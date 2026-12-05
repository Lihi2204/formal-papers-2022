module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragan Stankov, "The number of
   nonunimodular roots of a reciprocal polynomial", arXiv:2203.07710,
   https://arxiv.org/abs/2203.07710. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07710.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.ClusterPt

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import Papers.arxiv_2203_07710.LimitTheorem

/-!
# Trigonometric Envelope, Bounds for $H_{2n+2m-2}$, and Exact Table 2 Limit Ratios

This module formalizes Lemmas 2.4--2.5, Theorems 2.6 and 2.8, Corollary 2.9, and two exact Table 2
limit ratios ($P(2, 1)$ and $P(1, 3)$) of Stankov (`arXiv:2203.07710`, `LimitRatio.tex`):

- `lemma_cos_odd` (Lemma 2.4) and `lemma_cos_even` (Lemma 2.5): Dirichlet-kernel identities.
- `sin_half_mul_envelope_ones` and `thm_envelope_ones` (Theorem 2.6): closed form
  $E(t) = \sin((l+1)t/2) / \sin(t/2)$ when $b_0 = \cdots = b_l = 1$.
- `sum_sin_arithmetic`: exact sum $\sum_{j=1}^{m-1} \sin(j\pi/m)$.
- `bounds_limitRatioIntegral_H` and `thm_bounds_H` (Theorem 2.8): sharp lower and upper bounds
  for $LC(H_{2n+2m-2}) = LC(P_{m, 1})$ for every $m \ge 2$.
- `tendsto_lowerBound_H`, `tendsto_upperBound_H`, `cor_adherent_bounds_integral`, and
  `cor_adherent_bounds` (Corollary 2.9): every adherent point $A$ lies in $[2/\pi^2, 2/(3\pi)]$.
- `limitRatio_P21` and `limitRatio_P13`: exact Table 2 rows (2) and (2').
-/

public section

namespace Papers.arxiv_2203_07710

open Real Finset Filter MeasureTheory
open scoped Topology BigOperators

/-! ### Lemmas 2.4--2.5 and Theorem 2.6: Dirichlet-Kernel Envelope Formula -/

/-- Lemma 2.4 (`LimitRatio.tex:399-415`): for all $m \in \mathbb{N}$ and $t \in \mathbb{R}$,
$$\sin\frac{t}{2}\left(\sum_{j=1}^{m} 2 \cos(jt) + 1\right) = \sin\frac{(2m+1)t}{2}.$$ -/
theorem lemma_cos_odd (m : ℕ) (t : ℝ) :
    Real.sin (t / 2) * ((∑ j ∈ Finset.Icc 1 m, 2 * Real.cos ((j : ℝ) * t)) + 1) =
      Real.sin (((2 * m + 1 : ℕ) : ℝ) * t / 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hstep :
        Real.sin (t / 2) * (2 * Real.cos (((m + 1 : ℕ) : ℝ) * t)) =
          Real.sin (((2 * (m + 1) + 1 : ℕ) : ℝ) * t / 2) -
            Real.sin (((2 * m + 1 : ℕ) : ℝ) * t / 2) := by
      have h1 : (((2 * (m + 1) + 1 : ℕ) : ℝ) * t / 2) =
          (((m + 1 : ℕ) : ℝ) * t) + t / 2 := by push_cast; ring
      have h2 : (((2 * m + 1 : ℕ) : ℝ) * t / 2) =
          (((m + 1 : ℕ) : ℝ) * t) - t / 2 := by push_cast; ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
    linarith

/-- Lemma 2.5 (`LimitRatio.tex:417-429`): for all $m \in \mathbb{N}$ and $t \in \mathbb{R}$,
$$\sin\frac{t}{2}\sum_{j=1}^{m} 2 \cos\frac{(2j-1)t}{2} = \sin(mt).$$ -/
theorem lemma_cos_even (m : ℕ) (t : ℝ) :
    Real.sin (t / 2) *
        (∑ j ∈ Finset.Icc 1 m, 2 * Real.cos (((2 * j - 1 : ℕ) : ℝ) * t / 2)) =
      Real.sin ((m : ℝ) * t) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), mul_add, ih]
    have hstep :
        Real.sin (t / 2) * (2 * Real.cos (((2 * (m + 1) - 1 : ℕ) : ℝ) * t / 2)) =
          Real.sin (((m + 1 : ℕ) : ℝ) * t) - Real.sin ((m : ℝ) * t) := by
      rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
      have h1 : (((m + 1 : ℕ) : ℝ) * t) =
          (((2 * m + 1 : ℕ) : ℝ) * t / 2) + t / 2 := by push_cast; ring
      have h2 : ((m : ℝ) * t) =
          (((2 * m + 1 : ℕ) : ℝ) * t / 2) - t / 2 := by push_cast; ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
    linarith

/-- Theorem 2.6 (`LimitRatio.tex:431-462`, unguarded multiplied form): when
$b_0 = b_1 = \cdots = b_l = 1$,
$$\sin\frac{t}{2}\, E(t) = \sin\frac{(l+1)t}{2}.$$ -/
theorem sin_half_mul_envelope_ones {l : ℕ} {b : ℕ → ℤ} (hb : ∀ j ≤ l, b j = 1) (t : ℝ) :
    Real.sin (t / 2) * envelope l b t = Real.sin (((l + 1 : ℕ) : ℝ) * t / 2) := by
  rcases Nat.even_or_odd' l with ⟨m, rfl | rfl⟩
  · have hev : Even (2 * m) := ⟨m, by ring⟩
    rw [envelope_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hev h)]
    rw [show (2 * m) / 2 = m by omega, hb m (by omega)]
    have hsum :
        ∑ j ∈ Finset.range m,
            2 * (b j : ℝ) * Real.cos ((((2 * m : ℕ) : ℝ) / 2 - (j : ℝ)) * t) =
          ∑ j ∈ Finset.Icc 1 m, 2 * Real.cos ((j : ℝ) * t) := by
      refine Finset.sum_bij (fun j _ ↦ m - j) ?_ ?_ ?_ ?_
      · intro j hj
        have hjm : j < m := Finset.mem_range.mp hj
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 : j₁ < m := Finset.mem_range.mp hj₁
        have h2 : j₂ < m := Finset.mem_range.mp hj₂
        omega
      · intro J hJ
        rcases Finset.mem_Icc.mp hJ with ⟨h1, h2⟩
        exact ⟨m - J, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        have hjm : j < m := Finset.mem_range.mp hj
        rw [hb j (by omega), Int.cast_one, mul_one]
        congr 1; congr 1
        rw [Nat.cast_sub hjm.le]
        push_cast; ring
    rw [hsum, Int.cast_one]
    exact lemma_cos_odd m t
  · have hodd : ¬ Even (2 * m + 1) := by
      rintro ⟨r, hr⟩; omega
    rw [envelope_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hodd)]
    rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega]
    have hsum :
        ∑ j ∈ Finset.range (m + 1),
            2 * (b j : ℝ) * Real.cos ((((2 * m + 1 : ℕ) : ℝ) / 2 - (j : ℝ)) * t) =
          ∑ j ∈ Finset.Icc 1 (m + 1), 2 * Real.cos (((2 * j - 1 : ℕ) : ℝ) * t / 2) := by
      refine Finset.sum_bij (fun j _ ↦ m + 1 - j) ?_ ?_ ?_ ?_
      · intro j hj
        have hjm : j < m + 1 := Finset.mem_range.mp hj
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 : j₁ < m + 1 := Finset.mem_range.mp hj₁
        have h2 : j₂ < m + 1 := Finset.mem_range.mp hj₂
        omega
      · intro J hJ
        rcases Finset.mem_Icc.mp hJ with ⟨h1, h2⟩
        exact ⟨m + 1 - J, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        have hjm : j < m + 1 := Finset.mem_range.mp hj
        rw [hb j (by omega), Int.cast_one, mul_one]
        congr 1; congr 1
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * (m + 1 - j)),
          Nat.cast_mul, Nat.cast_sub (by omega : j ≤ m + 1)]
        push_cast; ring
    rw [hsum, lemma_cos_even (m + 1) t]
    congr 1; push_cast; ring

/-- Theorem 2.6 (`LimitRatio.tex:431-462`, eq. (11)): when $b_0 = b_1 = \cdots = b_l = 1$ and
$\sin(t/2) \ne 0$,
$$E(t) = \frac{\sin((l+1)t/2)}{\sin(t/2)}.$$ -/
theorem thm_envelope_ones {l : ℕ} {b : ℕ → ℤ} (hb : ∀ j ≤ l, b j = 1)
    {t : ℝ} (hsin : Real.sin (t / 2) ≠ 0) :
    envelope l b t = Real.sin (((l + 1 : ℕ) : ℝ) * t / 2) / Real.sin (t / 2) := by
  rw [eq_div_iff hsin, mul_comm]
  exact sin_half_mul_envelope_ones hb t

/-! ### Sum of Sines in Arithmetic Progression -/

/-- Sum-of-sines identity (`LimitRatio.tex:508`): for every integer $m \ge 2$,
$$\sum_{j=1}^{m-1} \sin\frac{j\pi}{m} =
  \frac{\sin\frac{(m-1)\pi}{2m}}{\sin\frac{\pi}{2m}}.$$ -/
theorem sum_sin_arithmetic {m : ℕ} (hm : 2 ≤ m) :
    ∑ j ∈ Finset.Icc 1 (m - 1), Real.sin ((j : ℝ) * Real.pi / (m : ℝ)) =
      Real.sin (((m - 1 : ℕ) : ℝ) * Real.pi / (2 * (m : ℝ))) /
        Real.sin (Real.pi / (2 * (m : ℝ))) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have harg_pos : 0 < Real.pi / (2 * (m : ℝ)) := by positivity
  have harg_lt : Real.pi / (2 * (m : ℝ)) < Real.pi := by
    have : (1 : ℝ) < 2 * (m : ℝ) := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    exact div_lt_self Real.pi_pos this
  have hsin_ne : Real.sin (Real.pi / (2 * (m : ℝ))) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt).ne'
  rw [eq_div_iff hsin_ne]
  have hmul :
      2 * Real.sin (Real.pi / (2 * (m : ℝ))) *
          ∑ j ∈ Finset.Icc 1 (m - 1), Real.sin ((j : ℝ) * Real.pi / (m : ℝ)) =
        2 * Real.sin (((m - 1 : ℕ) : ℝ) * Real.pi / (2 * (m : ℝ))) := by
    rw [Finset.mul_sum]
    have hterm : ∀ j ∈ Finset.Icc 1 (m - 1),
        2 * Real.sin (Real.pi / (2 * (m : ℝ))) * Real.sin ((j : ℝ) * Real.pi / (m : ℝ)) =
          Real.cos ((2 * (j : ℝ) - 1) * Real.pi / (2 * (m : ℝ))) -
            Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (2 * (m : ℝ))) := by
      intro j _
      have h1 : (2 * (j : ℝ) - 1) * Real.pi / (2 * (m : ℝ)) =
          (j : ℝ) * Real.pi / (m : ℝ) - Real.pi / (2 * (m : ℝ)) := by field_simp
      have h2 : (2 * (j : ℝ) + 1) * Real.pi / (2 * (m : ℝ)) =
          (j : ℝ) * Real.pi / (m : ℝ) + Real.pi / (2 * (m : ℝ)) := by field_simp
      rw [h1, h2, Real.cos_sub, Real.cos_add]; ring
    rw [Finset.sum_congr rfl hterm]
    have hteles : ∀ n : ℕ, 1 ≤ n →
        ∑ j ∈ Finset.Icc 1 n,
            (Real.cos ((2 * (j : ℝ) - 1) * Real.pi / (2 * (m : ℝ))) -
              Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (2 * (m : ℝ)))) =
          Real.cos (Real.pi / (2 * (m : ℝ))) -
            Real.cos ((2 * (n : ℝ) + 1) * Real.pi / (2 * (m : ℝ))) := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero =>
          simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one]
          norm_num
        | succ k' =>
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k' + 2), ih (by omega)]
          have heq : (2 * ((k' + 2 : ℕ) : ℝ) - 1) = 2 * ((k' + 1 : ℕ) : ℝ) + 1 := by
            push_cast; ring
          rw [heq]; ring
    have hsin_rhs :
        Real.sin (((m - 1 : ℕ) : ℝ) * Real.pi / (2 * (m : ℝ))) =
          Real.cos (Real.pi / (2 * (m : ℝ))) := by
      rw [Nat.cast_sub (by omega : 1 ≤ m)]
      have hpi : ((m : ℝ) - (1 : ℕ)) * Real.pi / (2 * (m : ℝ)) =
          Real.pi / 2 - Real.pi / (2 * (m : ℝ)) := by
        push_cast; field_simp
      rw [hpi, Real.sin_pi_div_two_sub]
    have hcos_end :
        Real.cos ((2 * ((m - 1 : ℕ) : ℝ) + 1) * Real.pi / (2 * (m : ℝ))) =
          -Real.cos (Real.pi / (2 * (m : ℝ))) := by
      rw [Nat.cast_sub (by omega : 1 ≤ m)]
      have hpi : (2 * ((m : ℝ) - (1 : ℕ)) + 1) * Real.pi / (2 * (m : ℝ)) =
          Real.pi - Real.pi / (2 * (m : ℝ)) := by
        push_cast; field_simp; ring
      rw [hpi, Real.cos_pi_sub]
    rw [hteles (m - 1) (by omega), hcos_end, hsin_rhs]; ring
  linarith

/-! ### Private Helpers for Interval Integrals and Trigonometric Bounds -/

private lemma intervalIntegrable_ite_one_zero {P : ℝ → Prop} [DecidablePred P]
    (hP : MeasurableSet {x : ℝ | P x}) (a b : ℝ) :
    IntervalIntegrable (fun x ↦ if P x then (1 : ℝ) else 0) volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun ?_ ?_
  · exact (measurable_const.ite hP measurable_const).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x ↦ by dsimp only; split_ifs <;> simp

private lemma intervalIntegral_ite_lt {a b q : ℝ} (haq : a ≤ q) (hqb : q ≤ b) :
    ∫ u in a..b, (if u < q then (1 : ℝ) else 0) = q - a := by
  have hint : ∀ x y : ℝ,
      IntervalIntegrable (fun u ↦ if u < q then (1 : ℝ) else 0) volume x y :=
    fun x y ↦ intervalIntegrable_ite_one_zero measurableSet_Iio x y
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint a q) (hint q b)]
  have h1 : ∫ u in a..q, (if u < q then (1 : ℝ) else 0) = ∫ _ in a..q, (1 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ u ∂volume, u ≠ q := by rw [ae_iff]; simp
    filter_upwards [hne] with u hu hmem
    rw [Set.uIoc_of_le haq] at hmem
    simp [lt_of_le_of_ne hmem.2 hu]
  have h2 : ∫ u in q..b, (if u < q then (1 : ℝ) else 0) = ∫ _ in q..b, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun u hmem ↦ ?_
    rw [Set.uIcc_of_le hqb] at hmem
    simp [not_lt_of_ge hmem.1]
  rw [h1, h2, intervalIntegral.integral_const, intervalIntegral.integral_zero, add_zero,
    smul_eq_mul, mul_one]

private lemma sum_range_two_mul (m : ℕ) (h : ℕ → ℝ) :
    ∑ k ∈ Finset.range (2 * m), h k =
      (∑ j ∈ Finset.range m, h (2 * j)) + ∑ j ∈ Finset.range m, h (2 * j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

private lemma abs_sin_nat_mul_pi_sub (m : ℕ) (x : ℝ) :
    |Real.sin ((m : ℝ) * Real.pi - x)| = |Real.sin x| := by
  rw [Real.sin_sub, Real.sin_nat_mul_pi, zero_mul, zero_sub, abs_neg, abs_mul,
    Real.cos_nat_mul_pi, abs_pow, abs_neg, abs_one, one_pow, one_mul]

private lemma abs_sin_nat_mul_pi_add (j : ℕ) (x : ℝ) :
    |Real.sin ((j : ℝ) * Real.pi + x)| = |Real.sin x| := by
  rw [Real.sin_add, Real.sin_nat_mul_pi, zero_mul, zero_add, abs_mul,
    Real.cos_nat_mul_pi, abs_pow, abs_neg, abs_one, one_pow, one_mul]

private lemma sin_gt_three_div_pi_mul {x : ℝ} (hx0 : 0 < x) (hx1 : x < Real.pi / 6) :
    (3 / Real.pi) * x < Real.sin x := by
  by_contra hle
  push Not at hle
  let g : ℝ → ℝ := fun t ↦ Real.sin t - (3 / Real.pi) * t
  have hderiv : ∀ t, HasDerivAt g (Real.cos t - 3 / Real.pi) t := fun t ↦ by
    have h2 : HasDerivAt (fun s : ℝ ↦ (3 / Real.pi) * s) (3 / Real.pi) t := by
      simpa using (hasDerivAt_id' t).const_mul (3 / Real.pi)
    exact (Real.hasDerivAt_sin t).fun_sub h2
  have hcont : Continuous g := by fun_prop
  have hdiff : ∀ t, DifferentiableAt ℝ g t := fun t ↦ (hderiv t).differentiableAt
  have hg0 : g 0 = 0 := by simp [g]
  have hgp : g (Real.pi / 6) = 0 := by
    simp only [g, Real.sin_pi_div_six]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp; ring
  have hgx : g x ≤ 0 := by simp only [g]; linarith
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_deriv_eq_slope g hx0 hcont.continuousOn
    (fun t _ ↦ (hdiff t).differentiableWithinAt)
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_deriv_eq_slope g hx1 hcont.continuousOn
    (fun t _ ↦ (hdiff t).differentiableWithinAt)
  rw [(hderiv c₁).deriv, hg0, sub_zero, sub_zero] at hslope₁
  rw [(hderiv c₂).deriv, hgp, zero_sub] at hslope₂
  have hcos₁ : Real.cos c₁ ≤ 3 / Real.pi := by
    have : g x / x ≤ 0 := div_nonpos_of_nonpos_of_nonneg hgx hx0.le
    linarith
  have hcos₂ : 3 / Real.pi ≤ Real.cos c₂ := by
    have : 0 ≤ -g x / (Real.pi / 6 - x) := div_nonneg (by linarith) (by linarith)
    linarith
  have hlt : Real.cos c₂ < Real.cos c₁ := by
    refine Real.strictAntiOn_cos ?_ ?_ (hc₁.2.trans hc₂.1)
    · exact ⟨hc₁.1.le, by linarith [hc₁.2, Real.pi_pos]⟩
    · exact ⟨by linarith [hc₁.1, hc₁.2, hc₂.1], by linarith [hc₂.2, Real.pi_pos]⟩
  linarith

private lemma sin_lt_one_of_ne_pi_div_two {x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi)
    (hne : x ≠ Real.pi / 2) : Real.sin x < 1 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · calc Real.sin x < Real.sin (Real.pi / 2) :=
          Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hlt.le⟩
            ⟨by linarith [Real.pi_pos], le_rfl⟩ hlt
      _ = 1 := Real.sin_pi_div_two
  · calc Real.sin x < Real.sin (Real.pi / 2) := by
          have hsub : Real.pi - x < Real.pi / 2 := by linarith
          rw [← Real.sin_pi_sub]
          exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hsub.le⟩
            ⟨by linarith [Real.pi_pos], le_rfl⟩ hsub
      _ = 1 := Real.sin_pi_div_two

private lemma single_branch_integral {m j : ℕ} (hm : 2 ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m - 1) :
    ∃ q : ℝ,
      Real.sin ((j : ℝ) * Real.pi / (m : ℝ)) / (2 * (m : ℝ) + 1) < q ∧
      q < Real.sin ((j : ℝ) * Real.pi / (m : ℝ)) / (6 * (m : ℝ) / Real.pi - 1) ∧
      (∫ u in (0 : ℝ)..(Real.pi / (2 * (m : ℝ))),
        if 2 * |Real.sin ((m : ℝ) * ((j : ℝ) * Real.pi / (m : ℝ) + u))| <
            Real.sin ((j : ℝ) * Real.pi / (m : ℝ) + u)
        then (1 : ℝ) else 0) = q := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hjltm : (j : ℝ) < (m : ℝ) := by exact_mod_cast (show j < m by omega)
  have hδ6_pos : 0 < Real.pi / (6 * (m : ℝ)) := by positivity
  have hδ2_pos : 0 < Real.pi / (2 * (m : ℝ)) := by positivity
  have hδ6_lt_δ2 : Real.pi / (6 * (m : ℝ)) < Real.pi / (2 * (m : ℝ)) :=
    div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
  set α : ℝ := (j : ℝ) * Real.pi / (m : ℝ)
  have hα_pos : 0 < α := by positivity
  have hα_lt_pi : α < Real.pi := by
    rw [div_lt_iff₀ hmpos]; nlinarith [Real.pi_pos]
  have hsinα_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt_pi
  let φ : ℝ → ℝ := fun u ↦ 2 * Real.sin ((m : ℝ) * u) - Real.sin (α + u)
  have hφ_deriv : ∀ u,
      HasDerivAt φ (2 * (m : ℝ) * Real.cos ((m : ℝ) * u) - Real.cos (α + u)) u := fun u ↦ by
    have hm_d : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * t) (m : ℝ) u := by
      simpa using (hasDerivAt_id' u).const_mul (m : ℝ)
    have h1 : HasDerivAt (fun t ↦ 2 * Real.sin ((m : ℝ) * t))
        (2 * (Real.cos ((m : ℝ) * u) * (m : ℝ))) u :=
      (hm_d.sin).const_mul 2
    have ha_d : HasDerivAt (fun t : ℝ ↦ α + t) 1 u := (hasDerivAt_id' u).const_add α
    have h2 : HasDerivAt (fun t ↦ Real.sin (α + t)) (Real.cos (α + u) * 1) u := ha_d.sin
    convert h1.fun_sub h2 using 1; ring
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_mono : StrictMonoOn φ (Set.Icc 0 (Real.pi / (6 * (m : ℝ)))) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / (6 * (m : ℝ))))
      hφ_cont.continuousOn fun u hu ↦ ?_
    rw [interior_Icc] at hu
    rw [(hφ_deriv u).deriv]
    have hmu_le : (m : ℝ) * u ≤ Real.pi / 3 := by
      have h1 : (m : ℝ) * u ≤ (m : ℝ) * (Real.pi / (6 * (m : ℝ))) :=
        mul_le_mul_of_nonneg_left hu.2.le hmpos.le
      have h2 : (m : ℝ) * (Real.pi / (6 * (m : ℝ))) = Real.pi / 6 := by field_simp
      linarith [Real.pi_pos]
    have hcos_ge : (1 : ℝ) / 2 ≤ Real.cos ((m : ℝ) * u) := by
      rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨mul_nonneg hmpos.le hu.1.le, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        hmu_le
    have hcos_le : Real.cos (α + u) ≤ 1 := Real.cos_le_one _
    nlinarith
  have hφ0 : φ 0 < 0 := by
    simp only [φ, mul_zero, Real.sin_zero, add_zero]; linarith
  have hφ6 : 0 < φ (Real.pi / (6 * (m : ℝ))) := by
    simp only [φ]
    have harg1 : (m : ℝ) * (Real.pi / (6 * (m : ℝ))) = Real.pi / 6 := by field_simp
    rw [harg1, Real.sin_pi_div_six]
    have hsum : α + Real.pi / (6 * (m : ℝ)) =
        (6 * (j : ℝ) + 1) * Real.pi / (6 * (m : ℝ)) := by
      simp only [α]; field_simp
    have harg2_lt : α + Real.pi / (6 * (m : ℝ)) < Real.pi := by
      have hje : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show j + 1 ≤ m by omega)
      rw [hsum, div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    have harg2_ne : α + Real.pi / (6 * (m : ℝ)) ≠ Real.pi / 2 := by
      intro heq
      rw [hsum] at heq
      have hreal : (6 * (j : ℝ) + 1) * 2 = 6 * (m : ℝ) := by
        have h1 : (6 * (j : ℝ) + 1) * Real.pi = Real.pi / 2 * (6 * (m : ℝ)) :=
          (div_eq_iff (by positivity : (6 * (m : ℝ)) ≠ 0)).mp heq
        nlinarith [Real.pi_pos]
      have hnat : (6 * j + 1) * 2 = 6 * m := by exact_mod_cast hreal
      omega
    linarith [sin_lt_one_of_ne_pi_div_two (by linarith) harg2_lt harg2_ne]
  obtain ⟨q, hq_mem, hφq⟩ :=
    intermediate_value_Icc hδ6_pos.le hφ_cont.continuousOn ⟨hφ0.le, hφ6.le⟩
  have hq_pos : 0 < q := lt_of_le_of_ne hq_mem.1 fun h ↦ by rw [← h] at hφq; linarith
  have hq_lt6 : q < Real.pi / (6 * (m : ℝ)) :=
    lt_of_le_of_ne hq_mem.2 fun h ↦ by rw [h] at hφq; linarith
  refine ⟨q, ?_, ?_, ?_⟩
  · -- Lower bound r_j < q
    set r : ℝ := Real.sin α / (2 * (m : ℝ) + 1)
    have hr_pos : 0 < r := by positivity
    have hr_lt6 : r < Real.pi / (6 * (m : ℝ)) := by
      have h1 : r ≤ 1 / (2 * (m : ℝ) + 1) :=
        div_le_div_of_nonneg_right (Real.sin_le_one α) (by positivity)
      have h2 : 1 / (2 * (m : ℝ) + 1) < Real.pi / (6 * (m : ℝ)) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Real.pi_gt_three]
      linarith
    have hφr : φ r < 0 := by
      simp only [φ]
      have hsin_lt : Real.sin ((m : ℝ) * r) < (m : ℝ) * r := Real.sin_lt (by positivity)
      have hlip : |Real.sin (α + r) - Real.sin α| ≤ |α + r - α| :=
        Real.abs_sin_sub_sin_le (α + r) α
      rw [add_sub_cancel_left, abs_of_pos hr_pos] at hlip
      have hsin_ge : Real.sin α - r ≤ Real.sin (α + r) := by
        linarith [(abs_le.mp hlip).1]
      have hr_mul : (2 * (m : ℝ) + 1) * r = Real.sin α :=
        mul_div_cancel₀ (Real.sin α) (by positivity)
      linarith
    by_contra hnot
    push Not at hnot
    have hle : φ q ≤ φ r := hφ_mono.monotoneOn hq_mem ⟨hr_pos.le, hr_lt6.le⟩ hnot
    linarith
  · -- Upper bound q < p_j
    set p : ℝ := Real.sin α / (6 * (m : ℝ) / Real.pi - 1)
    have hdenom_pos : 0 < 6 * (m : ℝ) / Real.pi - 1 := by
      rw [sub_pos, one_lt_div Real.pi_pos]
      linarith [Real.pi_lt_four]
    have hp_pos : 0 < p := div_pos hsinα_pos hdenom_pos
    by_cases hp6 : Real.pi / (6 * (m : ℝ)) ≤ p
    · linarith
    · push Not at hp6
      have hmp_lt : (m : ℝ) * p < Real.pi / 6 := by
        have h1 : (m : ℝ) * p < (m : ℝ) * (Real.pi / (6 * (m : ℝ))) :=
          mul_lt_mul_of_pos_left hp6 hmpos
        have h2 : (m : ℝ) * (Real.pi / (6 * (m : ℝ))) = Real.pi / 6 := by field_simp
        linarith
      have hsin_gt : (3 / Real.pi) * ((m : ℝ) * p) < Real.sin ((m : ℝ) * p) :=
        sin_gt_three_div_pi_mul (by positivity) hmp_lt
      have hlip : |Real.sin (α + p) - Real.sin α| ≤ |α + p - α| :=
        Real.abs_sin_sub_sin_le (α + p) α
      rw [add_sub_cancel_left, abs_of_pos hp_pos] at hlip
      have hsin_le : Real.sin (α + p) ≤ Real.sin α + p := by
        linarith [(abs_le.mp hlip).2]
      have hp_mul : (6 * (m : ℝ) / Real.pi - 1) * p = Real.sin α :=
        mul_div_cancel₀ (Real.sin α) hdenom_pos.ne'
      have hφp : 0 < φ p := by
        simp only [φ]
        have hlin : Real.sin α + p = 2 * ((3 / Real.pi) * ((m : ℝ) * p)) := by
          linarith [show 6 * (m : ℝ) / Real.pi * p = 2 * ((3 / Real.pi) * ((m : ℝ) * p)) by ring]
        linarith
      by_contra hnot
      push Not at hnot
      have hle : φ p ≤ φ q := hφ_mono.monotoneOn ⟨hp_pos.le, hp6.le⟩ hq_mem hnot
      linarith
  · -- Integral evaluation equals q
    have hcongr :
        ∫ u in (0 : ℝ)..(Real.pi / (2 * (m : ℝ))),
          (if 2 * |Real.sin ((m : ℝ) * (α + u))| < Real.sin (α + u) then (1 : ℝ) else 0) =
        ∫ u in (0 : ℝ)..(Real.pi / (2 * (m : ℝ))),
          (if u < q then (1 : ℝ) else 0) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le hδ2_pos.le] at hu
      have hmul_eq : (m : ℝ) * (α + u) = (j : ℝ) * Real.pi + (m : ℝ) * u := by
        simp only [α]; field_simp
      rw [hmul_eq, abs_sin_nat_mul_pi_add]
      have hmu_le : (m : ℝ) * u ≤ Real.pi / 2 := by
        have h1 : (m : ℝ) * u ≤ (m : ℝ) * (Real.pi / (2 * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hu.2 hmpos.le
        have h2 : (m : ℝ) * (Real.pi / (2 * (m : ℝ))) = Real.pi / 2 := by field_simp
        linarith
      have hsin_nn : 0 ≤ Real.sin ((m : ℝ) * u) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hmpos.le hu.1) (by linarith [Real.pi_pos])
      rw [abs_of_nonneg hsin_nn]
      have hiff : 2 * Real.sin ((m : ℝ) * u) < Real.sin (α + u) ↔ u < q := by
        constructor
        · intro hlt
          by_contra hge
          push Not at hge
          by_cases hu6 : u ≤ Real.pi / (6 * (m : ℝ))
          · have hle : φ q ≤ φ u := hφ_mono.monotoneOn hq_mem ⟨hu.1, hu6⟩ hge
            simp only [φ] at hle hφq; linarith
          · push Not at hu6
            have hmu_ge : Real.pi / 6 ≤ (m : ℝ) * u := by
              have h1 : (m : ℝ) * (Real.pi / (6 * (m : ℝ))) ≤ (m : ℝ) * u :=
                mul_le_mul_of_nonneg_left hu6.le hmpos.le
              have h2 : (m : ℝ) * (Real.pi / (6 * (m : ℝ))) = Real.pi / 6 := by field_simp
              linarith
            have hsin_ge : (1 : ℝ) / 2 ≤ Real.sin ((m : ℝ) * u) := by
              rw [← Real.sin_pi_div_six]
              exact Real.strictMonoOn_sin.monotoneOn
                ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
                ⟨by linarith [Real.pi_pos], hmu_le⟩ hmu_ge
            linarith [Real.sin_le_one (α + u)]
        · intro hlt
          have hφu : φ u < φ q := hφ_mono ⟨hu.1, (hlt.trans hq_lt6).le⟩ hq_mem hlt
          simp only [φ] at hφu hφq; linarith
      simp only [hiff]
    rw [hcongr, intervalIntegral_ite_lt hq_pos.le (hq_lt6.trans hδ6_lt_δ2).le, sub_zero]

/-! ### Theorem 2.8: Sharp Bounds for `limitRatioIntegral` of $H_{2n+2m-2}$ -/

/-- Theorem 2.8 (`LimitRatio.tex:478-510`, integral form): for every integer $m \ge 2$,
$$\frac{2}{\pi(2m+1)} \frac{\sin\frac{(m-1)\pi}{2m}}{\sin\frac{\pi}{2m}} <
  \text{limitRatioIntegral } 0\ (m-1)\ 1\ 1 <
  \frac{2}{6m-\pi} \frac{\sin\frac{(m-1)\pi}{2m}}{\sin\frac{\pi}{2m}}.$$ -/
theorem bounds_limitRatioIntegral_H {m : ℕ} (hm : 2 ≤ m) :
    (2 / (Real.pi * (2 * (m : ℝ) + 1))) *
      (Real.sin (((m - 1 : ℕ) : ℝ) * Real.pi / (2 * (m : ℝ))) /
        Real.sin (Real.pi / (2 * (m : ℝ)))) <
    limitRatioIntegral 0 (m - 1) (fun _ ↦ 1) (fun _ ↦ 1) ∧
    limitRatioIntegral 0 (m - 1) (fun _ ↦ 1) (fun _ ↦ 1) <
    (2 / (6 * (m : ℝ) - Real.pi)) *
      (Real.sin (((m - 1 : ℕ) : ℝ) * Real.pi / (2 * (m : ℝ))) /
        Real.sin (Real.pi / (2 * (m : ℝ)))) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set f : ℝ → ℝ := fun t ↦ if 2 * |Real.sin ((m : ℝ) * t)| < Real.sin t then 1 else 0
  have hf_meas : MeasurableSet {t : ℝ | 2 * |Real.sin ((m : ℝ) * t)| < Real.sin t} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b :=
    fun a b ↦ intervalIntegrable_ite_one_zero hf_meas a b
  -- Step 1: rewrite limitRatioIntegral as π⁻¹ * ∫ t in 0..π, f t
  have hrew : limitRatioIntegral 0 (m - 1) (fun _ ↦ 1) (fun _ ↦ 1) =
      Real.pi⁻¹ * ∫ t in (0 : ℝ)..Real.pi, f t := by
    rw [limitRatioIntegral_eq]
    have hcomp :
        ∫ T in (0 : ℝ)..(2 * Real.pi),
            limitIndicatorStrict 0 (m - 1) (fun _ ↦ 1) (fun _ ↦ 1) T =
          2 * ∫ t in (0 : ℝ)..Real.pi,
            limitIndicatorStrict 0 (m - 1) (fun _ ↦ 1) (fun _ ↦ 1) (2 * t) := by
      have h := intervalIntegral.mul_integral_comp_mul_left
        (f := limitIndicatorStrict 0 (m - 1) (fun _ ↦ 1) (fun _ ↦ 1))
        (a := (0 : ℝ)) (b := Real.pi) (c := (2 : ℝ))
      simp only [mul_zero] at h
      exact h.symm
    rw [hcomp]
    have hpi_inv : (2 * Real.pi)⁻¹ * (2 * ∫ t in (0 : ℝ)..Real.pi,
        limitIndicatorStrict 0 (m - 1) (fun _ ↦ 1) (fun _ ↦ 1) (2 * t)) =
      Real.pi⁻¹ * ∫ t in (0 : ℝ)..Real.pi,
        limitIndicatorStrict 0 (m - 1) (fun _ ↦ 1) (fun _ ↦ 1) (2 * t) := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
    rw [hpi_inv]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ t ∂volume, t ≠ Real.pi := by rw [ae_iff]; simp
    filter_upwards [hne] with t ht hmem
    rw [Set.uIoc_of_le Real.pi_pos.le] at hmem
    have hsin_pos : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi hmem.1 (lt_of_le_of_ne hmem.2 ht)
    have hcc : |centralCos 0 (fun _ ↦ 1) (2 * t)| = 1 / 2 := by
      rw [centralCos_eq, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]
      norm_num
    have henv : envelope (m - 1) (fun _ ↦ 1) (2 * t) =
        Real.sin ((m : ℝ) * t) / Real.sin t := by
      have h := thm_envelope_ones (l := m - 1) (b := fun _ ↦ 1) (fun _ _ ↦ rfl) (t := 2 * t)
        (by simpa using hsin_pos.ne')
      rw [h, show ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) by exact_mod_cast (show m - 1 + 1 = m by omega)]
      congr 2 <;> ring
    rw [limitIndicatorStrict_eq, hcc, henv, abs_div, abs_of_pos hsin_pos]
    have hiff : |Real.sin ((m : ℝ) * t)| / Real.sin t < 1 / 2 ↔
        2 * |Real.sin ((m : ℝ) * t)| < Real.sin t := by
      rw [div_lt_div_iff₀ hsin_pos two_pos]; ring_nf
    simp only [f, hiff]
  -- Step 2: partition [0, π] into 2m uniform subintervals of width δ = π / (2m)
  set δ : ℝ := Real.pi / (2 * (m : ℝ))
  have hδ_pos : 0 < δ := by positivity
  let g : ℕ → ℝ := fun k ↦ ∫ t in ((k : ℝ) * δ)..(((k + 1 : ℕ) : ℝ) * δ), f t
  have hpart : ∫ t in (0 : ℝ)..Real.pi, f t = ∑ k ∈ Finset.range (2 * m), g k := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (f := f) (a := fun k : ℕ ↦ (k : ℝ) * δ) (n := 2 * m)
      (fun k _ ↦ hf_int _ _)
    have h0 : ((0 : ℕ) : ℝ) * δ = 0 := by simp
    have htop : ((2 * m : ℕ) : ℝ) * δ = Real.pi := by
      simp only [δ]; push_cast; field_simp
    rw [h0, htop] at hsum
    exact hsum.symm
  -- Step 3: symmetry f (π - t) = f t implies g (2m - 1 - k) = g k
  have hf_symm : ∀ t, f (Real.pi - t) = f t := fun t ↦ by
    simp only [f, Real.sin_pi_sub, mul_sub, abs_sin_nat_mul_pi_sub]
  have hg_symm : ∀ k < 2 * m, g (2 * m - 1 - k) = g k := fun k hk ↦ by
    simp only [g]
    have hcomp := intervalIntegral.integral_comp_sub_left f Real.pi
      (a := (k : ℝ) * δ) (b := ((k + 1 : ℕ) : ℝ) * δ)
    simp_rw [hf_symm] at hcomp
    have ha : Real.pi - ((k + 1 : ℕ) : ℝ) * δ = ((2 * m - 1 - k : ℕ) : ℝ) * δ := by
      rw [Nat.cast_sub (by omega : k ≤ 2 * m - 1), Nat.cast_sub (by omega : 1 ≤ 2 * m)]
      simp only [δ]; push_cast; field_simp; ring
    have hb : Real.pi - (k : ℝ) * δ = ((2 * m - 1 - k + 1 : ℕ) : ℝ) * δ := by
      rw [show 2 * m - 1 - k + 1 = 2 * m - k by omega, Nat.cast_sub (by omega : k ≤ 2 * m)]
      simp only [δ]; push_cast; field_simp
    rw [ha, hb] at hcomp
    exact hcomp.symm
  -- Step 4: collapse to 2 * ∑_{j=1}^{m-1} g (2 * j) since g 0 = 0
  have hg0 : g 0 = 0 := by
    simp only [g, Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul]
    have hzero : ∫ t in (0 : ℝ)..δ, f t = ∫ _ in (0 : ℝ)..δ, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hδ_pos.le] at ht
      have hmt_le : (m : ℝ) * t ≤ Real.pi / 2 := by
        have h1 : (m : ℝ) * t ≤ (m : ℝ) * δ := mul_le_mul_of_nonneg_left ht.2 hmpos.le
        have h2 : (m : ℝ) * δ = Real.pi / 2 := by simp only [δ]; field_simp
        linarith
      have hmt_nn : 0 ≤ (m : ℝ) * t := mul_nonneg hmpos.le ht.1
      have hjordan : 2 / Real.pi * ((m : ℝ) * t) ≤ Real.sin ((m : ℝ) * t) :=
        Real.mul_le_sin hmt_nn hmt_le
      have hsin_nn : 0 ≤ Real.sin ((m : ℝ) * t) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hmt_nn (by linarith [Real.pi_pos])
      have hcoeff : (1 : ℝ) ≤ 4 * (m : ℝ) / Real.pi := by
        rw [le_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_four]
      have hbound : Real.sin t ≤ 2 * |Real.sin ((m : ℝ) * t)| := by
        rw [abs_of_nonneg hsin_nn]
        calc Real.sin t ≤ t := Real.sin_le ht.1
          _ ≤ (4 * (m : ℝ) / Real.pi) * t := le_mul_of_one_le_left ht.1 hcoeff
          _ = 2 * (2 / Real.pi * ((m : ℝ) * t)) := by ring
          _ ≤ 2 * Real.sin ((m : ℝ) * t) := by linarith
      simp [f, not_lt_of_ge hbound]
    rw [hzero, intervalIntegral.integral_zero]
  have hsum_even : ∫ t in (0 : ℝ)..Real.pi, f t =
      2 * ∑ j ∈ Finset.Icc 1 (m - 1), g (2 * j) := by
    rw [hpart, sum_range_two_mul]
    have hodd_eq : ∑ j ∈ Finset.range m, g (2 * j + 1) =
        ∑ j ∈ Finset.range m, g (2 * j) := by
      rw [← Finset.sum_range_reflect (fun j ↦ g (2 * j)) m]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j < m := Finset.mem_range.mp hj
      have hidx : 2 * m - 1 - (2 * j + 1) = 2 * (m - 1 - j) := by omega
      rw [← hg_symm (2 * j + 1) (by omega), hidx]
    rw [hodd_eq, ← two_mul]
    congr 1
    have hrange : Finset.range m = insert 0 (Finset.Icc 1 (m - 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp), mul_zero, hg0, zero_add]
  -- Step 5: apply single_branch_integral to each j ∈ Icc 1 (m - 1)
  have hbranch : ∀ j ∈ Finset.Icc 1 (m - 1),
      Real.sin ((j : ℝ) * Real.pi / (m : ℝ)) / (2 * (m : ℝ) + 1) < g (2 * j) ∧
      g (2 * j) < Real.sin ((j : ℝ) * Real.pi / (m : ℝ)) / (6 * (m : ℝ) / Real.pi - 1) := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
    obtain ⟨q, hr, hp, hq⟩ := single_branch_integral hm hj1 hjm
    have hg_eq : g (2 * j) = q := by
      simp only [g]
      have hshift := intervalIntegral.integral_comp_add_left f ((j : ℝ) * Real.pi / (m : ℝ))
        (a := (0 : ℝ)) (b := δ)
      have ha : (j : ℝ) * Real.pi / (m : ℝ) + 0 = ((2 * j : ℕ) : ℝ) * δ := by
        simp only [δ, add_zero]; push_cast; field_simp
      have hb : (j : ℝ) * Real.pi / (m : ℝ) + δ = ((2 * j + 1 : ℕ) : ℝ) * δ := by
        simp only [δ]; push_cast; field_simp
      rw [ha, hb] at hshift
      rw [← hshift]
      exact hq
    rw [hg_eq]
    exact ⟨hr, hp⟩
  have hne : (Finset.Icc 1 (m - 1)).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hlow_sum :
      ∑ j ∈ Finset.Icc 1 (m - 1),
          Real.sin ((j : ℝ) * Real.pi / (m : ℝ)) / (2 * (m : ℝ) + 1) <
        ∑ j ∈ Finset.Icc 1 (m - 1), g (2 * j) :=
    Finset.sum_lt_sum_of_nonempty hne fun j hj ↦ (hbranch j hj).1
  have hhigh_sum :
      ∑ j ∈ Finset.Icc 1 (m - 1), g (2 * j) <
        ∑ j ∈ Finset.Icc 1 (m - 1),
          Real.sin ((j : ℝ) * Real.pi / (m : ℝ)) / (6 * (m : ℝ) / Real.pi - 1) :=
    Finset.sum_lt_sum_of_nonempty hne fun j hj ↦ (hbranch j hj).2
  rw [← Finset.sum_div] at hlow_sum hhigh_sum
  rw [sum_sin_arithmetic hm] at hlow_sum hhigh_sum
  set S : ℝ :=
    Real.sin (((m - 1 : ℕ) : ℝ) * Real.pi / (2 * (m : ℝ))) /
      Real.sin (Real.pi / (2 * (m : ℝ)))
  rw [hrew, hsum_even]
  have h2pi_pos : (0 : ℝ) < 2 / Real.pi := by positivity
  have hlow_mul := mul_lt_mul_of_pos_left hlow_sum h2pi_pos
  have hhigh_mul := mul_lt_mul_of_pos_left hhigh_sum h2pi_pos
  have hmid : Real.pi⁻¹ * (2 * ∑ j ∈ Finset.Icc 1 (m - 1), g (2 * j)) =
      2 / Real.pi * ∑ j ∈ Finset.Icc 1 (m - 1), g (2 * j) := by ring
  rw [hmid]
  constructor
  · have heq : (2 / (Real.pi * (2 * (m : ℝ) + 1))) * S =
        2 / Real.pi * (S / (2 * (m : ℝ) + 1)) := by field_simp
    rw [heq]; exact hlow_mul
  · have heq : (2 / (6 * (m : ℝ) - Real.pi)) * S =
        2 / Real.pi * (S / (6 * (m : ℝ) / Real.pi - 1)) := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hd2 : 6 * (m : ℝ) - Real.pi ≠ 0 := by linarith [Real.pi_lt_four]
      have hd3 : 6 * (m : ℝ) / Real.pi - 1 ≠ 0 := by
        have : 1 < 6 * (m : ℝ) / Real.pi :=
          (one_lt_div Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
        linarith
      field_simp
    rw [heq]; exact hhigh_mul

/-! ### Corollary 2.9: Adherent Point Bounds -/

private lemma tendsto_sin_pi_div_two_mul_ratio :
    Tendsto (fun m : ℕ ↦ (m : ℝ) * Real.sin (Real.pi / (2 * (m : ℝ))))
      atTop (𝓝 (Real.pi / 2)) := by
  have hderiv : Tendsto (fun x : ℝ ↦ Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
    simpa [div_eq_inv_mul] using (Real.hasDerivAt_sin 0).tendsto_slope_zero
  have harg : Tendsto (fun m : ℕ ↦ Real.pi / (2 * (m : ℝ))) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h2m : Tendsto (fun m : ℕ ↦ 2 * (m : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop h2m
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      exact (div_pos Real.pi_pos (by positivity)).ne'
  have hcomp := (hderiv.comp harg).const_mul (Real.pi / 2)
  rw [mul_one] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [Function.comp_apply]
  field_simp

private lemma tendsto_sin_top_H :
    Tendsto (fun m : ℕ ↦ Real.sin (((m - 1 : ℕ) : ℝ) * Real.pi / (2 * (m : ℝ))))
      atTop (𝓝 1) := by
  have harg : Tendsto (fun m : ℕ ↦ Real.pi / (2 * (m : ℝ))) atTop (𝓝 0) := by
    have h2m : Tendsto (fun m : ℕ ↦ 2 * (m : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop h2m
  have hcos : Tendsto (fun m : ℕ ↦ Real.cos (Real.pi / (2 * (m : ℝ)))) atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp harg
  refine hcos.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_sub hm]
  have hpi : ((m : ℝ) - (1 : ℕ)) * Real.pi / (2 * (m : ℝ)) =
      Real.pi / 2 - Real.pi / (2 * (m : ℝ)) := by
    push_cast; field_simp
  rw [hpi, Real.sin_pi_div_two_sub]

/-- Limit of the lower bound in Theorem 2.8 (`LimitRatio.tex:518`):
$$\lim_{m \to \infty} \frac{2}{\pi(2m+1)}
  \frac{\sin\frac{(m-1)\pi}{2m}}{\sin\frac{\pi}{2m}} = \frac{2}{\pi^2}.$$ -/
theorem tendsto_lowerBound_H :
    Tendsto
      (fun m : ℕ ↦
        (2 / (Real.pi * (2 * (m : ℝ) + 1))) *
          (Real.sin (((m - 1 : ℕ) : ℝ) * Real.pi / (2 * (m : ℝ))) /
            Real.sin (Real.pi / (2 * (m : ℝ)))))
      atTop (𝓝 (2 / Real.pi ^ 2)) := by
  have hrat : Tendsto (fun m : ℕ ↦ (m : ℝ) / (2 * (m : ℝ) + 1)) atTop (𝓝 (1 / 2)) := by
    have hinv : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hden : Tendsto (fun m : ℕ ↦ (2 : ℝ) + (m : ℝ)⁻¹) atTop (𝓝 2) := by
      simpa using tendsto_const_nhds.add hinv
    have hq : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (2 + (m : ℝ)⁻¹)) atTop (𝓝 (1 / 2)) :=
      tendsto_const_nhds.div hden two_ne_zero
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hlim :
      Tendsto
        (fun m : ℕ ↦
          (2 / Real.pi) * ((m : ℝ) / (2 * (m : ℝ) + 1)) *
            (Real.sin (((m - 1 : ℕ) : ℝ) * Real.pi / (2 * (m : ℝ))) /
              ((m : ℝ) * Real.sin (Real.pi / (2 * (m : ℝ))))))
        atTop (𝓝 ((2 / Real.pi) * (1 / 2) * (1 / (Real.pi / 2)))) :=
    (tendsto_const_nhds.mul hrat).mul
      (tendsto_sin_top_H.div tendsto_sin_pi_div_two_mul_ratio (by positivity))
  have hval : (2 / Real.pi) * (1 / 2) * (1 / (Real.pi / 2)) = 2 / Real.pi ^ 2 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Limit of the upper bound in Theorem 2.8 (`LimitRatio.tex:518`):
$$\lim_{m \to \infty} \frac{2}{6m-\pi}
  \frac{\sin\frac{(m-1)\pi}{2m}}{\sin\frac{\pi}{2m}} = \frac{2}{3\pi}.$$ -/
theorem tendsto_upperBound_H :
    Tendsto
      (fun m : ℕ ↦
        (2 / (6 * (m : ℝ) - Real.pi)) *
          (Real.sin (((m - 1 : ℕ) : ℝ) * Real.pi / (2 * (m : ℝ))) /
            Real.sin (Real.pi / (2 * (m : ℝ)))))
      atTop (𝓝 (2 / (3 * Real.pi))) := by
  have hrat : Tendsto (fun m : ℕ ↦ (m : ℝ) / (6 * (m : ℝ) - Real.pi)) atTop (𝓝 (1 / 6)) := by
    have hinv : Tendsto (fun m : ℕ ↦ Real.pi * (m : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul Real.pi
    have hden : Tendsto (fun m : ℕ ↦ (6 : ℝ) - Real.pi * (m : ℝ)⁻¹) atTop (𝓝 6) := by
      simpa using tendsto_const_nhds.sub hinv
    have hq : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (6 - Real.pi * (m : ℝ)⁻¹)) atTop (𝓝 (1 / 6)) :=
      tendsto_const_nhds.div hden (by norm_num)
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hlim :
      Tendsto
        (fun m : ℕ ↦
          2 * ((m : ℝ) / (6 * (m : ℝ) - Real.pi)) *
            (Real.sin (((m - 1 : ℕ) : ℝ) * Real.pi / (2 * (m : ℝ))) /
              ((m : ℝ) * Real.sin (Real.pi / (2 * (m : ℝ))))))
        atTop (𝓝 (2 * (1 / 6) * (1 / (Real.pi / 2)))) :=
    (tendsto_const_nhds.mul hrat).mul
      (tendsto_sin_top_H.div tendsto_sin_pi_div_two_mul_ratio (by positivity))
  have hval : 2 * (1 / 6) * (1 / (Real.pi / 2)) = 2 / (3 * Real.pi) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp; ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Corollary 2.9 (`LimitRatio.tex:512-519`, integral form): every adherent point $A$ of the
sequence $m \mapsto \text{limitRatioIntegral } 0\ (m-1)\ 1\ 1$ satisfies
$$\frac{2}{\pi^2} \le A \le \frac{2}{3\pi}.$$ -/
theorem cor_adherent_bounds_integral {A : ℝ}
    (hA : MapClusterPt A Filter.atTop
      (fun m : ℕ ↦ limitRatioIntegral 0 (m - 1) (fun _ ↦ 1) (fun _ ↦ 1))) :
    2 / Real.pi ^ 2 ≤ A ∧ A ≤ 2 / (3 * Real.pi) := by
  set F : ℕ → ℝ := fun m ↦ limitRatioIntegral 0 (m - 1) (fun _ ↦ 1) (fun _ ↦ 1)
  constructor
  · by_contra hlt
    push Not at hlt
    let c : ℝ := (A + 2 / Real.pi ^ 2) / 2
    have hmem1 : Set.Iio c ∈ 𝓝 A := Iio_mem_nhds (by dsimp only [c]; linarith)
    have hev_L : ∀ᶠ (m : ℕ) in atTop,
        c < (2 / (Real.pi * (2 * (m : ℝ) + 1))) *
          (Real.sin (((m - 1 : ℕ) : ℝ) * Real.pi / (2 * (m : ℝ))) /
            Real.sin (Real.pi / (2 * (m : ℝ)))) :=
      tendsto_lowerBound_H.eventually (Ioi_mem_nhds (by dsimp only [c]; linarith))
    have hev_F : ∀ᶠ (m : ℕ) in atTop, c < F m := by
      filter_upwards [hev_L, eventually_ge_atTop 2] with m hmL hm2
      exact hmL.trans (bounds_limitRatioIntegral_H hm2).1
    have hne : (Set.Iio c ∩ Set.Ioi c).Nonempty :=
      hA.neBot.nonempty_of_mem (Filter.inter_mem (Filter.mem_inf_of_left hmem1)
        (Filter.mem_inf_of_right hev_F))
    rcases hne with ⟨x, hx1, hx2⟩
    exact absurd (hx1.trans hx2) (lt_irrefl x)
  · by_contra hgt
    push Not at hgt
    let c : ℝ := (2 / (3 * Real.pi) + A) / 2
    have hmem1 : Set.Ioi c ∈ 𝓝 A := Ioi_mem_nhds (by dsimp only [c]; linarith)
    have hev_U : ∀ᶠ (m : ℕ) in atTop,
        (2 / (6 * (m : ℝ) - Real.pi)) *
          (Real.sin (((m - 1 : ℕ) : ℝ) * Real.pi / (2 * (m : ℝ))) /
            Real.sin (Real.pi / (2 * (m : ℝ)))) < c :=
      tendsto_upperBound_H.eventually (Iio_mem_nhds (by dsimp only [c]; linarith))
    have hev_F : ∀ᶠ (m : ℕ) in atTop, F m < c := by
      filter_upwards [hev_U, eventually_ge_atTop 2] with m hmU hm2
      exact (bounds_limitRatioIntegral_H hm2).2.trans hmU
    have hne : (Set.Ioi c ∩ Set.Iio c).Nonempty :=
      hA.neBot.nonempty_of_mem (Filter.inter_mem (Filter.mem_inf_of_left hmem1)
        (Filter.mem_inf_of_right hev_F))
    rcases hne with ⟨x, hx1, hx2⟩
    exact absurd (hx2.trans hx1) (lt_irrefl x)

/-! ### Exact Table 2 Limit Ratios: $P(2, 1)$ and $P(1, 3)$ -/

/-- Table 2, Row 2 (`LimitRatio.tex:795`): exact limit ratio integral for $P(2, 1) = H_{2n+2}$,
$$LC(P(2, 1)) = 1 - \frac{2\arccos(1/4)}{\pi}.$$ -/
theorem limitRatioIntegral_P21 :
    limitRatioIntegral 0 1 (fun _ ↦ 1) (fun _ ↦ 1) =
      1 - 2 * Real.arccos (1 / 4) / Real.pi := by
  rw [limitRatioIntegral_eq]
  have hcomp :
      ∫ T in (0 : ℝ)..(2 * Real.pi),
          limitIndicatorStrict 0 1 (fun _ ↦ 1) (fun _ ↦ 1) T =
        2 * ∫ u in (0 : ℝ)..Real.pi,
          limitIndicatorStrict 0 1 (fun _ ↦ 1) (fun _ ↦ 1) (2 * u) := by
    have h := intervalIntegral.mul_integral_comp_mul_left
      (f := limitIndicatorStrict 0 1 (fun _ ↦ 1) (fun _ ↦ 1))
      (a := (0 : ℝ)) (b := Real.pi) (c := (2 : ℝ))
    simp only [mul_zero] at h
    exact h.symm
  rw [hcomp]
  set α : ℝ := Real.arccos (1 / 4)
  have hα_pos : 0 < α := Real.arccos_pos.mpr (by norm_num)
  have hα_lt_half : α < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr (by norm_num)
  have hα_lt_sub : α < Real.pi - α := by linarith
  have hsub_lt_pi : Real.pi - α < Real.pi := by linarith
  have hcos_α : Real.cos α = 1 / 4 := Real.cos_arccos (by norm_num) (by norm_num)
  have hcongr :
      ∫ u in (0 : ℝ)..Real.pi,
          limitIndicatorStrict 0 1 (fun _ ↦ 1) (fun _ ↦ 1) (2 * u) =
        ∫ u in (0 : ℝ)..Real.pi, (if α < u ∧ u < Real.pi - α then (1 : ℝ) else 0) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hu
    have henv : envelope 1 (fun _ ↦ 1) (2 * u) = 2 * Real.cos u := by
      rw [envelope_eq]
      have hodd : ¬ Even (1 : ℕ) := by decide
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hodd)]
      simp only [show (1 + 1) / 2 = 1 by decide, Finset.range_one, Finset.sum_singleton,
        Int.cast_one, Nat.cast_one, Nat.cast_zero, sub_zero, mul_one]
      congr 2; ring
    have hcc : |centralCos 0 (fun _ ↦ 1) (2 * u)| = 1 / 2 := by
      rw [centralCos_eq, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]
      norm_num
    rw [limitIndicatorStrict_eq, henv, hcc, abs_mul, abs_of_pos two_pos]
    have hiff : 2 * |Real.cos u| < 1 / 2 ↔ α < u ∧ u < Real.pi - α := by
      have hcos_pi_sub : Real.cos (Real.pi - α) = -(1 / 4 : ℝ) := by
        rw [Real.cos_pi_sub, hcos_α]
      constructor
      · intro hlt
        rcases abs_lt.mp (by linarith : |Real.cos u| < 1 / 4) with ⟨hlo, hhi⟩
        constructor
        · by_contra hle; push Not at hle
          have := Real.strictAntiOn_cos.antitoneOn hu ⟨hα_pos.le, by linarith⟩ hle
          linarith
        · by_contra hge; push Not at hge
          have := Real.strictAntiOn_cos.antitoneOn ⟨by linarith, hsub_lt_pi.le⟩ hu hge
          linarith
      · rintro ⟨h1, h2⟩
        have hhi : Real.cos u < 1 / 4 := by
          rw [← hcos_α]; exact Real.strictAntiOn_cos ⟨hα_pos.le, by linarith⟩ hu h1
        have hlo : -(1 / 4 : ℝ) < Real.cos u := by
          rw [← hcos_pi_sub]; exact Real.strictAntiOn_cos hu ⟨by linarith, hsub_lt_pi.le⟩ h2
        linarith [abs_lt.mpr ⟨hlo, hhi⟩]
    simp only [hiff]
  rw [hcongr]
  have hint : ∀ a b : ℝ,
      IntervalIntegrable (fun u ↦ if α < u ∧ u < Real.pi - α then (1 : ℝ) else 0) volume a b :=
    fun a b ↦ intervalIntegrable_ite_one_zero (measurableSet_Ioi.inter measurableSet_Iio) a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 α) (hint α Real.pi),
    ← intervalIntegral.integral_add_adjacent_intervals (hint α (Real.pi - α))
      (hint (Real.pi - α) Real.pi)]
  have h1 : ∫ u in (0 : ℝ)..α,
      (if α < u ∧ u < Real.pi - α then (1 : ℝ) else 0) = 0 := by
    have : ∫ u in (0 : ℝ)..α, (if α < u ∧ u < Real.pi - α then (1 : ℝ) else 0) =
        ∫ _ in (0 : ℝ)..α, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le hα_pos.le] at hu
      simp [not_lt_of_ge hu.2]
    rw [this, intervalIntegral.integral_zero]
  have h2 : ∫ u in α..(Real.pi - α),
      (if α < u ∧ u < Real.pi - α then (1 : ℝ) else 0) = Real.pi - 2 * α := by
    have : ∫ u in α..(Real.pi - α), (if α < u ∧ u < Real.pi - α then (1 : ℝ) else 0) =
        ∫ _ in α..(Real.pi - α), (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ u ∂volume, u ≠ Real.pi - α := by rw [ae_iff]; simp
      filter_upwards [hne] with u hu hmem
      rw [Set.uIoc_of_le hα_lt_sub.le] at hmem
      simp [hmem.1, lt_of_le_of_ne hmem.2 hu]
    rw [this, intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
  have h3 : ∫ u in (Real.pi - α)..Real.pi,
      (if α < u ∧ u < Real.pi - α then (1 : ℝ) else 0) = 0 := by
    have : ∫ u in (Real.pi - α)..Real.pi,
        (if α < u ∧ u < Real.pi - α then (1 : ℝ) else 0) =
        ∫ _ in (Real.pi - α)..Real.pi, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le hsub_lt_pi.le] at hu
      simp [not_lt_of_ge hu.1]
    rw [this, intervalIntegral.integral_zero]
  rw [h1, h2, h3, zero_add, add_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Table 2, Row 2' (`LimitRatio.tex:796`): exact limit ratio integral for $P(1, 3)$,
$$LC(P(1, 3)) = \frac{1}{3}.$$ -/
theorem limitRatioIntegral_P13 :
    limitRatioIntegral 1 0 (fun j ↦ if j ≤ 1 then 1 else 0) (fun _ ↦ 1) = 1 / 3 := by
  rw [limitRatioIntegral_eq]
  have hcongr :
      ∫ t in (0 : ℝ)..(2 * Real.pi),
          limitIndicatorStrict 1 0 (fun j ↦ if j ≤ 1 then 1 else 0) (fun _ ↦ 1) t =
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          (if t < Real.pi / 3 ∨ 5 * Real.pi / 3 < t then (1 : ℝ) else 0) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at ht
    have henv : |envelope 0 (fun _ ↦ 1) t| = 1 := by
      rw [envelope_eq]; simp
    have hcc : centralCos 1 (fun j ↦ if j ≤ 1 then 1 else 0) t = -(1 / 2 : ℝ) - Real.cos t := by
      rw [centralCos_eq, Finset.Icc_self, Finset.sum_singleton]; simp; ring
    rw [limitIndicatorStrict_eq, henv, hcc]
    have hiff : 1 < |-(1 / 2 : ℝ) - Real.cos t| ↔ t < Real.pi / 3 ∨ 5 * Real.pi / 3 < t := by
      have hstep : 1 < |-(1 / 2 : ℝ) - Real.cos t| ↔ (1 : ℝ) / 2 < Real.cos t := by
        have hcos_ge : -1 ≤ Real.cos t := Real.neg_one_le_cos t
        constructor
        · intro h; rcases lt_abs.mp h with h1 | h2 <;> linarith
        · intro h; exact lt_abs.mpr (Or.inr (by linarith))
      rw [hstep]
      by_cases htpi : t ≤ Real.pi
      · rw [or_iff_left (by linarith [Real.pi_pos] : ¬ (5 * Real.pi / 3 < t))]
        constructor
        · intro hcos
          by_contra hge; push Not at hge
          have := Real.strictAntiOn_cos.antitoneOn
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ⟨ht.1, htpi⟩ hge
          rw [Real.cos_pi_div_three] at this; linarith
        · intro hlt
          rw [← Real.cos_pi_div_three]
          exact Real.strictAntiOn_cos ⟨ht.1, htpi⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hlt
      · push Not at htpi
        rw [or_iff_right (by linarith [Real.pi_pos] : ¬ (t < Real.pi / 3))]
        have hsub_mem : 2 * Real.pi - t ∈ Set.Icc (0 : ℝ) Real.pi :=
          ⟨by linarith [ht.2], by linarith⟩
        rw [← Real.cos_two_pi_sub]
        constructor
        · intro hcos
          by_contra hle; push Not at hle
          have : Real.cos (2 * Real.pi - t) ≤ Real.cos (Real.pi / 3) :=
            Real.strictAntiOn_cos.antitoneOn
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hsub_mem (by linarith)
          rw [Real.cos_pi_div_three] at this; linarith
        · intro hgt
          rw [← Real.cos_pi_div_three]
          exact Real.strictAntiOn_cos hsub_mem
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
    simp only [hiff]
  rw [hcongr]
  have hint : ∀ a b : ℝ,
      IntervalIntegrable
        (fun t ↦ if t < Real.pi / 3 ∨ 5 * Real.pi / 3 < t then (1 : ℝ) else 0) volume a b :=
    fun a b ↦ intervalIntegrable_ite_one_zero (measurableSet_Iio.union measurableSet_Ioi) a b
  rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint 0 (Real.pi / 3)) (hint (Real.pi / 3) (2 * Real.pi)),
    ← intervalIntegral.integral_add_adjacent_intervals
        (hint (Real.pi / 3) (5 * Real.pi / 3)) (hint (5 * Real.pi / 3) (2 * Real.pi))]
  have h1 : ∫ t in (0 : ℝ)..(Real.pi / 3),
      (if t < Real.pi / 3 ∨ 5 * Real.pi / 3 < t then (1 : ℝ) else 0) = Real.pi / 3 := by
    have : ∫ t in (0 : ℝ)..(Real.pi / 3),
        (if t < Real.pi / 3 ∨ 5 * Real.pi / 3 < t then (1 : ℝ) else 0) =
        ∫ _ in (0 : ℝ)..(Real.pi / 3), (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ t ∂volume, t ≠ Real.pi / 3 := by rw [ae_iff]; simp
      filter_upwards [hne] with t ht hmem
      rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 3)] at hmem
      simp [lt_of_le_of_ne hmem.2 ht]
    rw [this, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  have h2 : ∫ t in (Real.pi / 3)..(5 * Real.pi / 3),
      (if t < Real.pi / 3 ∨ 5 * Real.pi / 3 < t then (1 : ℝ) else 0) = 0 := by
    have : ∫ t in (Real.pi / 3)..(5 * Real.pi / 3),
        (if t < Real.pi / 3 ∨ 5 * Real.pi / 3 < t then (1 : ℝ) else 0) =
        ∫ _ in (Real.pi / 3)..(5 * Real.pi / 3), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
      simp [not_lt_of_ge ht.1, not_lt_of_ge ht.2]
    rw [this, intervalIntegral.integral_zero]
  have h3 : ∫ t in (5 * Real.pi / 3)..(2 * Real.pi),
      (if t < Real.pi / 3 ∨ 5 * Real.pi / 3 < t then (1 : ℝ) else 0) = Real.pi / 3 := by
    have : ∫ t in (5 * Real.pi / 3)..(2 * Real.pi),
        (if t < Real.pi / 3 ∨ 5 * Real.pi / 3 < t then (1 : ℝ) else 0) =
        ∫ _ in (5 * Real.pi / 3)..(2 * Real.pi), (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t hmem
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hmem
      simp [hmem.1]
    rw [this, intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
  rw [h1, h2, h3, zero_add]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

/-! ### Headline Theorems on `limitRatio` and `limitRatioH` -/

/-- Equality between `limitRatioH m` and `limitRatioIntegral 0 (m - 1) 1 1`. -/
theorem limitRatioH_eq_limitRatioIntegral (m : ℕ) :
    limitRatioH m = limitRatioIntegral 0 (m - 1) (fun _ ↦ 1) (fun _ ↦ 1) := by
  rw [limitRatioH_eq]
  exact limitRatio_eq_limitRatioIntegral (by decide) (fun _ _ ↦ rfl)

/-- Theorem 2.8 (`ThmFig1`, `LimitRatio.tex:478-481`): for every integer $m > 1$,
$$\frac{2}{\pi(2m+1)} \frac{\sin\frac{(m-1)\pi}{2m}}{\sin\frac{\pi}{2m}}
  < LC(H_{2n+2m-2})
  < \frac{2}{6m - \pi} \frac{\sin\frac{(m-1)\pi}{2m}}{\sin\frac{\pi}{2m}}.$$ -/
theorem thm_bounds_H {m : ℕ} (hm : 2 ≤ m) :
    (2 / (Real.pi * (2 * (m : ℝ) + 1))) *
      (Real.sin (((m - 1 : ℕ) : ℝ) * Real.pi / (2 * (m : ℝ))) /
        Real.sin (Real.pi / (2 * (m : ℝ)))) <
      limitRatioH m ∧
    limitRatioH m <
      (2 / (6 * (m : ℝ) - Real.pi)) *
        (Real.sin (((m - 1 : ℕ) : ℝ) * Real.pi / (2 * (m : ℝ))) /
          Real.sin (Real.pi / (2 * (m : ℝ)))) := by
  rw [limitRatioH_eq_limitRatioIntegral]
  exact bounds_limitRatioIntegral_H hm

/-- Corollary 2.9 (`LimitRatio.tex:512-515`): if $A$ is an adherent point of the sequence
$m \mapsto LC(H_{2n+2m-2}) = LC(P_{m, 1})$, then
$$\frac{2}{\pi^2} \le A \le \frac{2}{3\pi}.$$ -/
theorem cor_adherent_bounds {A : ℝ}
    (hA : MapClusterPt A Filter.atTop limitRatioH) :
    2 / Real.pi ^ 2 ≤ A ∧ A ≤ 2 / (3 * Real.pi) := by
  have hfun : limitRatioH = fun m ↦ limitRatioIntegral 0 (m - 1) (fun _ ↦ 1) (fun _ ↦ 1) :=
    funext limitRatioH_eq_limitRatioIntegral
  rw [hfun] at hA
  exact cor_adherent_bounds_integral hA

/-- Table 2, Row 2 (`LimitRatio.tex:795`): exact limit ratio $LC(P(2, 1)) = 1 - 2\arccos(1/4)/\pi$.
-/
theorem limitRatio_P21 :
    limitRatio 0 1 (fun _ ↦ 1) (fun _ ↦ 1) =
      1 - 2 * Real.arccos (1 / 4) / Real.pi := by
  rw [limitRatio_eq_limitRatioIntegral (by decide) (fun _ _ ↦ rfl)]
  exact limitRatioIntegral_P21

/-- Table 2, Row 2' (`LimitRatio.tex:796`): exact limit ratio $LC(P(1, 3)) = 1/3$. -/
theorem limitRatio_P13 :
    limitRatio 1 0 (fun j ↦ if j ≤ 1 then 1 else 0) (fun _ ↦ 1) = 1 / 3 := by
  rw [limitRatio_eq_limitRatioIntegral (by decide) (fun _ _ ↦ rfl)]
  exact limitRatioIntegral_P13

end Papers.arxiv_2203_07710

end
