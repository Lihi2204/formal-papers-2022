module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Buhmann, Janin Jäger, Yuan Xu,
   "$$\ell ^1$$-summability and Fourier series of B-splines with respect to their knots",
   arXiv:2208.02167 (arXiv:2208.02167v1), https://arxiv.org/abs/2208.02167, DOI:
   https://doi.org/10.1007/s00209-024-03440-9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02167.BSplineFourierHigherSeries

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite

/-!
# Theorem 3.7 and Corollary 3.8: Explicit $m_{0,d}$ and Difference Recurrence for B-Spline Means

This module completes the higher-dimensional Section 3 results of Buhmann--Jäger--Xu
(`arXiv:2208.02167v1`) under standard Lean axioms, and publicly re-exports Proposition 3.6 from
`BSplineFourierHigherSeries`:

1. **Theorem 3.7** (`\label{eq:m0d(u)=}` and Introduction lines 255–256): the closed-form formula
   $$m_{0,d}(u) = \frac{\Gamma(\frac{d+1}{2})}{\sqrt{\pi}\,\Gamma(\frac{d}{2})\,(d-1)!}
     (1 - u^2)_+^{\frac{d-2}{2}}$$
   for $d \ge 3$, together with the Fourier--Gegenbauer expansion of $(1 - u^2)^{-(d-1)/2}$ on
   $(-1, 1)$ (lines 771–774).
2. **Corollary 3.8** (`\label{eq:mnd-recur}`): the $d$-term difference identity
   $$(d - 1)! \sum_{j=0}^{d-1} (-1)^j \binom{d-1}{j} m_{n+2j, d}(u) =
     c_{d-1} (1 - u^2)^{d - 3/2} \frac{C_n^{d-1}(u)}{C_n^{d-1}(1)}$$
   for all $d \ge 2$, $n \in \mathbb{N}$, and $u \in [-1, 1]$, plus the non-polynomiality of
   $m_{0,d}$ on $[-1, 1]$ for odd $d \ge 3$ (in particular $d = 3$, lines 817–820).

## Main declarations

* `bsplineFourierMean_zero_higher`, `integral_torusBSpline_higher`,
  `bsplineFourierMean_zero_higher_all`, `integral_torusBSpline_higher_all`,
  `tendsto_pochhammer_gegenbauer_one_sub_sq_rpow`: Theorem 3.7 (`3 ≤ d`), the global positive-part
  form on `ℝ`, and the Gegenbauer series of `(1 - u^2)^{-(d-1)/2}` on `(-1, 1)`.
* `sum_choose_bsplineFourierMean_eq`,
  `not_exists_polynomial_eqOn_bsplineFourierMean_zero_of_odd`,
  `not_exists_polynomial_eqOn_bsplineFourierMean_zero_three`: Corollary 3.8 (`2 ≤ d`) and the
  non-polynomiality remark at the end of Section 3.

## Source correspondence

* `main.tex` (Section 1, lines 253–257; Section 3, lines 743–820):
  - Theorem 3.7 (`\label{eq:m0d(u)=}`, lines 253–257 and 743–784):
    `bsplineFourierMean_zero_higher`, `integral_torusBSpline_higher`,
    `bsplineFourierMean_zero_higher_all`, `integral_torusBSpline_higher_all`,
    `tendsto_pochhammer_gegenbauer_one_sub_sq_rpow`.
  - Corollary 3.8 (`\label{eq:mnd-recur}` and non-polynomiality remark, lines 793–820):
    `sum_choose_bsplineFourierMean_eq`,
    `not_exists_polynomial_eqOn_bsplineFourierMean_zero_of_odd`,
    `not_exists_polynomial_eqOn_bsplineFourierMean_zero_three`.

-/

public section

noncomputable section

open Finset Filter MeasureTheory Polynomial Set
open scoped Nat Topology

namespace Papers.arxiv_2208_02167

private lemma continuousOn_one_sub_sq_rpow_aux {p : ℝ} (hp : 0 ≤ p) :
    ContinuousOn (fun u : ℝ ↦ (1 - u ^ 2) ^ p) (Set.Icc (-1 : ℝ) 1) :=
  (continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const fun _ _ ↦ Or.inr hp

private lemma one_sub_sq_eq_zero_of_notMem_Ioo_aux {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1)
    (hu_ioo : u ∉ Set.Ioo (-1 : ℝ) 1) : 1 - u ^ 2 = 0 := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu1
  · norm_num
  · have hu2 : u = 1 := le_antisymm hu.2 (not_lt.mp fun h ↦ hu_ioo ⟨hu1, h⟩)
    subst hu2; norm_num

private lemma intervalIntegrable_finset_sum_local {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun u ↦ ∑ i ∈ s, f i u) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum_local {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ u in a..b, ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in a..b, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_finset_sum_local s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma tendsto_finset_sum_local {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (𝓝 (g i))) :
    Filter.Tendsto (fun K ↦ ∑ i ∈ s, f i K) Filter.atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-! ### 1. Theorem 3.7: Explicit closed form of $m_{0,d}$ and Gegenbauer expansion of
$(1 - u^2)^{-(d-1)/2}$ -/

/-- **Explicit Beta/Gamma closed form of $m_{0,d}(u)$ on `[-1, 1]`**: for `3 ≤ d` and `u ∈ [-1, 1]`,
$$m_{0,d}(u) = \frac{\Gamma(\frac{d+1}{2})}{\sqrt{\pi}\,\Gamma(\frac{d}{2})\,(d-1)!}
  (1 - u^2)^{\frac{d-2}{2}}.$$ -/
theorem bsplineFourierMean_zero_higher {d : ℕ} (hd : 3 ≤ d) {u : ℝ}
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    bsplineFourierMean d 0 u =
      Real.Gamma (((d : ℝ) + 1) / 2) /
        (Real.sqrt Real.pi * Real.Gamma ((d : ℝ) / 2) * (((d - 1)! : ℕ) : ℝ)) *
        (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2) := by
  have hd2 : 2 ≤ d := by omega
  have hd3R : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hexp_pos : 0 < ((d : ℝ) - 2) / 2 := by linarith
  have hlam : 0 < (d : ℝ) - 1 := by linarith
  have hc1_ne : (gegenbauerNormConst ((d : ℝ) - 1)) ≠ 0 := (gegenbauerNormConst_pos hlam).ne'
  have hchalf_ne : (gegenbauerNormConst (((d : ℝ) - 1) / 2)) ≠ 0 :=
    (gegenbauerNormConst_pos (by linarith)).ne'
  have hfac_ne : (((d - 1)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  let rhs : ℝ → ℝ := fun v ↦
    (gegenbauerNormConst (((d : ℝ) - 1) / 2) / (((d - 1)! : ℕ) : ℝ)) *
      (1 - v ^ 2) ^ (((d : ℝ) - 2) / 2)
  have hrhs_eq : ∀ v : ℝ,
      Real.Gamma (((d : ℝ) + 1) / 2) /
        (Real.sqrt Real.pi * Real.Gamma ((d : ℝ) / 2) * (((d - 1)! : ℕ) : ℝ)) *
        (1 - v ^ 2) ^ (((d : ℝ) - 2) / 2) = rhs v := by
    intro v; dsimp only [rhs]; rw [gegenbauerNormConst_half (by omega : 1 ≤ d), div_div]
  rw [hrhs_eq u]
  by_cases hu_ioo : u ∈ Set.Ioo (-1 : ℝ) 1
  · have hrhs_cont : ContinuousOn rhs (Set.Icc (-1 : ℝ) 1) :=
      continuousOn_const.mul (continuousOn_one_sub_sq_rpow_aux hexp_pos.le)
    have hrhs_ivl : IntervalIntegrable rhs volume (-1) 1 :=
      hrhs_cont.intervalIntegrable_of_Icc (by norm_num : (-1 : ℝ) ≤ 1)
    have hmom (l : ℕ) :
        ∫ v in (-1 : ℝ)..1, bsplineFourierMean d 0 v * (hPoly d l).eval v =
          ∫ v in (-1 : ℝ)..1, rhs v * (hPoly d l).eval v := by
      rw [integral_bsplineFourierMean_mul_hPoly hd2 0 l]
      have hrew : ∀ v : ℝ, rhs v * (hPoly d l).eval v =
          ∑ j ∈ Finset.range d,
            (-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ) *
              (gegenbauerNormConst (((d : ℝ) - 1) / 2) *
                ((normalizedGegenbauer ((d : ℝ) - 1) ((l : ℤ) - 2 * (j : ℤ))).eval v *
                  (1 - v ^ 2) ^ (((d : ℝ) - 2) / 2))) := by
        intro v
        dsimp only [rhs]
        rw [hPoly_eq_sum_normalizedGegenbauer hd2 l]
        simp only [eval_mul, eval_C, eval_finsetSum]
        set S₂ := ∑ j ∈ Finset.range d, (-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ) *
          (normalizedGegenbauer ((d : ℝ) - 1) ((l : ℤ) - 2 * (j : ℤ))).eval v
        have hcanc :
            (gegenbauerNormConst (((d : ℝ) - 1) / 2) / (((d - 1)! : ℕ) : ℝ)) *
              (1 - v ^ 2) ^ (((d : ℝ) - 2) / 2) * ((((d - 1)! : ℕ) : ℝ) * S₂) =
            (gegenbauerNormConst (((d : ℝ) - 1) / 2) * (1 - v ^ 2) ^ (((d : ℝ) - 2) / 2)) * S₂ := by
          field_simp [hfac_ne]
        rw [hcanc]; dsimp only [S₂]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hrew]
      have hint_j (j : ℕ) : IntervalIntegrable
          (fun v : ℝ ↦
            (-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ) *
              (gegenbauerNormConst (((d : ℝ) - 1) / 2) *
                ((normalizedGegenbauer ((d : ℝ) - 1) ((l : ℤ) - 2 * (j : ℤ))).eval v *
                  (1 - v ^ 2) ^ (((d : ℝ) - 2) / 2))))
          volume (-1) 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact continuousOn_const.mul (continuousOn_const.mul
          (((normalizedGegenbauer ((d : ℝ) - 1)
            ((l : ℤ) - 2 * (j : ℤ))).continuous.continuousOn).mul
            (continuousOn_one_sub_sq_rpow_aux hexp_pos.le)))
      rw [intervalIntegral_finset_sum_local (Finset.range d) fun j _ ↦ hint_j j]
      rcases Nat.even_or_odd' l with ⟨r, rfl | rfl⟩
      · have hj_even (j : ℕ) :
            (∫ v in (-1 : ℝ)..1,
              (-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ) *
                (gegenbauerNormConst (((d : ℝ) - 1) / 2) *
                  ((normalizedGegenbauer ((d : ℝ) - 1) (((2 * r : ℕ) : ℤ) - 2 * (j : ℤ))).eval v *
                    (1 - v ^ 2) ^ (((d : ℝ) - 2) / 2)))) =
            if j ≤ r then
              (-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ) *
                ((ascPochhammer ℝ (r - j)).eval ((d : ℝ) - 1) / (((r - j)! : ℕ) : ℝ))
            else 0 := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
          by_cases hjr : j ≤ r
          · simp only [hjr, ↓reduceIte]
            congr 1
            have hZ : normalizedGegenbauer ((d : ℝ) - 1) (((2 * r : ℕ) : ℤ) - 2 * (j : ℤ)) =
                normalizedGegenbauer ((d : ℝ) - 1) ((2 * (r - j) : ℕ) : ℤ) := by
              congr 1; omega
            rw [hZ]
            have heval : ∀ v : ℝ,
                (normalizedGegenbauer ((d : ℝ) - 1) ((2 * (r - j) : ℕ) : ℤ)).eval v *
                  (1 - v ^ 2) ^ (((d : ℝ) - 2) / 2) =
                ((((2 * (r - j) : ℕ) : ℝ) + ((d : ℝ) - 1)) / ((d : ℝ) - 1)) *
                  ((Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (2 * (r - j))).eval v *
                    (1 - v ^ 2) ^ (((d : ℝ) - 2) / 2)) := fun v ↦ by
              rw [eval_normalizedGegenbauer_ofNat]; ring
            simp_rw [heval, intervalIntegral.integral_const_mul]
            have heven := integral_gegenbauerPoly_mul_one_sub_sq_rpow_even hd (r - j)
            have hint_val :
                ∫ v in (-1 : ℝ)..1,
                  (Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (2 * (r - j))).eval v *
                    (1 - v ^ 2) ^ (((d : ℝ) - 2) / 2) =
                (1 / gegenbauerNormConst (((d : ℝ) - 1) / 2)) *
                  ((ascPochhammer ℝ (r - j)).eval ((d : ℝ) - 1) / (((r - j)! : ℕ) : ℝ)) *
                  (((d : ℝ) - 1) / (2 * ((r - j : ℕ) : ℝ) + (d : ℝ) - 1)) := by
              apply mul_left_cancel₀ hc1_ne; rw [heven]; field_simp [hc1_ne, hchalf_ne]
            rw [hint_val]
            have hden : 2 * ((r - j : ℕ) : ℝ) + (d : ℝ) - 1 ≠ 0 := by
              linarith [Nat.cast_nonneg (α := ℝ) (r - j)]
            push_cast; field_simp [hchalf_ne, hlam.ne', hden]; ring
          · simp only [hjr, ↓reduceIte]
            rw [normalizedGegenbauer_of_neg _ (by omega)]; simp
        simp_rw [hj_even]
        rw [sum_range_choose_mul_ascPochhammer_div_factorial_ite hd2 r]
        by_cases hr0 : r = 0 <;> simp [hr0]
      · have hj_odd (j : ℕ) :
            (∫ v in (-1 : ℝ)..1,
              (-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ) *
                (gegenbauerNormConst (((d : ℝ) - 1) / 2) *
                  ((normalizedGegenbauer ((d : ℝ) - 1)
                    (((2 * r + 1 : ℕ) : ℤ) - 2 * (j : ℤ))).eval v *
                    (1 - v ^ 2) ^ (((d : ℝ) - 2) / 2)))) = 0 := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
          by_cases hjr : j ≤ r
          · have hZ : normalizedGegenbauer ((d : ℝ) - 1)
                (((2 * r + 1 : ℕ) : ℤ) - 2 * (j : ℤ)) =
                normalizedGegenbauer ((d : ℝ) - 1) ((2 * (r - j) + 1 : ℕ) : ℤ) := by
              congr 1; omega
            rw [hZ]
            have heval : ∀ v : ℝ,
                (normalizedGegenbauer ((d : ℝ) - 1) ((2 * (r - j) + 1 : ℕ) : ℤ)).eval v *
                  (1 - v ^ 2) ^ (((d : ℝ) - 2) / 2) =
                ((((2 * (r - j) + 1 : ℕ) : ℝ) + ((d : ℝ) - 1)) / ((d : ℝ) - 1)) *
                  ((Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (2 * (r - j) + 1)).eval v *
                    (1 - v ^ 2) ^ (((d : ℝ) - 2) / 2)) := fun v ↦ by
              rw [eval_normalizedGegenbauer_ofNat]; ring
            simp_rw [heval, intervalIntegral.integral_const_mul,
              integral_gegenbauerPoly_mul_one_sub_sq_rpow_odd (by omega : 1 ≤ d) (r - j), mul_zero]
          · rw [normalizedGegenbauer_of_neg _ (by omega)]; simp
        simp_rw [hj_odd]; simp
    exact eqOn_Ioo_of_integral_mul_hPoly_eq (by omega : 1 ≤ d)
      (intervalIntegrable_bsplineFourierMean hd2 0) hrhs_ivl
      (continuousOn_bsplineFourierMean hd2 0) (hrhs_cont.mono Set.Ioo_subset_Icc_self) hmom hu_ioo
  · rw [bsplineFourierMean_eq_zero_of_notMem_Ioo hd2 0 hu_ioo]
    dsimp only [rhs]
    rw [one_sub_sq_eq_zero_of_notMem_Ioo_aux hu hu_ioo, Real.zero_rpow hexp_pos.ne', mul_zero]

/-- **Explicit torus-integral evaluation of `torusBSpline d u` on `[-1, 1]`**: for `3 ≤ d` and
`u ∈ [-1, 1]`,
$$\frac{1}{(2\pi)^d} \int_{\mathbb{T}^d} M_{d-1}(u \mid \cos\theta_1, \dots, \cos\theta_d)\,d\theta
  = \frac{\Gamma(\frac{d+1}{2})}{\sqrt{\pi}\,\Gamma(\frac{d}{2})\,(d-1)!}
    (1 - u^2)^{\frac{d-2}{2}}.$$ -/
theorem integral_torusBSpline_higher {d : ℕ} (hd : 3 ≤ d) {u : ℝ}
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ θ, torusBSpline d u θ ∂torusMeasure d =
      Real.Gamma (((d : ℝ) + 1) / 2) /
        (Real.sqrt Real.pi * Real.Gamma ((d : ℝ) / 2) * (((d - 1)! : ℕ) : ℝ)) *
        (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2) := by
  rw [← bsplineFourierMean_zero_eq_integral, bsplineFourierMean_zero_higher hd hu]

/-- **Global positive-part formula for $m_{0,d}(u)$ on `ℝ`**: for `3 ≤ d` and every `u : ℝ`,
$$m_{0,d}(u) = \frac{\Gamma(\frac{d+1}{2})}{\sqrt{\pi}\,\Gamma(\frac{d}{2})\,(d-1)!}
  (1 - u^2)_+^{\frac{d-2}{2}}.$$ -/
theorem bsplineFourierMean_zero_higher_all {d : ℕ} (hd : 3 ≤ d) (u : ℝ) :
    bsplineFourierMean d 0 u =
      Real.Gamma (((d : ℝ) + 1) / 2) /
        (Real.sqrt Real.pi * Real.Gamma ((d : ℝ) / 2) * (((d - 1)! : ℕ) : ℝ)) *
        (max 0 (1 - u ^ 2)) ^ (((d : ℝ) - 2) / 2) := by
  by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
  · rw [max_eq_right (by nlinarith [hu.1, hu.2])]
    exact bsplineFourierMean_zero_higher hd hu
  · have hu_ioo : u ∉ Set.Ioo (-1 : ℝ) 1 := fun h ↦ hu ⟨h.1.le, h.2.le⟩
    rw [bsplineFourierMean_eq_zero_of_notMem_Ioo (by omega : 2 ≤ d) 0 hu_ioo]
    have hneg : 1 - u ^ 2 ≤ 0 := by
      by_contra hpos
      exact hu ⟨by nlinarith, by nlinarith⟩
    have hexp : ((d : ℝ) - 2) / 2 ≠ 0 := by
      have hd3R : (3 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    rw [max_eq_left hneg, Real.zero_rpow hexp, mul_zero]

/-- **Global torus-integral positive-part formula on `ℝ`**: for `3 ≤ d` and every `u : ℝ`,
`∫ θ, torusBSpline d u θ ∂torusMeasure d` equals
`Γ((d + 1)/2) / (√π * Γ(d/2) * (d - 1)!) * (max 0 (1 - u^2))^{(d - 2)/2}`. -/
theorem integral_torusBSpline_higher_all {d : ℕ} (hd : 3 ≤ d) (u : ℝ) :
    ∫ θ, torusBSpline d u θ ∂torusMeasure d =
      Real.Gamma (((d : ℝ) + 1) / 2) /
        (Real.sqrt Real.pi * Real.Gamma ((d : ℝ) / 2) * (((d - 1)! : ℕ) : ℝ)) *
        (max 0 (1 - u ^ 2)) ^ (((d : ℝ) - 2) / 2) := by
  rw [← bsplineFourierMean_zero_eq_integral, bsplineFourierMean_zero_higher_all hd u]

/-- **Fourier--Gegenbauer expansion of `(1 - u^2)^{-(d - 1)/2}` on `(-1, 1)`**: for `3 ≤ d` and
`u ∈ (-1, 1)`, the partial sums
`(c_{d-1} / c_{(d-1)/2}) * ∑ k < K, ((d - 1)_k / k!) * (C_{2k}^{d-1}(u) / C_{2k}^{d-1}(1))`
converge to `(1 - u^2)^{-(d - 1)/2}`. -/
theorem tendsto_pochhammer_gegenbauer_one_sub_sq_rpow {d : ℕ} (hd : 3 ≤ d) {u : ℝ}
    (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    Filter.Tendsto
      (fun K : ℕ ↦
        (gegenbauerNormConst ((d : ℝ) - 1) / gegenbauerNormConst (((d : ℝ) - 1) / 2)) *
          ∑ k ∈ Finset.range K,
            ((ascPochhammer ℝ k).eval ((d : ℝ) - 1) / (k ! : ℝ)) *
              ((Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (2 * k)).eval u /
                (Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (2 * k)).eval 1))
      Filter.atTop (𝓝 ((1 - u ^ 2) ^ (-(((d : ℝ) - 1) / 2)))) := by
  have hd3R : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hc1_ne : gegenbauerNormConst ((d : ℝ) - 1) ≠ 0 :=
    (gegenbauerNormConst_pos (by linarith)).ne'
  have hchalf_ne : gegenbauerNormConst (((d : ℝ) - 1) / 2) ≠ 0 :=
    (gegenbauerNormConst_pos (by linarith)).ne'
  have hfac_ne : (((d - 1)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h0 := (tendsto_pochhammer_gegenbauer_eq_bsplineFourierMean hd 0 hu).const_mul
    (gegenbauerNormConst ((d : ℝ) - 1) / gegenbauerNormConst (((d : ℝ) - 1) / 2))
  simp only [Nat.zero_add] at h0
  have hm0 : bsplineFourierMean d 0 u =
      (gegenbauerNormConst (((d : ℝ) - 1) / 2) / (((d - 1)! : ℕ) : ℝ)) *
        (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2) := by
    rw [bsplineFourierMean_zero_higher hd ⟨hu.1.le, hu.2.le⟩,
      gegenbauerNormConst_half (by omega : 1 ≤ d), div_div]
  have hlim_eq :
      (gegenbauerNormConst ((d : ℝ) - 1) / gegenbauerNormConst (((d : ℝ) - 1) / 2)) *
        (bsplineFourierMean d 0 u /
          ((1 - u ^ 2) ^ ((d : ℝ) - 3 / 2) *
            (gegenbauerNormConst ((d : ℝ) - 1) / (((d - 1)! : ℕ) : ℝ)))) =
      (1 - u ^ 2) ^ (-(((d : ℝ) - 1) / 2)) := by
    rw [hm0]
    have hw_ne : (1 - u ^ 2) ^ ((d : ℝ) - 3 / 2) ≠ 0 := (Real.rpow_pos_of_pos h1u _).ne'
    have hdiv : (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2) / (1 - u ^ 2) ^ ((d : ℝ) - 3 / 2) =
        (1 - u ^ 2) ^ (-(((d : ℝ) - 1) / 2)) := by
      rw [← Real.rpow_sub h1u]; congr 1; ring
    rw [← hdiv]; field_simp [hc1_ne, hchalf_ne, hfac_ne, hw_ne]
  rwa [hlim_eq] at h0

/-! ### 2. Corollary 3.8 (`\label{eq:mnd-recur}`) and non-polynomiality of $m_{0,d}$ for odd $d$ -/

private lemma sum_choose_pochhammer_gegenbauer_partialSum_eq {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    (u : ℝ) {K : ℕ} (hK : 1 ≤ K) :
    (∑ j ∈ Finset.range d,
      (-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ) *
        ∑ k ∈ Finset.range (K - j),
          ((ascPochhammer ℝ k).eval ((d : ℝ) - 1) / (k ! : ℝ)) *
            ((Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * (j + k))).eval u /
              (Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * (j + k))).eval 1)) =
      (Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) n).eval u /
        (Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) n).eval 1 := by
  let T : ℕ → ℝ := fun m ↦
    (Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * m)).eval u /
      (Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * m)).eval 1
  have hinner : ∀ (M j : ℕ),
      (-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ) *
        (∑ k ∈ Finset.range (M - j),
          ((ascPochhammer ℝ k).eval ((d : ℝ) - 1) / (k ! : ℝ)) * T (j + k)) =
      ∑ m ∈ Finset.range M,
        if j ≤ m then
          (-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ) *
            ((ascPochhammer ℝ (m - j)).eval ((d : ℝ) - 1) / (((m - j)! : ℕ) : ℝ)) * T m
        else 0 := by
    intro M; induction M with
    | zero => intro j; simp
    | succ M ih =>
      intro j; rw [Finset.sum_range_succ]
      by_cases hjM : j ≤ M
      · simp only [hjM, ↓reduceIte]
        rw [Nat.succ_sub hjM, Finset.sum_range_succ, mul_add, ih j,
          show j + (M - j) = M by omega]; ring
      · simp only [hjM, ↓reduceIte, add_zero]
        have hih := ih j; rw [show M - j = 0 by omega] at hih
        rwa [show M + 1 - j = 0 by omega]
  change (∑ j ∈ Finset.range d,
      (-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ) *
        ∑ k ∈ Finset.range (K - j),
          ((ascPochhammer ℝ k).eval ((d : ℝ) - 1) / (k ! : ℝ)) * T (j + k)) = T 0
  simp_rw [hinner K]; rw [Finset.sum_comm]
  have hm_eval (m : ℕ) :
      (∑ j ∈ Finset.range d,
        if j ≤ m then
          (-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ) *
            ((ascPochhammer ℝ (m - j)).eval ((d : ℝ) - 1) / (((m - j)! : ℕ) : ℝ)) * T m
        else 0) = (if m = 0 then 1 else 0) * T m := by
    rw [← sum_range_choose_mul_ascPochhammer_div_factorial_ite hd m, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  simp_rw [hm_eval]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro m _ hm0; simp [hm0]
  · intro hnot; exact absurd (Finset.mem_range.mpr hK) hnot

/-- **Alternating binomial difference recurrence for `bsplineFourierMean`**: for all `2 ≤ d`,
`n : ℕ`, and `u ∈ [-1, 1]`,
$$(d - 1)! \sum_{j=0}^{d-1} (-1)^j \binom{d-1}{j} m_{n+2j, d}(u) =
  c_{d-1} (1 - u^2)^{d - 3/2} \frac{C_n^{d-1}(u)}{C_n^{d-1}(1)}.$$ -/
theorem sum_choose_bsplineFourierMean_eq {d : ℕ} (hd : 2 ≤ d) (n : ℕ) {u : ℝ}
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    (((d - 1)! : ℕ) : ℝ) *
        ∑ j ∈ Finset.range d,
          (-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ) * bsplineFourierMean d (n + 2 * j) u =
      gegenbauerNormConst ((d : ℝ) - 1) * (1 - u ^ 2) ^ ((d : ℝ) - 3 / 2) *
        ((Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) n).eval u /
          (Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) n).eval 1) := by
  have hfac_ne : (((d - 1)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rcases eq_or_lt_of_le hd with rfl | hd3
  · have hlhs_two : ∀ v : ℝ,
        (((2 - 1)! : ℕ) : ℝ) *
          ∑ j ∈ Finset.range 2,
            (-1 : ℝ) ^ j * (Nat.choose (2 - 1) j : ℝ) * bsplineFourierMean 2 (n + 2 * j) v =
        bsplineFourierMean 2 n v - bsplineFourierMean 2 (n + 2) v := fun v ↦ by
      rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]; norm_num; ring
    rw [hlhs_two u]
    by_cases hu_ioo : u ∈ Set.Ioo (-1 : ℝ) 1
    · let lhs_fn : ℝ → ℝ := fun v ↦ bsplineFourierMean 2 n v - bsplineFourierMean 2 (n + 2) v
      let rhs_fn : ℝ → ℝ := fun v ↦
        gegenbauerNormConst 1 * (1 - v ^ 2) ^ (1 / 2 : ℝ) *
          ((Polynomial.gegenbauerPoly ℝ 1 n).eval v / (Polynomial.gegenbauerPoly ℝ 1 n).eval 1)
      have hlhs_ivl : IntervalIntegrable lhs_fn volume (-1) 1 :=
        (intervalIntegrable_bsplineFourierMean (by omega) n).sub
          (intervalIntegrable_bsplineFourierMean (by omega) (n + 2))
      have hrhs_cont : ContinuousOn rhs_fn (Set.Icc (-1 : ℝ) 1) :=
        (continuousOn_const.mul (continuousOn_one_sub_sq_rpow_aux (by norm_num))).mul
          ((Polynomial.gegenbauerPoly ℝ 1 n).continuous.div_const _).continuousOn
      have hrhs_ivl : IntervalIntegrable rhs_fn volume (-1) 1 :=
        hrhs_cont.intervalIntegrable_of_Icc (by norm_num : (-1 : ℝ) ≤ 1)
      have hlhs_cont : ContinuousOn lhs_fn (Set.Ioo (-1 : ℝ) 1) :=
        (continuousOn_bsplineFourierMean (by omega) n).sub
          (continuousOn_bsplineFourierMean (by omega) (n + 2))
      have hmom (l : ℕ) :
          ∫ v in (-1 : ℝ)..1, lhs_fn v * (hPoly 2 l).eval v =
            ∫ v in (-1 : ℝ)..1, rhs_fn v * (hPoly 2 l).eval v := by
        have hlhs_m : ∫ v in (-1 : ℝ)..1, lhs_fn v * (hPoly 2 l).eval v =
            (if n = l then 1 else 0) - if n + 2 = l then 1 else 0 := by
          have hsub : (fun v ↦ lhs_fn v * (hPoly 2 l).eval v) =
              fun v ↦ bsplineFourierMean 2 n v * (hPoly 2 l).eval v -
                bsplineFourierMean 2 (n + 2) v * (hPoly 2 l).eval v :=
            funext fun _ ↦ sub_mul _ _ _
          rw [hsub, intervalIntegral.integral_sub
            ((intervalIntegrable_bsplineFourierMean (by omega) n).mul_continuousOn
              (hPoly 2 l).continuous.continuousOn)
            ((intervalIntegrable_bsplineFourierMean (by omega) (n + 2)).mul_continuousOn
              (hPoly 2 l).continuous.continuousOn),
            integral_bsplineFourierMean_mul_hPoly (by omega) n l,
            integral_bsplineFourierMean_mul_hPoly (by omega) (n + 2) l]
        have hrhs_m : ∫ v in (-1 : ℝ)..1, rhs_fn v * (hPoly 2 l).eval v =
            (if n = l then 1 else 0) - if n + 2 = l then 1 else 0 := by
          have hh2 : ∀ v : ℝ, (hPoly 2 l).eval v =
              (normalizedGegenbauer 1 (l : ℤ)).eval v -
                (normalizedGegenbauer 1 ((l : ℤ) - 2)).eval v := fun v ↦ by
            rw [hPoly_eq_sum_normalizedGegenbauer (by omega : 2 ≤ 2) l, Finset.sum_range_succ,
              Finset.range_one, Finset.sum_singleton]
            simp only [eval_mul, eval_C, eval_add]; norm_num; ring
          have hint_Z (m : ℤ) : IntervalIntegrable
              (fun v : ℝ ↦ rhs_fn v * (normalizedGegenbauer 1 m).eval v) volume (-1) 1 :=
            hrhs_ivl.mul_continuousOn (normalizedGegenbauer 1 m).continuous.continuousOn
          have heval_Z (m : ℤ) : ∫ v in (-1 : ℝ)..1, rhs_fn v * (normalizedGegenbauer 1 m).eval v =
              if (n : ℤ) = m then 1 else 0 := by
            have hrew_Z : (fun v : ℝ ↦ rhs_fn v * (normalizedGegenbauer 1 m).eval v) =
                fun v ↦ gegenbauerNormConst 1 *
                  (((Polynomial.gegenbauerPoly ℝ 1 n).eval v /
                      (Polynomial.gegenbauerPoly ℝ 1 n).eval 1) *
                    (normalizedGegenbauer 1 m).eval v * (1 - v ^ 2) ^ (1 - 1 / 2 : ℝ)) := by
              funext v; dsimp only [rhs_fn]; norm_num; ring
            rw [hrew_Z, intervalIntegral.integral_const_mul]
            by_cases hm : 0 ≤ m
            · lift m to ℕ using hm
              simpa using gegenbauer_orthogonality_Z one_pos n m
            · rw [normalizedGegenbauer_of_neg _ (not_le.mp hm)]
              simp [show (n : ℤ) ≠ m by omega]
          have hsub : (fun v ↦ rhs_fn v * (hPoly 2 l).eval v) =
              fun v ↦ rhs_fn v * (normalizedGegenbauer 1 (l : ℤ)).eval v -
                rhs_fn v * (normalizedGegenbauer 1 ((l : ℤ) - 2)).eval v :=
            funext fun v ↦ by rw [hh2 v, mul_sub]
          rw [hsub, intervalIntegral.integral_sub (hint_Z _) (hint_Z _), heval_Z, heval_Z]
          have h1 : ((n : ℤ) = (l : ℤ)) ↔ (n = l) := by omega
          have h2 : ((n : ℤ) = (l : ℤ) - 2) ↔ (n + 2 = l) := by omega
          simp [h1, h2]
        rw [hlhs_m, hrhs_m]
      have heq := eqOn_Ioo_of_integral_mul_hPoly_eq (by omega : 1 ≤ 2) hlhs_ivl hrhs_ivl hlhs_cont
        (hrhs_cont.mono Set.Ioo_subset_Icc_self) hmom hu_ioo
      simpa [lhs_fn, rhs_fn, show (2 : ℝ) - 1 = 1 by norm_num,
        show (2 : ℝ) - 3 / 2 = 1 / 2 by norm_num] using heq
    · rw [bsplineFourierMean_eq_zero_of_notMem_Ioo (by omega) n hu_ioo,
        bsplineFourierMean_eq_zero_of_notMem_Ioo (by omega) (n + 2) hu_ioo, sub_zero,
        one_sub_sq_eq_zero_of_notMem_Ioo_aux hu hu_ioo, Real.zero_rpow (by norm_num), mul_zero,
        zero_mul]
  · -- Series-reindexing proof from `main.tex` lines 801–812 using Proposition 3.6
    let W : ℝ := (1 - u ^ 2) ^ ((d : ℝ) - 3 / 2) *
      (gegenbauerNormConst ((d : ℝ) - 1) / (((d - 1)! : ℕ) : ℝ))
    let F : ℕ → ℝ := fun K ↦
      (((d - 1)! : ℕ) : ℝ) *
        ∑ j ∈ Finset.range d,
          (-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ) *
            (W * ∑ k ∈ Finset.range (K - j),
              ((ascPochhammer ℝ k).eval ((d : ℝ) - 1) / (k ! : ℝ)) *
                ((Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * (j + k))).eval u /
                  (Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * (j + k))).eval 1))
    have hF_tendsto : Filter.Tendsto F Filter.atTop
        (𝓝 ((((d - 1)! : ℕ) : ℝ) *
          ∑ j ∈ Finset.range d,
            (-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ) * bsplineFourierMean d (n + 2 * j) u)) := by
      refine (tendsto_finset_sum_local (Finset.range d) fun j _ ↦ ?_).const_mul _
      have hj := (tendsto_weighted_gegenbauer_bsplineFourierMean hd3 (n + 2 * j) hu).comp
        (tendsto_sub_atTop_nat j)
      refine (hj.const_mul ((-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ))).congr fun K ↦ ?_
      dsimp only [Function.comp_apply, W]
      congr 2
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show n + 2 * j + 2 * k = n + 2 * (j + k) by omega]
    have hF_const : Filter.Tendsto F Filter.atTop
        (𝓝 (gegenbauerNormConst ((d : ℝ) - 1) * (1 - u ^ 2) ^ ((d : ℝ) - 3 / 2) *
          ((Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) n).eval u /
            (Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) n).eval 1))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with K hK
      dsimp only [F]
      have hpull :
          (((d - 1)! : ℕ) : ℝ) *
            (∑ j ∈ Finset.range d,
              (-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ) *
                (W * ∑ k ∈ Finset.range (K - j),
                  ((ascPochhammer ℝ k).eval ((d : ℝ) - 1) / (k ! : ℝ)) *
                    ((Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * (j + k))).eval u /
                      (Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * (j + k))).eval 1))) =
          ((((d - 1)! : ℕ) : ℝ) * W) *
            ∑ j ∈ Finset.range d,
              (-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ) *
                ∑ k ∈ Finset.range (K - j),
                  ((ascPochhammer ℝ k).eval ((d : ℝ) - 1) / (k ! : ℝ)) *
                    ((Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * (j + k))).eval u /
                      (Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * (j + k))).eval 1) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hW_eq : (((d - 1)! : ℕ) : ℝ) * W =
          gegenbauerNormConst ((d : ℝ) - 1) * (1 - u ^ 2) ^ ((d : ℝ) - 3 / 2) := by
        dsimp only [W]; field_simp [hfac_ne]
      rw [hpull, hW_eq, sum_choose_pochhammer_gegenbauer_partialSum_eq hd n u hK]
    exact tendsto_nhds_unique hF_tendsto hF_const

/-- **Non-polynomiality of $m_{0,d}$ on `[-1, 1]` for odd `d ≥ 3`**: for every odd dimension
`d ≥ 3`, `bsplineFourierMean d 0` does not agree on `[-1, 1]` with any real polynomial
`P ∈ ℝ[X]`. -/
theorem not_exists_polynomial_eqOn_bsplineFourierMean_zero_of_odd {d : ℕ} (hd : 3 ≤ d)
    (hodd : Odd d) :
    ¬ ∃ P : ℝ[X], Set.EqOn (fun u ↦ P.eval u) (bsplineFourierMean d 0) (Set.Icc (-1 : ℝ) 1) := by
  rintro ⟨P, hP⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = 2 * m + 3 := by
    obtain ⟨k, rfl⟩ := hodd
    exact ⟨k - 1, by omega⟩
  set d' : ℕ := 2 * m + 3
  have hd' : 3 ≤ d' := by omega
  let c : ℝ := Real.Gamma (((d' : ℝ) + 1) / 2) /
    (Real.sqrt Real.pi * Real.Gamma ((d' : ℝ) / 2) * (((d' - 1)! : ℕ) : ℝ))
  have hc_pos : 0 < c :=
    div_pos (Real.Gamma_pos_of_pos (by positivity))
      (mul_pos (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.Gamma_pos_of_pos (by positivity)))
        (Nat.cast_pos.mpr (Nat.factorial_pos _)))
  let Q : ℝ[X] := Polynomial.C (c ^ 2) * (1 - Polynomial.X ^ 2) ^ (2 * m + 1)
  have hPQ_icc : ∀ u ∈ Set.Icc (-1 : ℝ) 1, (P ^ 2).eval u = Q.eval u := by
    intro u hu
    have hPu : P.eval u = c * (1 - u ^ 2) ^ (((d' : ℝ) - 2) / 2) :=
      (hP hu).trans (bsplineFourierMean_zero_higher hd' hu)
    have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hrpow_sq : ((1 - u ^ 2) ^ (((d' : ℝ) - 2) / 2)) ^ 2 = (1 - u ^ 2) ^ (2 * m + 1) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h1u]
      have hexp : (((d' : ℝ) - 2) / 2) * ((2 : ℕ) : ℝ) = ((2 * m + 1 : ℕ) : ℝ) := by
        dsimp only [d']; push_cast; ring
      rw [hexp, Real.rpow_natCast]
    simp only [Q, eval_pow, eval_mul, eval_C, eval_sub, eval_one, eval_X, hPu, mul_pow, hrpow_sq]
  have hPQ : P ^ 2 = Q := by
    refine Polynomial.eq_of_infinite_eval_eq (P ^ 2) Q ?_
    exact (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun u hu ↦ hPQ_icc u hu
  let R : ℝ[X] :=
    Polynomial.C (c ^ 2 * (-1 : ℝ) ^ (2 * m + 1)) * (Polynomial.X + 1) ^ (2 * m + 1)
  have hQ_fac : Q = R * (Polynomial.X - Polynomial.C 1) ^ (2 * m + 1) := by
    dsimp only [Q, R]
    have h1X2 : (1 - Polynomial.X ^ 2 : ℝ[X]) =
        Polynomial.C (-1 : ℝ) * (Polynomial.X + 1) * (Polynomial.X - Polynomial.C 1) := by
      simp only [map_neg, map_one]; ring
    rw [h1X2, mul_pow, mul_pow, ← Polynomial.C_pow]
    simp only [map_mul]; ring
  have hR_eval : R.eval 1 ≠ 0 := by
    simp only [R, eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hc_pos.ne') (pow_ne_zero _ (by norm_num)))
      (pow_ne_zero _ (by norm_num))
  have hR_ne : R ≠ 0 := fun h0 ↦ hR_eval (by simp [h0])
  have hR_rm : R.rootMultiplicity 1 = 0 :=
    Polynomial.rootMultiplicity_eq_zero (by rwa [Polynomial.IsRoot.def])
  have hQ_rm : Q.rootMultiplicity 1 = 2 * m + 1 := by
    rw [hQ_fac, Polynomial.rootMultiplicity_mul_X_sub_C_pow hR_ne, hR_rm, zero_add]
  have hPP_ne : P * P ≠ 0 := by
    rw [← sq, hPQ]
    intro hQ0
    have h0 : Q.eval 0 = 0 := by simp [hQ0]
    simp only [Q, eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, one_pow, mul_one] at h0
    exact (pow_ne_zero 2 hc_pos.ne') h0
  have hP2_rm : (P ^ 2).rootMultiplicity 1 = P.rootMultiplicity 1 + P.rootMultiplicity 1 := by
    rw [sq, Polynomial.rootMultiplicity_mul hPP_ne]
  have hparity : P.rootMultiplicity 1 + P.rootMultiplicity 1 = 2 * m + 1 := by
    rw [← hP2_rm, hPQ, hQ_rm]
  omega

/-- **Non-polynomiality of $m_{0,3}$ on `[-1, 1]`**: in dimension `d = 3`,
`bsplineFourierMean 3 0` does not agree on `[-1, 1]` with any polynomial `P ∈ ℝ[X]`. -/
theorem not_exists_polynomial_eqOn_bsplineFourierMean_zero_three :
    ¬ ∃ P : ℝ[X], Set.EqOn (fun u ↦ P.eval u) (bsplineFourierMean 3 0) (Set.Icc (-1 : ℝ) 1) :=
  not_exists_polynomial_eqOn_bsplineFourierMean_zero_of_odd (by omega) ⟨1, rfl⟩

end Papers.arxiv_2208_02167

end
