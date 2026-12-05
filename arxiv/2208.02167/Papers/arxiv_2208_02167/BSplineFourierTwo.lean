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

public import Papers.arxiv_2208_02167.BSplineBiorthogonality

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevII
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Two-Dimensional B-Spline $\ell^1$-Fourier Means: Closed Forms and Trigonometric Series

This module establishes the closed-form trigonometric formulas, pointwise-convergent sine and
Chebyshev-$U$ series expansions, and two-step difference identities for the two-dimensional
B-spline $\ell^1$-Fourier means $m_{n,2}(u)$ (`bsplineFourierMean 2 n u`), under standard Lean
axioms.

We prove the classical pointwise Fourier sine series identities on $(0, \pi)$ and $[-\pi, \pi]$
via the Dirichlet-kernel integral representation and integration by parts, use biorthogonality
against $h_{l,2}(u) = (l+1)U_l(u) - (l-1)U_{l-2}(u)$ and polynomial moment uniqueness on $(-1, 1)$
(`eqOn_Ioo_of_integral_mul_hPoly_eq`) to derive the finite trigonometric closed forms of
$m_{2n,2}(\cos\alpha)$ and $m_{2n+1,2}(\cos\alpha)$ and evaluate $m_{0,2}(u)$, establish the
Chebyshev-$U$ orthogonality and recurrence characterization, deduce the conditionally convergent
sine and Chebyshev-$U$ series expansions of $m_{n,2}$, and prove the two-dimensional difference
relation for $m_{n,2}(u) - m_{n+2,2}(u)$.

## Main declarations

* `tendsto_sum_sin_div_nat`, `tendsto_sum_alternating_sin_div_nat`,
  `tendsto_sum_alternating_sin_div_nat_Icc`, `tendsto_sum_sin_odd_div`,
  `tendsto_sum_sin_odd_div_Icc`, `tendsto_sum_sin_even_div`: classical Fourier sine series limits.
* `bsplineFourierMean_two_even_cos`, `bsplineFourierMean_two_odd_cos`,
  `bsplineFourierMean_two_zero`, `integral_torusBSpline_two`: finite trigonometric closed forms
  for $m_{2n,2}(\cos\alpha)$ and $m_{2n+1,2}(\cos\alpha)$ and piecewise constant form of $m_{0,2}$.
* `bsplineFourierMean_two_eq_zero_of_abs_ge_one`, `integral_chebyshevU_mul_chebyshevU_sqrt`,
  `setIntegral_Ioo_chebyshevU_mul_chebyshevU_sqrt`, `integral_chebyshevU_div_mul_hPoly_two_sqrt`,
  `sub_pred_eq_kronecker_zero_iff`, `tendsto_bsplineFourierMean_two_cos`,
  `tendsto_bsplineFourierMean_two_chebyshevU`, `tendsto_bsplineFourierMean_two_chebyshevU_Icc`:
  Chebyshev-$U$ orthogonality, recurrence, and infinite series expansions for $m_{n,2}$.
* `bsplineFourierMean_two_sub_add_two_cos`, `bsplineFourierMean_two_sub_add_two`: two-step
  difference identities for $m_{n,2} - m_{n+2,2}$.

## Source correspondence

* `main.tex` (Section 3, lines 598–685 and 786–790):
  - Proposition 3.4 and `\label{eq:mnd=2}` (lines 600–636):
    `bsplineFourierMean_two_eq_zero_of_abs_ge_one`, `integral_chebyshevU_mul_chebyshevU_sqrt`,
    `setIntegral_Ioo_chebyshevU_mul_chebyshevU_sqrt`, `integral_chebyshevU_div_mul_hPoly_two_sqrt`,
    `sub_pred_eq_kronecker_zero_iff`, `tendsto_bsplineFourierMean_two_cos`,
    `tendsto_bsplineFourierMean_two_chebyshevU`, `tendsto_bsplineFourierMean_two_chebyshevU_Icc`.
  - Theorem 3.5, `\label{thm:mnd=2}`, `\label{eq:mnd=2Even}`, `\label{eq:mnd=2Odd}`, and
    `\label{eq:m0d=2}` (lines 640–651): `bsplineFourierMean_two_even_cos`,
    `bsplineFourierMean_two_odd_cos`, `bsplineFourierMean_two_zero`, `integral_torusBSpline_two`.
  - Proof of Theorem 3.5 (`f_0` and `f_1` Fourier sine series, lines 653–684):
    `tendsto_sum_sin_div_nat`, `tendsto_sum_alternating_sin_div_nat`,
    `tendsto_sum_alternating_sin_div_nat_Icc`, `tendsto_sum_sin_odd_div`,
    `tendsto_sum_sin_odd_div_Icc`, `tendsto_sum_sin_even_div`.
  - Two-dimensional difference relation (lines 786–790): `bsplineFourierMean_two_sub_add_two_cos`,
    `bsplineFourierMean_two_sub_add_two`.

-/

public section

open Finset Filter MeasureTheory Polynomial Set Topology

namespace Papers.arxiv_2208_02167

private lemma c_int {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) : IntervalIntegrable f volume a b :=
  hf.intervalIntegrable a b

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x : ℝ ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert j t hj ih =>
    rw [show (fun x : ℝ ↦ ∑ i ∈ insert j t, f i x) = fun x : ℝ ↦ f j x + ∑ i ∈ t, f i x from
      funext fun _ ↦ Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    have hcont_t := continuous_sum_finset t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [show (fun x : ℝ ↦ ∑ i ∈ insert j t, f i x) = fun x : ℝ ↦ f j x + ∑ i ∈ t, f i x from
        funext fun _ ↦ Finset.sum_insert hj,
      intervalIntegral.integral_add (c_int (hf j (Finset.mem_insert_self j t)) a b)
        (c_int hcont_t a b),
      Finset.sum_insert hj, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma integral_cos_mul {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    ∫ x in a..b, Real.cos (c * x) = (Real.sin (c * b) - Real.sin (c * a)) / c := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ ↦ Real.sin (c * t) / c) (Real.cos (c * x)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ c * t) c x := by simpa using (hasDerivAt_id x).const_mul c
    exact (h1.sin.div_const c).congr_deriv (by field_simp [hc])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (c_int (by fun_prop) a b), sub_div]

/-! ### 1. Classical Fourier sine series -/

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, f m = ∑ k ∈ Finset.range M, f (k + 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1), Finset.sum_range_succ, ih]

private lemma two_mul_sin_half_mul_sum_cos (θ : ℝ) (M : ℕ) :
    2 * Real.sin (θ / 2) * (1 / 2 + ∑ k ∈ Finset.range M, Real.cos (((k + 1 : ℕ) : ℝ) * θ)) =
      Real.sin (((M : ℝ) + 1 / 2) * θ) := by
  induction M with
  | zero => simp only [range_zero, sum_empty, add_zero, Nat.cast_zero, zero_add]; ring_nf
  | succ M ih =>
    rw [Finset.sum_range_succ, ← add_assoc, mul_add, ih,
      show (((M + 1 : ℕ) : ℝ) + 1 / 2) * θ = ((M + 1 : ℕ) : ℝ) * θ + θ / 2 by push_cast; ring,
      show ((M : ℝ) + 1 / 2) * θ = ((M + 1 : ℕ) : ℝ) * θ - θ / 2 by push_cast; ring,
      Real.sin_add, Real.sin_sub]
    ring

/-- Pointwise convergence of the classical sawtooth Fourier sine series on `(0, π)`:
`∑_{m=1}^M sin(m α) / m → (π - α) / 2` as `M → ∞`. -/
theorem tendsto_sum_sin_div_nat {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) Real.pi) :
    Filter.Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.Icc 1 M, Real.sin ((m : ℝ) * α) / (m : ℝ))
      Filter.atTop (𝓝 ((Real.pi - α) / 2)) := by
  have hα_le : α ≤ Real.pi := hα.2.le
  let u : ℝ → ℝ := fun θ ↦ (2 * Real.sin (θ / 2))⁻¹
  let u' : ℝ → ℝ := fun θ ↦ -Real.cos (θ / 2) / (4 * Real.sin (θ / 2) ^ 2)
  have hsin_pos : ∀ θ ∈ Set.uIcc α Real.pi, 0 < Real.sin (θ / 2) := fun θ hθ ↦ by
    rw [Set.uIcc_of_le hα_le] at hθ
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1, hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  have hu_deriv : ∀ θ ∈ Set.uIcc α Real.pi, HasDerivAt u (u' θ) θ := fun θ hθ ↦
    ((((hasDerivAt_id θ).div_const 2).sin.const_mul 2).inv
      (mul_ne_zero two_ne_zero (hsin_pos θ hθ).ne')).congr_deriv (by dsimp [u']; ring)
  have hu'_cont : ContinuousOn u' (Set.uIcc α Real.pi) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun θ hθ ↦
      mul_ne_zero (by norm_num) (pow_ne_zero 2 (hsin_pos θ hθ).ne')
  have hdiff (M : ℕ) :
      (Real.pi - α) / 2 - ∑ m ∈ Finset.Icc 1 M, Real.sin ((m : ℝ) * α) / (m : ℝ) =
        ∫ θ in α..Real.pi, u θ * Real.sin (((M : ℝ) + 1 / 2) * θ) := by
    rw [sum_Icc_one_eq_sum_range]
    have hconst : (Real.pi - α) / 2 = ∫ _θ in α..Real.pi, (1 / 2 : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hsum_cont := continuous_sum_finset (Finset.range M)
      (f := fun k θ ↦ Real.cos (((k + 1 : ℕ) : ℝ) * θ)) fun _ _ ↦ by fun_prop
    have hsum_int : -(∑ k ∈ Finset.range M,
        Real.sin (((k + 1 : ℕ) : ℝ) * α) / ((k + 1 : ℕ) : ℝ)) =
        ∫ θ in α..Real.pi, ∑ k ∈ Finset.range M, Real.cos (((k + 1 : ℕ) : ℝ) * θ) := by
      rw [intervalIntegral_sum (Finset.range M) (fun _ _ ↦ by fun_prop), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_cos_mul (Nat.cast_ne_zero.mpr (by omega : k + 1 ≠ 0)) α Real.pi,
        Real.sin_nat_mul_pi, zero_sub, neg_div]
    rw [sub_eq_add_neg, hconst, hsum_int,
      ← intervalIntegral.integral_add intervalIntegrable_const (c_int hsum_cont α Real.pi)]
    refine intervalIntegral.integral_congr fun θ hθ ↦
      (eq_inv_mul_iff_mul_eq₀ (mul_ne_zero two_ne_zero (hsin_pos θ hθ).ne')).mpr
        (two_mul_sin_half_mul_sum_cos θ M)
  let C : ℝ := |u Real.pi| + |u α| + ∫ θ in α..Real.pi, |u' θ|
  have hbd (M : ℕ) :
      |∫ θ in α..Real.pi, u θ * Real.sin (((M : ℝ) + 1 / 2) * θ)| ≤ C / ((M : ℝ) + 1 / 2) := by
    let ω : ℝ := (M : ℝ) + 1 / 2
    have hω : 0 < ω := by positivity
    let v : ℝ → ℝ := fun θ ↦ -Real.cos (ω * θ) / ω
    let v' : ℝ → ℝ := fun θ ↦ Real.sin (ω * θ)
    have hv_deriv : ∀ θ ∈ Set.uIcc α Real.pi, HasDerivAt v (v' θ) θ := fun θ _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ ω * t) ω θ := by simpa using (hasDerivAt_id θ).const_mul ω
      exact (h1.cos.neg.div_const ω).congr_deriv (by dsimp [v']; field_simp [hω.ne'])
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv
      hu'_cont.intervalIntegrable (c_int (by dsimp [v']; fun_prop) α Real.pi)
    have hv_le (θ : ℝ) : |v θ| ≤ 1 / ω := by
      dsimp only [v]; rw [abs_div, abs_neg, abs_of_pos hω]
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hω.le
    have hint_le : |∫ θ in α..Real.pi, u' θ * v θ| ≤ (∫ θ in α..Real.pi, |u' θ|) * (1 / ω) := by
      have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (f := fun θ ↦ u' θ * v θ) hα_le
      have hv_cont : ContinuousOn v (Set.uIcc α Real.pi) := by dsimp [v]; fun_prop
      have h2 : ∫ θ in α..Real.pi, |u' θ * v θ| ≤ ∫ θ in α..Real.pi, |u' θ| * (1 / ω) :=
        intervalIntegral.integral_mono_on hα_le (hu'_cont.mul hv_cont).abs.intervalIntegrable
          (hu'_cont.abs.intervalIntegrable.mul_const _) fun θ _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv_le θ) (abs_nonneg _)
      rw [intervalIntegral.integral_mul_const] at h2
      exact h1.trans h2
    rw [hibp]
    have htri : |u Real.pi * v Real.pi - u α * v α - ∫ θ in α..Real.pi, u' θ * v θ| ≤
        |u Real.pi| * |v Real.pi| + |u α| * |v α| + |∫ θ in α..Real.pi, u' θ * v θ| := by
      have h_a := abs_sub (u Real.pi * v Real.pi - u α * v α) (∫ θ in α..Real.pi, u' θ * v θ)
      have h_b := abs_sub (u Real.pi * v Real.pi) (u α * v α)
      rw [abs_mul, abs_mul] at h_b; linarith
    calc |u Real.pi * v Real.pi - u α * v α - ∫ θ in α..Real.pi, u' θ * v θ|
        ≤ |u Real.pi| * |v Real.pi| + |u α| * |v α| + |∫ θ in α..Real.pi, u' θ * v θ| := htri
      _ ≤ |u Real.pi| * (1 / ω) + |u α| * (1 / ω) + (∫ θ in α..Real.pi, |u' θ|) * (1 / ω) := by
          gcongr; exacts [hv_le Real.pi, hv_le α]
      _ = C / ω := by dsimp [C]; ring
  have hg : Filter.Tendsto (fun M : ℕ ↦ C / ((M : ℝ) + 1 / 2)) Filter.atTop (𝓝 0) := by
    have h1 := (tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right Filter.atTop
      (1 / 2 : ℝ) tendsto_natCast_atTop_atTop)).const_mul C
    rw [mul_zero] at h1
    exact h1.congr fun _ ↦ (div_eq_mul_inv C _).symm
  have hzero : Filter.Tendsto
      (fun M : ℕ ↦ (Real.pi - α) / 2 - ∑ m ∈ Finset.Icc 1 M, Real.sin ((m : ℝ) * α) / (m : ℝ))
      Filter.atTop (𝓝 0) :=
    squeeze_zero_norm (fun M ↦ by rw [Real.norm_eq_abs, hdiff M]; exact hbd M) hg
  have hsub := (tendsto_const_nhds (x := (Real.pi - α) / 2)).sub hzero
  rw [sub_zero] at hsub
  exact hsub.congr fun _ ↦ sub_sub_cancel _ _

/-- Pointwise convergence of the alternating Fourier sine series on `(0, π)`:
`∑_{m=1}^M (-1)^{m-1} sin(m α) / m → α / 2` as `M → ∞`. -/
theorem tendsto_sum_alternating_sin_div_nat {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) Real.pi) :
    Filter.Tendsto
      (fun M : ℕ ↦ ∑ m ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (m - 1) * Real.sin ((m : ℝ) * α) / (m : ℝ))
      Filter.atTop (𝓝 (α / 2)) := by
  have h := tendsto_sum_sin_div_nat (α := Real.pi - α) ⟨by linarith [hα.2], by linarith [hα.1]⟩
  rw [show (Real.pi - (Real.pi - α)) / 2 = α / 2 by ring] at h
  refine h.congr fun M ↦ Finset.sum_congr rfl fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hpow : -((-1 : ℝ) ^ m) = (-1 : ℝ) ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    ring
  rw [show (m : ℝ) * (Real.pi - α) = (m : ℝ) * Real.pi - (m : ℝ) * α by ring,
    Real.sin_nat_mul_pi_sub, neg_mul_eq_neg_mul, hpow]

/-- Pointwise convergence of the alternating Fourier sine series across `[-π, π]`:
equals `α / 2` on `(-π, π)` and `0` at the endpoints `±π`. -/
theorem tendsto_sum_alternating_sin_div_nat_Icc {α : ℝ} (hα : α ∈ Set.Icc (-Real.pi) Real.pi) :
    Filter.Tendsto
      (fun M : ℕ ↦ ∑ m ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (m - 1) * Real.sin ((m : ℝ) * α) / (m : ℝ))
      Filter.atTop (𝓝 (if -Real.pi < α ∧ α < Real.pi then α / 2 else 0)) := by
  by_cases h_in : -Real.pi < α ∧ α < Real.pi
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h_in h]
    rcases lt_trichotomy α 0 with hneg | rfl | hpos
    · have h := (tendsto_sum_alternating_sin_div_nat
        (α := -α) ⟨by linarith, by linarith [h_in.1]⟩).neg
      rw [show -(-α / 2) = α / 2 by ring] at h
      refine h.congr fun M ↦ ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [mul_neg, Real.sin_neg]; ring
    · simp
    · exact tendsto_sum_alternating_sin_div_nat ⟨hpos, h_in.2⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h_in]
    have h_end : α = -Real.pi ∨ α = Real.pi := by
      rcases eq_or_lt_of_le hα.1 with rfl | h1
      · exact Or.inl rfl
      · exact Or.inr ((eq_or_lt_of_le hα.2).resolve_right fun h2 ↦ h_in ⟨h1, h2⟩)
    refine (tendsto_const_nhds (x := (0 : ℝ))).congr fun M ↦ (Finset.sum_eq_zero fun m _ ↦ ?_).symm
    rcases h_end with rfl | rfl
    · rw [mul_neg, Real.sin_neg, Real.sin_nat_mul_pi, neg_zero, mul_zero, zero_div]
    · rw [Real.sin_nat_mul_pi, mul_zero, zero_div]

private lemma sum_Icc_two_mul_split (α : ℝ) (K : ℕ) :
    (∑ m ∈ Finset.Icc 1 (2 * K), Real.sin ((m : ℝ) * α) / (m : ℝ) =
      (∑ k ∈ Finset.range K, Real.sin (((2 * k + 1 : ℕ) : ℝ) * α) / ((2 * k + 1 : ℕ) : ℝ)) +
        ∑ k ∈ Finset.Icc 1 K, Real.sin (((2 * k : ℕ) : ℝ) * α) / ((2 * k : ℕ) : ℝ)) ∧
    (∑ m ∈ Finset.Icc 1 (2 * K), (-1 : ℝ) ^ (m - 1) * Real.sin ((m : ℝ) * α) / (m : ℝ) =
      (∑ k ∈ Finset.range K, Real.sin (((2 * k + 1 : ℕ) : ℝ) * α) / ((2 * k + 1 : ℕ) : ℝ)) -
        ∑ k ∈ Finset.Icc 1 K, Real.sin (((2 * k : ℕ) : ℝ) * α) / ((2 * k : ℕ) : ℝ)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hstep1 : 2 * (K + 1) = 2 * K + 1 + 1 := by omega
    constructor
    · rw [hstep1, Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
        ih.1, Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 1),
        show 2 * K + 1 + 1 = 2 * (K + 1) by omega]; ring
    · rw [hstep1, Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
        ih.2, Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 1)]
      have hp_odd : (-1 : ℝ) ^ (2 * K + 1 - 1) = 1 := by rw [Nat.add_sub_cancel, pow_mul]; norm_num
      have hp_even : (-1 : ℝ) ^ (2 * K + 1 + 1 - 1) = -1 := by
        rw [Nat.add_sub_cancel, pow_add, pow_mul]; norm_num
      rw [hp_odd, hp_even, show 2 * K + 1 + 1 = 2 * (K + 1) by omega]; ring

/-- Pointwise convergence of the odd-harmonic Fourier sine series on `(0, π)`:
`∑_{k=0}^{K-1} sin((2k + 1) α) / (2k + 1) → π / 4` as `K → ∞`. -/
theorem tendsto_sum_sin_odd_div {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) Real.pi) :
    Filter.Tendsto
      (fun K : ℕ ↦ ∑ k ∈ Finset.range K,
        Real.sin (((2 * k + 1 : ℕ) : ℝ) * α) / ((2 * k + 1 : ℕ) : ℝ))
      Filter.atTop (𝓝 (Real.pi / 4)) := by
  have h2K : Filter.Tendsto (fun K : ℕ ↦ 2 * K) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun K ↦ by dsimp; omega) tendsto_id
  have hcomb := (((tendsto_sum_sin_div_nat hα).comp h2K).add
    ((tendsto_sum_alternating_sin_div_nat hα).comp h2K)).const_mul (1 / 2 : ℝ)
  rw [show (1 / 2 : ℝ) * ((Real.pi - α) / 2 + α / 2) = Real.pi / 4 by ring] at hcomb
  refine hcomb.congr fun K ↦ ?_
  dsimp only [Function.comp_def]
  obtain ⟨h1, h2⟩ := sum_Icc_two_mul_split α K
  rw [h1, h2]; ring

/-- Pointwise convergence of the odd-harmonic Fourier sine series across `[-π, π]`:
equals `π / 4` on `(0, π)`, `-π / 4` on `(-π, 0)`, and `0` at `-π`, `0`, and `π`. -/
theorem tendsto_sum_sin_odd_div_Icc {α : ℝ} (hα : α ∈ Set.Icc (-Real.pi) Real.pi) :
    Filter.Tendsto
      (fun K : ℕ ↦ ∑ k ∈ Finset.range K,
        Real.sin (((2 * k + 1 : ℕ) : ℝ) * α) / ((2 * k + 1 : ℕ) : ℝ))
      Filter.atTop (𝓝 (if 0 < α ∧ α < Real.pi then Real.pi / 4
        else if -Real.pi < α ∧ α < 0 then -(Real.pi / 4) else 0)) := by
  by_cases hpos : 0 < α ∧ α < Real.pi
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h]
    exact tendsto_sum_sin_odd_div hpos
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpos]
    by_cases hneg : -Real.pi < α ∧ α < 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hneg h]
      refine (tendsto_sum_sin_odd_div
        (α := -α) ⟨by linarith [hneg.2], by linarith [hneg.1]⟩).neg.congr fun K ↦ ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_neg, Real.sin_neg, neg_div, neg_neg]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneg]
      have hend : α = -Real.pi ∨ α = 0 ∨ α = Real.pi := by
        rcases lt_trichotomy α 0 with hlt | rfl | hgt
        · exact Or.inl (((eq_or_lt_of_le hα.1).resolve_right fun h1 ↦ hneg ⟨h1, hlt⟩).symm)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ((eq_or_lt_of_le hα.2).resolve_right fun h2 ↦ hpos ⟨hgt, h2⟩))
      refine (tendsto_const_nhds (x := (0 : ℝ))).congr fun K ↦
        (Finset.sum_eq_zero fun k _ ↦ ?_).symm
      rcases hend with rfl | rfl | rfl
      · rw [mul_neg, Real.sin_neg, Real.sin_nat_mul_pi, neg_zero, zero_div]
      · simp
      · rw [Real.sin_nat_mul_pi, zero_div]

/-- Pointwise convergence of the even-harmonic Fourier sine series on `(0, π)`:
`∑_{k=1}^K sin(2k α) / (2k) → π / 4 - α / 2` as `K → ∞`. -/
theorem tendsto_sum_sin_even_div {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) Real.pi) :
    Filter.Tendsto
      (fun K : ℕ ↦ ∑ k ∈ Finset.Icc 1 K, Real.sin (((2 * k : ℕ) : ℝ) * α) / ((2 * k : ℕ) : ℝ))
      Filter.atTop (𝓝 (Real.pi / 4 - α / 2)) := by
  have h2K : Filter.Tendsto (fun K : ℕ ↦ 2 * K) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun K ↦ by dsimp; omega) tendsto_id
  have hcomb := (((tendsto_sum_sin_div_nat hα).comp h2K).sub
    ((tendsto_sum_alternating_sin_div_nat hα).comp h2K)).const_mul (1 / 2 : ℝ)
  rw [show (1 / 2 : ℝ) * ((Real.pi - α) / 2 - α / 2) = Real.pi / 4 - α / 2 by ring] at hcomb
  refine hcomb.congr fun K ↦ ?_
  dsimp only [Function.comp_def]
  obtain ⟨h1, h2⟩ := sum_Icc_two_mul_split α K
  rw [h1, h2]; ring

/-! ### 2. Finite trigonometric closed forms for $m_{n,2}$ and evaluation of $m_{0,2}$ -/

private lemma integral_arccos_mul_hPoly_two {F : ℝ → ℝ} (hF : Continuous F) (l : ℕ) :
    ∫ u in (-1 : ℝ)..1, F (Real.arccos u) * (hPoly 2 l).eval u =
      ∫ α in (0 : ℝ)..Real.pi, F α * ((hPoly 2 l).eval (Real.cos α) * Real.sin α) := by
  let H : ℝ → ℝ := fun u ↦ F (Real.arccos u) * (hPoly 2 l).eval u
  have hH_cont : Continuous H := (hF.comp Real.continuous_arccos).mul (hPoly 2 l).continuous
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := Real.pi)
    (f := Real.cos) (f' := fun α ↦ -Real.sin α) (g := H)
    (fun α _ ↦ Real.hasDerivAt_cos α) Real.continuous_sin.neg.continuousOn hH_cont
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1 : ℝ) 1] at hsub
  have hneg : ∫ u in (-1 : ℝ)..1, H u = ∫ α in (0 : ℝ)..Real.pi, H (Real.cos α) * Real.sin α := by
    have h1 := congrArg Neg.neg hsub
    rw [neg_neg, ← intervalIntegral.integral_neg] at h1
    exact h1.symm.trans (intervalIntegral.integral_congr fun α _ ↦ by
      dsimp only [Function.comp_def]; ring)
  rw [hneg]
  refine intervalIntegral.integral_congr fun α hα ↦ ?_
  rw [Set.uIcc_of_le Real.pi_pos.le] at hα
  dsimp only [H]
  rw [Real.arccos_cos hα.1 hα.2, mul_assoc]

private lemma chebyshevU_cos_mul_sin (n : ℕ) (α : ℝ) :
    (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval (Real.cos α) * Real.sin α =
      Real.sin (((n + 1 : ℕ) : ℝ) * α) := by
  by_cases hsin : Real.sin α = 0
  · rw [hsin, mul_zero]
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
    rw [← hk,
      show ((n + 1 : ℕ) : ℝ) * (k * Real.pi) = (((n + 1 : ℤ) * k : ℤ) : ℝ) * Real.pi by
        push_cast; ring, Real.sin_int_mul_pi]
  · rw [PaperLib.Polynomial.Chebyshev.U_real_cos_eq_div hsin n, div_mul_cancel₀ _ hsin,
      Nat.cast_add, Nat.cast_one]

private lemma eval_hPoly_two_cos_mul_sin (l : ℕ) (α : ℝ) :
    (hPoly 2 l).eval (Real.cos α) * Real.sin α =
      (((l + 1 : ℕ) : ℝ) * Real.sin (((l + 1 : ℕ) : ℝ) * α)) -
        if 1 ≤ l then (((l - 1 : ℕ) : ℝ) * Real.sin (((l - 1 : ℕ) : ℝ) * α)) else 0 := by
  rw [hPoly_two_eq_chebyshevU, sub_mul, mul_assoc]
  have hU1 : (Polynomial.Chebyshev.U ℝ (l : ℤ)).eval (Real.cos α) * Real.sin α =
      Real.sin (((l + 1 : ℕ) : ℝ) * α) := chebyshevU_cos_mul_sin l α
  rw [hU1, show ((l : ℝ) + 1) = ((l + 1 : ℕ) : ℝ) by push_cast; ring]
  by_cases hl2 : 2 ≤ l
  · have hl1 : 1 ≤ l := by omega
    simp only [hl2, hl1, ↓reduceIte, mul_assoc]
    have h := chebyshevU_cos_mul_sin (l - 2) α
    rw [show (l - 2 + 1 : ℕ) = l - 1 by omega] at h
    rw [h]
  · simp only [hl2, ↓reduceIte, zero_mul]
    rcases l with _ | _ | _ <;> simp at hl2 ⊢

private lemma integral_cos_int_mul_zero_pi {m : ℤ} (hm : m ≠ 0) :
    ∫ α in (0 : ℝ)..Real.pi, Real.cos ((m : ℝ) * α) = 0 := by
  rw [integral_cos_mul (Int.cast_ne_zero.mpr hm) 0 Real.pi, mul_zero, Real.sin_zero,
    Real.sin_int_mul_pi, sub_self, zero_div]

private lemma integral_sin_div_mul_nat_sin {j : ℕ} (hj : 1 ≤ j) (r : ℕ) :
    ∫ α in (0 : ℝ)..Real.pi,
        ((2 / Real.pi) * (Real.sin ((j : ℝ) * α) / (j : ℝ))) * ((r : ℝ) * Real.sin ((r : ℝ) * α)) =
      if j = r then 1 else 0 := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp [show j ≠ 0 by omega]
  · have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrew : (fun α : ℝ ↦
        ((2 / Real.pi) * (Real.sin ((j : ℝ) * α) / (j : ℝ))) * ((r : ℝ) * Real.sin ((r : ℝ) * α))) =
        fun α : ℝ ↦ ((r : ℝ) / (Real.pi * (j : ℝ))) *
          (Real.cos ((((j : ℤ) - (r : ℤ) : ℤ) : ℝ) * α) -
            Real.cos ((((j + r : ℕ) : ℤ) : ℝ) * α)) := funext fun α ↦ by
      have h1 := Real.cos_sub ((j : ℝ) * α) ((r : ℝ) * α)
      have h2 := Real.cos_add ((j : ℝ) * α) ((r : ℝ) * α)
      push_cast; rw [sub_mul, add_mul, h1, h2]; ring
    rw [hrew, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (c_int (by fun_prop) 0 Real.pi) (c_int (by fun_prop) 0 Real.pi),
      integral_cos_int_mul_zero_pi (by omega : ((j + r : ℕ) : ℤ) ≠ 0), sub_zero]
    by_cases hjr : j = r
    · subst hjr
      simp only [↓reduceIte, sub_self, Int.cast_zero, zero_mul, Real.cos_zero,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
      field_simp [Real.pi_pos.ne', hj0]
    · simp only [hjr, ↓reduceIte]
      rw [integral_cos_int_mul_zero_pi (by omega : (j : ℤ) - (r : ℤ) ≠ 0), mul_zero]

private lemma integral_sum_sin_div_mul_nat_sin (s : Finset ℕ) (idx : ℕ → ℕ)
    (hidx : ∀ k ∈ s, 1 ≤ idx k) (r : ℕ) :
    ∫ α in (0 : ℝ)..Real.pi, ((2 / Real.pi) * ∑ k ∈ s, Real.sin ((idx k : ℝ) * α) / (idx k : ℝ)) *
        ((r : ℝ) * Real.sin ((r : ℝ) * α)) = ∑ k ∈ s, if idx k = r then 1 else 0 := by
  have hrew : (fun α : ℝ ↦ ((2 / Real.pi) * ∑ k ∈ s, Real.sin ((idx k : ℝ) * α) / (idx k : ℝ)) *
        ((r : ℝ) * Real.sin ((r : ℝ) * α))) = fun α : ℝ ↦ ∑ k ∈ s,
        ((2 / Real.pi) * (Real.sin ((idx k : ℝ) * α) / (idx k : ℝ))) *
          ((r : ℝ) * Real.sin ((r : ℝ) * α)) :=
    funext fun _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]
  rw [hrew, intervalIntegral_sum s (fun _ _ ↦ by fun_prop)]
  exact Finset.sum_congr rfl fun k hk ↦ integral_sin_div_mul_nat_sin (hidx k hk) r

private lemma integral_half_mul_nat_sin (r : ℕ) :
    ∫ α in (0 : ℝ)..Real.pi, (1 / 2 : ℝ) * ((r : ℝ) * Real.sin ((r : ℝ) * α)) =
      if r % 2 = 1 then 1 else 0 := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * Real.cos ((r : ℝ) * t))
          ((1 / 2 : ℝ) * ((r : ℝ) * Real.sin ((r : ℝ) * α))) α := fun α _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (r : ℝ) * t) (r : ℝ) α := by
        simpa using (hasDerivAt_id α).const_mul (r : ℝ)
      exact (h1.cos.const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (c_int (by fun_prop) 0 Real.pi),
      mul_zero, Real.cos_zero, Real.cos_nat_mul_pi]
    rcases Nat.even_or_odd' r with ⟨m, rfl | rfl⟩
    · rw [show (2 * m) % 2 = 0 by omega, pow_mul]; norm_num
    · rw [show (2 * m + 1) % 2 = 1 by omega, pow_add, pow_mul]; norm_num

private lemma integral_linear_mul_nat_sin (r : ℕ) :
    ∫ α in (0 : ℝ)..Real.pi, (1 / 2 - α / Real.pi) * ((r : ℝ) * Real.sin ((r : ℝ) * α)) =
      if 2 ≤ r ∧ r % 2 = 0 then 1 else 0 := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · have hr_cast : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr0
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    let Φ : ℝ → ℝ := fun α ↦ -(1 / 2 - α / Real.pi) * Real.cos ((r : ℝ) * α) -
      Real.sin ((r : ℝ) * α) / (Real.pi * (r : ℝ))
    have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt Φ ((1 / 2 - α / Real.pi) * ((r : ℝ) * Real.sin ((r : ℝ) * α))) α := fun α _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ -(1 / 2 - t / Real.pi)) (1 / Real.pi) α :=
        (((hasDerivAt_const α (1 / 2 : ℝ)).sub
          ((hasDerivAt_id α).div_const Real.pi)).neg).congr_deriv (by ring)
      have hmul : HasDerivAt (fun t : ℝ ↦ (r : ℝ) * t) (r : ℝ) α := by
        simpa using (hasDerivAt_id α).const_mul (r : ℝ)
      exact ((hlin.mul hmul.cos).sub (hmul.sin.div_const (Real.pi * (r : ℝ)))).congr_deriv
        (by field_simp [hpi, hr_cast]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (c_int (by fun_prop) 0 Real.pi)]
    dsimp only [Φ]
    rw [mul_zero, Real.cos_zero, Real.sin_zero, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi,
      div_self hpi, zero_div, zero_div]
    rcases Nat.even_or_odd' r with ⟨m, rfl | rfl⟩
    · have hcond : 2 ≤ 2 * m ∧ (2 * m) % 2 = 0 := ⟨by omega, by omega⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, pow_mul]; norm_num
    · have hcond : ¬(2 ≤ 2 * m + 1 ∧ (2 * m + 1) % 2 = 0) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond, pow_add, pow_mul]; norm_num

private lemma eq_bsplineFourierMean_two_of_integral_nat_sin {F : ℝ → ℝ} (hF : Continuous F) (n : ℕ)
    (hint : ∀ r : ℕ, ∫ α in (0 : ℝ)..Real.pi, F α * ((r : ℝ) * Real.sin ((r : ℝ) * α)) =
      if r % 2 = (n + 1) % 2 ∧ n + 1 ≤ r then 1 else 0)
    {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) : bsplineFourierMean 2 n u = F (Real.arccos u) := by
  let g : ℝ → ℝ := fun v ↦ F (Real.arccos v)
  have hg_cont : Continuous g := hF.comp Real.continuous_arccos
  have hmom (l : ℕ) : ∫ v in (-1 : ℝ)..1, bsplineFourierMean 2 n v * (hPoly 2 l).eval v =
      ∫ v in (-1 : ℝ)..1, g v * (hPoly 2 l).eval v := by
    rw [integral_bsplineFourierMean_mul_hPoly (by omega : 2 ≤ 2) n l,
      integral_arccos_mul_hPoly_two hF l]
    rcases l with _ | l'
    · have hrew0 : (fun α : ℝ ↦ F α * ((hPoly 2 0).eval (Real.cos α) * Real.sin α)) =
          fun α : ℝ ↦ F α * (((1 : ℕ) : ℝ) * Real.sin (((1 : ℕ) : ℝ) * α)) :=
        funext fun α ↦ by rw [eval_hPoly_two_cos_mul_sin 0 α]; simp
      rw [hrew0, hint 1]
      rcases eq_or_ne n 0 with rfl | hn0 <;> simp [*]
    · have hrew1 : (fun α : ℝ ↦ F α * ((hPoly 2 (l' + 1)).eval (Real.cos α) * Real.sin α)) =
          fun α : ℝ ↦ F α * (((l' + 2 : ℕ) : ℝ) * Real.sin (((l' + 2 : ℕ) : ℝ) * α)) -
            F α * ((l' : ℝ) * Real.sin ((l' : ℝ) * α)) := funext fun α ↦ by
        rw [eval_hPoly_two_cos_mul_sin (l' + 1) α]
        simp only [Nat.le_add_left 1 l', ↓reduceIte, Nat.add_sub_cancel]; ring
      rw [hrew1, intervalIntegral.integral_sub (c_int (by fun_prop) 0 Real.pi)
        (c_int (by fun_prop) 0 Real.pi), hint (l' + 2), hint l']
      by_cases hpar : (l' + 2) % 2 = (n + 1) % 2
      · have hpar0 : l' % 2 = (n + 1) % 2 := by omega
        by_cases hnl : n = l' + 1
        · subst hnl; simp [hpar, hpar0, show ¬(l' + 2 ≤ l') by omega]
        · by_cases hlt : n < l' + 1
          · simp [hnl, hpar, hpar0, show n + 1 ≤ l' + 2 by omega, show n + 1 ≤ l' by omega]
          · simp [hnl, hpar, hpar0, show ¬(n + 1 ≤ l' + 2) by omega, show ¬(n + 1 ≤ l') by omega]
      · simp [show n ≠ l' + 1 by omega, show l' % 2 ≠ (n + 1) % 2 by omega]
  exact eqOn_Ioo_of_integral_mul_hPoly_eq (by omega : 1 ≤ 2)
    (intervalIntegrable_bsplineFourierMean (by omega : 2 ≤ 2) n) (hg_cont.intervalIntegrable (-1) 1)
    (continuousOn_bsplineFourierMean_two n) hg_cont.continuousOn hmom hu

private noncomputable def closedFormEvenTrig (n : ℕ) (α : ℝ) : ℝ :=
  1 / 2 - (2 / Real.pi) *
    ∑ k ∈ Finset.range n, Real.sin (((2 * k + 1 : ℕ) : ℝ) * α) / ((2 * k + 1 : ℕ) : ℝ)

private noncomputable def closedFormOddTrig (n : ℕ) (α : ℝ) : ℝ :=
  1 / 2 - α / Real.pi - (2 / Real.pi) *
    ∑ k ∈ Finset.Icc 1 n, Real.sin (((2 * k : ℕ) : ℝ) * α) / ((2 * k : ℕ) : ℝ)

private lemma bsplineFourierMean_two_even_arccos (n : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    bsplineFourierMean 2 (2 * n) u = closedFormEvenTrig n (Real.arccos u) := by
  have hsum_c := continuous_sum_finset (Finset.range n)
    (f := fun k α ↦ Real.sin (((2 * k + 1 : ℕ) : ℝ) * α) / ((2 * k + 1 : ℕ) : ℝ))
    fun _ _ ↦ by fun_prop
  have hF_cont : Continuous (closedFormEvenTrig n) :=
    continuous_const.sub (continuous_const.mul hsum_c)
  refine eq_bsplineFourierMean_two_of_integral_nat_sin hF_cont (2 * n) (fun r ↦ ?_) hu
  have hrew : (fun α : ℝ ↦ closedFormEvenTrig n α * ((r : ℝ) * Real.sin ((r : ℝ) * α))) =
      fun α : ℝ ↦ (1 / 2 : ℝ) * ((r : ℝ) * Real.sin ((r : ℝ) * α)) -
        ((2 / Real.pi) * ∑ k ∈ Finset.range n,
          Real.sin (((2 * k + 1 : ℕ) : ℝ) * α) / ((2 * k + 1 : ℕ) : ℝ)) *
          ((r : ℝ) * Real.sin ((r : ℝ) * α)) := funext fun _ ↦ sub_mul _ _ _
  have h2_c : Continuous (fun α : ℝ ↦ ((2 / Real.pi) * ∑ k ∈ Finset.range n,
      Real.sin (((2 * k + 1 : ℕ) : ℝ) * α) / ((2 * k + 1 : ℕ) : ℝ)) *
      ((r : ℝ) * Real.sin ((r : ℝ) * α))) := (continuous_const.mul hsum_c).mul (by fun_prop)
  rw [hrew, intervalIntegral.integral_sub (c_int (by fun_prop) 0 Real.pi) (c_int h2_c 0 Real.pi),
    integral_half_mul_nat_sin,
    integral_sum_sin_div_mul_nat_sin (Finset.range n) (fun k ↦ 2 * k + 1) (fun _ _ ↦ by omega) r,
    show (2 * n + 1) % 2 = 1 by omega]
  rcases Nat.even_or_odd' r with ⟨m, rfl | rfl⟩
  · have h0 : ∑ k ∈ Finset.range n, (if 2 * k + 1 = 2 * m then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
    simp [show (2 * m) % 2 = 0 by omega, h0]
  · have hite : ∑ k ∈ Finset.range n, (if 2 * k + 1 = 2 * m + 1 then (1 : ℝ) else 0) =
        if m < n then 1 else 0 := by
      have hcongr : ∑ k ∈ Finset.range n, (if 2 * k + 1 = 2 * m + 1 then (1 : ℝ) else 0) =
          ∑ k ∈ Finset.range n, (if k = m then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k = m <;> simp [hk]
      rw [hcongr, Finset.sum_ite_eq']; simp [Finset.mem_range]
    rw [show (2 * m + 1) % 2 = 1 by omega, hite]
    by_cases hmn : m < n
    · simp [hmn, show ¬(2 * n + 1 ≤ 2 * m + 1) by omega]
    · simp [hmn, show 2 * n + 1 ≤ 2 * m + 1 by omega]

private lemma bsplineFourierMean_two_odd_arccos (n : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    bsplineFourierMean 2 (2 * n + 1) u = closedFormOddTrig n (Real.arccos u) := by
  have hsum_c := continuous_sum_finset (Finset.Icc 1 n)
    (f := fun k α ↦ Real.sin (((2 * k : ℕ) : ℝ) * α) / ((2 * k : ℕ) : ℝ)) fun _ _ ↦ by fun_prop
  have hF_cont : Continuous (closedFormOddTrig n) :=
    (continuous_const.sub (continuous_id.div_const Real.pi)).sub (continuous_const.mul hsum_c)
  refine eq_bsplineFourierMean_two_of_integral_nat_sin hF_cont (2 * n + 1) (fun r ↦ ?_) hu
  have hrew : (fun α : ℝ ↦ closedFormOddTrig n α * ((r : ℝ) * Real.sin ((r : ℝ) * α))) =
      fun α : ℝ ↦ (1 / 2 - α / Real.pi) * ((r : ℝ) * Real.sin ((r : ℝ) * α)) -
        ((2 / Real.pi) * ∑ k ∈ Finset.Icc 1 n,
          Real.sin (((2 * k : ℕ) : ℝ) * α) / ((2 * k : ℕ) : ℝ)) *
          ((r : ℝ) * Real.sin ((r : ℝ) * α)) := funext fun _ ↦ sub_mul _ _ _
  have h2_c : Continuous (fun α : ℝ ↦ ((2 / Real.pi) * ∑ k ∈ Finset.Icc 1 n,
      Real.sin (((2 * k : ℕ) : ℝ) * α) / ((2 * k : ℕ) : ℝ)) *
      ((r : ℝ) * Real.sin ((r : ℝ) * α))) := (continuous_const.mul hsum_c).mul (by fun_prop)
  rw [hrew, intervalIntegral.integral_sub (c_int (by fun_prop) 0 Real.pi) (c_int h2_c 0 Real.pi),
    integral_linear_mul_nat_sin,
    integral_sum_sin_div_mul_nat_sin (Finset.Icc 1 n) (fun k ↦ 2 * k)
      (fun k hk ↦ by have := (Finset.mem_Icc.mp hk).1; omega) r,
    show (2 * n + 1 + 1) % 2 = 0 by omega, show 2 * n + 1 + 1 = 2 * n + 2 by omega]
  rcases Nat.even_or_odd' r with ⟨m, rfl | rfl⟩
  · have hite : ∑ k ∈ Finset.Icc 1 n, (if 2 * k = 2 * m then (1 : ℝ) else 0) =
        if 1 ≤ m ∧ m ≤ n then 1 else 0 := by
      have hcongr : ∑ k ∈ Finset.Icc 1 n, (if 2 * k = 2 * m then (1 : ℝ) else 0) =
          ∑ k ∈ Finset.Icc 1 n, (if k = m then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k = m <;> simp [hk]
      rw [hcongr, Finset.sum_ite_eq']; simp [Finset.mem_Icc]
    rw [show (2 * m) % 2 = 0 by omega, hite]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · by_cases hmn : m ≤ n
      · simp [show 2 ≤ 2 * m by omega, show 1 ≤ m ∧ m ≤ n from ⟨by omega, hmn⟩,
          show ¬(2 * n + 2 ≤ 2 * m) by omega]
      · simp [show 2 ≤ 2 * m by omega, show ¬(1 ≤ m ∧ m ≤ n) by omega,
          show 2 * n + 2 ≤ 2 * m by omega]
  · have h0 : ∑ k ∈ Finset.Icc 1 n, (if 2 * k = 2 * m + 1 then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
    simp [show (2 * m + 1) % 2 = 1 by omega, h0]

private lemma cos_mem_Ioo_of_mem_Ioo_zero_pi {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) Real.pi) :
    Real.cos α ∈ Set.Ioo (-1 : ℝ) 1 :=
  ⟨by rw [← Real.cos_pi]
      exact Real.strictAntiOn_cos ⟨hα.1.le, hα.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hα.2,
    by rw [← Real.cos_zero]
       exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hα.1.le, hα.2.le⟩ hα.1⟩

/-- Finite trigonometric closed form for the even-indexed two-dimensional B-spline $\ell^1$-Fourier
mean on `(0, π)`:
`m_{2n, 2}(cos α) = 1/2 - (2/π) * ∑_{k=0}^{n-1} sin((2k + 1) α) / (2k + 1)`. -/
theorem bsplineFourierMean_two_even_cos (n : ℕ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) Real.pi) :
    bsplineFourierMean 2 (2 * n) (Real.cos α) = 1 / 2 - (2 / Real.pi) *
      ∑ k ∈ Finset.range n, Real.sin (((2 * k + 1 : ℕ) : ℝ) * α) / ((2 * k + 1 : ℕ) : ℝ) := by
  rw [bsplineFourierMean_two_even_arccos n (cos_mem_Ioo_of_mem_Ioo_zero_pi hα),
    Real.arccos_cos hα.1.le hα.2.le]; rfl

/-- Finite trigonometric closed form for the odd-indexed two-dimensional B-spline $\ell^1$-Fourier
mean on `(0, π)`:
`m_{2n+1, 2}(cos α) = 1/2 - α/π - (2/π) * ∑_{k=1}^n sin(2k α) / (2k)`. -/
theorem bsplineFourierMean_two_odd_cos (n : ℕ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) Real.pi) :
    bsplineFourierMean 2 (2 * n + 1) (Real.cos α) = 1 / 2 - α / Real.pi - (2 / Real.pi) *
      ∑ k ∈ Finset.Icc 1 n, Real.sin (((2 * k : ℕ) : ℝ) * α) / ((2 * k : ℕ) : ℝ) := by
  rw [bsplineFourierMean_two_odd_arccos n (cos_mem_Ioo_of_mem_Ioo_zero_pi hα),
    Real.arccos_cos hα.1.le hα.2.le]; rfl

/-- Explicit piecewise-constant evaluation of `m_{0, 2}(u)`: equals `1 / 2` for `-1 < u < 1` and
`0` for `|u| ≥ 1`. -/
theorem bsplineFourierMean_two_zero (u : ℝ) :
    bsplineFourierMean 2 0 u = if -1 < u ∧ u < 1 then 1 / 2 else 0 := by
  by_cases hu : -1 < u ∧ u < 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h]
    simpa [closedFormEvenTrig] using bsplineFourierMean_two_even_arccos 0 hu
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu]
    exact bsplineFourierMean_eq_zero_of_notMem_Ioo (by omega : 2 ≤ 2) 0 hu

/-- Explicit evaluation of the normalized torus integral of the two-dimensional B-spline
`torusBSpline 2 u`: equals `1 / 2` for `-1 < u < 1` and `0` otherwise. -/
theorem integral_torusBSpline_two (u : ℝ) :
    (∫ θ, torusBSpline 2 u θ ∂torusMeasure 2) = if -1 < u ∧ u < 1 then 1 / 2 else 0 := by
  rw [← bsplineFourierMean_zero_eq_integral, bsplineFourierMean_two_zero]

/-! ### 3. Chebyshev-$U$ orthogonality, recurrence, and infinite series expansions -/

private lemma sqrt_one_sub_sq_mul_chebyshevU {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) (m : ℕ) :
    Real.sqrt (1 - u ^ 2) * (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval u =
      Real.sin (((m + 1 : ℕ) : ℝ) * Real.arccos u) := by
  have h := chebyshevU_cos_mul_sin m (Real.arccos u)
  rwa [Real.cos_arccos hu.1 hu.2, Real.sin_arccos u, mul_comm] at h

/-- Support vanishing for `m_{n, 2}`: `bsplineFourierMean 2 n u = 0` whenever `1 ≤ |u|`. -/
theorem bsplineFourierMean_two_eq_zero_of_abs_ge_one (n : ℕ) {u : ℝ} (hu : 1 ≤ |u|) :
    bsplineFourierMean 2 n u = 0 :=
  bsplineFourierMean_eq_zero_of_notMem_Ioo (by omega : 2 ≤ 2) n fun h ↦ by linarith [abs_lt.mpr h]

/-- Orthonormality of Chebyshev polynomials of the second kind on `[-1, 1]` with weight
`(2 / π) * √(1 - t^2)`: `(2 / π) * ∫_{-1}^1 U_n(t) U_m(t) √(1 - t^2) dt = δ_{n, m}`. -/
theorem integral_chebyshevU_mul_chebyshevU_sqrt (n m : ℕ) :
    (2 / Real.pi) * (∫ t in (-1 : ℝ)..1, (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval t *
      (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval t * Real.sqrt (1 - t ^ 2)) =
      if n = m then 1 else 0 := by
  have hcongr : (∫ t in (-1 : ℝ)..1, (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval t *
      (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval t * Real.sqrt (1 - t ^ 2)) =
      ∫ t in (-1 : ℝ)..1, Real.sqrt (1 - t ^ 2) * (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval t *
        (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval t :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hcongr, PaperLib.Polynomial.Chebyshev.integral_sqrt_one_sub_sq_mul_U_mul_U]
  by_cases hnm : n = m
  · subst hnm; simp only [↓reduceIte]; field_simp [Real.pi_pos.ne']
  · simp [hnm]

/-- Orthonormality of Chebyshev polynomials of the second kind on the open interval `(-1, 1)` with
weight `(2 / π) * √(1 - t^2)`. -/
theorem setIntegral_Ioo_chebyshevU_mul_chebyshevU_sqrt (n m : ℕ) :
    (2 / Real.pi) * (∫ t in Set.Ioo (-1 : ℝ) 1, (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval t *
      (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval t * Real.sqrt (1 - t ^ 2)) =
      if n = m then 1 else 0 := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact integral_chebyshevU_mul_chebyshevU_sqrt n m

/-- Pairing of the Chebyshev-$U$ expansion basis against `hPoly 2 l` on `[-1, 1]`:
`(2 / π) * ∫_{-1}^1 (U_{n+2k}(u) / (n + 2k + 1)) h_{l, 2}(u) √(1 - u^2) du`
equals `δ_{n + 2k, l} - δ_{n + 2k + 2, l}`. -/
theorem integral_chebyshevU_div_mul_hPoly_two_sqrt (n k l : ℕ) :
    (2 / Real.pi) * (∫ u in (-1 : ℝ)..1,
      ((Polynomial.Chebyshev.U ℝ ((n + 2 * k : ℕ) : ℤ)).eval u / ((n + 2 * k + 1 : ℕ) : ℝ)) *
        (hPoly 2 l).eval u * Real.sqrt (1 - u ^ 2)) =
      (if n + 2 * k = l then 1 else 0) - (if n + 2 * k + 2 = l then 1 else 0) := by
  have hden : ((n + 2 * k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let c₂ : ℝ := if 2 ≤ l then ((l - 1 : ℕ) : ℝ) else 0
  have hrew : (fun u : ℝ ↦
      ((Polynomial.Chebyshev.U ℝ ((n + 2 * k : ℕ) : ℤ)).eval u / ((n + 2 * k + 1 : ℕ) : ℝ)) *
        (hPoly 2 l).eval u * Real.sqrt (1 - u ^ 2)) = fun u : ℝ ↦
      (((l : ℝ) + 1) / ((n + 2 * k + 1 : ℕ) : ℝ)) *
        ((Polynomial.Chebyshev.U ℝ ((n + 2 * k : ℕ) : ℤ)).eval u *
          (Polynomial.Chebyshev.U ℝ (l : ℤ)).eval u * Real.sqrt (1 - u ^ 2)) -
      (c₂ / ((n + 2 * k + 1 : ℕ) : ℝ)) *
        ((Polynomial.Chebyshev.U ℝ ((n + 2 * k : ℕ) : ℤ)).eval u *
          (Polynomial.Chebyshev.U ℝ ((l - 2 : ℕ) : ℤ)).eval u * Real.sqrt (1 - u ^ 2)) :=
    funext fun u ↦ by rw [hPoly_two_eq_chebyshevU]; dsimp [c₂]; split_ifs <;> ring
  rw [hrew, intervalIntegral.integral_sub (c_int (by fun_prop) (-1) 1) (c_int (by fun_prop) (-1) 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mul_sub,
    ← mul_assoc, ← mul_assoc,
    mul_comm (2 / Real.pi) (((l : ℝ) + 1) / ((n + 2 * k + 1 : ℕ) : ℝ)),
    mul_comm (2 / Real.pi) (c₂ / ((n + 2 * k + 1 : ℕ) : ℝ)),
    mul_assoc, mul_assoc, integral_chebyshevU_mul_chebyshevU_sqrt,
    integral_chebyshevU_mul_chebyshevU_sqrt]
  congr 1
  · by_cases h1 : n + 2 * k = l
    · subst h1; simp only [↓reduceIte, mul_one]
      rw [show ((n + 2 * k : ℕ) : ℝ) + 1 = ((n + 2 * k + 1 : ℕ) : ℝ) by push_cast; ring,
        div_self hden]
    · simp [h1]
  · by_cases hl2 : 2 ≤ l
    · dsimp only [c₂]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hl2 h]
      by_cases h2 : n + 2 * k = l - 2
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
          ite_eq_left_iff.mpr fun h ↦ absurd (by omega : n + 2 * k + 2 = l) h,
          mul_one, ← show n + 2 * k + 1 = l - 1 by omega, div_self hden]
      · simp [h2, show n + 2 * k + 2 ≠ l by omega]
    · dsimp only [c₂]; simp [hl2, show n + 2 * k + 2 ≠ l by omega]

/-- First-order difference uniqueness for the Chebyshev-$U$ series coefficients of `m_{n, 2}`:
`a_j - a_{j-1} = δ_{j, 0}` for all `j : ℕ` (with `a_{-1} = 0`) holds if and only if `a_j = 1` for
all `j : ℕ`. -/
theorem sub_pred_eq_kronecker_zero_iff (a : ℕ → ℝ) :
    (∀ j : ℕ, a j - (if j = 0 then 0 else a (j - 1)) = if j = 0 then 1 else 0) ↔
      ∀ j : ℕ, a j = 1 := by
  constructor
  · intro h j
    induction j with
    | zero => simpa using h 0
    | succ j ih =>
      have hj := h (j + 1)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, sub_eq_zero] at hj
      exact hj.trans ih
  · intro h j; rcases j with _ | j <;> simp [h]

/-- Pointwise-convergent Fourier sine series expansion of `m_{n, 2}(cos α)` on `(0, π)`:
`(2 / π) * ∑_{k=0}^{K-1} sin((n + 2k + 1) α) / (n + 2k + 1) → m_{n, 2}(cos α)` as `K → ∞`. -/
theorem tendsto_bsplineFourierMean_two_cos (n : ℕ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) Real.pi) :
    Filter.Tendsto (fun K : ℕ ↦ (2 / Real.pi) * ∑ k ∈ Finset.range K,
      Real.sin (((n + 2 * k + 1 : ℕ) : ℝ) * α) / ((n + 2 * k + 1 : ℕ) : ℝ))
      Filter.atTop (𝓝 (bsplineFourierMean 2 n (Real.cos α))) := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [bsplineFourierMean_two_even_cos m hα]
    let f : ℕ → ℝ := fun j ↦ Real.sin (((2 * j + 1 : ℕ) : ℝ) * α) / ((2 * j + 1 : ℕ) : ℝ)
    have hmul := (((tendsto_sum_sin_odd_div hα).comp (tendsto_add_atTop_nat m)).sub_const
      (∑ j ∈ Finset.range m, f j)).const_mul (2 / Real.pi)
    rw [show (2 / Real.pi) * (Real.pi / 4 - ∑ j ∈ Finset.range m, f j) =
        1 / 2 - (2 / Real.pi) * ∑ j ∈ Finset.range m, f j by field_simp [hpi]; ring] at hmul
    refine hmul.congr fun K ↦ ?_
    dsimp only [Function.comp_def, f]; congr 1
    rw [Nat.add_comm K m, Finset.sum_range_add, add_sub_cancel_left]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [show 2 * (m + k) + 1 = 2 * m + 2 * k + 1 by omega]
  · rw [bsplineFourierMean_two_odd_cos m hα]
    let f : ℕ → ℝ := fun j ↦ Real.sin (((2 * j : ℕ) : ℝ) * α) / ((2 * j : ℕ) : ℝ)
    have hmul := (((tendsto_sum_sin_even_div hα).comp (tendsto_add_atTop_nat m)).sub_const
      (∑ j ∈ Finset.Icc 1 m, f j)).const_mul (2 / Real.pi)
    rw [show (2 / Real.pi) * ((Real.pi / 4 - α / 2) - ∑ j ∈ Finset.Icc 1 m, f j) =
        1 / 2 - α / Real.pi - (2 / Real.pi) * ∑ j ∈ Finset.Icc 1 m, f j by
        field_simp [hpi]; ring] at hmul
    refine hmul.congr fun K ↦ ?_
    dsimp only [Function.comp_def, f]; congr 1
    have hsplit : ∑ j ∈ Finset.Icc 1 (m + K), f j - ∑ j ∈ Finset.Icc 1 m, f j =
        ∑ k ∈ Finset.range K, f (m + k + 1) := by
      rw [sum_Icc_one_eq_sum_range, sum_Icc_one_eq_sum_range, Finset.sum_range_add,
        add_sub_cancel_left]
    rw [Nat.add_comm K m]
    exact hsplit.trans (Finset.sum_congr rfl fun k _ ↦ by
      dsimp only [f]; rw [show 2 * (m + k + 1) = 2 * m + 1 + 2 * k + 1 by omega])

/-- Pointwise-convergent Chebyshev-$U$ orthogonal series expansion of `m_{n, 2}(u)` on `(-1, 1)`:
`(2 / π) √(1 - u^2) * ∑_{k=0}^{K-1} U_{n + 2k}(u) / (n + 2k + 1) → m_{n, 2}(u)` as `K → ∞`. -/
theorem tendsto_bsplineFourierMean_two_chebyshevU (n : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    Filter.Tendsto (fun K : ℕ ↦ (2 / Real.pi) * Real.sqrt (1 - u ^ 2) * ∑ k ∈ Finset.range K,
      (Polynomial.Chebyshev.U ℝ ((n + 2 * k : ℕ) : ℤ)).eval u / ((n + 2 * k + 1 : ℕ) : ℝ))
      Filter.atTop (𝓝 (bsplineFourierMean 2 n u)) := by
  have ht := tendsto_bsplineFourierMean_two_cos n
    (α := Real.arccos u) ⟨Real.arccos_pos.mpr hu.2, Real.arccos_lt_pi.mpr hu.1⟩
  rw [Real.cos_arccos hu.1.le hu.2.le] at ht
  refine ht.congr fun K ↦ ?_
  rw [mul_assoc]
  refine congrArg ((2 / Real.pi) * ·) ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [← mul_div_assoc, sqrt_one_sub_sq_mul_chebyshevU ⟨hu.1.le, hu.2.le⟩ (n + 2 * k)]

/-- Pointwise-convergent weighted Chebyshev-$U$ series expansion of `m_{n, 2}(u)` on the full
closed interval `[-1, 1]`. -/
theorem tendsto_bsplineFourierMean_two_chebyshevU_Icc (n : ℕ) {u : ℝ}
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    Filter.Tendsto (fun K : ℕ ↦ (2 / Real.pi) * Real.sqrt (1 - u ^ 2) * ∑ k ∈ Finset.range K,
      (Polynomial.Chebyshev.U ℝ ((n + 2 * k : ℕ) : ℤ)).eval u / ((n + 2 * k + 1 : ℕ) : ℝ))
      Filter.atTop (𝓝 (bsplineFourierMean 2 n u)) := by
  by_cases h_ioo : u ∈ Set.Ioo (-1 : ℝ) 1
  · exact tendsto_bsplineFourierMean_two_chebyshevU n h_ioo
  · rw [bsplineFourierMean_eq_zero_of_notMem_Ioo (by omega : 2 ≤ 2) n h_ioo]
    have hsq : 1 - u ^ 2 = 0 := by
      rcases eq_or_lt_of_le hu.1 with rfl | h1
      · norm_num
      · rcases eq_or_lt_of_le hu.2 with rfl | h2
        · norm_num
        · exact absurd ⟨h1, h2⟩ h_ioo
    simp [hsq]

/-! ### 4. Two-step difference identities in dimension $d = 2$ -/

/-- Trigonometric two-step difference identity for `m_{n, 2}` on `(0, π)`:
`m_{n, 2}(cos α) - m_{n + 2, 2}(cos α) = (2 / π) * (sin((n + 1) α) / (n + 1))`. -/
theorem bsplineFourierMean_two_sub_add_two_cos (n : ℕ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) Real.pi) :
    bsplineFourierMean 2 n (Real.cos α) - bsplineFourierMean 2 (n + 2) (Real.cos α) =
      (2 / Real.pi) * (Real.sin (((n + 1 : ℕ) : ℝ) * α) / ((n + 1 : ℕ) : ℝ)) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [show 2 * m + 2 = 2 * (m + 1) by omega, bsplineFourierMean_two_even_cos m hα,
      bsplineFourierMean_two_even_cos (m + 1) hα, Finset.sum_range_succ]; ring
  · rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega, bsplineFourierMean_two_odd_cos m hα,
      bsplineFourierMean_two_odd_cos (m + 1) hα,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1),
      show 2 * m + 1 + 1 = 2 * (m + 1) by omega]; ring

/-- Chebyshev-$U$ two-step difference identity for `m_{n, 2}` across `[-1, 1]`:
`m_{n, 2}(u) - m_{n + 2, 2}(u) = (2 / π) √(1 - u^2) * (U_n(u) / U_n(1))`. -/
theorem bsplineFourierMean_two_sub_add_two (n : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    bsplineFourierMean 2 n u - bsplineFourierMean 2 (n + 2) u =
      (2 / Real.pi) * Real.sqrt (1 - u ^ 2) *
        ((Polynomial.Chebyshev.U ℝ (n : ℤ)).eval u /
          (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval 1) := by
  by_cases h_ioo : u ∈ Set.Ioo (-1 : ℝ) 1
  · have hdiff := bsplineFourierMean_two_sub_add_two_cos n
      (α := Real.arccos u) ⟨Real.arccos_pos.mpr h_ioo.2, Real.arccos_lt_pi.mpr h_ioo.1⟩
    rw [Real.cos_arccos hu.1 hu.2] at hdiff
    rw [hdiff, Polynomial.Chebyshev.U_eval_one,
      show ((n : ℤ) : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, mul_assoc]
    congr 1; rw [← mul_div_assoc, sqrt_one_sub_sq_mul_chebyshevU hu n]
  · rw [bsplineFourierMean_eq_zero_of_notMem_Ioo (by omega : 2 ≤ 2) n h_ioo,
      bsplineFourierMean_eq_zero_of_notMem_Ioo (by omega : 2 ≤ 2) (n + 2) h_ioo]
    have hsq : 1 - u ^ 2 = 0 := by
      rcases eq_or_lt_of_le hu.1 with rfl | h1
      · norm_num
      · rcases eq_or_lt_of_le hu.2 with rfl | h2
        · norm_num
        · exact absurd ⟨h1, h2⟩ h_ioo
    simp [hsq]

end Papers.arxiv_2208_02167
