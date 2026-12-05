module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Fanaskov, Ivan Oseledets,
   "Spectral Neural Operators", arXiv:2205.10573 (v1), https://arxiv.org/abs/2205.10573.
   Dedicated to the public domain (2022) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10573.ReluChebyshevSeries

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Exact ReLU Aliasing Theorem and Refined-Grid Asymptotics

Main spectral aliasing theorem and refined-grid extension
(`E_a(f, σ, k)`) from Section 3.1 and Appendix A of
Vladimir Fanaskov and Ivan Oseledets, *Spectral Neural Operators* (`arXiv:2205.10573v1`):

1. **Geometric half-energy & Parseval tail sum**: `integral_relu_cos_pi_mul_sq`,
   `integral_relu_cos_pi_mul_sq_eq_half`, `integral_relu_eval_T_sq_measureT`, and
   `tsum_reluChebyshevCoeff_sq_from_two` (`∑_{i=2}^∞ p_i^2 = (π^2 - 8) / (4 π^2)`).
2. **Main ReLU aliasing theorem**: `fourierAliasingError_cos_relu`,
   `chebyshevAliasingError_T_relu`, `aliasing_and_relu`
   (`E_a(cos(π N x), ReLU) = E_a(T_N(x), ReLU) = (1 / π) √(π^2 / 2 - 4)` for all `N > 0`),
   numerical enclosure `relu_aliasing_constant_bounds` (`0.30 < (1 / π) √(π^2 / 2 - 4) < 0.31`),
   and `N = 0` sharpness (`fourierAliasingError_cos_relu_zero`,
   `chebyshevAliasingError_T_relu_zero`).
3. **Refined-grid aliasing `E_a(f, ReLU, k)`**: `fourierAliasingErrorRefined_cos_relu`,
   `chebyshevAliasingErrorRefined_T_relu`, `antitoneOn_fourierAliasingErrorRefined_cos_relu`,
   `antitoneOn_chebyshevAliasingErrorRefined_T_relu`,
   `tendsto_fourierAliasingErrorRefined_cos_relu`, and
   `tendsto_chebyshevAliasingErrorRefined_T_relu`.

## Main declarations

* `Papers.arxiv_2205_10573.integral_relu_cos_pi_mul_sq`,
  `Papers.arxiv_2205_10573.integral_relu_cos_pi_mul_sq_eq_half`,
  `Papers.arxiv_2205_10573.integral_relu_eval_T_sq_measureT`,
  `Papers.arxiv_2205_10573.tsum_reluChebyshevCoeff_sq_from_two`.
* `Papers.arxiv_2205_10573.fourierAliasingErrorRefined_cos_relu`,
  `Papers.arxiv_2205_10573.chebyshevAliasingErrorRefined_T_relu`,
  `Papers.arxiv_2205_10573.fourierAliasingError_cos_relu_eq_coeff_ratio`,
  `Papers.arxiv_2205_10573.chebyshevAliasingError_T_relu_eq_coeff_ratio`.
* `Papers.arxiv_2205_10573.fourierAliasingError_cos_relu`,
  `Papers.arxiv_2205_10573.chebyshevAliasingError_T_relu`,
  `Papers.arxiv_2205_10573.aliasing_and_relu`,
  `Papers.arxiv_2205_10573.relu_aliasing_constant_bounds`,
  `Papers.arxiv_2205_10573.fourierAliasingError_cos_relu_zero`,
  `Papers.arxiv_2205_10573.chebyshevAliasingError_T_relu_zero`.
* `Papers.arxiv_2205_10573.fourierAliasingErrorRefined_cos_relu_one`,
  `Papers.arxiv_2205_10573.chebyshevAliasingErrorRefined_T_relu_one`,
  `Papers.arxiv_2205_10573.antitoneOn_fourierAliasingErrorRefined_cos_relu`,
  `Papers.arxiv_2205_10573.antitoneOn_chebyshevAliasingErrorRefined_T_relu`,
  `Papers.arxiv_2205_10573.tendsto_fourierAliasingErrorRefined_cos_relu`,
  `Papers.arxiv_2205_10573.tendsto_chebyshevAliasingErrorRefined_T_relu`.

## Source correspondence

In `main.tex` (`arXiv:2205.10573v1`):
* Section 3.1, `\label{theorem:aliasing_and_relu}` (Eq. (2), lines 158–164):
  `fourierAliasingError_cos_relu`, `chebyshevAliasingError_T_relu`, `aliasing_and_relu`,
  `relu_aliasing_constant_bounds`, `fourierAliasingError_cos_relu_zero`,
  `chebyshevAliasingError_T_relu_zero`.
* Appendix A, `\label{aliasing_error_p}` and Eq. (17)
  (lines 413–422): `fourierAliasingError_cos_relu_eq_coeff_ratio`,
  `chebyshevAliasingError_T_relu_eq_coeff_ratio`, `integral_relu_cos_pi_mul_sq`,
  `tsum_reluChebyshevCoeff_sq_from_two`.
* Appendix A, Eq. (18) (lines 424–428): `fourierAliasingErrorRefined_cos_relu`,
  `chebyshevAliasingErrorRefined_T_relu`, `antitoneOn_fourierAliasingErrorRefined_cos_relu`,
  `antitoneOn_chebyshevAliasingErrorRefined_T_relu`,
  `tendsto_fourierAliasingErrorRefined_cos_relu`,
  `tendsto_chebyshevAliasingErrorRefined_T_relu`.

## Formalization Notes

None. Note that `0 < N` is a standard standing hypothesis for a nontrivial frequency band `N` in
`\label{theorem:aliasing_and_relu}`: at `N = 0` both `cos(π · 0 · x) = 1` and `T_0(x) = 1` are
constant, `relu(1) = 1` has zero energy above mode `0`, and both relative aliasing errors vanish
(`fourierAliasingError_cos_relu_zero`, `chebyshevAliasingError_T_relu_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2205_10573

open NeuralNetwork MeasureTheory Set Complex intervalIntegral Polynomial.Chebyshev
open scoped Real Topology

/-! ### 1. Geometric Half-Energy Identity & Parseval Tail Sum -/

section HalfEnergyAndParseval

private lemma relu_sq_add_relu_neg_sq (y : ℝ) : relu y ^ 2 + relu (-y) ^ 2 = y ^ 2 := by
  rcases le_total 0 y with hy | hy
  · rw [relu_eq_self_of_nonneg hy, relu_eq_zero_of_nonpos (neg_nonpos.mpr hy)]; ring
  · rw [relu_eq_zero_of_nonpos hy, relu_eq_self_of_nonneg (neg_nonneg.mpr hy)]; ring

/-- **Geometric half-energy identity on `[-1, 1]`.** For every `N > 0`,
`∫_{-1}^1 relu(cos(π N x))^2 dx = (1 / 2) ∫_{-1}^1 cos(π N x)^2 dx`. -/
theorem integral_relu_cos_pi_mul_sq {N : ℕ} (hN : 0 < N) :
    ∫ x in (-1 : ℝ)..1, (relu (Real.cos (Real.pi * (N : ℝ) * x))) ^ 2 =
      (1 / 2) * ∫ x in (-1 : ℝ)..1, (Real.cos (Real.pi * (N : ℝ) * x)) ^ 2 := by
  let F : ℝ → ℝ := fun x ↦ (relu (Real.cos (Real.pi * (N : ℝ) * x))) ^ 2
  have hF_cont : Continuous F :=
    Continuous.pow (continuous_relu.comp (Real.continuous_cos.comp (by fun_prop))) 2
  have hFs_cont : Continuous (fun x : ℝ ↦ F (x + 1 / (N : ℝ))) :=
    Continuous.pow (continuous_relu.comp (Real.continuous_cos.comp (by fun_prop))) 2
  have hper : Function.Periodic F 2 := fun x ↦ by
    simp only [F, show Real.pi * (N : ℝ) * (x + 2) =
      Real.pi * (N : ℝ) * x + (N : ℝ) * (2 * Real.pi) by ring, Real.cos_add_nat_mul_two_pi]
  have hshift : ∫ x in (-1 : ℝ)..1, F (x + 1 / (N : ℝ)) = ∫ x in (-1 : ℝ)..1, F x := by
    rw [intervalIntegral.integral_comp_add_right (a := (-1 : ℝ)) (b := 1) F (1 / (N : ℝ))]
    have hper_eq := hper.intervalIntegral_add_eq (-1 + 1 / (N : ℝ)) (-1)
    rwa [show -1 + 1 / (N : ℝ) + 2 = 1 + 1 / (N : ℝ) by ring,
      show (-1 : ℝ) + 2 = 1 by ring] at hper_eq
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hint_add := intervalIntegral.integral_add
    (hF_cont.intervalIntegrable (μ := volume) (-1) 1)
    (hFs_cont.intervalIntegrable (μ := volume) (-1) 1)
  simp_rw [show ∀ x : ℝ, F x + F (x + 1 / (N : ℝ)) = (Real.cos (Real.pi * (N : ℝ) * x)) ^ 2 from
    fun x ↦ by simp only [F, show Real.pi * (N : ℝ) * (x + 1 / (N : ℝ)) =
      Real.pi * (N : ℝ) * x + Real.pi by field_simp [hN_ne],
      Real.cos_add_pi, relu_sq_add_relu_neg_sq]] at hint_add
  rw [hshift] at hint_add; linarith

/-- For every `N > 0`, `∫_{-1}^1 relu(cos(π N x))^2 dx = 1 / 2`. -/
theorem integral_relu_cos_pi_mul_sq_eq_half {N : ℕ} (hN : 0 < N) :
    ∫ x in (-1 : ℝ)..1, (relu (Real.cos (Real.pi * (N : ℝ) * x))) ^ 2 = 1 / 2 := by
  rw [integral_relu_cos_pi_mul_sq hN]
  have hcos_cont : Continuous (fun x : ℝ ↦ Real.cos (Real.pi * ((2 * N : ℕ) : ℝ) * x)) :=
    Real.continuous_cos.comp (by fun_prop)
  simp_rw [show ∀ x : ℝ, (Real.cos (Real.pi * (N : ℝ) * x)) ^ 2 =
      (1 + Real.cos (Real.pi * ((2 * N : ℕ) : ℝ) * x)) / 2 from fun x ↦ by
    rw [show Real.pi * ((2 * N : ℕ) : ℝ) * x = 2 * (Real.pi * (N : ℝ) * x) by push_cast; ring,
      Real.cos_two_mul]; ring]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    ((continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)).intervalIntegrable (-1) 1)
    (hcos_cont.intervalIntegrable (-1) 1)]
  have hc_ne : Real.pi * ((2 * N : ℕ) : ℝ) ≠ 0 := by positivity
  have hderiv : ∀ x ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * ((2 * N : ℕ) : ℝ) * t) /
        (Real.pi * ((2 * N : ℕ) : ℝ))) (Real.cos (Real.pi * ((2 * N : ℕ) : ℝ) * x)) x :=
    fun x _ ↦ ((((hasDerivAt_id x).const_mul (Real.pi * ((2 * N : ℕ) : ℝ))).sin).div_const
      (Real.pi * ((2 * N : ℕ) : ℝ))).congr_deriv (by dsimp only [id]; field_simp [hc_ne])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcos_cont.intervalIntegrable (-1) 1),
    show Real.pi * ((2 * N : ℕ) : ℝ) * 1 = ((2 * N : ℕ) : ℝ) * Real.pi by ring,
    show Real.pi * ((2 * N : ℕ) : ℝ) * (-1) = -(((2 * N : ℕ) : ℝ) * Real.pi) by ring,
    Real.sin_neg, Real.sin_nat_mul_pi, neg_zero, zero_div, sub_self,
    intervalIntegral.integral_const, smul_eq_mul]
  norm_num

/-- For every `N > 0`, `∫ relu(T_N(x))^2 d\mu_T(x) = π / 4`. -/
theorem integral_relu_eval_T_sq_measureT {N : ℕ} (hN : 0 < N) :
    ∫ x, (relu ((T ℝ N).eval x)) ^ 2 ∂measureT = Real.pi / 4 := by
  rw [integral_measureT_eq_integral_cos,
    intervalIntegral.integral_congr fun θ _ ↦ by rw [T_real_cos, Int.cast_natCast]]
  have hscale := intervalIntegral.integral_comp_mul_left
    (fun θ : ℝ ↦ (relu (Real.cos ((N : ℝ) * θ))) ^ 2) Real.pi_ne_zero (a := 0) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul] at hscale
  have hrew : ∫ x in (0 : ℝ)..1, (relu (Real.cos ((N : ℝ) * (Real.pi * x)))) ^ 2 =
      ∫ x in (0 : ℝ)..1, (relu (Real.cos (Real.pi * (N : ℝ) * x))) ^ 2 :=
    intervalIntegral.integral_congr fun x _ ↦ by congr 2; congr 1; ring
  rw [hrew] at hscale
  have hfull := integral_relu_cos_pi_mul_sq_eq_half hN
  rw [even_intervalIntegral_neg_one_one
    (F := fun x ↦ (relu (Real.cos (Real.pi * (N : ℝ) * x))) ^ 2)
    (Continuous.pow (continuous_relu.comp (Real.continuous_cos.comp (by fun_prop))) 2)
    (fun x ↦ by simp [mul_neg, Real.cos_neg]), smul_eq_mul] at hfull
  have h01 : ∫ x in (0 : ℝ)..1, (relu (Real.cos (Real.pi * (N : ℝ) * x))) ^ 2 = 1 / 4 := by
    linarith
  rw [h01] at hscale
  field_simp [Real.pi_ne_zero] at hscale
  linarith

private lemma sum_range_mul_of_not_dvd {N : ℕ} (hN : 0 < N) (k : ℕ) (ψ : ℕ → ℝ)
    (hψ : ∀ m : ℕ, ¬(N ∣ m) → ψ m = 0) :
    (∑ m ∈ Finset.range (k * N + 1), ψ m) = ∑ j ∈ Finset.range (k + 1), ψ (j * N) := by
  let S : Finset ℕ := (Finset.range (k + 1)).image (fun j : ℕ ↦ j * N)
  have hsub : S ⊆ Finset.range (k * N + 1) := fun m hm ↦ by
    simp only [S, Finset.mem_image, Finset.mem_range] at hm ⊢
    rcases hm with ⟨j, hj, rfl⟩
    have := Nat.mul_le_mul_right N (by omega : j ≤ k); omega
  have hrest : ∀ m ∈ Finset.range (k * N + 1), m ∉ S → ψ m = 0 := fun m hm hnot ↦
    hψ m fun ⟨q, hq⟩ ↦ hnot <| by
      subst hq; simp only [Finset.mem_range] at hm
      have : q ≤ k := Nat.le_of_mul_le_mul_right (by linarith : q * N ≤ k * N) hN
      exact Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr (by omega), mul_comm q N⟩
  rw [← Finset.sum_subset hsub hrest,
    Finset.sum_image fun a _ b _ h ↦ Nat.eq_of_mul_eq_mul_right hN h]

private lemma sum_Icc_neg_even (φ : ℤ → ℝ) (hφ : ∀ m : ℤ, φ (-m) = φ m) :
    ∀ M : ℕ, (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), φ m) =
      φ 0 + 2 * ∑ n ∈ Finset.range M, φ ((n + 1 : ℕ) : ℤ)
  | 0 => by simp
  | M + 1 => by
    have hsplit : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
        insert ((M + 1 : ℕ) : ℤ) (insert (-((M + 1 : ℕ) : ℤ)) (Finset.Icc (-(M : ℤ)) (M : ℤ))) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      sum_Icc_neg_even φ hφ M, Finset.sum_range_succ, hφ]
    ring

private lemma sum_fourier_relu_cos_modes {N k : ℕ} (hN : 0 < N) :
    (∑ m ∈ Finset.Icc (-((k * N : ℕ) : ℤ)) (k * N : ℕ),
        2 * ‖realFourierModeCoeff (fun x ↦ relu (Real.cos (Real.pi * (N : ℝ) * x))) m‖ ^ 2) =
      2 * reluChebyshevCoeff 0 ^ 2 +
        ∑ j ∈ Finset.range k, reluChebyshevCoeff (j + 1) ^ 2 := by
  let φ : ℤ → ℝ := fun m ↦
    2 * ‖realFourierModeCoeff (fun x ↦ relu (Real.cos (Real.pi * (N : ℝ) * x))) m‖ ^ 2
  change ∑ m ∈ Finset.Icc (-((k * N : ℕ) : ℤ)) (k * N : ℕ), φ m = _
  rw [sum_Icc_neg_even φ
    (fun m ↦ by simp only [φ, realFourierModeCoeff_relu_comp_cos hN, Int.natAbs_neg, neg_eq_zero])
    (k * N)]
  let ψ : ℕ → ℝ := fun m ↦ if m = 0 then 0 else 2 * φ (m : ℤ)
  rw [show φ 0 = 2 * reluChebyshevCoeff 0 ^ 2 by
      simp [φ, realFourierModeCoeff_relu_comp_cos hN, Complex.norm_real, Real.norm_eq_abs],
    show 2 * (∑ n ∈ Finset.range (k * N), φ ((n + 1 : ℕ) : ℤ)) =
      ∑ m ∈ Finset.range (k * N + 1), ψ m by rw [Finset.sum_range_succ', Finset.mul_sum]; simp [ψ],
    sum_range_mul_of_not_dvd hN k ψ (fun m hm ↦ by
      by_cases hm0 : m = 0 <;> simp [ψ, hm0, φ, realFourierModeCoeff_relu_comp_cos hN, hm]),
    Finset.sum_range_succ']
  simp only [ψ, zero_mul, ↓reduceIte, add_zero]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hjN_ne : (j + 1) * N ≠ 0 := (Nat.mul_pos (Nat.succ_pos j) hN).ne'
  simp only [hjN_ne, ↓reduceIte, φ, realFourierModeCoeff_relu_comp_cos hN, Int.natAbs_natCast,
    dvd_mul_left N (j + 1), Int.natCast_eq_zero, Nat.mul_div_cancel (j + 1) hN, Complex.norm_real,
    Real.norm_eq_abs, abs_div, Nat.abs_ofNat, div_pow, sq_abs]; ring

private lemma sum_chebyshev_relu_T_modes {N k : ℕ} (hN : 0 < N) :
    (∑ m ∈ Finset.range (k * N + 1),
        chebyshevModeCoeff (fun x ↦ relu ((T ℝ N).eval x)) m ^ 2 *
          (if m = 0 then Real.pi else Real.pi / 2)) =
      (Real.pi / 2) * (2 * reluChebyshevCoeff 0 ^ 2 +
        ∑ j ∈ Finset.range k, reluChebyshevCoeff (j + 1) ^ 2) := by
  rw [sum_range_mul_of_not_dvd hN k _ (fun m hm ↦ by
    simp [chebyshevModeCoeff_relu_comp_eval_T hN, hm]), Finset.sum_range_succ']
  have h0 : chebyshevModeCoeff (fun x ↦ relu ((T ℝ N).eval x)) (0 * N) ^ 2 *
      (if 0 * N = 0 then Real.pi else Real.pi / 2) =
      (Real.pi / 2) * (2 * reluChebyshevCoeff 0 ^ 2) := by
    simp only [zero_mul, chebyshevModeCoeff_relu_comp_eval_T hN, dvd_zero, ↓reduceIte,
      Nat.zero_div]; ring
  have hsucc : ∀ j : ℕ, chebyshevModeCoeff (fun x ↦ relu ((T ℝ N).eval x)) ((j + 1) * N) ^ 2 *
      (if (j + 1) * N = 0 then Real.pi else Real.pi / 2) =
      (Real.pi / 2) * reluChebyshevCoeff (j + 1) ^ 2 := fun j ↦ by
    have hpos : (j + 1) * N ≠ 0 := (Nat.mul_pos (Nat.succ_pos j) hN).ne'
    simp only [chebyshevModeCoeff_relu_comp_eval_T hN, dvd_mul_left N (j + 1), hpos, ↓reduceIte,
      Nat.mul_div_cancel (j + 1) hN]; ring
  simp_rw [h0, hsucc, ← Finset.mul_sum]; ring

/-- **Exact Parseval sum of squared Chebyshev coefficients of `relu` from `i = 2`.**
`∑_{i=2}^∞ p_i^2 = (π^2 - 8) / (4 π^2)`. -/
theorem tsum_reluChebyshevCoeff_sq_from_two :
    (∑' i : ℕ, reluChebyshevCoeff (i + 2) ^ 2) = (Real.pi ^ 2 - 8) / (4 * Real.pi ^ 2) := by
  have hcheb_parseval := hasSum_chebyshevModeCoeff_sq_mul_weight
    (g := relu) continuous_relu.continuousOn
  simp_rw [chebyshevModeCoeff_relu] at hcheb_parseval
  have hT1 := integral_relu_eval_T_sq_measureT one_pos
  simp only [Nat.cast_one, T_one, Polynomial.eval_X] at hT1
  rw [hT1] at hcheb_parseval
  have hsplit := Summable.sum_add_tsum_nat_add 2 hcheb_parseval.summable
  rw [hcheb_parseval.tsum_eq, Finset.sum_range_succ, Finset.sum_range_one] at hsplit
  simp only [↓reduceIte, Nat.one_ne_zero, reluChebyshevCoeff_zero, reluChebyshevCoeff_one,
    Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false] at hsplit
  rw [show (∑' i : ℕ, reluChebyshevCoeff (i + 2) ^ 2 * (Real.pi / 2)) =
    (Real.pi / 2) * ∑' i : ℕ, reluChebyshevCoeff (i + 2) ^ 2 by
      simp_rw [mul_comm _ (Real.pi / 2)]; exact tsum_mul_left] at hsplit
  field_simp [Real.pi_ne_zero] at hsplit ⊢
  linarith

private lemma relu_tail_sq_from_succ {k : ℕ} (hk : 1 ≤ k) :
    (1 / 2 : ℝ) - (2 * reluChebyshevCoeff 0 ^ 2 +
        ∑ j ∈ Finset.range k, reluChebyshevCoeff (j + 1) ^ 2) =
      ∑' i : ℕ, reluChebyshevCoeff (i + (k + 1)) ^ 2 := by
  rw [(Nat.sub_add_cancel hk).symm, Finset.sum_range_succ']
  have hsplit := Summable.sum_add_tsum_nat_add (k - 1)
    ((summable_nat_add_iff 2).mpr summable_reluChebyshevCoeff_sq)
  rw [tsum_reluChebyshevCoeff_sq_from_two] at hsplit
  have hsum_eq : (∑ i ∈ Finset.range (k - 1), reluChebyshevCoeff (i + 2) ^ 2) =
      ∑ x ∈ Finset.range (k - 1), reluChebyshevCoeff (x + 1 + 1) ^ 2 := rfl
  have htail_eq : (∑' i : ℕ, reluChebyshevCoeff (i + (k - 1) + 2) ^ 2) =
      ∑' i : ℕ, reluChebyshevCoeff (i + (k - 1 + 1 + 1)) ^ 2 :=
    tsum_congr fun i ↦ by rw [Nat.add_assoc i (k - 1) 2]
  rw [hsum_eq, htail_eq] at hsplit
  have hbase : (1 / 2 : ℝ) - (2 * reluChebyshevCoeff 0 ^ 2 + reluChebyshevCoeff 1 ^ 2) =
      (Real.pi ^ 2 - 8) / (4 * Real.pi ^ 2) := by
    rw [reluChebyshevCoeff_zero, reluChebyshevCoeff_one]; field_simp [Real.pi_ne_zero]; ring
  linarith

end HalfEnergyAndParseval

/-! ### 2. Main Aliasing Theorem, Numerical Enclosure, `N = 0` Sharpness & Refined Grid -/

section MainTheorems

/-- **Refined-grid Fourier aliasing error for `cos(π N x)` and `relu` (`k ≥ 1`).** -/
theorem fourierAliasingErrorRefined_cos_relu {N k : ℕ} (hN : 0 < N) (hk : 1 ≤ k) :
    fourierAliasingErrorRefined N k (fun x ↦ Real.cos (Real.pi * (N : ℝ) * x)) relu =
      Real.sqrt (2 * ∑' i : ℕ, reluChebyshevCoeff (i + (k + 1)) ^ 2) := by
  have hcont : ContinuousOn (relu ∘ fun x : ℝ ↦ Real.cos (Real.pi * (N : ℝ) * x))
      (Icc (-1 : ℝ) 1) :=
    (continuous_relu.comp (Real.continuous_cos.comp (by fun_prop))).continuousOn
  rw [fourierAliasingErrorRefined_def, fourierAliasingError_def,
    tsum_fourierAliasing_tail_eq_sub hcont (k * N)]
  change Real.sqrt
      ((∫ x in (-1 : ℝ)..1, (relu (Real.cos (Real.pi * (N : ℝ) * x))) ^ 2) -
        ∑ m ∈ Finset.Icc (-((k * N : ℕ) : ℤ)) (k * N : ℕ),
          2 * ‖realFourierModeCoeff (fun x ↦ relu (Real.cos (Real.pi * (N : ℝ) * x))) m‖ ^ 2) /
      Real.sqrt (∫ x in (-1 : ℝ)..1, (relu (Real.cos (Real.pi * (N : ℝ) * x))) ^ 2) = _
  rw [integral_relu_cos_pi_mul_sq_eq_half hN, sum_fourier_relu_cos_modes hN,
    relu_tail_sq_from_succ hk, ← Real.sqrt_div (tsum_nonneg fun _ ↦ sq_nonneg _)]
  congr 1; ring

/-- **Refined-grid Chebyshev aliasing error for `T_N(x)` and `relu` (`k ≥ 1`).** -/
theorem chebyshevAliasingErrorRefined_T_relu {N k : ℕ} (hN : 0 < N) (hk : 1 ≤ k) :
    chebyshevAliasingErrorRefined N k (fun x ↦ (T ℝ N).eval x) relu =
      Real.sqrt (2 * ∑' i : ℕ, reluChebyshevCoeff (i + (k + 1)) ^ 2) := by
  rw [chebyshevAliasingErrorRefined_def, chebyshevAliasingError_def,
    tsum_chebyshevAliasing_tail_eq_sub
      ((continuous_relu.comp (T ℝ N).continuous).continuousOn) (k * N)]
  change Real.sqrt
      ((∫ x, (relu ((T ℝ N).eval x)) ^ 2 ∂measureT) -
        ∑ m ∈ Finset.range (k * N + 1),
          chebyshevModeCoeff (fun x ↦ relu ((T ℝ N).eval x)) m ^ 2 *
            (if m = 0 then Real.pi else Real.pi / 2)) /
      Real.sqrt (∫ x, (relu ((T ℝ N).eval x)) ^ 2 ∂measureT) = _
  rw [integral_relu_eval_T_sq_measureT hN, sum_chebyshev_relu_T_modes hN]
  have htail : (Real.pi / 4 : ℝ) - (Real.pi / 2) * (2 * reluChebyshevCoeff 0 ^ 2 +
      ∑ j ∈ Finset.range k, reluChebyshevCoeff (j + 1) ^ 2) =
      (Real.pi / 2) * ∑' i : ℕ, reluChebyshevCoeff (i + (k + 1)) ^ 2 := by
    linear_combination (Real.pi / 2) * relu_tail_sq_from_succ hk
  rw [htail, ← Real.sqrt_div (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ sq_nonneg _))]
  congr 1; field_simp [Real.pi_ne_zero]; ring

/-- Representation of the Fourier aliasing error of `cos(π N x)` under `relu` as the square-root
coefficient energy ratio `√((∑_{i=2}^∞ p_i^2) / (2 p_0^2 + p_1^2 + ∑_{i=2}^∞ p_i^2))`. -/
theorem fourierAliasingError_cos_relu_eq_coeff_ratio {N : ℕ} (hN : 0 < N) :
    fourierAliasingError N (fun x ↦ Real.cos (Real.pi * (N : ℝ) * x)) relu =
      Real.sqrt ((∑' i : ℕ, reluChebyshevCoeff (i + 2) ^ 2) /
        (2 * reluChebyshevCoeff 0 ^ 2 + reluChebyshevCoeff 1 ^ 2 +
          ∑' i : ℕ, reluChebyshevCoeff (i + 2) ^ 2)) := by
  have h := fourierAliasingErrorRefined_cos_relu hN le_rfl
  rw [fourierAliasingErrorRefined_one] at h; rw [h]; congr 1
  rw [show 2 * reluChebyshevCoeff 0 ^ 2 + reluChebyshevCoeff 1 ^ 2 +
      (∑' i : ℕ, reluChebyshevCoeff (i + 2) ^ 2) = 1 / 2 by
    rw [tsum_reluChebyshevCoeff_sq_from_two, reluChebyshevCoeff_zero, reluChebyshevCoeff_one]
    field_simp [Real.pi_ne_zero]; ring]; ring

/-- Representation of the Chebyshev aliasing error of `T_N(x)` under `relu` as the square-root
coefficient energy ratio `√((∑_{i=2}^∞ p_i^2) / (2 p_0^2 + p_1^2 + ∑_{i=2}^∞ p_i^2))`. -/
theorem chebyshevAliasingError_T_relu_eq_coeff_ratio {N : ℕ} (hN : 0 < N) :
    chebyshevAliasingError N (fun x ↦ (Polynomial.Chebyshev.T ℝ N).eval x) relu =
      Real.sqrt ((∑' i : ℕ, reluChebyshevCoeff (i + 2) ^ 2) /
        (2 * reluChebyshevCoeff 0 ^ 2 + reluChebyshevCoeff 1 ^ 2 +
          ∑' i : ℕ, reluChebyshevCoeff (i + 2) ^ 2)) := by
  have h := chebyshevAliasingErrorRefined_T_relu hN le_rfl
  rw [chebyshevAliasingErrorRefined_one] at h
  rw [h, ← fourierAliasingErrorRefined_cos_relu hN le_rfl, fourierAliasingErrorRefined_one,
    fourierAliasingError_cos_relu_eq_coeff_ratio hN]

/-- **Exact relative Fourier aliasing error of `cos(π N x)` under `relu`.** -/
theorem fourierAliasingError_cos_relu {N : ℕ} (hN : 0 < N) :
    fourierAliasingError N (fun x ↦ Real.cos (Real.pi * (N : ℝ) * x)) relu =
      (1 / Real.pi) * Real.sqrt (Real.pi ^ 2 / 2 - 4) := by
  have h := fourierAliasingErrorRefined_cos_relu hN le_rfl
  rw [fourierAliasingErrorRefined_one] at h
  rw [h, show 1 + 1 = 2 from rfl, tsum_reluChebyshevCoeff_sq_from_two]
  have hpos : 0 ≤ Real.pi ^ 2 / 2 - 4 := by nlinarith [Real.pi_gt_three]
  rw [show 2 * ((Real.pi ^ 2 - 8) / (4 * Real.pi ^ 2)) = (Real.pi ^ 2 / 2 - 4) / Real.pi ^ 2 by
    field_simp [Real.pi_ne_zero]; ring, Real.sqrt_div hpos, Real.sqrt_sq Real.pi_pos.le]; ring

/-- **Exact relative Chebyshev aliasing error of `T_N(x)` under `relu`.** -/
theorem chebyshevAliasingError_T_relu {N : ℕ} (hN : 0 < N) :
    chebyshevAliasingError N (fun x ↦ (Polynomial.Chebyshev.T ℝ N).eval x) relu =
      (1 / Real.pi) * Real.sqrt (Real.pi ^ 2 / 2 - 4) := by
  rw [chebyshevAliasingError_T_relu_eq_coeff_ratio hN,
    ← fourierAliasingError_cos_relu_eq_coeff_ratio hN, fourierAliasingError_cos_relu hN]

/-- **Aliasing and ReLU.** For every positive frequency `N > 0`, the relative Fourier aliasing error
of `cos(π N x)` and the relative Chebyshev aliasing error of `T_N(x)` under `relu` both equal the
frequency-independent constant `(1 / π) * √(π^2 / 2 - 4)`. -/
theorem aliasing_and_relu {N : ℕ} (hN : 0 < N) :
    fourierAliasingError N (fun x ↦ Real.cos (Real.pi * (N : ℝ) * x)) relu =
        (1 / Real.pi) * Real.sqrt (Real.pi ^ 2 / 2 - 4) ∧
      chebyshevAliasingError N (fun x ↦ (Polynomial.Chebyshev.T ℝ N).eval x) relu =
        (1 / Real.pi) * Real.sqrt (Real.pi ^ 2 / 2 - 4) :=
  ⟨fourierAliasingError_cos_relu hN, chebyshevAliasingError_T_relu hN⟩

/-- **Numerical enclosure of the ReLU aliasing constant:**
`0.30 < (1 / π) * √(π^2 / 2 - 4) < 0.31`. -/
theorem relu_aliasing_constant_bounds :
    (30 : ℝ) / 100 < (1 / Real.pi) * Real.sqrt (Real.pi ^ 2 / 2 - 4) ∧
      (1 / Real.pi) * Real.sqrt (Real.pi ^ 2 / 2 - 4) < (31 : ℝ) / 100 := by
  have hlo := Real.pi_gt_d2; have hhi := Real.pi_lt_d4
  norm_num at hlo hhi
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  constructor
  · rw [one_div_mul_eq_div, lt_div_iff₀ hpi_pos]
    exact Real.lt_sqrt_of_sq_lt (by nlinarith)
  · rw [one_div_mul_eq_div, div_lt_iff₀ hpi_pos, Real.sqrt_lt' (by positivity)]
    nlinarith

/-- **Sharpness of `0 < N` in Fourier basis:** at `N = 0`, `relu(cos(0)) = 1` has zero high-mode
energy while `∫_{-1}^1 relu(cos(0))^2 dx = 2 > 0`, so the relative Fourier aliasing error is `0`. -/
theorem fourierAliasingError_cos_relu_zero :
    fourierAliasingError 0 (fun x ↦ Real.cos (Real.pi * ((0 : ℕ) : ℝ) * x)) relu = 0 := by
  rw [fourierAliasingError_def, show (relu ∘ fun x : ℝ ↦ Real.cos (Real.pi * ((0 : ℕ) : ℝ) * x)) =
    fun _ ↦ (1 : ℝ) by ext x; simp [relu_eq_self_of_nonneg zero_le_one]]
  have hzero_mode : ∀ i : {i : ℤ // 0 < i.natAbs},
      realFourierModeCoeff (fun _ : ℝ ↦ (1 : ℝ)) i.1 = 0 := fun ⟨i, hi⟩ ↦ by
    have heq : ∫ x in (-1 : ℝ)..1,
        ((1 : ℝ) : ℂ) * Complex.exp (-Complex.I * Real.pi * (i : ℂ) * (x : ℂ)) =
        ∫ x in (-1 : ℝ)..1, Complex.exp (Complex.I * Real.pi * ((-i : ℤ) : ℂ) * (x : ℂ)) :=
      intervalIntegral.integral_congr fun x _ ↦ by push_cast; ring_nf
    rw [realFourierModeCoeff_def, heq, integral_exp_pi_int_mul]
    simp [neg_ne_zero.mpr (Int.natAbs_ne_zero.mp hi.ne')]
  simp [hzero_mode]

/-- **Sharpness of `0 < N` in Chebyshev basis:** at `N = 0`, `relu(T_0(x)) = 1` has zero Chebyshev
energy above degree `0`, so the relative Chebyshev aliasing error is `0`. -/
theorem chebyshevAliasingError_T_relu_zero :
    chebyshevAliasingError 0 (fun x ↦ (Polynomial.Chebyshev.T ℝ 0).eval x) relu = 0 := by
  rw [chebyshevAliasingError_def, show (relu ∘ fun x : ℝ ↦ (Polynomial.Chebyshev.T ℝ 0).eval x) =
    fun _ ↦ (1 : ℝ) by ext x; simp [relu_eq_self_of_nonneg zero_le_one]]
  have hzero_mode : ∀ i : {i : ℕ // 0 < i},
      chebyshevModeCoeff (fun _ : ℝ ↦ (1 : ℝ)) i.1 = 0 := fun ⟨i, hi⟩ ↦ by
    rw [chebyshevModeCoeff_def]
    have hint : ∫ x, (1 : ℝ) * (T ℝ i).eval x ∂measureT = 0 := by
      simpa using integral_eval_T_real_measureT_of_ne_zero (Nat.cast_ne_zero.mpr hi.ne')
    rw [hint, mul_zero]
  simp [hzero_mode]

/-- Specialization of `fourierAliasingErrorRefined_cos_relu` at `k = 1` recovers the closed-form
constant `(1 / π) * √(π^2 / 2 - 4)`. -/
theorem fourierAliasingErrorRefined_cos_relu_one {N : ℕ} (hN : 0 < N) :
    fourierAliasingErrorRefined N 1 (fun x ↦ Real.cos (Real.pi * (N : ℝ) * x)) relu =
      (1 / Real.pi) * Real.sqrt (Real.pi ^ 2 / 2 - 4) := by
  rw [fourierAliasingErrorRefined_one, fourierAliasingError_cos_relu hN]

/-- Specialization of `chebyshevAliasingErrorRefined_T_relu` at `k = 1` recovers the closed-form
constant `(1 / π) * √(π^2 / 2 - 4)`. -/
theorem chebyshevAliasingErrorRefined_T_relu_one {N : ℕ} (hN : 0 < N) :
    chebyshevAliasingErrorRefined N 1 (fun x ↦ (Polynomial.Chebyshev.T ℝ N).eval x) relu =
      (1 / Real.pi) * Real.sqrt (Real.pi ^ 2 / 2 - 4) := by
  rw [chebyshevAliasingErrorRefined_one, chebyshevAliasingError_T_relu hN]

/-- **Monotonicity of refined-grid Fourier aliasing error (`k ≥ 1`).** -/
theorem antitoneOn_fourierAliasingErrorRefined_cos_relu {N : ℕ} (hN : 0 < N) :
    AntitoneOn
      (fun k : ℕ ↦ fourierAliasingErrorRefined N k (fun x ↦ Real.cos (Real.pi * (N : ℝ) * x)) relu)
      (Ici 1) := by
  intro k₁ hk₁ k₂ hk₂ hk₁₂; dsimp only
  rw [fourierAliasingErrorRefined_cos_relu hN hk₁, fourierAliasingErrorRefined_cos_relu hN hk₂]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  have hsplit := Summable.sum_add_tsum_nat_add (k₂ - k₁)
    ((summable_nat_add_iff (k₁ + 1)).mpr summable_reluChebyshevCoeff_sq)
  have hnonneg : 0 ≤ ∑ i ∈ Finset.range (k₂ - k₁), reluChebyshevCoeff (i + (k₁ + 1)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hshift : (∑' i : ℕ, reluChebyshevCoeff (i + (k₂ - k₁) + (k₁ + 1)) ^ 2) =
      ∑' i : ℕ, reluChebyshevCoeff (i + (k₂ + 1)) ^ 2 :=
    tsum_congr fun i ↦ by congr 2; omega
  rw [hshift] at hsplit
  linarith

/-- **Monotonicity of refined-grid Chebyshev aliasing error (`k ≥ 1`).** -/
theorem antitoneOn_chebyshevAliasingErrorRefined_T_relu {N : ℕ} (hN : 0 < N) :
    AntitoneOn
      (fun k : ℕ ↦ chebyshevAliasingErrorRefined N k (fun x ↦ (T ℝ N).eval x) relu)
      (Ici 1) := by
  intro k₁ hk₁ k₂ hk₂ hk₁₂; dsimp only
  rw [chebyshevAliasingErrorRefined_T_relu hN hk₁, chebyshevAliasingErrorRefined_T_relu hN hk₂,
    ← fourierAliasingErrorRefined_cos_relu hN hk₁, ← fourierAliasingErrorRefined_cos_relu hN hk₂]
  exact antitoneOn_fourierAliasingErrorRefined_cos_relu hN hk₁ hk₂ hk₁₂

/-- **Asymptotic vanishing of refined-grid Fourier aliasing error as `k → ∞`.** -/
theorem tendsto_fourierAliasingErrorRefined_cos_relu {N : ℕ} (hN : 0 < N) :
    Filter.Tendsto
      (fun k : ℕ ↦ fourierAliasingErrorRefined N k (fun x ↦ Real.cos (Real.pi * (N : ℝ) * x)) relu)
      Filter.atTop (𝓝 0) := by
  let S : ℝ := ∑' i : ℕ, reluChebyshevCoeff i ^ 2
  have htail : Filter.Tendsto (fun n : ℕ ↦ ∑' i : ℕ, reluChebyshevCoeff (i + n) ^ 2)
      Filter.atTop (𝓝 0) := by
    rw [show (fun n : ℕ ↦ ∑' i : ℕ, reluChebyshevCoeff (i + n) ^ 2) =
        fun n : ℕ ↦ S - ∑ i ∈ Finset.range n, reluChebyshevCoeff i ^ 2 by
      ext n; simp only [S]
      linarith [Summable.sum_add_tsum_nat_add n summable_reluChebyshevCoeff_sq]]
    have hsub := (tendsto_const_nhds (x := S)).sub
      summable_reluChebyshevCoeff_sq.hasSum.tendsto_sum_nat
    rwa [sub_self] at hsub
  have hmul : Filter.Tendsto
      (fun k : ℕ ↦ 2 * ∑' i : ℕ, reluChebyshevCoeff (i + (k + 1)) ^ 2) Filter.atTop (𝓝 0) := by
    have h := (htail.comp (Filter.tendsto_add_atTop_nat 1)).const_mul (2 : ℝ)
    rwa [mul_zero] at h
  have hsqrt : Filter.Tendsto
      (fun k : ℕ ↦ Real.sqrt (2 * ∑' i : ℕ, reluChebyshevCoeff (i + (k + 1)) ^ 2))
      Filter.atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hmul
    rwa [Real.sqrt_zero] at h
  refine hsqrt.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  exact (fourierAliasingErrorRefined_cos_relu hN hk).symm

/-- **Asymptotic vanishing of refined-grid Chebyshev aliasing error as `k → ∞`.** -/
theorem tendsto_chebyshevAliasingErrorRefined_T_relu {N : ℕ} (hN : 0 < N) :
    Filter.Tendsto
      (fun k : ℕ ↦ chebyshevAliasingErrorRefined N k (fun x ↦ (T ℝ N).eval x) relu)
      Filter.atTop (𝓝 0) := by
  refine (tendsto_fourierAliasingErrorRefined_cos_relu hN).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  rw [fourierAliasingErrorRefined_cos_relu hN hk, chebyshevAliasingErrorRefined_T_relu hN hk]

end MainTheorems

end Papers.arxiv_2205_10573
