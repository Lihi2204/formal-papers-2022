module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "An asymptotic approximation for
   the Riemann zeta function revisited", arXiv:2203.07863 (v2), https://arxiv.org/abs/2203.07863.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07863.TemmeAsymptotics
public import PaperLib.NumberTheory.LFunctions.RiemannSiegel

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Truncated Main Sums, Transition-Point Decay, Tables 1--2 Cutoffs, and Source Discrepancies

This module formalizes Section 4 of R. B. Paris, "An asymptotic approximation for the Riemann zeta
function revisited" (`arXiv:2203.07863v2`) under standard Lean axioms, together with genuine
critical-line counterexamples and sharp repairs for the source discrepancies across Sections 2--4.

1. **Truncated main sum, correction approximation, and Footnote 3**: defines `truncatedMainSum`,
   `correctionApprox`, and `hardyZApprox`, proves the exact sign-flipped reflection splitting for
   the truncated main sum via `Complex.modifiedErfc_neg`, and verifies Footnote 3 identifying the
   extracted `2`-term sum over `1 ≤ n ≤ N_t` with the classical Riemann--Siegel main sum.
2. **Transition-point identity, decay scaling, and Tables 1--2 cutoffs**: verifies the transition
   factorization of `muParam`, the power-law identity `(4π K^2)^(-m - 1/2)`, the sectorial
   asymptotic equivalence for `n^(-s) * modifiedErfc m z`, the uniform `(t / (2π))^(-1/4)` upper
   bound for the Gaussian prefactor `n^(-s) * exp(-((1/2) * η_n * √s)^2)`, and the exact
   cutoffs `cutOffN 2600 = 20` (Table 1) and `cutOffN 200000 = 178` (Table 2).
3. **Critical-line counterexamples and sharp repairs for source discrepancies**: proves explicit
   critical-line witnesses refuting the misprinted reciprocal-Gamma Stirling index list, the
   swapped `temmeAlpha` indices in `B_r(ω)`, the misprinted `ω^k` exponent in `S_{k+1}(ω)`, the
   misprinted `K^(-2m - 1/2)` decay exponent, and the missing minus sign inside the first sum of
   the reflected main-sum decomposition.

## Main declarations

* `Papers.arxiv_2203_07863.truncatedMainSum`,
  `Papers.arxiv_2203_07863.correctionApprox`, `Papers.arxiv_2203_07863.hardyZApprox`:
  Section 4 numerical approximations to the main sum, correction term, and `Z(t)`.
* `Papers.arxiv_2203_07863.re_exp_theta_mul_truncatedMainSum_eq`,
  `Papers.arxiv_2203_07863.re_exp_theta_mul_sum_two_eq_riemannSiegel`: repaired reflection
  splitting and Footnote 3 reduction to the Riemann--Siegel cosine sum.
* `Papers.arxiv_2203_07863.muParam_eq_pi_sq_div_omega_sq`,
  `Papers.arxiv_2203_07863.decay_scale_eq`,
  `Papers.arxiv_2203_07863.norm_term_isEquivalent_of_sector`,
  `Papers.arxiv_2203_07863.norm_cpow_neg_critS_mul_exp_neg_sq_le`,
  `Papers.arxiv_2203_07863.cutOffN_2600`, `Papers.arxiv_2203_07863.cutOffN_200000`:
  transition-point scaling, sectorial asymptotic, Gaussian prefactor bound, and table cutoffs.
* `Papers.arxiv_2203_07863.recipGammaStirlingCoeff_one_two_ne`,
  `Papers.arxiv_2203_07863.recipGammaStirlingCoeff_table`,
  `Papers.arxiv_2203_07863.swappedCoeffB`, `Papers.arxiv_2203_07863.temmeAlpha_swap_ne`,
  `Papers.arxiv_2203_07863.exists_swappedCoeffB_one_ne_coeffB_one`,
  `Papers.arxiv_2203_07863.coeffB_one_omega_eq`,
  `Papers.arxiv_2203_07863.cscSeries_two_ne_printed_line183`,
  `Papers.arxiv_2203_07863.cscSeries_succ_omega_eq_sum`,
  `Papers.arxiv_2203_07863.rpow_decay_two_ne`,
  `Papers.arxiv_2203_07863.tendsto_decay_ratio_atTop`,
  `Papers.arxiv_2203_07863.printedTruncatedMainSumRHS`,
  `Papers.arxiv_2203_07863.exists_truncatedMainSum_ne_printedRHS`:
  critical-line counterexamples and sharp repairs for the source discrepancies.

## Source correspondence

* `main.tex` (Section 4 and Errata across Sections 2--4):
  - Transition-point expansion (line 262): `muParam_eq_pi_sq_div_omega_sq`.
  - Term magnitude scaling (lines 267--269): `decay_scale_eq`, `norm_term_isEquivalent_of_sector`,
    `norm_cpow_neg_critS_mul_exp_neg_sq_le`.
  - Tables 1--2 cutoffs (lines 274, 314): `cutOffN_2600`, `cutOffN_200000`.
  - Eq. `(4.1)` and Footnote 3 (lines 353--361): `truncatedMainSum`, `correctionApprox`,
    `hardyZApprox`, `re_exp_theta_mul_truncatedMainSum_eq`,
    `re_exp_theta_mul_sum_two_eq_riemannSiegel`.

## Formalization Notes

* In `main.tex` (Section 2, line 133), the reciprocal-Gamma Stirling coefficients are printed as
  `γ₁ = 1, γ₂ = -1/12, γ₂ = 1/288, γ₃ = 139/51840`; the true indexing is `γ₀ = 1, γ₁ = -1/12,
  γ₂ = 1/288, γ₃ = 139/51840` (`recipGammaStirlingCoeff_one_two_ne`,
  `recipGammaStirlingCoeff_table`).
* In `main.tex` (Section 2, line 144 and Eq. `(2.7)` on line 151), `α_{r,k}` has swapped indices
  relative to Eq. `(2.2a)` (`temmeAlpha k r`); `exists_swappedCoeffB_one_ne_coeffB_one` exhibits a
  critical-line point `t > 0` where the swapped sum `swappedCoeffB 1 (omega t)` differs from
  `coeffB 1 (omega t)`, and `coeffB_one_omega_eq` gives the exact evaluation.
* In `main.tex` (Section 3, Eq. `(3.1)`, line 183), the denominator of the `r`-th summand in
  `S_{k+1}(ω)` is printed as `ω^k` instead of `ω^r`; `cscSeries_two_ne_printed_line183` proves
  inequality at `k = 1`, `t = 1`, and `cscSeries_succ_omega_eq_sum` supplies the exact form.
* In `main.tex` (Section 4, line 270), the decay exponent of `(4π K^2)^(-m - 1/2)` is stated as
  `K^(-2m - 1/2)` instead of `K^(-2m - 1)`; `rpow_decay_two_ne` and `tendsto_decay_ratio_atTop`
  establish the discrepancy (`O(K^(-1/2))` ratio tending to `0`).
* In `main.tex` (Section 4, Eq. `(4.1)`, lines 354--356), the first sum on the right-hand side
  prints `2 - erfc(1/2 η_n √s; m)` instead of `2 - erfc(-1/2 η_n √s; m)` (and uses `k = 1` as
  summation index); `exists_truncatedMainSum_ne_printedRHS` gives an explicit counterexample in
  `[21, 25]` and `re_exp_theta_mul_truncatedMainSum_eq` proves the repaired identity.
-/

@[expose] public section

noncomputable section

open Complex (I)
open Asymptotics Bornology Filter
open scoped Topology

namespace Papers.arxiv_2203_07863

/-! ### 1. Truncated main sum, correction term, and reflection splitting -/

/-- Truncated main sum (`Z_approx` main contribution):
`Re (exp (i * θ(t)) * ∑_{n=1}^{N_t + K} n^{-s} erfc (1/2 * η_n * √s; m))`. -/
def truncatedMainSum (m K : ℕ) (t : ℝ) : ℝ :=
  (Complex.exp (I * (RiemannSiegel.theta t : ℂ)) *
    ∑ n ∈ Finset.Icc 1 (cutOffN t + K),
      (n : ℂ) ^ (-critS t) *
        Complex.modifiedErfc m
          ((1 / 2 : ℂ) * temmeEta (lambdaParam t n) * Complex.sqrt (critS t))).re

/-- Definitional unfolding lemma for `truncatedMainSum`. -/
theorem truncatedMainSum_def (m K : ℕ) (t : ℝ) :
    truncatedMainSum m K t =
      (Complex.exp (I * (RiemannSiegel.theta t : ℂ)) *
        ∑ n ∈ Finset.Icc 1 (cutOffN t + K),
          (n : ℂ) ^ (-critS t) *
            Complex.modifiedErfc m
              ((1 / 2 : ℂ) * temmeEta (lambdaParam t n) * Complex.sqrt (critS t))).re :=
  rfl

/-- Asymptotic correction contribution:
`Re (exp (i * θ(t)) / √(2i) * (π e^{1/2} / ω)^s * T_m(ω))`. -/
def correctionApprox (m : ℕ) (t : ℝ) : ℝ :=
  (Complex.exp (I * (RiemannSiegel.theta t : ℂ)) / Complex.sqrt (2 * I) *
    ((Real.pi : ℂ) * Real.exp (1 / 2) / omega t) ^ critS t * corrT m (omega t)).re

/-- Definitional unfolding lemma for `correctionApprox`. -/
theorem correctionApprox_def (m : ℕ) (t : ℝ) :
    correctionApprox m t =
      (Complex.exp (I * (RiemannSiegel.theta t : ℂ)) / Complex.sqrt (2 * I) *
        ((Real.pi : ℂ) * Real.exp (1 / 2) / omega t) ^ critS t * corrT m (omega t)).re :=
  rfl

/-- Approximated Hardy `Z`-function `Z_approx = truncatedMainSum m K t - correctionApprox m t`. -/
def hardyZApprox (m K : ℕ) (t : ℝ) : ℝ :=
  truncatedMainSum m K t - correctionApprox m t

/-- Definitional unfolding lemma for `hardyZApprox`. -/
theorem hardyZApprox_def (m K : ℕ) (t : ℝ) :
    hardyZApprox m K t = truncatedMainSum m K t - correctionApprox m t :=
  rfl

private lemma Icc_one_add_eq_union (N K : ℕ) :
    Finset.Icc 1 (N + K) = Finset.Icc 1 N ∪ Finset.Icc (N + 1) (N + K) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_union]
  omega

private lemma disjoint_Icc_one_add (N K : ℕ) :
    Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (N + K)) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [Finset.mem_Icc] at hx1 hx2
  omega

/-- Reflection splitting of the truncated main sum at `cutOffN t`: using
`Complex.modifiedErfc_neg`, `erfc(1/2 * η_n * √s; m)` on `1 ≤ n ≤ cutOffN t` is replaced by
`2 - erfc(-1/2 * η_n * √s; m)`. -/
theorem re_exp_theta_mul_truncatedMainSum_eq (m K : ℕ) (t : ℝ) :
    truncatedMainSum m K t =
      (Complex.exp (I * (RiemannSiegel.theta t : ℂ)) *
        (∑ n ∈ Finset.Icc 1 (cutOffN t),
          (n : ℂ) ^ (-critS t) *
            (2 - Complex.modifiedErfc m
              (-(1 / 2 : ℂ) * temmeEta (lambdaParam t n) * Complex.sqrt (critS t))) +
          ∑ n ∈ Finset.Icc (cutOffN t + 1) (cutOffN t + K),
            (n : ℂ) ^ (-critS t) *
              Complex.modifiedErfc m
                ((1 / 2 : ℂ) * temmeEta (lambdaParam t n) * Complex.sqrt (critS t)))).re := by
  rw [truncatedMainSum_def, Icc_one_add_eq_union (cutOffN t) K,
    Finset.sum_union (disjoint_Icc_one_add (cutOffN t) K)]
  congr 2
  refine congrArg (· + _) (Finset.sum_congr rfl fun n _ ↦ ?_)
  congr 1
  have hneg := Complex.modifiedErfc_neg m
    (-(1 / 2 : ℂ) * temmeEta (lambdaParam t n) * Complex.sqrt (critS t))
  rw [show -(-(1 / 2 : ℂ) * temmeEta (lambdaParam t n) * Complex.sqrt (critS t)) =
      (1 / 2 : ℂ) * temmeEta (lambdaParam t n) * Complex.sqrt (critS t) by ring] at hneg
  exact hneg

private lemma re_finsetSum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum Complex.reAddGroupHom f s

/-- The `2`-term extracted from `1 ≤ n ≤ cutOffN t` in the reflected main sum equals the
classical Riemann--Siegel main sum `2 * ∑_{n=1}^{N_t} n^{-1/2} cos (θ(t) - t log n)`. -/
theorem re_exp_theta_mul_sum_two_eq_riemannSiegel (t : ℝ) :
    (Complex.exp (I * (RiemannSiegel.theta t : ℂ)) *
      ∑ n ∈ Finset.Icc 1 (cutOffN t), (n : ℂ) ^ (-critS t) * 2).re =
      2 * ∑ n ∈ Finset.Icc 1 (cutOffN t),
        (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (RiemannSiegel.theta t - t * Real.log n) := by
  rw [Finset.mul_sum, re_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.mem_Icc] at hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn.1
  have hn_ne : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
  have hpow : (n : ℂ) ^ (-critS t) =
      (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (((-(t * Real.log n) : ℝ) : ℂ) * I) := by
    rw [Complex.cpow_def_of_ne_zero hn_ne, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hn_pos.le, critS_def]
    have harg : (Real.log n : ℂ) * -(1 / 2 + (t : ℂ) * I) =
        ((Real.log n * -(1 / 2 : ℝ) : ℝ) : ℂ) + (((-(t * Real.log n) : ℝ) : ℂ) * I) := by
      push_cast
      ring
    rw [harg, Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hn_pos]
  have hprod :
      Complex.exp (I * (RiemannSiegel.theta t : ℂ)) * ((n : ℂ) ^ (-critS t) * 2) =
        ((2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (((RiemannSiegel.theta t - t * Real.log n : ℝ) : ℂ) * I) := by
    rw [hpow]
    calc
      Complex.exp (I * (RiemannSiegel.theta t : ℂ)) *
          ((((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            Complex.exp (((-(t * Real.log n) : ℝ) : ℂ) * I) * 2)
          = ((2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              (Complex.exp (I * (RiemannSiegel.theta t : ℂ)) *
                Complex.exp (((-(t * Real.log n) : ℝ) : ℂ) * I)) := by
            push_cast
            ring
      _ = ((2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            Complex.exp (((RiemannSiegel.theta t - t * Real.log n : ℝ) : ℂ) * I) := by
          rw [← Complex.exp_add]
          congr 2
          push_cast
          ring
  rw [hprod, Complex.re_ofReal_mul, Complex.exp_mul_I]
  have hre :
      (Complex.cos (RiemannSiegel.theta t - t * Real.log n : ℝ) +
          Complex.sin (RiemannSiegel.theta t - t * Real.log n : ℝ) * I).re =
        Real.cos (RiemannSiegel.theta t - t * Real.log n) := by
    rw [Complex.add_re, Complex.mul_I_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero]
  rw [hre]
  ring

/-! ### 2. Transition-point identity, decay scaling, and Riemann--Siegel cutoffs -/

/-- Transition-point factorization of `muParam`:
`μ_n = (π^2 / ω^2) * (n^2 - ω^2 / π^2)`. -/
theorem muParam_eq_pi_sq_div_omega_sq (t : ℝ) (n : ℕ) :
    muParam t n = (Real.pi : ℂ) ^ 2 / omega t ^ 2 *
      ((n : ℂ) ^ 2 - omega t ^ 2 / (Real.pi : ℂ) ^ 2) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hω : omega t ≠ 0 := omega_ne_zero t
  rw [muParam_eq_pi_mul_div_omega_sq_sub_one]
  field_simp [hpi, hω]

/-- Decay-scale power identity `(4π K^2)^(-m - 1/2) = (4π)^(-m - 1/2) * K^(-2m - 1)` for
`K > 0`. -/
theorem decay_scale_eq (m : ℕ) {K : ℝ} (hK : 0 < K) :
    (4 * Real.pi * K ^ 2) ^ (-(m : ℝ) - 1 / 2) =
      (4 * Real.pi) ^ (-(m : ℝ) - 1 / 2) * K ^ (-2 * (m : ℝ) - 1) := by
  rw [Real.mul_rpow (by positivity) (sq_nonneg K), ← Real.rpow_natCast K 2,
    ← Real.rpow_mul hK.le]
  congr 2
  norm_num
  ring

private lemma isEquivalent_norm {α E : Type*} [NormedAddCommGroup E] {l : Filter α}
    {u v : α → E} (h : u ~[l] v) : (fun x ↦ ‖u x‖) ~[l] (fun x ↦ ‖v x‖) := by
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff] at h ⊢
  intro c hc
  filter_upwards [h hc] with x hx
  calc
    ‖‖u x‖ - ‖v x‖‖ = |‖u x‖ - ‖v x‖| := Real.norm_eq_abs _
    _ ≤ ‖u x - v x‖ := abs_norm_sub_norm_le _ _
    _ ≤ c * ‖v x‖ := hx
    _ = c * ‖‖v x‖‖ := by rw [Real.norm_of_nonneg (norm_nonneg _)]

/-- Sectorial asymptotic equivalence for the `n`-th term norm `‖n^{-s} * erfc(z; m)‖` on
closed subsectors `|arg z| ≤ 3π/4 - δ` (`δ > 0`) via `Complex.isEquivalent_modifiedErfc`. -/
theorem norm_term_isEquivalent_of_sector (m : ℕ) (t : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {δ : ℝ} (hδ : 0 < δ) :
    (fun z : ℂ ↦ ‖(n : ℂ) ^ (-critS t) * Complex.modifiedErfc m z‖)
      ~[cobounded ℂ ⊓ 𝓟 {z : ℂ | |z.arg| ≤ 3 * Real.pi / 4 - δ}]
      fun z : ℂ ↦
        (n : ℝ) ^ (-(1 / 2 : ℝ)) * (TauCeti.Real.erfcAsympCoeff m / Real.sqrt Real.pi) *
          (‖Complex.exp (-z ^ 2)‖ / ‖z‖ ^ (2 * m + 1)) := by
  have hbase :
      (fun z : ℂ ↦ (n : ℂ) ^ (-critS t) * Complex.modifiedErfc m z)
        ~[cobounded ℂ ⊓ 𝓟 {z : ℂ | |z.arg| ≤ 3 * Real.pi / 4 - δ}]
        fun z : ℂ ↦ (n : ℂ) ^ (-critS t) *
          (Complex.exp (-z ^ 2) / Real.sqrt Real.pi *
            ((-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (1 / 2 : ℂ) / z ^ (2 * m + 1))) :=
    IsEquivalent.refl.mul (Complex.isEquivalent_modifiedErfc m hδ)
  have hnorm := isEquivalent_norm hbase
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnorm_n : ‖(n : ℂ) ^ (-critS t)‖ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
      Complex.neg_re, critS_re]
  refine hnorm.congr_right (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [norm_mul, hnorm_n, norm_mul, norm_div, norm_div, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, Complex.ascPochhammer_half_eq_erfcAsympCoeff m,
    Complex.norm_of_nonneg (TauCeti.Real.erfcAsympCoeff_pos m).le,
    Complex.norm_of_nonneg (Real.sqrt_pos.mpr Real.pi_pos).le, norm_pow]
  ring

/-- Uniform `O((t / (2π))^{-1/4})` bound on the Gaussian prefactor
`‖n^{-s} * exp (-((1/2) * η_n * √s)^2)‖` for `t > 0` and `n ≥ 1` via
`exp_neg_half_shapeParam_mul_sq_temmeEta`. -/
theorem norm_cpow_neg_critS_mul_exp_neg_sq_le {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) :
    ‖(n : ℂ) ^ (-critS t) *
        Complex.exp (-((1 / 2 : ℂ) * temmeEta (lambdaParam t n) * Complex.sqrt (critS t)) ^ 2)‖ ≤
      Real.exp (1 / 4) * (t / (2 * Real.pi)) ^ (-(1 / 4 : ℝ)) := by
  have hsq :
      -((1 / 2 : ℂ) * temmeEta (lambdaParam t n) * Complex.sqrt (critS t)) ^ 2 =
        -(1 / 2 : ℂ) * shapeParam t * temmeEta (lambdaParam t n) ^ 2 := by
    have hs := Complex.sq_sqrt (critS t)
    rw [shapeParam_def]
    calc
      -((1 / 2 : ℂ) * temmeEta (lambdaParam t n) * Complex.sqrt (critS t)) ^ 2
          = -(1 / 4 : ℂ) * temmeEta (lambdaParam t n) ^ 2 * Complex.sqrt (critS t) ^ 2 := by ring
      _ = -(1 / 4 : ℂ) * temmeEta (lambdaParam t n) ^ 2 * critS t := by rw [hs]
      _ = -(1 / 2 : ℂ) * (critS t / 2) * temmeEta (lambdaParam t n) ^ 2 := by ring
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
  have hs_ne : critS t ≠ 0 := critS_ne_zero t
  have hred :
      (n : ℂ) ^ (-critS t) *
          Complex.exp (-((1 / 2 : ℂ) * temmeEta (lambdaParam t n) * Complex.sqrt (critS t)) ^ 2) =
        (-1 : ℂ) ^ n * Complex.exp ((Real.pi : ℂ) * I * critS t / 4) *
          (2 * (Real.pi : ℂ) * Real.exp 1 / critS t) ^ (critS t / 2) := by
    rw [hsq, exp_neg_half_shapeParam_mul_sq_temmeEta t hn]
    have hcancel : (n : ℂ) ^ (-critS t) * (n : ℂ) ^ critS t = 1 := by
      rw [← Complex.cpow_add _ _ hn_ne, neg_add_cancel, Complex.cpow_zero]
    calc
      (n : ℂ) ^ (-critS t) *
          ((-1 : ℂ) ^ n * (n : ℂ) ^ critS t * Complex.exp ((Real.pi : ℂ) * I * critS t / 4) *
            (2 * (Real.pi : ℂ) * Real.exp 1 / critS t) ^ (critS t / 2))
          = ((n : ℂ) ^ (-critS t) * (n : ℂ) ^ critS t) *
              ((-1 : ℂ) ^ n * Complex.exp ((Real.pi : ℂ) * I * critS t / 4) *
                (2 * (Real.pi : ℂ) * Real.exp 1 / critS t) ^ (critS t / 2)) := by ring
      _ = (-1 : ℂ) ^ n * Complex.exp ((Real.pi : ℂ) * I * critS t / 4) *
            (2 * (Real.pi : ℂ) * Real.exp 1 / critS t) ^ (critS t / 2) := by
          rw [hcancel, one_mul]
  let w : ℂ := 2 * (Real.pi : ℂ) * Real.exp 1 / critS t
  have hc_pos : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hw_eq : w = ((2 * Real.pi * Real.exp 1 : ℝ) : ℂ) * (critS t)⁻¹ := by
    dsimp [w]
    push_cast
    rw [div_eq_mul_inv]
  have hw_ne : w ≠ 0 := by
    rw [hw_eq]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hc_pos.ne') (inv_ne_zero hs_ne)
  have hs_arg_lt : (critS t).arg < Real.pi / 2 :=
    (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simp)))).2
  have hs_arg_ne_pi : (critS t).arg ≠ Real.pi := by linarith [Real.pi_pos]
  have hw_arg : w.arg = -(critS t).arg := by
    rw [hw_eq, Complex.arg_real_mul _ hc_pos, Complex.arg_inv (critS t),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hs_arg_ne_pi)]
  have hexp1 : ‖Complex.exp ((Real.pi : ℂ) * I * critS t / 4)‖ =
      Real.exp (-Real.pi * t / 4) := by
    rw [Complex.norm_exp]
    congr 1
    rw [critS_def]
    simp [div_eq_mul_inv]
  have hexp2 : ‖w ^ (critS t / 2)‖ =
      ‖w‖ ^ (1 / 4 : ℝ) * Real.exp ((critS t).arg * t / 2) := by
    have hre : (critS t / 2).re = 1 / 4 := by simp [critS_def]; norm_num
    have him : (critS t / 2).im = t / 2 := by simp [critS_def]
    rw [Complex.cpow_def_of_ne_zero hw_ne, Complex.norm_exp, Complex.mul_re,
      Complex.log_re, Complex.log_im, hw_arg, hre, him,
      show Real.log ‖w‖ * (1 / 4) - -(critS t).arg * (t / 2) =
        Real.log ‖w‖ * (1 / 4 : ℝ) + (critS t).arg * t / 2 by ring,
      Real.exp_add, ← Real.rpow_def_of_pos (norm_pos_iff.mpr hw_ne)]
  have hexp_prod : Real.exp (-Real.pi * t / 4) * Real.exp ((critS t).arg * t / 2) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]
    nlinarith [hs_arg_lt, ht]
  have hs_norm_ge : t ≤ ‖critS t‖ := by
    have h := Complex.abs_im_le_norm (critS t)
    rwa [critS_im, abs_of_pos ht] at h
  have hw_norm_le : ‖w‖ ≤ 2 * Real.pi * Real.exp 1 / t := by
    rw [norm_div, show ‖2 * (Real.pi : ℂ) * Real.exp 1‖ = 2 * Real.pi * Real.exp 1 by
      rw [show 2 * (Real.pi : ℂ) * Real.exp 1 = ((2 * Real.pi * Real.exp 1 : ℝ) : ℂ) by
        push_cast; rfl, Complex.norm_of_nonneg hc_pos.le]]
    exact div_le_div_of_nonneg_left hc_pos.le ht hs_norm_ge
  have hw_rpow_le :
      ‖w‖ ^ (1 / 4 : ℝ) ≤ Real.exp (1 / 4) * (t / (2 * Real.pi)) ^ (-(1 / 4 : ℝ)) := by
    have h1 : ‖w‖ ^ (1 / 4 : ℝ) ≤ (2 * Real.pi * Real.exp 1 / t) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg w) hw_norm_le (by norm_num)
    have h2 : (2 * Real.pi * Real.exp 1 / t) ^ (1 / 4 : ℝ) =
        Real.exp 1 ^ (1 / 4 : ℝ) * (t / (2 * Real.pi)) ^ (-(1 / 4 : ℝ)) := by
      rw [show 2 * Real.pi * Real.exp 1 / t = Real.exp 1 * (t / (2 * Real.pi))⁻¹ by
        field_simp [ht.ne', Real.pi_ne_zero]]
      rw [Real.mul_rpow (Real.exp_pos 1).le (by positivity),
        Real.inv_rpow (div_pos ht (by positivity)).le,
        ← Real.rpow_neg (div_pos ht (by positivity)).le]
    have h3 : Real.exp 1 ^ (1 / 4 : ℝ) = Real.exp (1 / 4) := by
      rw [← Real.exp_mul, one_mul]
    rw [h2, h3] at h1
    exact h1
  rw [hred, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hexp1, hexp2]
  calc
    Real.exp (-Real.pi * t / 4) * (‖w‖ ^ (1 / 4 : ℝ) * Real.exp ((critS t).arg * t / 2))
        = ‖w‖ ^ (1 / 4 : ℝ) * (Real.exp (-Real.pi * t / 4) * Real.exp ((critS t).arg * t / 2)) := by
          ring
    _ ≤ ‖w‖ ^ (1 / 4 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hexp_prod (Real.rpow_nonneg (norm_nonneg w) _)
    _ ≤ Real.exp (1 / 4) * (t / (2 * Real.pi)) ^ (-(1 / 4 : ℝ)) := by
        simpa only [mul_one] using hw_rpow_le

private lemma cutOffN_eq_of_bounds {t : ℝ} {N : ℕ} (hlo : (N : ℝ) ^ 2 ≤ t / (2 * Real.pi))
    (hhi : t / (2 * Real.pi) < ((N : ℝ) + 1) ^ 2) : cutOffN t = N := by
  rw [cutOffN_def, Nat.floor_eq_iff (Real.sqrt_nonneg _)]
  exact ⟨Real.le_sqrt_of_sq_le hlo, Real.sqrt_lt' (by positivity) |>.mpr hhi⟩

/-- Riemann--Siegel cutoff evaluation: at `t = 2600`, `cutOffN 2600 = 20`. -/
theorem cutOffN_2600 : cutOffN 2600 = 20 := by
  refine cutOffN_eq_of_bounds ?_ ?_
  · rw [le_div_iff₀ (by positivity)]
    have hpi := Real.pi_lt_d4
    norm_num
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    have hpi := Real.pi_gt_d4
    norm_num
    nlinarith

/-- Riemann--Siegel cutoff evaluation: at `t = 200000`, `cutOffN 200000 = 178`. -/
theorem cutOffN_200000 : cutOffN 200000 = 178 := by
  refine cutOffN_eq_of_bounds ?_ ?_
  · rw [le_div_iff₀ (by positivity)]
    have hpi := Real.pi_lt_d4
    norm_num
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    have hpi := Real.pi_gt_d4
    norm_num
    nlinarith

/-! ### 3. Critical-line counterexamples and sharp repairs for source discrepancies -/

/-- Witness showing the reciprocal-Gamma Stirling coefficients `γ₁ = -1/12` and `γ₂ = 1/288`
differ from the shifted/duplicated labels `1` and `-1/12`. -/
theorem recipGammaStirlingCoeff_one_two_ne :
    (Complex.recipGammaStirlingCoeff 1 = -(1 / 12 : ℚ) ∧
      Complex.recipGammaStirlingCoeff 1 ≠ 1) ∧
    (Complex.recipGammaStirlingCoeff 2 = 1 / 288 ∧
      Complex.recipGammaStirlingCoeff 2 ≠ -(1 / 12 : ℚ)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    norm_num [Complex.recipGammaStirlingCoeff_one, Complex.recipGammaStirlingCoeff_two]

/-- Exact values of the reciprocal-Gamma Stirling coefficients `γ₀, γ₁, γ₂, γ₃`. -/
theorem recipGammaStirlingCoeff_table :
    Complex.recipGammaStirlingCoeff 0 = 1 ∧
      Complex.recipGammaStirlingCoeff 1 = -(1 / 12 : ℚ) ∧
      Complex.recipGammaStirlingCoeff 2 = 1 / 288 ∧
      Complex.recipGammaStirlingCoeff 3 = 139 / 51840 := by
  refine ⟨Complex.recipGammaStirlingCoeff_zero, ?_, Complex.recipGammaStirlingCoeff_two,
    Complex.recipGammaStirlingCoeff_three⟩
  norm_num [Complex.recipGammaStirlingCoeff_one]

/-- Swapped-index variant of `coeffB` replacing `temmeAlpha k r` by `temmeAlpha r k`. -/
def swappedCoeffB (r : ℕ) (ω : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (2 * r + 1),
    (-1 : ℂ) ^ k * (temmeAlpha r k : ℂ) * Complex.cscSeries (2 * r + 1 - k) ω / (ω / 2) ^ k

/-- Definitional unfolding lemma for `swappedCoeffB`. -/
theorem swappedCoeffB_def (r : ℕ) (ω : ℂ) :
    swappedCoeffB r ω =
      ∑ k ∈ Finset.range (2 * r + 1),
        (-1 : ℂ) ^ k * (temmeAlpha r k : ℂ) * Complex.cscSeries (2 * r + 1 - k) ω / (ω / 2) ^ k :=
  rfl

/-- Asymmetry witness for Temme coefficients: `temmeAlpha 1 2 ≠ temmeAlpha 2 1`. -/
theorem temmeAlpha_swap_ne : temmeAlpha 1 2 ≠ temmeAlpha 2 1 := by
  rw [temmeAlpha_1_2, temmeAlpha_2_1]
  norm_num

private lemma cosh_1_div_84_le : Real.cosh (1 / 84 : ℝ) ≤ 167 / 166 := by
  have hexp_neg : (83 / 84 : ℝ) ≤ Real.exp (-(1 / 84 : ℝ)) := by
    have h := Real.add_one_le_exp (-(1 / 84 : ℝ))
    linarith
  have hexp_pos : Real.exp (1 / 84 : ℝ) ≤ 84 / 83 := by
    rw [show (1 / 84 : ℝ) = -(-(1 / 84 : ℝ)) by ring, Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by norm_num; exact hexp_neg)
  have hexp_neg_le : Real.exp (-(1 / 84 : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by norm_num)
  rw [Real.cosh_eq]
  linarith

private lemma sinh_1_div_84_le : Real.sinh (1 / 84 : ℝ) ≤ 1 / 40 := by
  have hexp_neg : (83 / 84 : ℝ) ≤ Real.exp (-(1 / 84 : ℝ)) := by
    have h := Real.add_one_le_exp (-(1 / 84 : ℝ))
    linarith
  have hexp_pos : Real.exp (1 / 84 : ℝ) ≤ 84 / 83 := by
    rw [show (1 / 84 : ℝ) = -(-(1 / 84 : ℝ)) by ring, Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by norm_num; exact hexp_neg)
  rw [Real.sinh_eq]
  linarith

/-- Critical-line witness: there exists `t > 0` where the swapped-index sum
`swappedCoeffB 1 (omega t)` differs from `coeffB 1 (omega t)`. -/
theorem exists_swappedCoeffB_one_ne_coeffB_one :
    ∃ t > 0, swappedCoeffB 1 (omega t) ≠ coeffB 1 (omega t) := by
  let t : ℝ := (441 / 2 : ℝ) * Real.pi - 1 / (3528 * Real.pi)
  have ht_pos : 0 < t := by
    have hpi1 := Real.pi_gt_three
    have h1 : 1 / (3528 * Real.pi) < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    dsimp [t]
    nlinarith
  refine ⟨t, ht_pos, ?_⟩
  let ω : ℂ := omega t
  let x₀ : ℝ := 21 * Real.pi / 2
  have hx₀_pos : 0 < x₀ := by dsimp [x₀]; positivity
  have hω_re_pos : 0 < ω.re := re_omega_pos t
  have hsq_eq := sq_omega_eq t
  have hsq_re : ω.re ^ 2 - ω.im ^ 2 = Real.pi * t / 2 := by
    have h := congrArg Complex.re hsq_eq
    change (ω ^ 2).re = ((Real.pi * t / 2 : ℝ) : ℂ).re - (((Real.pi / 4 : ℝ) : ℂ) * I).re at h
    rw [pow_two, Complex.mul_re] at h
    simp only [Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, sub_zero] at h
    linarith
  have hsq_im : 2 * ω.re * ω.im = -(Real.pi / 4) := by
    have h := congrArg Complex.im hsq_eq
    change (ω ^ 2).im = ((Real.pi * t / 2 : ℝ) : ℂ).im - (((Real.pi / 4 : ℝ) : ℂ) * I).im at h
    rw [pow_two, Complex.mul_im] at h
    simp only [Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_sub] at h
    linarith
  have him_eq_div : ω.im = -(Real.pi / 8) / ω.re := by
    field_simp [hω_re_pos.ne']
    linarith
  have ht_alg : Real.pi * t / 2 = x₀ ^ 2 - (Real.pi / 8) ^ 2 / x₀ ^ 2 := by
    dsimp [t, x₀]
    field_simp [Real.pi_ne_zero]
    ring
  have hre_sq : ω.re ^ 2 = x₀ ^ 2 := by
    rw [him_eq_div, ht_alg] at hsq_re
    have hclear : (ω.re ^ 2 - x₀ ^ 2) * (ω.re ^ 2 * x₀ ^ 2 + (Real.pi / 8) ^ 2) = 0 := by
      have hdiff : ω.re ^ 2 - (Real.pi / 8) ^ 2 / ω.re ^ 2 -
          (x₀ ^ 2 - (Real.pi / 8) ^ 2 / x₀ ^ 2) = 0 := by
        linear_combination hsq_re
      calc
        (ω.re ^ 2 - x₀ ^ 2) * (ω.re ^ 2 * x₀ ^ 2 + (Real.pi / 8) ^ 2)
            = (ω.re ^ 2 * x₀ ^ 2) *
                (ω.re ^ 2 - (Real.pi / 8) ^ 2 / ω.re ^ 2 -
                  (x₀ ^ 2 - (Real.pi / 8) ^ 2 / x₀ ^ 2)) := by
              field_simp [hω_re_pos.ne', hx₀_pos.ne']
              ring
        _ = 0 := by rw [hdiff, mul_zero]
    rcases mul_eq_zero.mp hclear with h | h
    · exact sub_eq_zero.mp h
    · have hpos : 0 < ω.re ^ 2 * x₀ ^ 2 + (Real.pi / 8) ^ 2 := by positivity
      exact absurd h hpos.ne'
  have hω_re : ω.re = x₀ := by
    nlinarith [hω_re_pos, hx₀_pos]
  have hω_im : ω.im = -(1 / 84 : ℝ) := by
    rw [him_eq_div, hω_re]
    dsimp [x₀]
    field_simp [Real.pi_ne_zero]
    norm_num
  have hω_cart : ω = (x₀ : ℂ) + (-(1 / 84 : ℝ) : ℂ) * I := by
    apply Complex.ext
    · simp [hω_re]
    · simp [hω_im]
  have hx₀_eq : x₀ = Real.pi / 2 + (5 : ℕ) * (2 * Real.pi) := by
    dsimp [x₀]; ring
  have hsin_x₀ : Real.sin x₀ = 1 := by
    rw [hx₀_eq, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hcos_x₀ : Real.cos x₀ = 0 := by
    rw [hx₀_eq, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]
  have hsin_ω : Complex.sin ω = (Real.cosh (1 / 84 : ℝ) : ℂ) := by
    rw [hω_cart, Complex.sin_add, Complex.sin_mul_I, Complex.cos_mul_I,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, hsin_x₀, hcos_x₀,
      Complex.cosh_neg, Complex.sinh_neg]
    have hch : Complex.cosh ((1 / 84 : ℝ) : ℂ) = (Real.cosh (1 / 84 : ℝ) : ℂ) :=
      (Complex.ofReal_cosh _).symm
    rw [hch]
    simp
  have hcos_ω : Complex.cos ω = (Real.sinh (1 / 84 : ℝ) : ℂ) * I := by
    rw [hω_cart, Complex.cos_add, Complex.sin_mul_I, Complex.cos_mul_I,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, hsin_x₀, hcos_x₀,
      Complex.cosh_neg, Complex.sinh_neg]
    have hsh : Complex.sinh ((1 / 84 : ℝ) : ℂ) = (Real.sinh (1 / 84 : ℝ) : ℂ) :=
      (Complex.ofReal_sinh _).symm
    rw [hsh]
    simp
  have hcot_ω : Complex.cot ω = (Real.sinh (1 / 84 : ℝ) / Real.cosh (1 / 84 : ℝ) : ℂ) * I := by
    rw [Complex.cot_eq_cos_div_sin, hcos_ω, hsin_ω]
    push_cast
    ring
  have hω_dom : ω / (Real.pi : ℂ) ∈ Complex.integerComplement :=
    omega_div_pi_mem_integerComplement t
  have hsin_ne : Complex.sin ω ≠ 0 := sin_omega_ne_zero t
  have hω_ne : ω ≠ 0 := omega_ne_zero t
  have hdiff_eq :
      (coeffB 1 ω - swappedCoeffB 1 ω) * Complex.sin ω =
        (1 / 2 : ℂ) * (Complex.cot ω ^ 2 + (Complex.sin ω)⁻¹ ^ 2) +
          (3 / 2 : ℂ) * Complex.cot ω / ω - (109 / 6 : ℂ) / ω ^ 2 := by
    have h10 : temmeAlpha 1 0 = 0 := temmeAlpha_eq_zero_of_lt (by decide : 2 * 0 < 1)
    rw [coeffB_def, swappedCoeffB_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [temmeAlpha_0_1, temmeAlpha_1_1, temmeAlpha_2_1, h10, temmeAlpha_1_2,
      Complex.cscSeries_three hω_dom, Complex.cscSeries_one hω_dom]
    push_cast
    field_simp [hsin_ne, hω_ne]
    ring
  have hmain_val :
      (1 / 2 : ℂ) * (Complex.cot ω ^ 2 + (Complex.sin ω)⁻¹ ^ 2) =
        (((1 - Real.sinh (1 / 84 : ℝ) ^ 2) / (2 * Real.cosh (1 / 84 : ℝ) ^ 2) : ℝ) : ℂ) := by
    rw [hcot_ω, hsin_ω]
    have hcs : (Real.cosh (1 / 84 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
    calc
      (1 / 2 : ℂ) * (((Real.sinh (1 / 84 : ℝ) : ℂ) / (Real.cosh (1 / 84 : ℝ) : ℂ) * I) ^ 2 +
          ((Real.cosh (1 / 84 : ℝ) : ℂ)⁻¹) ^ 2)
          = (1 / 2 : ℂ) *
              (-(Real.sinh (1 / 84 : ℝ) : ℂ) ^ 2 / (Real.cosh (1 / 84 : ℝ) : ℂ) ^ 2 +
                1 / (Real.cosh (1 / 84 : ℝ) : ℂ) ^ 2) := by
            rw [mul_pow, Complex.I_sq, div_pow, inv_pow, one_div]
            ring
      _ = (((1 - Real.sinh (1 / 84 : ℝ) ^ 2) / (2 * Real.cosh (1 / 84 : ℝ) ^ 2) : ℝ) : ℂ) := by
            push_cast
            field_simp [hcs]
            ring
  have hexp_ge_one : 1 ≤ Real.exp (1 / 84 : ℝ) := Real.one_le_exp (by norm_num)
  have hexp_inv : Real.exp (-(1 / 84 : ℝ)) = (Real.exp (1 / 84 : ℝ))⁻¹ := Real.exp_neg _
  have hexp_mul : Real.exp (1 / 84 : ℝ) * (Real.exp (1 / 84 : ℝ))⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.exp_pos _).ne'
  have hsinh_nn : 0 ≤ Real.sinh (1 / 84 : ℝ) := by
    rw [Real.sinh_eq, hexp_inv]
    have hinv_le : (Real.exp (1 / 84 : ℝ))⁻¹ ≤ 1 :=
      (inv_le_one_iff₀).mpr (Or.inr hexp_ge_one)
    linarith
  have hsinh_le := sinh_1_div_84_le
  have hcosh_ge : 1 ≤ Real.cosh (1 / 84 : ℝ) := by
    rw [Real.cosh_eq, hexp_inv]
    nlinarith [sq_nonneg (Real.exp (1 / 84 : ℝ) - 1), hexp_mul]
  have hcosh_le := cosh_1_div_84_le
  have hmain_norm :
      (2 / 5 : ℝ) < ‖(1 / 2 : ℂ) * (Complex.cot ω ^ 2 + (Complex.sin ω)⁻¹ ^ 2)‖ := by
    rw [hmain_val, Complex.norm_real, Real.norm_of_nonneg (by
      refine div_nonneg ?_ (by positivity)
      nlinarith)]
    rw [lt_div_iff₀ (by positivity)]
    have hs2 : Real.sinh (1 / 84 : ℝ) ^ 2 ≤ (1 / 40 : ℝ) ^ 2 := by nlinarith
    have hc2 : Real.cosh (1 / 84 : ℝ) ^ 2 ≤ (167 / 166 : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hω_norm : (30 : ℝ) ≤ ‖ω‖ := by
    have hre := Complex.re_le_norm ω
    have hpi := Real.pi_gt_three
    rw [hω_re] at hre
    dsimp [x₀] at hre
    linarith
  have hcot_norm : ‖Complex.cot ω‖ ≤ 1 / 40 := by
    rw [hcot_ω, norm_mul, Complex.norm_I, mul_one,
      show (Real.sinh (1 / 84 : ℝ) : ℂ) / (Real.cosh (1 / 84 : ℝ) : ℂ) =
        ((Real.sinh (1 / 84 : ℝ) / Real.cosh (1 / 84 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (div_nonneg hsinh_nn (Real.cosh_pos _).le)]
    exact (div_le_self hsinh_nn hcosh_ge).trans hsinh_le
  have hterm1_norm : ‖(3 / 2 : ℂ) * Complex.cot ω / ω‖ ≤ 1 / 800 := by
    rw [norm_div, norm_mul, show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num,
      Complex.norm_of_nonneg (by norm_num)]
    calc
      3 / 2 * ‖Complex.cot ω‖ / ‖ω‖ ≤ 3 / 2 * (1 / 40) / 30 :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hcot_norm (by norm_num))
          (by norm_num) hω_norm
      _ = 1 / 800 := by norm_num
  have hterm2_norm : ‖(109 / 6 : ℂ) / ω ^ 2‖ ≤ 109 / 5400 := by
    rw [norm_div, show (109 / 6 : ℂ) = ((109 / 6 : ℝ) : ℂ) by norm_num,
      Complex.norm_of_nonneg (by norm_num), norm_pow]
    calc
      (109 / 6 : ℝ) / ‖ω‖ ^ 2 ≤ (109 / 6 : ℝ) / 30 ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num)
          (pow_le_pow_left₀ (by norm_num) hω_norm 2)
      _ = 109 / 5400 := by norm_num
  have hprod_pos : 0 < ‖(coeffB 1 ω - swappedCoeffB 1 ω) * Complex.sin ω‖ := by
    let A := (1 / 2 : ℂ) * (Complex.cot ω ^ 2 + (Complex.sin ω)⁻¹ ^ 2)
    let B := (3 / 2 : ℂ) * Complex.cot ω / ω
    let C := (109 / 6 : ℂ) / ω ^ 2
    have htri1 : ‖A + B‖ - ‖C‖ ≤ ‖(A + B) - C‖ := norm_sub_norm_le (A + B) C
    have htri2 : ‖A‖ - ‖B‖ ≤ ‖A + B‖ := by
      simpa [sub_neg_eq_add, norm_neg] using norm_sub_norm_le A (-B)
    have hpos : (0 : ℝ) < ‖A‖ - ‖B‖ - ‖C‖ := by
      linarith only [hmain_norm, hterm1_norm, hterm2_norm]
    rw [hdiff_eq]
    calc
      (0 : ℝ) < ‖A‖ - ‖B‖ - ‖C‖ := hpos
      _ ≤ ‖A + B‖ - ‖C‖ := sub_le_sub_right htri2 _
      _ ≤ ‖A + B - C‖ := htri1
  intro heq
  rw [← heq, sub_self, zero_mul, norm_zero] at hprod_pos
  exact hprod_pos.false

/-- Explicit trigonometric evaluation of `coeffB 1 (omega t)` via the cosecant series. -/
theorem coeffB_one_omega_eq (t : ℝ) :
    coeffB 1 (omega t) = (Complex.sin (omega t))⁻¹ *
      ((1 / 2 : ℂ) * (Complex.cot (omega t) ^ 2 + (Complex.sin (omega t))⁻¹ ^ 2) -
        (1 / 2 : ℂ) * Complex.cot (omega t) / omega t - (1 / 6 : ℂ) / omega t ^ 2) := by
  have hω_dom := omega_div_pi_mem_integerComplement t
  have hsin := sin_omega_ne_zero t
  have hω := omega_ne_zero t
  rw [coeffB_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [temmeAlpha_0_1, temmeAlpha_1_1, temmeAlpha_2_1,
    Complex.cscSeries_three hω_dom, Complex.cscSeries_two hω_dom, Complex.cscSeries_one hω_dom]
  push_cast
  field_simp [hsin, hω]
  ring

/-- Counterexample showing that replacing the denominator exponent `(omega 1) ^ r` by
`(omega 1) ^ 1` in the trigonometric expansion of `Complex.cscSeries 2 (omega 1)` yields an
unequal value. -/
theorem cscSeries_two_ne_printed_line183 :
    Complex.cscSeries (1 + 1) (omega 1) ≠
      (Complex.sin (omega 1))⁻¹ / ((1 : ℕ).factorial : ℂ) *
        ∑ r ∈ Finset.range 2,
          Complex.evalBivariateIntPoly (Complex.cscSeriesCoeffPoly r 1)
            (Complex.cot (omega 1)) (Complex.sin (omega 1))⁻¹ / (omega 1) ^ 1 := by
  have hω_dom := omega_div_pi_mem_integerComplement 1
  have hsin := sin_omega_ne_zero 1
  have hω := omega_ne_zero 1
  have hω_im := im_omega_neg 1
  have hω_ne_one : omega 1 ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    rw [Complex.one_im] at him
    exact hω_im.ne him
  have hcot_ne_zero : Complex.cot (omega 1) ≠ 0 := by
    rw [Complex.cot_eq_cos_div_sin, div_ne_zero_iff]
    refine ⟨?_, hsin⟩
    intro hcos
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
    have him := congrArg Complex.im hk
    have hreal_im : ((2 * (k : ℂ) + 1) * (Real.pi : ℂ) / 2).im = 0 := by
      have hcast : (2 * (k : ℂ) + 1) * (Real.pi : ℂ) / 2 =
          (((2 * (k : ℝ) + 1) * Real.pi / 2 : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.ofReal_im]
    rw [hreal_im] at him
    exact hω_im.ne him
  rw [Complex.cscSeries_two hω_dom, Finset.sum_range_succ, Finset.sum_range_one,
    Complex.cscSeriesCoeffPoly_zero_one, Complex.cscSeriesCoeffPoly_one_one,
    Complex.evalBivariateIntPoly_X, Complex.evalBivariateIntPoly_one]
  simp only [Nat.factorial_one, Nat.cast_one, div_one, pow_one]
  intro heq
  have hcancel : Complex.cot (omega 1) + 1 / omega 1 =
      Complex.cot (omega 1) / omega 1 + 1 / omega 1 :=
    mul_left_cancel₀ (inv_ne_zero hsin) heq
  have hcot_eq : Complex.cot (omega 1) * (1 - (omega 1)⁻¹) = 0 := by
    have hsub : Complex.cot (omega 1) - Complex.cot (omega 1) / omega 1 = 0 := by
      linear_combination hcancel
    simpa [div_eq_mul_inv, mul_sub] using hsub
  rcases mul_eq_zero.mp hcot_eq with hc | ho
  · exact hcot_ne_zero hc
  · apply hω_ne_one
    have hinv : (omega 1)⁻¹ = 1 := by linear_combination -ho
    rw [← inv_inv (omega 1), hinv, inv_one]

/-- Exact finite trigonometric-polynomial expansion of `Complex.cscSeries (k + 1) (omega t)` with
denominator `(omega t) ^ r` on each `r`-th summand. -/
theorem cscSeries_succ_omega_eq_sum (k : ℕ) (t : ℝ) :
    Complex.cscSeries (k + 1) (omega t) =
      ((Complex.sin (omega t))⁻¹ / (k.factorial : ℂ)) *
        ∑ r ∈ Finset.range (k + 1),
          Complex.evalBivariateIntPoly (Complex.cscSeriesCoeffPoly r k)
            (Complex.cot (omega t)) (Complex.sin (omega t))⁻¹ / (omega t) ^ r :=
  Complex.cscSeries_succ_eq_sum k (omega_div_pi_mem_integerComplement t)

/-- Witness showing `2 ^ (-2 * 1 - 1) ≠ 2 ^ (-2 * 1 - 1 / 2)`. -/
theorem rpow_decay_two_ne :
    (2 : ℝ) ^ (-2 * (1 : ℝ) - 1) ≠ (2 : ℝ) ^ (-2 * (1 : ℝ) - 1 / 2) := by
  have hlt : (2 : ℝ) ^ (-2 * (1 : ℝ) - 1) < (2 : ℝ) ^ (-2 * (1 : ℝ) - 1 / 2) :=
    (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ) < 2)) (by norm_num)
  exact hlt.ne

/-- The ratio of the true scaling `(4π K^2)^(-m - 1/2)` to `K^(-2m - 1/2)` vanishes like
`O(K^(-1/2))` as `K → +∞`. -/
theorem tendsto_decay_ratio_atTop (m : ℕ) :
    Tendsto
      (fun K : ℝ ↦ (4 * Real.pi * K ^ 2) ^ (-(m : ℝ) - 1 / 2) / K ^ (-2 * (m : ℝ) - 1 / 2))
      atTop (𝓝 0) := by
  have h0 : Tendsto (fun K : ℝ ↦ (4 * Real.pi) ^ (-(m : ℝ) - 1 / 2) * K ^ (-(1 / 2 : ℝ)))
      atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
      ((4 * Real.pi) ^ (-(m : ℝ) - 1 / 2))
  refine h0.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with K hK
  rw [decay_scale_eq m hK, mul_div_assoc, ← Real.rpow_sub hK]
  congr 2
  ring

/-- Reflected main-sum variant omitting the minus sign inside `modifiedErfc` in the first sum. -/
def printedTruncatedMainSumRHS (m K : ℕ) (t : ℝ) : ℝ :=
  (Complex.exp (I * (RiemannSiegel.theta t : ℂ)) *
    (∑ n ∈ Finset.Icc 1 (cutOffN t),
      (n : ℂ) ^ (-critS t) *
        (2 - Complex.modifiedErfc m
          ((1 / 2 : ℂ) * temmeEta (lambdaParam t n) * Complex.sqrt (critS t))) +
      ∑ n ∈ Finset.Icc (cutOffN t + 1) (cutOffN t + K),
        (n : ℂ) ^ (-critS t) *
          Complex.modifiedErfc m
            ((1 / 2 : ℂ) * temmeEta (lambdaParam t n) * Complex.sqrt (critS t)))).re

/-- Definitional unfolding lemma for `printedTruncatedMainSumRHS`. -/
theorem printedTruncatedMainSumRHS_def (m K : ℕ) (t : ℝ) :
    printedTruncatedMainSumRHS m K t =
      (Complex.exp (I * (RiemannSiegel.theta t : ℂ)) *
        (∑ n ∈ Finset.Icc 1 (cutOffN t),
          (n : ℂ) ^ (-critS t) *
            (2 - Complex.modifiedErfc m
              ((1 / 2 : ℂ) * temmeEta (lambdaParam t n) * Complex.sqrt (critS t))) +
          ∑ n ∈ Finset.Icc (cutOffN t + 1) (cutOffN t + K),
            (n : ℂ) ^ (-critS t) *
              Complex.modifiedErfc m
                ((1 / 2 : ℂ) * temmeEta (lambdaParam t n) * Complex.sqrt (critS t)))).re :=
  rfl

private lemma cutOffN_eq_one_of_mem_Icc_21_25 {t : ℝ} (ht : t ∈ Set.Icc (21 : ℝ) 25) :
    cutOffN t = 1 := by
  refine cutOffN_eq_of_bounds ?_ ?_
  · rw [le_div_iff₀ (by positivity)]
    have hpi := Real.pi_lt_d4
    push_cast
    nlinarith [ht.1]
  · rw [div_lt_iff₀ (by positivity)]
    have hpi := Real.pi_gt_d4
    push_cast
    nlinarith [ht.2]

private lemma theta_21_lt_pi : RiemannSiegel.theta 21 < Real.pi := by
  have hbd := RiemannSiegel.abs_theta_sub_asymp_le (t := 21) (by norm_num)
  have hpi := Real.pi_gt_three
  have hexp := Real.exp_one_gt_d9
  have harg_pos : 0 < (21 : ℝ) / (2 * Real.pi * Real.exp 1) := by positivity
  have hlog_le := Real.log_le_sub_one_of_pos harg_pos
  have hden : (16.2 : ℝ) < 2 * Real.pi * Real.exp 1 := by nlinarith
  have hfrac : (21 : ℝ) / (2 * Real.pi * Real.exp 1) < 35 / 27 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hup := (abs_sub_le_iff.mp hbd).1
  linarith

private lemma pi_lt_theta_25 : Real.pi < RiemannSiegel.theta 25 := by
  have hbd := RiemannSiegel.abs_theta_sub_asymp_le (t := 25) (by norm_num)
  have hpi := Real.pi_lt_d4
  have hexp := Real.exp_one_lt_d9
  have harg_pos : 0 < (25 : ℝ) / (2 * Real.pi * Real.exp 1) := by positivity
  have hlog_ge := Real.one_sub_inv_le_log_of_pos harg_pos
  have hden : 2 * Real.pi * Real.exp 1 < (17.1 : ℝ) := by
    nlinarith [Real.pi_pos, Real.exp_pos 1]
  have hinv_le : ((25 : ℝ) / (2 * Real.pi * Real.exp 1))⁻¹ < 17.1 / 25 := by
    rw [inv_div, div_lt_div_iff_of_pos_right (by norm_num)]
    exact hden
  have hlo := (abs_sub_le_iff.mp hbd).2
  linarith

private lemma wedge_mul_bounds {a b : ℂ} {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hprod : c₁ * c₂ < 1) (ha_re : 0 < a.re) (ha_im : |a.im| ≤ c₁ * a.re)
    (hb_re : 0 < b.re) (hb_im : |b.im| ≤ c₂ * b.re) :
    0 < (a * b).re ∧ |(a * b).im| ≤ ((c₁ + c₂) / (1 - c₁ * c₂)) * (a * b).re := by
  have hre : (1 - c₁ * c₂) * (a.re * b.re) ≤ (a * b).re := by
    rw [Complex.mul_re]
    have him : a.im * b.im ≤ (c₁ * a.re) * (c₂ * b.re) := by
      have h1 : a.im * b.im ≤ |a.im * b.im| := le_abs_self _
      rw [abs_mul] at h1
      exact h1.trans (mul_le_mul ha_im hb_im (abs_nonneg _) (mul_nonneg hc₁ ha_re.le))
    linarith
  have hre_pos : 0 < (a * b).re := lt_of_lt_of_le (mul_pos (sub_pos.mpr hprod)
    (mul_pos ha_re hb_re)) hre
  refine ⟨hre_pos, ?_⟩
  have him : |(a * b).im| ≤ (c₁ + c₂) * (a.re * b.re) := by
    rw [Complex.mul_im]
    calc
      |a.re * b.im + a.im * b.re| ≤ |a.re * b.im| + |a.im * b.re| := abs_add_le _ _
      _ = a.re * |b.im| + |a.im| * b.re := by
          rw [abs_mul, abs_mul, abs_of_pos ha_re, abs_of_pos hb_re]
      _ ≤ a.re * (c₂ * b.re) + (c₁ * a.re) * b.re := by gcongr
      _ = (c₁ + c₂) * (a.re * b.re) := by ring
  calc
    |(a * b).im| ≤ (c₁ + c₂) * (a.re * b.re) := him
    _ = ((c₁ + c₂) / (1 - c₁ * c₂)) * ((1 - c₁ * c₂) * (a.re * b.re)) := by
        field_simp [(sub_pos.mpr hprod).ne']
    _ ≤ ((c₁ + c₂) / (1 - c₁ * c₂)) * (a * b).re :=
        mul_le_mul_of_nonneg_left hre (div_nonneg (add_nonneg hc₁ hc₂) (sub_pos.mpr hprod).le)

private lemma wedge_div_bounds {a b : ℂ} {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hprod : c₁ * c₂ < 1) (ha_re : 0 < a.re) (ha_im : |a.im| ≤ c₁ * a.re)
    (hb_re : 0 < b.re) (hb_im : |b.im| ≤ c₂ * b.re) :
    0 < (a / b).re ∧ |(a / b).im| ≤ ((c₁ + c₂) / (1 - c₁ * c₂)) * (a / b).re := by
  have hb_ne : b ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hb_re; exact hb_re.false
  have hd : 0 < Complex.normSq b := Complex.normSq_pos.mpr hb_ne
  have hre_eq : (a / b).re = (a.re * b.re + a.im * b.im) / Complex.normSq b := by
    rw [div_eq_mul_inv, Complex.mul_re, Complex.inv_re, Complex.inv_im]
    ring
  have him_eq : (a / b).im = (a.im * b.re - a.re * b.im) / Complex.normSq b := by
    rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_re, Complex.inv_im]
    ring
  have hre : (1 - c₁ * c₂) * (a.re * b.re) / Complex.normSq b ≤ (a / b).re := by
    rw [hre_eq]
    refine div_le_div_of_nonneg_right ?_ hd.le
    have him : -(a.im * b.im) ≤ (c₁ * a.re) * (c₂ * b.re) := by
      have h1 : -(a.im * b.im) ≤ |a.im * b.im| := neg_le_abs _
      rw [abs_mul] at h1
      exact h1.trans (mul_le_mul ha_im hb_im (abs_nonneg _) (mul_nonneg hc₁ ha_re.le))
    linarith
  have hre_pos : 0 < (a / b).re := lt_of_lt_of_le (div_pos (mul_pos (sub_pos.mpr hprod)
    (mul_pos ha_re hb_re)) hd) hre
  refine ⟨hre_pos, ?_⟩
  have him : |(a / b).im| ≤ (c₁ + c₂) * (a.re * b.re) / Complex.normSq b := by
    rw [him_eq, abs_div, abs_of_pos hd]
    refine div_le_div_of_nonneg_right ?_ hd.le
    calc
      |a.im * b.re - a.re * b.im| ≤ |a.im * b.re| + |a.re * b.im| := abs_sub _ _
      _ = |a.im| * b.re + a.re * |b.im| := by
          rw [abs_mul, abs_mul, abs_of_pos ha_re, abs_of_pos hb_re]
      _ ≤ (c₁ * a.re) * b.re + a.re * (c₂ * b.re) := by gcongr
      _ = (c₁ + c₂) * (a.re * b.re) := by ring
  calc
    |(a / b).im| ≤ (c₁ + c₂) * (a.re * b.re) / Complex.normSq b := him
    _ = ((c₁ + c₂) / (1 - c₁ * c₂)) * ((1 - c₁ * c₂) * (a.re * b.re) / Complex.normSq b) := by
        field_simp [(sub_pos.mpr hprod).ne']
    _ ≤ ((c₁ + c₂) / (1 - c₁ * c₂)) * (a / b).re :=
        mul_le_mul_of_nonneg_left hre (div_nonneg (add_nonneg hc₁ hc₂) (sub_pos.mpr hprod).le)

private lemma sqrt_wedge_bounds {g : ℂ} {c : ℝ} (hc : 0 ≤ c) (hg_re : 0 < g.re)
    (hg_im : |g.im| ≤ c * g.re) :
    0 < (Complex.sqrt g).re ∧ |(Complex.sqrt g).im| ≤ (c / 2) * (Complex.sqrt g).re := by
  let r := Complex.sqrt g
  have hr_re : 0 < r.re := (Complex.sqrt_re_pos_iff g).mpr
    (Complex.mem_slitPlane_iff.mpr (Or.inl hg_re))
  have hsq : r ^ 2 = g := Complex.sq_sqrt g
  have hre_sq : g.re = r.re ^ 2 - r.im ^ 2 := by
    rw [← hsq, pow_two, Complex.mul_re]
    ring
  have him_sq : g.im = 2 * r.re * r.im := by
    rw [← hsq, pow_two, Complex.mul_im]
    ring
  have him_bd : 2 * r.re * |r.im| ≤ c * r.re ^ 2 := by
    calc
      2 * r.re * |r.im| = |2 * r.re * r.im| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hr_re]
      _ = |g.im| := by rw [him_sq]
      _ ≤ c * g.re := hg_im
      _ = c * (r.re ^ 2 - r.im ^ 2) := by rw [hre_sq]
      _ ≤ c * r.re ^ 2 := mul_le_mul_of_nonneg_left (by linarith [sq_nonneg r.im]) hc
  refine ⟨hr_re, ?_⟩
  nlinarith [hr_re]

private lemma arg_pos_of_re_pos_of_im_pos {z : ℂ} (hre : 0 < z.re) (him : 0 < z.im) :
    0 < z.arg := by
  have hlt := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))
  by_contra! hle
  have hsin_le : Real.sin z.arg ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (by linarith [Real.pi_pos])
  have hnz : z ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hre; exact hre.false
  have hsin_pos : 0 < Real.sin z.arg := by
    rw [Complex.sin_arg]
    exact div_pos him (norm_pos_iff.mpr hnz)
  linarith

/-- Witness on `[21, 25]` showing that omitting the minus sign inside `modifiedErfc` in the
first sum of the reflected main sum produces a value distinct from `truncatedMainSum 1 0 t`. -/
theorem exists_truncatedMainSum_ne_printedRHS :
    ∃ t ∈ Set.Icc (21 : ℝ) 25, 0 < t ∧
      truncatedMainSum 1 0 t ≠ printedTruncatedMainSumRHS 1 0 t := by
  have hle : (21 : ℝ) ≤ 25 := by norm_num
  have hmem : Real.pi ∈ Set.Icc (RiemannSiegel.theta 21) (RiemannSiegel.theta 25) :=
    ⟨theta_21_lt_pi.le, pi_lt_theta_25.le⟩
  obtain ⟨t, ht_mem, htheta⟩ := intermediate_value_Icc hle
    RiemannSiegel.continuous_theta.continuousOn hmem
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht_mem.1
  refine ⟨t, ht_mem, ht_pos, ?_⟩
  have hcut : cutOffN t = 1 := cutOffN_eq_one_of_mem_Icc_21_25 ht_mem
  let s : ℂ := critS t
  let lam : ℂ := lambdaParam t 1
  let w : ℂ := -((1 / 2 : ℂ) * temmeEta lam * Complex.sqrt s)
  have hs_norm_ge : 21 ≤ ‖s‖ := by
    have h := Complex.abs_im_le_norm s
    rw [show s.im = t by simp [s], abs_of_pos ht_pos] at h
    exact ht_mem.1.trans h
  have hlam_norm : ‖lam‖ ≤ 3 / 10 := by
    dsimp [lam]
    rw [lambdaParam_def]
    simp only [Nat.cast_one, one_pow, mul_one]
    rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hpi := Real.pi_lt_d4
    calc
      2 * Real.pi / ‖s‖ ≤ 2 * 3.1416 / 21 :=
        div_le_div₀ (by positivity) (by linarith) (by norm_num) hs_norm_ge
      _ ≤ 3 / 10 := by norm_num
  have hlam_norm_pos : 0 < ‖lam‖ := norm_pos_iff.mpr (lambdaParam_ne_zero t le_rfl)
  have hlam_ne0 : lam ≠ 0 := norm_pos_iff.mp hlam_norm_pos
  have hlam_eq :
      lam = ((2 * Real.pi * t / (1 / 4 + t ^ 2) : ℝ) : ℂ) +
        ((Real.pi / (1 / 4 + t ^ 2) : ℝ) : ℂ) * I := by
    dsimp [lam]
    rw [lambdaParam_def]
    simp only [Nat.cast_one, one_pow, mul_one]
    symm
    rw [eq_div_iff (critS_ne_zero t), critS_def]
    let a : ℝ := 2 * Real.pi * t / (1 / 4 + t ^ 2)
    let b : ℝ := Real.pi / (1 / 4 + t ^ 2)
    have hre_alg : a * (1 / 2) - b * t = 0 := by
      dsimp [a, b]
      field_simp [(by positivity : 1 / 4 + t ^ 2 ≠ 0)]
      ring
    have him_alg : a * t + b * (1 / 2) = 2 * Real.pi := by
      dsimp [a, b]
      field_simp [(by positivity : 1 / 4 + t ^ 2 ≠ 0)]
      ring
    calc
      ((a : ℂ) + (b : ℂ) * I) * (1 / 2 + (t : ℂ) * I)
          = (a : ℂ) * (1 / 2 : ℂ) + (b : ℂ) * (t : ℂ) * I ^ 2 +
              ((a : ℂ) * (t : ℂ) + (b : ℂ) * (1 / 2 : ℂ)) * I := by ring
      _ = ((a * (1 / 2) - b * t : ℝ) : ℂ) + ((a * t + b * (1 / 2) : ℝ) : ℂ) * I := by
          rw [Complex.I_sq]
          push_cast
          ring
      _ = 2 * (Real.pi : ℂ) * I := by
          rw [hre_alg, him_alg]
          push_cast
          ring
  have hlam_re : lam.re = 2 * Real.pi * t / (1 / 4 + t ^ 2) := by
    rw [hlam_eq, Complex.add_re, Complex.mul_I_re, Complex.ofReal_re, Complex.ofReal_im,
      neg_zero, add_zero]
  have hlam_im : lam.im = Real.pi / (1 / 4 + t ^ 2) := by
    rw [hlam_eq, Complex.add_im, Complex.mul_I_im, Complex.ofReal_im, Complex.ofReal_re,
      zero_add]
  have hlam_re_pos : 0 < lam.re := by
    rw [hlam_re]
    positivity
  have hlam_im_pos : 0 < lam.im := im_lambdaParam_pos t le_rfl
  have hlam_im_le : lam.im ≤ 1 / 100 := by
    rw [hlam_im, div_le_iff₀ (by positivity)]
    have hpi := Real.pi_lt_d4
    have hden : 441 < 1 / 4 + t ^ 2 := by nlinarith [ht_mem.1]
    nlinarith
  have hlam_im_div_re : lam.im / lam.re = 1 / (2 * t) := by
    rw [hlam_re, hlam_im]
    field_simp [ht_pos.ne', Real.pi_ne_zero, (by positivity : 1 / 4 + t ^ 2 ≠ 0)]
  have hlam_arg_pos : 0 < lam.arg := arg_pos_of_re_pos_of_im_pos hlam_re_pos hlam_im_pos
  have hlam_arg_lt : lam.arg < Real.pi / 2 :=
    (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hlam_re_pos))).2
  have hlam_arg_le : lam.arg ≤ 1 / 42 := by
    have htan : Real.tan lam.arg = lam.im / lam.re := by
      rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hlam_ne0]
      field_simp [hlam_norm_pos.ne']
    have hle := Real.le_tan hlam_arg_pos.le hlam_arg_lt
    rw [htan, hlam_im_div_re] at hle
    calc
      lam.arg ≤ 1 / (2 * t) := hle
      _ ≤ 1 / (2 * 21) :=
          div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith [ht_mem.1])
      _ = 1 / 42 := by norm_num
  have hlog_norm_le : Real.log ‖lam‖ ≤ -(1.2039 : ℝ) := by
    have h1 : Real.log ‖lam‖ ≤ Real.log (3 / 10 : ℝ) :=
      Real.log_le_log hlam_norm_pos hlam_norm
    have hlog10 : Real.log 10 = Real.log 2 + Real.log 5 := Real.log_ten_eq
    have h2 := Real.log_two_gt_d9
    have h3 := Real.log_three_lt_d9
    have h5 := Real.log_five_gt_d9
    have hlog310 : Real.log (3 / 10 : ℝ) = Real.log 3 - (Real.log 2 + Real.log 5) := by
      rw [← hlog10, Real.log_div (by norm_num) (by norm_num)]
    linarith
  have hw_re_pos : 0 < w.re := by
    have hlam_ne1 : lam ≠ 1 := lambdaParam_ne_one t 1
    let u : ℂ := 1 - lam
    let num : ℂ := lam - 1 - Complex.log lam
    let g : ℂ := 2 * num / (lam - 1) ^ 2
    have hw_eq : w = (1 / 2 : ℂ) * (u * Complex.sqrt g * Complex.sqrt s) := by
      dsimp [w, u, num, g]
      rw [temmeEta_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hlam_ne1)]
      ring
    have hu_re : 7 / 10 ≤ u.re := by
      have hle := Complex.re_le_norm lam
      dsimp [u]
      linarith
    have hu_im : |u.im| ≤ (1 / 20 : ℝ) * u.re := by
      have him : u.im = -lam.im := by simp [u]
      rw [him, abs_neg, abs_of_pos hlam_im_pos]
      linarith [hlam_im_le, hu_re]
    have hu2_re : 0 < (u ^ 2).re ∧ |(u ^ 2).im| ≤ (1 / 8 : ℝ) * (u ^ 2).re := by
      have h := wedge_mul_bounds (a := u) (b := u) (c₁ := 1 / 20) (c₂ := 1 / 20)
        (by norm_num) (by norm_num) (by norm_num) (by linarith) hu_im (by linarith) hu_im
      have him_coeff : (1 / 20 + 1 / 20) / (1 - (1 / 20) * (1 / 20)) ≤ (1 / 8 : ℝ) := by norm_num
      rw [← pow_two] at h
      exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right him_coeff h.1.le)⟩
    have hnum_re : 1 / 5 ≤ num.re := by
      simp only [num, Complex.sub_re, Complex.one_re, Complex.log_re]
      linarith
    have hnum_im : |num.im| ≤ (1 / 5 : ℝ) * num.re := by
      have him_eq : num.im = lam.im - lam.arg := by
        simp [num, Complex.log_im]
      rw [him_eq]
      have h1 : |lam.im - lam.arg| ≤ lam.im + lam.arg := by
        calc
          |lam.im - lam.arg| ≤ |lam.im| + |lam.arg| := abs_sub _ _
          _ = lam.im + lam.arg := by rw [abs_of_pos hlam_im_pos, abs_of_pos hlam_arg_pos]
      linarith [h1, hnum_re, hlam_im_le, hlam_arg_le]
    have hg_bd : 0 < g.re ∧ |g.im| ≤ (1 / 3 : ℝ) * g.re := by
      have hu2_eq : (lam - 1) ^ 2 = u ^ 2 := by dsimp [u]; ring
      have h2num_re : 0 < (2 * num).re := by
        rw [show (2 : ℂ) * num = ((2 : ℝ) : ℂ) * num by norm_num, Complex.re_ofReal_mul]
        linarith
      have h2num_im : |(2 * num).im| ≤ (1 / 5 : ℝ) * (2 * num).re := by
        rw [show (2 : ℂ) * num = ((2 : ℝ) : ℂ) * num by norm_num, Complex.im_ofReal_mul,
          Complex.re_ofReal_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        nlinarith
      have h := wedge_div_bounds (a := 2 * num) (b := u ^ 2) (c₁ := 1 / 5) (c₂ := 1 / 8)
        (by norm_num) (by norm_num) (by norm_num) h2num_re h2num_im hu2_re.1 hu2_re.2
      rw [← hu2_eq] at h
      have hc_eq : (1 / 5 + 1 / 8) / (1 - (1 / 5) * (1 / 8)) = (1 / 3 : ℝ) := by norm_num
      rwa [hc_eq] at h
    have hr_bd := sqrt_wedge_bounds (by norm_num : (0 : ℝ) ≤ 1 / 3) hg_bd.1 hg_bd.2
    have hA_bd : 0 < (u * Complex.sqrt g).re ∧
        |(u * Complex.sqrt g).im| ≤ (1 / 2 : ℝ) * (u * Complex.sqrt g).re := by
      have h := wedge_mul_bounds (a := u) (b := Complex.sqrt g) (c₁ := 1 / 20) (c₂ := (1 / 3) / 2)
        (by norm_num) (by norm_num) (by norm_num) (by linarith) hu_im hr_bd.1 hr_bd.2
      have hle_c : (1 / 20 + (1 / 3) / 2) / (1 - (1 / 20) * ((1 / 3) / 2)) ≤ (1 / 2 : ℝ) := by
        norm_num
      exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right hle_c h.1.le)⟩
    have hB_re : 0 < (Complex.sqrt s).re :=
      (Complex.sqrt_re_pos_iff s).mpr (critS_mem_slitPlane t)
    have hB_im : |(Complex.sqrt s).im| ≤ 1 * (Complex.sqrt s).re := by
      have hsq : Complex.sqrt s ^ 2 = s := Complex.sq_sqrt s
      have hre_sq : (Complex.sqrt s).re ^ 2 - (Complex.sqrt s).im ^ 2 = 1 / 2 := by
        have h := congrArg Complex.re hsq
        rw [pow_two, Complex.mul_re] at h
        simpa [s, pow_two] using h
      have him_sq : (Complex.sqrt s).im ^ 2 < (Complex.sqrt s).re ^ 2 := by linarith
      rw [one_mul]
      nlinarith [hB_re, abs_nonneg (Complex.sqrt s).im, sq_abs (Complex.sqrt s).im]
    have hAB := wedge_mul_bounds (a := u * Complex.sqrt g) (b := Complex.sqrt s)
      (c₁ := 1 / 2) (c₂ := 1) (by norm_num) (by norm_num) (by norm_num)
      hA_bd.1 hA_bd.2 hB_re hB_im
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hw_eq, hhalf, Complex.re_ofReal_mul]
    exact mul_pos (by norm_num) hAB.1
  have hw_sq_eq : w ^ 2 = (Real.pi : ℂ) * I - (1 / 2 : ℂ) * s -
      (1 / 2 : ℂ) * s * Complex.log lam := by
    have hs_sq := Complex.sq_sqrt s
    have hprod_s : (1 / 2 : ℂ) * s * lam = (Real.pi : ℂ) * I := by
      dsimp [lam]
      rw [lambdaParam_def]
      field_simp [critS_ne_zero t]
      ring
    calc
      w ^ 2 = (1 / 2 : ℂ) * s * (1 / 2 * temmeEta lam ^ 2) := by
          dsimp [w]
          calc
            (-((1 / 2 : ℂ) * temmeEta lam * Complex.sqrt s)) ^ 2
                = (1 / 4 : ℂ) * temmeEta lam ^ 2 * Complex.sqrt s ^ 2 := by ring
            _ = (1 / 4 : ℂ) * temmeEta lam ^ 2 * s := by rw [hs_sq]
            _ = (1 / 2 : ℂ) * s * (1 / 2 * temmeEta lam ^ 2) := by ring
      _ = (1 / 2 : ℂ) * s * (lam - 1 - Complex.log lam) := by rw [half_sq_temmeEta]
      _ = (1 / 2 : ℂ) * s * lam - (1 / 2 : ℂ) * s - (1 / 2 : ℂ) * s * Complex.log lam := by ring
      _ = (Real.pi : ℂ) * I - (1 / 2 : ℂ) * s - (1 / 2 : ℂ) * s * Complex.log lam := by
          rw [hprod_s]
  have hw_sq_re_pos : 0 < (w ^ 2).re := by
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    have hpi_re : ((Real.pi : ℂ) * I).re = 0 := by simp
    have hs_half_re : ((1 / 2 : ℂ) * s).re = 1 / 4 := by
      rw [hhalf, Complex.re_ofReal_mul, critS_re t]
      norm_num
    have hlog_mul_re : (s * Complex.log lam).re =
        1 / 2 * Real.log ‖lam‖ - t * lam.arg := by
      rw [Complex.mul_re, Complex.log_re, Complex.log_im, critS_re t, critS_im t]
    have hs_log_re : ((1 / 2 : ℂ) * s * Complex.log lam).re =
        1 / 4 * Real.log ‖lam‖ - t / 2 * lam.arg := by
      rw [mul_assoc, hhalf, Complex.re_ofReal_mul, hlog_mul_re]
      ring
    rw [hw_sq_eq, Complex.sub_re, Complex.sub_re, hpi_re, hs_half_re, hs_log_re]
    have harg_nonneg : 0 ≤ t / 2 * lam.arg := mul_nonneg (by linarith) hlam_arg_pos.le
    linarith
  have hw_sq_im_gt : 5 < (w ^ 2).im := by
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    have hpi_im : ((Real.pi : ℂ) * I).im = Real.pi := by simp
    have hs_half_im : ((1 / 2 : ℂ) * s).im = t / 2 := by
      rw [hhalf, Complex.im_ofReal_mul, critS_im t]
      ring
    have hlog_mul_im : (s * Complex.log lam).im =
        1 / 2 * lam.arg + t * Real.log ‖lam‖ := by
      rw [Complex.mul_im, Complex.log_re, Complex.log_im, critS_re t, critS_im t]
    have hs_log_im : ((1 / 2 : ℂ) * s * Complex.log lam).im =
        1 / 4 * lam.arg + t / 2 * Real.log ‖lam‖ := by
      rw [mul_assoc, hhalf, Complex.im_ofReal_mul, hlog_mul_im]
      ring
    rw [hw_sq_eq, Complex.sub_im, Complex.sub_im, hpi_im, hs_half_im, hs_log_im]
    have hpi := Real.pi_gt_three
    have ht1 : -(t / 2 * (1 + Real.log ‖lam‖)) ≥ (21 / 2 : ℝ) * (0.2039 : ℝ) := by
      have h1 : 1 + Real.log ‖lam‖ ≤ -(0.2039 : ℝ) := by linarith
      nlinarith [ht_mem.1]
    linarith
  have hw_re_sq_gt : 5 / 2 < w.re ^ 2 := by
    have hnorm_ge : 5 < ‖w ^ 2‖ := lt_of_lt_of_le hw_sq_im_gt (Complex.im_le_norm (w ^ 2))
    have hnorm_sq : ‖w ^ 2‖ = w.re ^ 2 + w.im ^ 2 := by
      rw [norm_pow, Complex.sq_norm, Complex.normSq_apply, pow_two, pow_two]
    have hre_sq : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by
      rw [pow_two, Complex.mul_re]
      ring
    linarith
  have hw_re_sqrt_pi_gt : 2 < w.re * Real.sqrt Real.pi := by
    have hsq : (2 : ℝ) ^ 2 < (w.re * Real.sqrt Real.pi) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]
      nlinarith [Real.pi_gt_three]
    nlinarith [mul_pos hw_re_pos (Real.sqrt_pos.mpr Real.pi_pos)]
  have hmod_lt_one : ‖Complex.modifiedErfc 1 w‖ < 1 := by
    rw [Complex.modifiedErfc_def, Finset.sum_range_one, pow_zero, one_mul,
      ascPochhammer_zero, Polynomial.eval_one, mul_zero, zero_add, pow_one,
      show Complex.exp (-w ^ 2) / Real.sqrt Real.pi * (1 / w) =
        Complex.exp (-w ^ 2) / (w * Real.sqrt Real.pi) by ring]
    have htri : ‖Complex.erfc w - Complex.exp (-w ^ 2) / (w * Real.sqrt Real.pi)‖ ≤
        ‖Complex.erfc w‖ + ‖Complex.exp (-w ^ 2) / (w * Real.sqrt Real.pi)‖ :=
      norm_sub_le _ _
    have herfc_lt := Complex.norm_erfc_lt_exp_div_of_re_pos hw_re_pos
    have hre_sq : (-w ^ 2).re = w.im ^ 2 - w.re ^ 2 := by
      rw [Complex.neg_re, pow_two, Complex.mul_re]
      ring
    have htail_le : ‖Complex.exp (-w ^ 2) / (w * Real.sqrt Real.pi)‖ ≤
        Real.exp (w.im ^ 2 - w.re ^ 2) / (w.re * Real.sqrt Real.pi) := by
      rw [norm_div, norm_mul, Complex.norm_exp, hre_sq,
        Complex.norm_of_nonneg (Real.sqrt_pos.mpr Real.pi_pos).le]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le
        (mul_pos hw_re_pos (Real.sqrt_pos.mpr Real.pi_pos))
        (mul_le_mul_of_nonneg_right (Complex.re_le_norm w) (Real.sqrt_pos.mpr Real.pi_pos).le)
    have hexp_le : Real.exp (w.im ^ 2 - w.re ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by
        rw [pow_two, Complex.mul_re]
        ring
      linarith
    have hsum_lt : ‖Complex.erfc w‖ + ‖Complex.exp (-w ^ 2) / (w * Real.sqrt Real.pi)‖ <
        2 * Real.exp (w.im ^ 2 - w.re ^ 2) / (w.re * Real.sqrt Real.pi) := by
      calc
        ‖Complex.erfc w‖ + ‖Complex.exp (-w ^ 2) / (w * Real.sqrt Real.pi)‖
            < Real.exp (w.im ^ 2 - w.re ^ 2) / (w.re * Real.sqrt Real.pi) +
                Real.exp (w.im ^ 2 - w.re ^ 2) / (w.re * Real.sqrt Real.pi) :=
              add_lt_add_of_lt_of_le herfc_lt htail_le
        _ = 2 * Real.exp (w.im ^ 2 - w.re ^ 2) / (w.re * Real.sqrt Real.pi) := by ring
    have hdiv_le : 2 * Real.exp (w.im ^ 2 - w.re ^ 2) / (w.re * Real.sqrt Real.pi) ≤ 1 := by
      rw [div_le_one (mul_pos hw_re_pos (Real.sqrt_pos.mpr Real.pi_pos))]
      linarith
    exact (htri.trans_lt hsum_lt).trans_le hdiv_le
  have hexp_theta : Complex.exp (I * (RiemannSiegel.theta t : ℂ)) = -1 := by
    rw [htheta, mul_comm, Complex.exp_pi_mul_I]
  rw [truncatedMainSum_def, printedTruncatedMainSumRHS_def, hcut, add_zero]
  simp only [Nat.reduceAdd, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Complex.one_cpow,
    one_mul]
  have hIcc_empty : Finset.Icc (1 + 1) (1 : ℕ) = ∅ :=
    Finset.Icc_eq_empty (by norm_num)
  rw [hIcc_empty, Finset.sum_empty, add_zero, hexp_theta]
  have hneg_w : Complex.modifiedErfc 1 ((1 / 2 : ℂ) * temmeEta lam * Complex.sqrt s) =
      2 - Complex.modifiedErfc 1 w := by
    rw [(Complex.modifiedErfc_neg 1 w).symm]
    simp [w]
  change (-1 * Complex.modifiedErfc 1 ((1 / 2 : ℂ) * temmeEta lam * Complex.sqrt s)).re ≠
    (-1 * (2 - Complex.modifiedErfc 1 ((1 / 2 : ℂ) * temmeEta lam * Complex.sqrt s))).re
  rw [hneg_w]
  simp only [neg_mul, one_mul, Complex.neg_re, Complex.sub_re, Complex.re_ofNat]
  have hre_lt : (Complex.modifiedErfc 1 w).re < 1 :=
    (Complex.re_le_norm _).trans_lt hmod_lt_one
  linarith

end Papers.arxiv_2203_07863

end
