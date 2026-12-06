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

public import Papers.arxiv_2208_02167.BSplineContinuity

import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerGenerating

/-!
# $\ell^1$-Fourier Means of B-Splines, Biorthogonality with $h_{n,d}$, and Moment Uniqueness

This module defines the $\ell^1$-Fourier mean $m_{n,d}(u)$ (`bsplineFourierMean`) of
the torus B-spline $\theta \mapsto M_{d-1}(u \mid \cos\theta_1, \ldots, \cos\theta_d)$ with respect
to its knots, establishes its Fourier-coefficient representation, compact support, pointwise
majorant by $m_{0,d}$, Lebesgue integrability, and continuity, proves the biorthogonality identity
$\int_{-1}^1 m_{n,d}(u) h_{n',d}(u)\,du = \delta_{n,n'}$, and deduces that `torusBSpline d u` is
$\ell^1$-invariant with individual Fourier coefficients equal to $m_{|\alpha|_1, d}(u)$.

We also prove that $\{h_{n,d} : n \in \mathbb{N}\}$ spans $\mathbb{R}[X]$ for every $d \ge 1$ and
deduce uniqueness on $(-1, 1)$ for integrable functions continuous on $(-1, 1)$ whose moments
against all $h_{l,d}$ agree.

## Main declarations

* `bsplineFourierMean`, `bsplineFourierMean_def`,
  `bsplineFourierMean_zero_dim`, `bsplineFourierMean_zero_eq_integral`,
  `bsplineFourierMean_eq_mean_fourierCoeff`: the $\ell^1$-Fourier mean $m_{n,d}$ and
  its identification with the average of the Fourier coefficients of `torusBSpline d u` over the
  $\ell^1$-sphere.
* `bsplineFourierMean_eq_zero_of_notMem_Ioo`,
  `bsplineFourierMean_zero_nonneg`, `abs_bsplineFourierMean_le`,
  `integrableOn_bsplineFourierMean`,
  `integrableOn_Icc_bsplineFourierMean`,
  `intervalIntegrable_bsplineFourierMean`,
  `integrable_bsplineFourierMean`: support in $(-1, 1)$, pointwise bound
  $|m_{n,d}(u)| \le m_{0,d}(u)$, and integrability in $u$.
* `integral_bsplineFourierMean_mul_hPoly`: biorthogonality of $\{m_{n,d}\}$ and
  $\{h_{n,d}\}$ on $[-1, 1]$.
* `mem_span_hPoly`,
  `integral_mul_polynomial_eq_of_integral_mul_hPoly_eq`,
  `eqOn_Ioo_of_integral_mul_hPoly_eq`: polynomial span of $\{h_{n,d}\}$ and
  moment-uniqueness on $(-1, 1)$.
* `continuous_bsplineFourierMean`, `continuousOn_bsplineFourierMean_two`,
  `continuousOn_bsplineFourierMean`, `torusFourierCoeffReal_torusBSpline`,
  `isL1Invariant_torusBSpline`, `l1FourierCoeff_torusBSpline`: continuity of $m_{n,d}$ and
  $\ell^1$-invariance of `torusBSpline d u` (`2 ≤ d`).

## Source correspondence

* `main.tex` (Section 1, lines 241–246; Section 3, lines 560–597):
  - $\ell^1$-invariance of $\theta \mapsto M_{d-1}(u \mid \cos\theta)$ and identification of its
    Fourier coefficients with $m_{|\alpha|_1, d}(u)$ (lines 241–246):
    `torusFourierCoeffReal_torusBSpline`, `isL1Invariant_torusBSpline`,
    `l1FourierCoeff_torusBSpline`.
  - Definition of $m_{n,d}$ and $\ell^1$-Fourier-mean remark (lines 564–572):
    `bsplineFourierMean`, `bsplineFourierMean_zero_eq_integral`,
    `bsplineFourierMean_eq_mean_fourierCoeff`,
    `bsplineFourierMean_eq_zero_of_notMem_Ioo`,
    `abs_bsplineFourierMean_le`, `integrable_bsplineFourierMean`.
  - Theorem 3.3 (Eq. (3.1), lines 574–596):
    `integral_bsplineFourierMean_mul_hPoly`.
  - Biorthogonal moment uniqueness underlying the series expansions in Section 3:
    `mem_span_hPoly`,
    `integral_mul_polynomial_eq_of_integral_mul_hPoly_eq`,
    `eqOn_Ioo_of_integral_mul_hPoly_eq`.

-/

public section

open Finset Filter MeasureTheory Polynomial Set Topology
open scoped Nat

namespace Papers.arxiv_2208_02167

private local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. The $\ell^1$-Fourier mean $m_{n,d}$: definition, support, bounds, and integrability -/

/-- The $\ell^1$-Fourier mean $m_{n,d}(u)$ of the torus B-spline with respect to its knots:
`∫ θ, torusBSpline d u θ * (l1ShellSum d n θ / l1SphereCard d n) ∂torusMeasure d`. -/
@[expose]
noncomputable def bsplineFourierMean (d n : ℕ) (u : ℝ) : ℝ :=
  ∫ θ, torusBSpline d u θ * (l1ShellSum d n θ / (l1SphereCard d n : ℝ)) ∂torusMeasure d

/-- Definitional unfolding of `bsplineFourierMean`. -/
theorem bsplineFourierMean_def (d n : ℕ) (u : ℝ) :
    bsplineFourierMean d n u =
      ∫ θ, torusBSpline d u θ * (l1ShellSum d n θ / (l1SphereCard d n : ℝ)) ∂torusMeasure d := rfl

@[simp, grind =]
theorem bsplineFourierMean_zero_dim (n : ℕ) (u : ℝ) : bsplineFourierMean 0 n u = 0 := by
  simp [bsplineFourierMean_def]

/-- At index `n = 0`, `bsplineFourierMean d 0 u` equals the unweighted torus integral of
`torusBSpline d u`. -/
theorem bsplineFourierMean_zero_eq_integral (d : ℕ) (u : ℝ) :
    bsplineFourierMean d 0 u = ∫ θ, torusBSpline d u θ ∂torusMeasure d := by
  simp [bsplineFourierMean_def, l1ShellSum_zero_index, l1SphereCard_zero]

/-- For `2 ≤ d`, `bsplineFourierMean d n u` equals the arithmetic mean over `l1Sphere d n` of the
real parts of the Fourier coefficients of `torusBSpline d u`. -/
theorem bsplineFourierMean_eq_mean_fourierCoeff {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (u : ℝ) :
    bsplineFourierMean d n u =
      (∑ α ∈ l1Sphere d n, (torusFourierCoeffReal (torusBSpline d u) α).re) /
        (l1SphereCard d n : ℝ) := by
  have hf : Integrable (torusBSpline d u) (torusMeasure d) := integrable_torusBSpline_all hd u
  have hint_char (α : Fin d → ℤ) :
      Integrable (fun θ : Torus d ↦ torusChar (-α) θ * (torusBSpline d u θ : ℂ))
        (torusMeasure d) :=
    hf.ofReal.bdd_mul (torusChar (-α)).continuous.aestronglyMeasurable (c := 1)
      (.of_forall fun θ ↦ (norm_torusChar_apply (-α) θ).le)
  have hsum_eq : ∑ α ∈ l1Sphere d n, torusFourierCoeffReal (torusBSpline d u) α =
      ((∫ θ, torusBSpline d u θ * l1ShellSum d n θ ∂torusMeasure d : ℝ) : ℂ) := by
    simp_rw [torusFourierCoeffReal_def]
    rw [← integral_finsetSum _ fun α _ ↦ hint_char α, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun θ ↦ ?_)
    dsimp only
    rw [← Finset.sum_mul]
    have hneg : ∑ α ∈ l1Sphere d n, torusChar (-α) θ = ∑ α ∈ l1Sphere d n, torusChar α θ :=
      Finset.sum_bij (fun α _ ↦ -α)
        (fun α hα ↦ mem_l1Sphere_iff.mpr (by rw [l1Norm_neg]; exact mem_l1Sphere_iff.mp hα))
        (fun _ _ _ _ h ↦ neg_inj.mp h)
        (fun β hβ ↦
          ⟨-β, mem_l1Sphere_iff.mpr (by rw [l1Norm_neg]; exact mem_l1Sphere_iff.mp hβ), neg_neg β⟩)
        (fun _ _ ↦ rfl)
    rw [hneg, sum_l1Sphere_torusChar_eq_ofReal, Complex.ofReal_mul, mul_comm]
  have hre : ∑ α ∈ l1Sphere d n, (torusFourierCoeffReal (torusBSpline d u) α).re =
      ∫ θ, torusBSpline d u θ * l1ShellSum d n θ ∂torusMeasure d := by
    simpa only [Complex.re_sum, Complex.ofReal_re] using congrArg Complex.re hsum_eq
  rw [bsplineFourierMean_def, hre, ← integral_div]
  exact integral_congr_ae (.of_forall fun _ ↦ (mul_div_assoc _ _ _).symm)

/-- For `2 ≤ d` and `u ∉ (-1, 1)`, `bsplineFourierMean d n u = 0`. -/
theorem bsplineFourierMean_eq_zero_of_notMem_Ioo {d : ℕ} (hd : 2 ≤ d) (n : ℕ) {u : ℝ}
    (hu : u ∉ Set.Ioo (-1 : ℝ) 1) : bsplineFourierMean d n u = 0 := by
  rw [bsplineFourierMean_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [torusBSpline_ae_eq_zero_of_notMem_Ioo hd hu] with θ hθ
  simp [hθ]

/-- Nonnegativity of `bsplineFourierMean d 0 u`. -/
theorem bsplineFourierMean_zero_nonneg (d : ℕ) (u : ℝ) : 0 ≤ bsplineFourierMean d 0 u := by
  rw [bsplineFourierMean_zero_eq_integral]
  exact integral_nonneg fun θ ↦ torusBSpline_nonneg d u θ

private lemma abs_l1ShellSum_div_card_le_one {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (θ : Torus d) :
    |l1ShellSum d n θ / (l1SphereCard d n : ℝ)| ≤ 1 := by
  have hpos : (0 : ℝ) < (l1SphereCard d n : ℝ) := Nat.cast_pos.mpr (l1SphereCard_pos hd n)
  rw [abs_div, abs_of_pos hpos, div_le_one hpos]
  exact abs_l1ShellSum_le d n θ

private lemma abs_torusBSpline_mul_shell_le {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (u : ℝ) (θ : Torus d) :
    |torusBSpline d u θ * (l1ShellSum d n θ / (l1SphereCard d n : ℝ))| ≤ torusBSpline d u θ := by
  rw [abs_mul, abs_of_nonneg (torusBSpline_nonneg d u θ)]
  exact (mul_le_mul_of_nonneg_left (abs_l1ShellSum_div_card_le_one hd n θ)
    (torusBSpline_nonneg d u θ)).trans_eq (mul_one _)

/-- Pointwise domination `|bsplineFourierMean d n u| ≤ bsplineFourierMean d 0 u` for `2 ≤ d`. -/
theorem abs_bsplineFourierMean_le {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (u : ℝ) :
    |bsplineFourierMean d n u| ≤ bsplineFourierMean d 0 u := by
  rw [bsplineFourierMean_def, bsplineFourierMean_zero_eq_integral]
  exact abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
      (integrable_torusBSpline_all hd u)
      (.of_forall fun θ ↦ abs_torusBSpline_mul_shell_le (by omega) n u θ))

private lemma integrable_prod_torusBSpline_mul_shell {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    Integrable
      (fun p : ℝ × Torus d ↦
        torusBSpline d p.1 p.2 * (l1ShellSum d n p.2 / (l1SphereCard d n : ℝ)))
      ((volume.restrict (Set.Ioc (-1 : ℝ) 1)).prod (torusMeasure d)) := by
  have hmeas : Measurable fun p : ℝ × Torus d ↦
      torusBSpline d p.1 p.2 * (l1ShellSum d n p.2 / (l1SphereCard d n : ℝ)) :=
    (measurable_torusBSpline d).mul
      (((continuous_l1ShellSum d n).comp continuous_snd).measurable.div_const _)
  refine (integrable_uncurry_torusBSpline hd).mono' hmeas.aestronglyMeasurable
    (.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_torusBSpline_mul_shell_le (by omega) n p.1 p.2

/-- Integrability of `bsplineFourierMean d n` on `(-1, 1]` for `2 ≤ d`. -/
theorem integrableOn_bsplineFourierMean {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    IntegrableOn (bsplineFourierMean d n) (Set.Ioc (-1 : ℝ) 1) volume :=
  (integrable_prod_torusBSpline_mul_shell hd n).integral_prod_left

/-- Integrability of `bsplineFourierMean d n` on `[-1, 1]` for `2 ≤ d`. -/
theorem integrableOn_Icc_bsplineFourierMean {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    IntegrableOn (bsplineFourierMean d n) (Set.Icc (-1 : ℝ) 1) volume :=
  (integrableOn_bsplineFourierMean hd n).congr_set_ae Ioc_ae_eq_Icc.symm

/-- Interval integrability of `bsplineFourierMean d n` on `[-1, 1]` for `2 ≤ d`. -/
theorem intervalIntegrable_bsplineFourierMean {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    IntervalIntegrable (bsplineFourierMean d n) volume (-1) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact integrableOn_bsplineFourierMean hd n

/-- Global Lebesgue integrability of `bsplineFourierMean d n` on `ℝ` for `2 ≤ d`. -/
theorem integrable_bsplineFourierMean {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    Integrable (bsplineFourierMean d n) volume := by
  have hind : (Set.Ioc (-1 : ℝ) 1).indicator (bsplineFourierMean d n) = bsplineFourierMean d n := by
    funext u
    by_cases hu : u ∈ Set.Ioc (-1 : ℝ) 1
    · exact Set.indicator_of_mem hu _
    · rw [Set.indicator_of_notMem hu, bsplineFourierMean_eq_zero_of_notMem_Ioo hd n
        (fun h ↦ hu (Set.Ioo_subset_Ioc_self h))]
  rw [← hind, integrable_indicator_iff measurableSet_Ioc]
  exact integrableOn_bsplineFourierMean hd n

/-! ### 2. Biorthogonality of $m_{n,d}$ and $h_{n,d}$ -/

private lemma pow_eq_integral_poissonKernel_mul_bsplineFourierMean {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    r ^ n =
      ∫ u in Set.Ioc (-1 : ℝ) 1,
        ((((d - 1)! : ℕ) : ℝ) * ((1 - r ^ 2) ^ d / (1 - 2 * r * u + r ^ 2) ^ d)) *
          bsplineFourierMean d n u := by
  have h1d : 1 ≤ d := by omega
  have hr_abs : |r| < 1 := by rw [abs_of_pos hr.1]; exact hr.2
  let K : ℝ → ℝ := fun u ↦ (1 - r ^ 2) ^ d / (1 - 2 * r * u + r ^ 2) ^ d
  let M_r : ℝ := (1 - r ^ 2) ^ d / ((1 - r) ^ 2) ^ d
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr.2
  have h1r2_nn : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hK_le {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ K u ∧ K u ≤ M_r := by
    have hden_ge : (1 - r) ^ 2 ≤ 1 - 2 * r * u + r ^ 2 := by nlinarith [hu.2, hr.1]
    have hden_pos : 0 < 1 - 2 * r * u + r ^ 2 := lt_of_lt_of_le (sq_pos_of_pos h1r_pos) hden_ge
    exact ⟨div_nonneg (pow_nonneg h1r2_nn d) (pow_nonneg hden_pos.le d),
      div_le_div_of_nonneg_left (pow_nonneg h1r2_nn d) (pow_pos (sq_pos_of_pos h1r_pos) d)
        (pow_le_pow_left₀ (sq_nonneg _) hden_ge d)⟩
  let G : ℝ → Torus d → ℝ := fun u θ ↦
    K u * (torusBSpline d u θ * (l1ShellSum d n θ / (l1SphereCard d n : ℝ)))
  have hG_int : Integrable (Function.uncurry G)
      ((volume.restrict (Set.Ioc (-1 : ℝ) 1)).prod (torusMeasure d)) := by
    have hK_meas : Measurable K := by dsimp only [K]; fun_prop
    have hG_meas : Measurable (Function.uncurry G) :=
      (hK_meas.comp measurable_fst).mul
        ((measurable_torusBSpline d).mul
          (((continuous_l1ShellSum d n).comp continuous_snd).measurable.div_const _))
    refine ((integrable_prod_torusBSpline_mul_shell hd n).norm.const_mul M_r).mono'
      hG_meas.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    change ‖G p.1 p.2‖ ≤ M_r * ‖torusBSpline d p.1 p.2 *
      (l1ShellSum d n p.2 / (l1SphereCard d n : ℝ))‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hu : p.1 ∈ Set.Icc (-1 : ℝ) 1
    · obtain ⟨hK0, hKM⟩ := hK_le hu
      dsimp only [G]
      rw [abs_mul, abs_of_nonneg hK0]
      exact mul_le_mul_of_nonneg_right hKM (abs_nonneg _)
    · have h0 := torusBSpline_eq_zero_of_notMem_Icc hd hu p.2
      simp [G, h0]
  have hswap := MeasureTheory.integral_integral_swap hG_int
  have hswap_lhs : (∫ u in Set.Ioc (-1 : ℝ) 1, ∫ θ, G u θ ∂torusMeasure d) =
      ∫ u in Set.Ioc (-1 : ℝ) 1, K u * bsplineFourierMean d n u :=
    integral_congr_ae (.of_forall fun u ↦ by
      dsimp only [G]; rw [integral_const_mul, ← bsplineFourierMean_def])
  have hswap_rhs : (((d - 1)! : ℕ) : ℝ) *
        (∫ θ, (∫ u in Set.Ioc (-1 : ℝ) 1, G u θ) ∂torusMeasure d) = r ^ n := by
    rw [← integral_const_mul, ← integral_poissonProd_mul_l1ShellSum h1d hr.1.le hr.2 n]
    refine integral_congr_ae ?_
    filter_upwards [ae_exists_cosCircle_ne hd] with θ hne
    have hinner : ∫ u in Set.Ioc (-1 : ℝ) 1, G u θ =
        (∫ u in (-1 : ℝ)..1, K u * torusBSpline d u θ) *
          (l1ShellSum d n θ / (l1SphereCard d n : ℝ)) := by
      have hrew : (fun u ↦ G u θ) =
          fun u ↦ (K u * torusBSpline d u θ) *
            (l1ShellSum d n θ / (l1SphereCard d n : ℝ)) := funext fun _ ↦ by dsimp [G]; ring
      rw [hrew, integral_mul_const,
        intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    rw [hinner, ← mul_assoc, ← poissonProd_eq_integral_torusBSpline hd hr_abs hne]
  rw [← hswap_rhs, ← hswap, hswap_lhs, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only [K]; ring)

/-- Biorthogonality of the $\ell^1$-Fourier means `bsplineFourierMean d n` and the polynomials
`hPoly d n'` on `[-1, 1]` for `2 ≤ d`:
`∫ u in -1..1, bsplineFourierMean d n u * (hPoly d n').eval u = δ_{n, n'}`. -/
theorem integral_bsplineFourierMean_mul_hPoly {d : ℕ} (hd : 2 ≤ d) (n n' : ℕ) :
    ∫ u in (-1 : ℝ)..1, bsplineFourierMean d n u * (hPoly d n').eval u =
      if n = n' then 1 else 0 := by
  have h1d : 1 ≤ d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_int : IntegrableOn (bsplineFourierMean d n) (Set.Ioc (-1 : ℝ) 1) volume :=
    integrableOn_bsplineFourierMean hd n
  let C_m : ℝ := ∫ u in Set.Ioc (-1 : ℝ) 1, |bsplineFourierMean d n u|
  have htsum_C (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
      Summable fun k : ℕ ↦ (Polynomial.gegenbauerPoly ℝ (d : ℝ) k).eval 1 * r ^ k :=
    (Polynomial.hasSum_gegenbauerPoly_mul_pow hdpos
      (show (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by norm_num)
      (by rw [abs_of_pos hr0]; exact hr1)).summable
  have hcoeff_bd (k : ℕ) :
      |∫ u in (-1 : ℝ)..1, bsplineFourierMean d n u * (hPoly d k).eval u| ≤
        (C_m * (2 : ℝ) ^ d * (((d - 1)! : ℕ) : ℝ)) *
          (Polynomial.gegenbauerPoly ℝ (d : ℝ) k).eval 1 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    calc |∫ u in Set.Ioc (-1 : ℝ) 1, bsplineFourierMean d n u * (hPoly d k).eval u|
        ≤ ∫ u in Set.Ioc (-1 : ℝ) 1, |bsplineFourierMean d n u * (hPoly d k).eval u| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ u in Set.Ioc (-1 : ℝ) 1,
            |bsplineFourierMean d n u| *
              ((2 : ℝ) ^ d * (((d - 1)! : ℕ) : ℝ) *
                (Polynomial.gegenbauerPoly ℝ (d : ℝ) k).eval 1) := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
            (hm_int.abs.mul_const _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_eval_hPoly_le h1d k (Set.Ioc_subset_Icc_self hu))
            (abs_nonneg _)
      _ = (C_m * (2 : ℝ) ^ d * (((d - 1)! : ℕ) : ℝ)) *
            (Polynomial.gegenbauerPoly ℝ (d : ℝ) k).eval 1 := by
          rw [integral_mul_const]; ring
  have hfun_eq :
      (fun k : ℕ ↦ ∫ u in (-1 : ℝ)..1, bsplineFourierMean d n u * (hPoly d k).eval u) =
        fun k : ℕ ↦ if n = k then 1 else 0 := by
    refine eq_of_tsum_mul_pow_eq (R := 1) one_pos ?_ ?_ ?_
    · intro r hr
      have hmaj : Summable fun k : ℕ ↦
          (C_m * (2 : ℝ) ^ d * (((d - 1)! : ℕ) : ℝ)) *
            (Polynomial.gegenbauerPoly ℝ (d : ℝ) k).eval 1 * r ^ k :=
        ((htsum_C r hr.1 hr.2).mul_left
          (C_m * (2 : ℝ) ^ d * (((d - 1)! : ℕ) : ℝ))).congr fun _ ↦ by ring
      exact Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr.1.le _))
        (fun k ↦ mul_le_mul_of_nonneg_right (hcoeff_bd k) (pow_nonneg hr.1.le _)) hmaj
    · intro r _
      refine summable_of_ne_finset_zero (s := {n}) fun k hk ↦ ?_
      rw [Finset.mem_singleton] at hk
      simp [Ne.symm hk]
    · intro r hr
      have hr_abs : |r| < 1 := by rw [abs_of_pos hr.1]; exact hr.2
      have hr_rhs : ∑' k : ℕ, (if n = k then (1 : ℝ) else 0) * r ^ k = r ^ n := by
        have hite : (fun k : ℕ ↦ (if n = k then (1 : ℝ) else 0) * r ^ k) =
            fun k : ℕ ↦ if k = n then r ^ n else 0 := funext fun k ↦ by
          by_cases hk : k = n
          · simp [hk]
          · simp [hk, Ne.symm hk]
        rw [hite, tsum_ite_eq]
      rw [hr_rhs, pow_eq_integral_poissonKernel_mul_bsplineFourierMean hd n hr]
      have hpw : ∀ u ∈ Set.Ioc (-1 : ℝ) 1,
          ((((d - 1)! : ℕ) : ℝ) * ((1 - r ^ 2) ^ d / (1 - 2 * r * u + r ^ 2) ^ d)) *
              bsplineFourierMean d n u =
            ∑' k : ℕ, (bsplineFourierMean d n u * (hPoly d k).eval u) * r ^ k := fun u hu ↦ by
        have hs := (hasSum_hPoly_mul_pow h1d (Set.Ioc_subset_Icc_self hu) hr_abs).mul_left
          (bsplineFourierMean d n u)
        have hlhs :
            ((((d - 1)! : ℕ) : ℝ) * ((1 - r ^ 2) ^ d / (1 - 2 * r * u + r ^ 2) ^ d)) *
              bsplineFourierMean d n u =
            bsplineFourierMean d n u *
              ((((d - 1)! : ℕ) : ℝ) * (1 - r ^ 2) ^ d / (1 - 2 * r * u + r ^ 2) ^ d) := by ring
        rw [hlhs, ← hs.tsum_eq]
        exact tsum_congr fun _ ↦ by ring
      rw [setIntegral_congr_fun measurableSet_Ioc hpw]
      have hpw_bd (k : ℕ) (u : ℝ) (hu : u ∈ Set.Ioc (-1 : ℝ) 1) :
          ‖(bsplineFourierMean d n u * (hPoly d k).eval u) * r ^ k‖ ≤
            |bsplineFourierMean d n u| *
              ((2 : ℝ) ^ d * (((d - 1)! : ℕ) : ℝ) *
                (Polynomial.gegenbauerPoly ℝ (d : ℝ) k).eval 1 * r ^ k) := by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (pow_pos hr.1 k), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have h := mul_le_mul_of_nonneg_right
          (abs_eval_hPoly_le h1d k (Set.Ioc_subset_Icc_self hu)) (pow_nonneg hr.1.le k)
        linarith
      have hint_k (k : ℕ) : IntegrableOn
          (fun u : ℝ ↦ (bsplineFourierMean d n u * (hPoly d k).eval u) * r ^ k)
          (Set.Ioc (-1 : ℝ) 1) volume := by
        refine (hm_int.abs.mul_const ((2 : ℝ) ^ d * (((d - 1)! : ℕ) : ℝ) *
            (Polynomial.gegenbauerPoly ℝ (d : ℝ) k).eval 1 * r ^ k)).mono'
          ((hm_int.aestronglyMeasurable.mul (hPoly d k).continuous.aestronglyMeasurable).mul
            aestronglyMeasurable_const) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact hpw_bd k u hu
      have hnorm_sum : Summable fun k : ℕ ↦
          ∫ u in Set.Ioc (-1 : ℝ) 1,
            ‖(bsplineFourierMean d n u * (hPoly d k).eval u) * r ^ k‖ := by
        have hmaj : Summable fun k : ℕ ↦
            (C_m * (2 : ℝ) ^ d * (((d - 1)! : ℕ) : ℝ)) *
              ((Polynomial.gegenbauerPoly ℝ (d : ℝ) k).eval 1 * r ^ k) :=
          (htsum_C r hr.1 hr.2).mul_left (C_m * (2 : ℝ) ^ d * (((d - 1)! : ℕ) : ℝ))
        refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
          (fun k ↦ ?_) hmaj
        calc ∫ u in Set.Ioc (-1 : ℝ) 1,
              ‖(bsplineFourierMean d n u * (hPoly d k).eval u) * r ^ k‖
            ≤ ∫ u in Set.Ioc (-1 : ℝ) 1,
                |bsplineFourierMean d n u| *
                  ((2 : ℝ) ^ d * (((d - 1)! : ℕ) : ℝ) *
                    (Polynomial.gegenbauerPoly ℝ (d : ℝ) k).eval 1 * r ^ k) := by
              refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
                (hm_int.abs.mul_const _) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
              exact hpw_bd k u hu
          _ = (C_m * (2 : ℝ) ^ d * (((d - 1)! : ℕ) : ℝ)) *
                ((Polynomial.gegenbauerPoly ℝ (d : ℝ) k).eval 1 * r ^ k) := by
              rw [integral_mul_const]; ring
      rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint_k hnorm_sum]
      refine tsum_congr fun k ↦ ?_
      rw [integral_mul_const, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact congrFun hfun_eq n'

/-! ### 3. Polynomial span of $\{h_{n,d}\}$ and polynomial-moment uniqueness on $(-1, 1)$ -/

/-- For `1 ≤ d`, the family `{hPoly d n : n ∈ ℕ}` spans the entire polynomial module `ℝ[X]`. -/
theorem mem_span_hPoly {d : ℕ} (hd : 1 ≤ d) (P : Polynomial ℝ) :
    P ∈ Submodule.span ℝ (Set.range (hPoly d)) := by
  let S : Submodule ℝ ℝ[X] := Submodule.span ℝ (Set.range (hPoly d))
  suffices ∀ m : ℕ, ∀ Q : ℝ[X], Q.natDegree ≤ m → Q ∈ S from this P.natDegree P le_rfl
  intro m
  induction m with
  | zero =>
    intro Q hQ
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ)]
    have hfac : (((d - 1)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h0 : hPoly d 0 ∈ S := Submodule.subset_span ⟨0, rfl⟩
    have hsmul : (Q.coeff 0 / (((d - 1)! : ℕ) : ℝ)) • hPoly d 0 = Polynomial.C (Q.coeff 0) := by
      rw [hPoly_zero, Algebra.smul_def, Polynomial.algebraMap_eq, ← map_mul,
        div_mul_cancel₀ _ hfac]
    exact hsmul ▸ S.smul_mem _ h0
  | succ m ih =>
    intro Q hQ
    by_cases hle : Q.natDegree ≤ m
    · exact ih Q hle
    · have hH_deg : (hPoly d (m + 1)).natDegree = m + 1 := natDegree_hPoly hd (m + 1)
      have hH_ne : hPoly d (m + 1) ≠ 0 := fun h0 ↦ by simp [h0] at hH_deg
      have hlead_ne : (hPoly d (m + 1)).coeff (m + 1) ≠ 0 := by
        rw [show (hPoly d (m + 1)).coeff (m + 1) = (hPoly d (m + 1)).leadingCoeff by
          rw [Polynomial.leadingCoeff, hH_deg]]
        exact Polynomial.leadingCoeff_ne_zero.mpr hH_ne
      let c : ℝ := Q.coeff (m + 1) / (hPoly d (m + 1)).coeff (m + 1)
      let R : ℝ[X] := Q - c • hPoly d (m + 1)
      have hR_deg : R.natDegree ≤ m := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
        simp only [R, coeff_sub, Algebra.smul_def, Polynomial.algebraMap_eq, coeff_C_mul]
        by_cases hk_eq : k = m + 1
        · subst hk_eq
          dsimp only [c]
          rw [div_mul_cancel₀ _ hlead_ne, sub_self]
        · have hk_gt : m + 1 < k := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hQ.trans_lt hk_gt),
            Polynomial.coeff_eq_zero_of_natDegree_lt (hH_deg.trans_lt hk_gt), mul_zero, sub_zero]
      have hR_mem : R ∈ S := ih R hR_deg
      have hH_mem : c • hPoly d (m + 1) ∈ S := S.smul_mem c (Submodule.subset_span ⟨m + 1, rfl⟩)
      simpa only [R, sub_add_cancel] using S.add_mem hR_mem hH_mem

/-- If two interval-integrable functions `f, g : ℝ → ℝ` on `[-1, 1]` have equal moments against
`hPoly d l` for all `l : ℕ` (`1 ≤ d`), then they have equal moments against every polynomial
`P : ℝ[X]`. -/
theorem integral_mul_polynomial_eq_of_integral_mul_hPoly_eq {d : ℕ} (hd : 1 ≤ d) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1) (hg : IntervalIntegrable g volume (-1) 1)
    (h : ∀ l : ℕ, ∫ u in (-1 : ℝ)..1, f u * (hPoly d l).eval u =
      ∫ u in (-1 : ℝ)..1, g u * (hPoly d l).eval u)
    (P : Polynomial ℝ) :
    ∫ u in (-1 : ℝ)..1, f u * P.eval u = ∫ u in (-1 : ℝ)..1, g u * P.eval u := by
  refine Submodule.span_induction (p := fun Q _ ↦
      ∫ u in (-1 : ℝ)..1, f u * Q.eval u = ∫ u in (-1 : ℝ)..1, g u * Q.eval u)
    ?_ ?_ ?_ ?_ (mem_span_hPoly hd P)
  · rintro _ ⟨l, rfl⟩
    exact h l
  · simp
  · intro Q₁ Q₂ _ _ h₁ h₂
    have hf₁ : IntervalIntegrable (fun u ↦ f u * Q₁.eval u) volume (-1) 1 :=
      hf.mul_continuousOn Q₁.continuous.continuousOn
    have hf₂ : IntervalIntegrable (fun u ↦ f u * Q₂.eval u) volume (-1) 1 :=
      hf.mul_continuousOn Q₂.continuous.continuousOn
    have hg₁ : IntervalIntegrable (fun u ↦ g u * Q₁.eval u) volume (-1) 1 :=
      hg.mul_continuousOn Q₁.continuous.continuousOn
    have hg₂ : IntervalIntegrable (fun u ↦ g u * Q₂.eval u) volume (-1) 1 :=
      hg.mul_continuousOn Q₂.continuous.continuousOn
    simp only [eval_add, mul_add]
    rw [intervalIntegral.integral_add hf₁ hf₂, intervalIntegral.integral_add hg₁ hg₂, h₁, h₂]
  · intro c Q _ hQ
    have hlhs : (fun u ↦ f u * (c • Q).eval u) = fun u ↦ c * (f u * Q.eval u) :=
      funext fun _ ↦ by rw [eval_smul, smul_eq_mul]; ring
    have hrhs : (fun u ↦ g u * (c • Q).eval u) = fun u ↦ c * (g u * Q.eval u) :=
      funext fun _ ↦ by rw [eval_smul, smul_eq_mul]; ring
    rw [hlhs, hrhs, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hQ]

private lemma integral_Icc_mul_continuousOn_eq_zero {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Icc (-1 : ℝ) 1) volume)
    (hpoly : ∀ P : ℝ[X], ∫ u in Set.Icc (-1 : ℝ) 1, w u * P.eval u = 0)
    {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Set.Icc (-1 : ℝ) 1)) :
    ∫ u in Set.Icc (-1 : ℝ) 1, w u * ψ u = 0 := by
  let L : ℝ := ∫ u in Set.Icc (-1 : ℝ) 1, w u * ψ u
  by_contra hL
  have hL_pos : 0 < |L| := abs_pos.mpr hL
  let M : ℝ := (∫ u in Set.Icc (-1 : ℝ) 1, |w u|) + 1
  have hint_abs_nn : 0 ≤ ∫ u in Set.Icc (-1 : ℝ) 1, |w u| :=
    integral_nonneg fun _ ↦ abs_nonneg _
  have hM_pos : 0 < M := by positivity
  let η : ℝ := |L| / (2 * M)
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-1) 1 ψ hψ η (by positivity)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ
  have hwψ_int : IntegrableOn (fun u ↦ w u * ψ u) (Set.Icc (-1 : ℝ) 1) volume := by
    refine (hw_int.abs.mul_const (max B 0)).mono'
      (hw_int.aestronglyMeasurable.mul (hψ.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs (ψ u) ▸ hB u hu).trans (le_max_left B 0))
      (abs_nonneg _)
  obtain ⟨B_P, hBP⟩ := isCompact_Icc.exists_bound_of_continuousOn P.continuous.continuousOn
  have hwP_int : IntegrableOn (fun u ↦ w u * P.eval u) (Set.Icc (-1 : ℝ) 1) volume := by
    refine (hw_int.abs.mul_const (max B_P 0)).mono'
      (hw_int.aestronglyMeasurable.mul P.continuous.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((Real.norm_eq_abs (P.eval u) ▸ hBP u hu).trans (le_max_left B_P 0)) (abs_nonneg _)
  have hL_diff : L = ∫ u in Set.Icc (-1 : ℝ) 1, w u * (ψ u - P.eval u) := by
    have hsub := integral_sub hwψ_int hwP_int
    rw [hpoly P, sub_zero] at hsub
    exact hsub.symm.trans (setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by ring)
  have hL_le : |L| ≤ (∫ u in Set.Icc (-1 : ℝ) 1, |w u|) * η := by
    rw [hL_diff]
    calc |∫ u in Set.Icc (-1 : ℝ) 1, w u * (ψ u - P.eval u)|
        ≤ ∫ u in Set.Icc (-1 : ℝ) 1, |w u * (ψ u - P.eval u)| := abs_integral_le_integral_abs
      _ ≤ ∫ u in Set.Icc (-1 : ℝ) 1, |w u| * η := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
            (hw_int.abs.mul_const η) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul_of_nonneg_left (hP u hu).le (abs_nonneg _)
      _ = (∫ u in Set.Icc (-1 : ℝ) 1, |w u|) * η := integral_mul_const _ _
  have hstrict : (∫ u in Set.Icc (-1 : ℝ) 1, |w u|) * η < |L| := by
    have h1 : (∫ u in Set.Icc (-1 : ℝ) 1, |w u|) * η < M * η :=
      mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
    have h2 : M * η = |L| / 2 := by dsimp only [η]; field_simp [hM_pos.ne']
    linarith
  linarith

private lemma nonpos_of_integral_Icc_mul_continuousOn_eq_zero {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Icc (-1 : ℝ) 1) volume)
    (hw_cont : ContinuousOn w (Set.Ioo (-1 : ℝ) 1))
    (hzero : ∀ ψ : ℝ → ℝ, ContinuousOn ψ (Set.Icc (-1 : ℝ) 1) →
      ∫ u in Set.Icc (-1 : ℝ) 1, w u * ψ u = 0)
    {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Ioo (-1 : ℝ) 1) : w u₀ ≤ 0 := by
  by_contra hpos'
  have hpos : 0 < w u₀ := lt_of_not_ge hpos'
  have hcat : ContinuousAt w u₀ := hw_cont.continuousAt (isOpen_Ioo.mem_nhds hu₀)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ :=
    Metric.mem_nhds_iff.mp (hcat.eventually (lt_mem_nhds (half_lt_self hpos)))
  let δ : ℝ := min (δ₁ / 2) (min ((u₀ + 1) / 2) ((1 - u₀) / 2))
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos)
    (lt_min (by linarith [hu₀.1]) (by linarith [hu₀.2]))
  have hδ_lt_δ₁ : δ < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁_pos)
  have hδ_l : -1 < u₀ - δ := by
    have : δ ≤ (u₀ + 1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [hu₀.1]
  have hδ_r : u₀ + δ < 1 := by
    have : δ ≤ (1 - u₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [hu₀.2]
  let ψ : ℝ → ℝ := fun u ↦ max 0 (δ - |u - u₀|)
  have hψ_cont : Continuous ψ := by
    dsimp only [ψ]; fun_prop
  have hψ_nn (u : ℝ) : 0 ≤ ψ u := le_max_left 0 _
  have hψ_int : IntegrableOn ψ (Set.Icc (-1 : ℝ) 1) volume :=
    hψ_cont.continuousOn.integrableOn_compact isCompact_Icc
  have hwψ_int : IntegrableOn (fun u ↦ w u * ψ u) (Set.Icc (-1 : ℝ) 1) volume := by
    refine (hw_int.abs.mul_const δ).mono'
      (hw_int.aestronglyMeasurable.mul hψ_cont.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ_nn u)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    dsimp only [ψ]
    exact max_le hδ_pos.le (sub_le_self δ (abs_nonneg _))
  have hpw_lb (u : ℝ) : (w u₀ / 2) * ψ u ≤ w u * ψ u := by
    by_cases hd : |u - u₀| ≤ δ
    · have hball : u ∈ Metric.ball u₀ δ₁ := by
        rw [Metric.mem_ball, Real.dist_eq]
        exact hd.trans_lt hδ_lt_δ₁
      exact mul_le_mul_of_nonneg_right (le_of_lt (hδ₁_sub hball)) (hψ_nn u)
    · have h0 : ψ u = 0 := max_eq_left (by linarith [not_le.mp hd])
      simp [h0]
  let J : Set ℝ := Set.Icc (u₀ - δ / 2) (u₀ + δ / 2)
  have hJ_sub : J ⊆ Set.Icc (-1 : ℝ) 1 := fun u hu ↦
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hψ_lb_int : δ * (δ / 2) ≤ ∫ u in Set.Icc (-1 : ℝ) 1, ψ u := by
    have h1 : ∫ u in J, (δ / 2) ≤ ∫ u in J, ψ u := by
      refine setIntegral_mono_on (continuousOn_const.integrableOn_compact isCompact_Icc)
        (hψ_int.mono_set hJ_sub) measurableSet_Icc fun u hu ↦ ?_
      have habs : |u - u₀| ≤ δ / 2 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      exact le_max_of_le_right (by linarith)
    have h2 : ∫ u in J, ψ u ≤ ∫ u in Set.Icc (-1 : ℝ) 1, ψ u :=
      setIntegral_mono_set hψ_int (.of_forall hψ_nn) (.of_forall hJ_sub)
    have hconst : ∫ _u in J, (δ / 2) = δ * (δ / 2) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
      ring
    linarith
  have h0_eq : ∫ u in Set.Icc (-1 : ℝ) 1, w u * ψ u = 0 := hzero ψ hψ_cont.continuousOn
  have hlb_prod : (w u₀ / 2) * (δ * (δ / 2)) ≤ ∫ u in Set.Icc (-1 : ℝ) 1, w u * ψ u := by
    calc (w u₀ / 2) * (δ * (δ / 2))
        ≤ (w u₀ / 2) * ∫ u in Set.Icc (-1 : ℝ) 1, ψ u :=
          mul_le_mul_of_nonneg_left hψ_lb_int (by positivity)
      _ = ∫ u in Set.Icc (-1 : ℝ) 1, (w u₀ / 2) * ψ u := (integral_const_mul _ _).symm
      _ ≤ ∫ u in Set.Icc (-1 : ℝ) 1, w u * ψ u :=
          integral_mono (hψ_int.const_mul _) hwψ_int hpw_lb
  have hstrict : 0 < (w u₀ / 2) * (δ * (δ / 2)) := by positivity
  linarith

/-- **Uniqueness on `(-1, 1)` from `hPoly` moments:** if two interval-integrable functions
`f, g : ℝ → ℝ` on `[-1, 1]` are continuous on `(-1, 1)` and satisfy
`∫ u in -1..1, f u * (hPoly d l).eval u = ∫ u in -1..1, g u * (hPoly d l).eval u` for every
`l : ℕ` (`1 ≤ d`), then `f` and `g` agree at every point of `(-1, 1)`. -/
theorem eqOn_Ioo_of_integral_mul_hPoly_eq {d : ℕ} (hd : 1 ≤ d) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1) (hg : IntervalIntegrable g volume (-1) 1)
    (hfc : ContinuousOn f (Set.Ioo (-1 : ℝ) 1)) (hgc : ContinuousOn g (Set.Ioo (-1 : ℝ) 1))
    (h : ∀ l : ℕ, ∫ u in (-1 : ℝ)..1, f u * (hPoly d l).eval u =
      ∫ u in (-1 : ℝ)..1, g u * (hPoly d l).eval u) :
    Set.EqOn f g (Set.Ioo (-1 : ℝ) 1) := by
  let w : ℝ → ℝ := fun u ↦ f u - g u
  have hw_ivl : IntervalIntegrable w volume (-1) 1 := hf.sub hg
  have hw_ioc : IntegrableOn w (Set.Ioc (-1 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp hw_ivl
  have hw_icc : IntegrableOn w (Set.Icc (-1 : ℝ) 1) volume :=
    hw_ioc.congr_set_ae Ioc_ae_eq_Icc.symm
  have hw_cont : ContinuousOn w (Set.Ioo (-1 : ℝ) 1) := hfc.sub hgc
  have hpoly (P : ℝ[X]) : ∫ u in Set.Icc (-1 : ℝ) 1, w u * P.eval u = 0 := by
    have hfP : IntervalIntegrable (fun u ↦ f u * P.eval u) volume (-1) 1 :=
      hf.mul_continuousOn P.continuous.continuousOn
    have hgP : IntervalIntegrable (fun u ↦ g u * P.eval u) volume (-1) 1 :=
      hg.mul_continuousOn P.continuous.continuousOn
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hsub : (fun u ↦ w u * P.eval u) = fun u ↦ f u * P.eval u - g u * P.eval u :=
      funext fun _ ↦ sub_mul _ _ _
    rw [hsub, intervalIntegral.integral_sub hfP hgP,
      integral_mul_polynomial_eq_of_integral_mul_hPoly_eq hd hf hg h P, sub_self]
  have hcont_zero : ∀ ψ : ℝ → ℝ, ContinuousOn ψ (Set.Icc (-1 : ℝ) 1) →
      ∫ u in Set.Icc (-1 : ℝ) 1, w u * ψ u = 0 :=
    fun _ hψ ↦ integral_Icc_mul_continuousOn_eq_zero hw_icc hpoly hψ
  have hcont_zero_neg : ∀ ψ : ℝ → ℝ, ContinuousOn ψ (Set.Icc (-1 : ℝ) 1) →
      ∫ u in Set.Icc (-1 : ℝ) 1, (-w u) * ψ u = 0 := fun ψ hψ ↦ by
    have hrew : (fun u ↦ (-w u) * ψ u) = fun u ↦ -(w u * ψ u) := funext fun _ ↦ neg_mul _ _
    rw [hrew, integral_neg, hcont_zero ψ hψ, neg_zero]
  intro u₀ hu₀
  have hle : w u₀ ≤ 0 :=
    nonpos_of_integral_Icc_mul_continuousOn_eq_zero hw_icc hw_cont hcont_zero hu₀
  have hge : -w u₀ ≤ 0 :=
    nonpos_of_integral_Icc_mul_continuousOn_eq_zero hw_icc.neg hw_cont.neg hcont_zero_neg hu₀
  exact sub_eq_zero.mp (le_antisymm hle (neg_nonpos.mp hge))

/-! ### 4. Continuity of $m_{n,d}$ and $\ell^1$-invariance of `torusBSpline` -/

/-- For `3 ≤ d` and `n : ℕ`, `bsplineFourierMean d n` is globally continuous on `ℝ`. -/
theorem continuous_bsplineFourierMean {d : ℕ} (hd : 3 ≤ d) (n : ℕ) :
    Continuous (bsplineFourierMean d n) := by
  unfold bsplineFourierMean
  exact continuous_integral_torusBSpline_mul hd ((continuous_l1ShellSum d n).div_const _)

/-- In dimension `d = 2`, `bsplineFourierMean 2 n` is continuous on `(-1, 1)` for every `n : ℕ`. -/
theorem continuousOn_bsplineFourierMean_two (n : ℕ) :
    ContinuousOn (bsplineFourierMean 2 n) (Set.Ioo (-1 : ℝ) 1) := by
  unfold bsplineFourierMean
  exact continuousOn_integral_torusBSpline_two_mul ((continuous_l1ShellSum 2 n).div_const _)

/-- For `2 ≤ d` and `n : ℕ`, `bsplineFourierMean d n` is continuous on `(-1, 1)`. -/
theorem continuousOn_bsplineFourierMean {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    ContinuousOn (bsplineFourierMean d n) (Set.Ioo (-1 : ℝ) 1) := by
  rcases eq_or_lt_of_le hd with rfl | hd3
  · exact continuousOn_bsplineFourierMean_two n
  · exact (continuous_bsplineFourierMean hd3 n).continuousOn

/-- Every individual Fourier coefficient of `torusBSpline d u` (`2 ≤ d`) equals
`bsplineFourierMean d (l1Norm α) u`. -/
theorem torusFourierCoeffReal_torusBSpline {d : ℕ} (hd : 2 ≤ d) (u : ℝ) (α : Fin d → ℤ) :
    torusFourierCoeffReal (torusBSpline d u) α =
      (bsplineFourierMean d (l1Norm α) u : ℂ) := by
  have him_zero (v : ℝ) : (torusFourierCoeffReal (torusBSpline d v) α).im = 0 := by
    let eNeg : Torus d ≃ᵐ Torus d := MeasurableEquiv.neg (Torus d)
    have hmp_neg : MeasurePreserving eNeg (torusMeasure d) (torusMeasure d) :=
      AddMonoidHom.measurePreserving (f := (AddEquiv.neg (Torus d)).toAddMonoidHom)
        continuous_neg neg_surjective (by simp)
    have heven : torusFourierCoeffReal (torusBSpline d v) (-α) =
        torusFourierCoeffReal (torusBSpline d v) α := by
      rw [torusFourierCoeffReal_def, torusFourierCoeffReal_def, neg_neg,
        ← hmp_neg.integral_comp' (fun θ : Torus d ↦ torusChar α θ * (torusBSpline d v θ : ℂ))]
      refine integral_congr_ae (.of_forall fun θ ↦ ?_)
      have hbs : torusBSpline d v (-θ) = torusBSpline d v θ := by
        rw [Pi.neg_def]
        simpa using torusBSpline_comp_neg v θ (fun _ ↦ true)
      have he : eNeg θ = -θ := rfl
      dsimp only
      rw [he, hbs, torusChar_apply_neg, torusChar_neg]
    exact Complex.conj_eq_iff_im.mp (by rw [← torusFourierCoeffReal_neg, heven])
  let ψ : Torus d → ℝ := fun θ ↦ (torusChar (-α) θ).re
  have hψ_cont : Continuous ψ := Complex.continuous_re.comp (torusChar (-α)).continuous
  have hψ_abs (θ : Torus d) : |ψ θ| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans_eq (norm_torusChar_apply (-α) θ)
  let fα : ℝ → ℝ := fun v ↦ ∫ θ, torusBSpline d v θ * ψ θ ∂torusMeasure d
  have hfα_re (v : ℝ) : (torusFourierCoeffReal (torusBSpline d v) α).re = fα v := by
    have hint : Integrable (fun θ : Torus d ↦ torusChar (-α) θ * (torusBSpline d v θ : ℂ))
        (torusMeasure d) :=
      (integrable_torusBSpline_all hd v).ofReal.bdd_mul
        (torusChar (-α)).continuous.aestronglyMeasurable (c := 1)
        (.of_forall fun θ ↦ (norm_torusChar_apply (-α) θ).le)
    have hre : (∫ θ, torusChar (-α) θ * (torusBSpline d v θ : ℂ) ∂torusMeasure d).re =
        ∫ θ, (torusChar (-α) θ * (torusBSpline d v θ : ℂ)).re ∂torusMeasure d :=
      (Complex.reCLM.integral_comp_comm hint).symm
    rw [torusFourierCoeffReal_def, hre]
    refine integral_congr_ae (.of_forall fun θ ↦ ?_)
    simp [ψ, mul_comm]
  have hprod_int : Integrable (fun p : ℝ × Torus d ↦ torusBSpline d p.1 p.2 * ψ p.2)
      ((volume.restrict (Set.Ioc (-1 : ℝ) 1)).prod (torusMeasure d)) := by
    have hmeas : Measurable fun p : ℝ × Torus d ↦ torusBSpline d p.1 p.2 * ψ p.2 :=
      (measurable_torusBSpline d).mul (hψ_cont.comp continuous_snd).measurable
    refine (integrable_uncurry_torusBSpline hd).mono' hmeas.aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (torusBSpline_nonneg d p.1 p.2)]
    exact (mul_le_mul_of_nonneg_left (hψ_abs p.2)
      (torusBSpline_nonneg d p.1 p.2)).trans_eq (mul_one _)
  have hfα_ivl : IntervalIntegrable fα volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact hprod_int.integral_prod_left
  have hfα_cont : ContinuousOn fα (Set.Ioo (-1 : ℝ) 1) := by
    rcases eq_or_lt_of_le hd with rfl | hd3
    · exact continuousOn_integral_torusBSpline_two_mul hψ_cont
    · exact (continuous_integral_torusBSpline_mul hd3 hψ_cont).continuousOn
  have hmom (l : ℕ) : ∫ v in (-1 : ℝ)..1, fα v * (hPoly d l).eval v =
      ∫ v in (-1 : ℝ)..1, bsplineFourierMean d (l1Norm α) v * (hPoly d l).eval v := by
    rw [integral_bsplineFourierMean_mul_hPoly hd (l1Norm α) l]
    let H : ℝ → Torus d → ℝ := fun v θ ↦ (torusBSpline d v θ * ψ θ) * (hPoly d l).eval v
    let B : ℝ := (2 : ℝ) ^ d * (((d - 1)! : ℕ) : ℝ) *
      (Polynomial.gegenbauerPoly ℝ (d : ℝ) l).eval 1
    have hH_int : Integrable (Function.uncurry H)
        ((volume.restrict (Set.Ioc (-1 : ℝ) 1)).prod (torusMeasure d)) := by
      have hmeas : Measurable (Function.uncurry H) :=
        ((measurable_torusBSpline d).mul (hψ_cont.comp continuous_snd).measurable).mul
          ((hPoly d l).continuous.comp continuous_fst).measurable
      refine ((integrable_uncurry_torusBSpline hd).norm.mul_const B).mono'
        hmeas.aestronglyMeasurable ?_
      have hae_ioc : ∀ᵐ p : ℝ × Torus d
          ∂((volume.restrict (Set.Ioc (-1 : ℝ) 1)).prod (torusMeasure d)),
          p.1 ∈ Set.Ioc (-1 : ℝ) 1 :=
        MeasureTheory.Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [hae_ioc] with p hp
      change ‖H p.1 p.2‖ ≤ ‖torusBSpline d p.1 p.2‖ * B
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (torusBSpline_nonneg d p.1 p.2)]
      dsimp only [H]
      rw [abs_mul, abs_mul, abs_of_nonneg (torusBSpline_nonneg d p.1 p.2)]
      have h1 : torusBSpline d p.1 p.2 * |ψ p.2| ≤ torusBSpline d p.1 p.2 :=
        (mul_le_mul_of_nonneg_left (hψ_abs p.2)
          (torusBSpline_nonneg d p.1 p.2)).trans_eq (mul_one _)
      exact mul_le_mul h1 (abs_eval_hPoly_le (by omega) l (Set.Ioc_subset_Icc_self hp))
        (abs_nonneg _) (torusBSpline_nonneg d p.1 p.2)
    have hswap := MeasureTheory.integral_integral_swap hH_int
    have hlhs : (∫ v in Set.Ioc (-1 : ℝ) 1, ∫ θ, H v θ ∂torusMeasure d) =
        ∫ v in (-1 : ℝ)..1, fα v * (hPoly d l).eval v := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact integral_congr_ae (.of_forall fun v ↦ by dsimp only [H, fα]; rw [integral_mul_const])
    have hrhs : (∫ θ, (∫ v in Set.Ioc (-1 : ℝ) 1, H v θ) ∂torusMeasure d) =
        if l1Norm α = l then 1 else 0 := by
      have hcongr : (∫ θ, (∫ v in Set.Ioc (-1 : ℝ) 1, H v θ) ∂torusMeasure d) =
          ∫ θ, ψ θ * l1ShellSum d l θ ∂torusMeasure d := by
        refine integral_congr_ae ?_
        filter_upwards [ae_exists_cosCircle_ne hd] with θ hne
        have hin : (∫ v in Set.Ioc (-1 : ℝ) 1, H v θ) =
            ψ θ * ∫ v in (-1 : ℝ)..1, (hPoly d l).eval v * torusBSpline d v θ := by
          rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← integral_const_mul]
          exact integral_congr_ae (.of_forall fun v ↦ by dsimp only [H]; ring)
        rw [hin, ← l1ShellSum_eq_integral_hPoly_mul_torusBSpline hd l hne]
      rw [hcongr]
      have hshell_int : Integrable (fun θ : Torus d ↦ torusChar (-α) θ * (l1ShellSum d l θ : ℂ))
          (torusMeasure d) := by
        have hcont : Continuous fun θ : Torus d ↦ torusChar (-α) θ * (l1ShellSum d l θ : ℂ) :=
          (torusChar (-α)).continuous.mul
            (Complex.continuous_ofReal.comp (continuous_l1ShellSum d l))
        exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hre_shell : ∫ θ, (torusChar (-α) θ * (l1ShellSum d l θ : ℂ)).re ∂torusMeasure d =
          (∫ θ, torusChar (-α) θ * (l1ShellSum d l θ : ℂ) ∂torusMeasure d).re :=
        Complex.reCLM.integral_comp_comm hshell_int
      have hrew : (∫ θ, ψ θ * l1ShellSum d l θ ∂torusMeasure d) =
          (torusFourierCoeffReal (l1ShellSum d l) α).re := by
        rw [torusFourierCoeffReal_def, ← hre_shell]
        refine integral_congr_ae (.of_forall fun θ ↦ ?_)
        simp [ψ]
      rw [hrew, torusFourierCoeffReal_l1ShellSum]
      split_ifs <;> simp
    rw [← hlhs, hswap, hrhs]
  have heq_ioo := eqOn_Ioo_of_integral_mul_hPoly_eq (by omega : 1 ≤ d) hfα_ivl
    (intervalIntegrable_bsplineFourierMean hd (l1Norm α)) hfα_cont
    (continuousOn_bsplineFourierMean hd (l1Norm α)) hmom
  have hre_eq : fα u = bsplineFourierMean d (l1Norm α) u := by
    by_cases hu : u ∈ Set.Ioo (-1 : ℝ) 1
    · exact heq_ioo hu
    · rw [bsplineFourierMean_eq_zero_of_notMem_Ioo hd _ hu]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [torusBSpline_ae_eq_zero_of_notMem_Ioo hd hu] with θ hθ
      simp [hθ]
  exact Complex.ext (by simpa [hfα_re] using hre_eq) (by simp [him_zero u])

/-- For `2 ≤ d` and every `u : ℝ`, the torus B-spline `torusBSpline d u` is $\ell^1$-invariant. -/
theorem isL1Invariant_torusBSpline {d : ℕ} (hd : 2 ≤ d) (u : ℝ) :
    IsL1Invariant (torusBSpline d u) := fun α β h ↦ by
  rw [torusFourierCoeffReal_torusBSpline hd u α, torusFourierCoeffReal_torusBSpline hd u β, h]

/-- For `2 ≤ d`, `n : ℕ`, and `u : ℝ`, the radial $\ell^1$-Fourier coefficient of
`torusBSpline d u` at index `n` equals `bsplineFourierMean d n u`. -/
theorem l1FourierCoeff_torusBSpline {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (u : ℝ) :
    l1FourierCoeff (torusBSpline d u) n = (bsplineFourierMean d n u : ℂ) := by
  have hd0 : d ≠ 0 := by omega
  simp only [l1FourierCoeff_def, hd0, ↓reduceDIte]
  rw [torusFourierCoeffReal_torusBSpline hd u, l1Norm_single_zero (by omega) n]

end Papers.arxiv_2208_02167
