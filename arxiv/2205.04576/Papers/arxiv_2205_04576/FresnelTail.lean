module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William D. Banks, "Towards the Generalized
   Riemann Hypothesis using only zeros of the Riemann zeta function", arXiv:2205.04576,
   https://arxiv.org/abs/2205.04576, DOI: https://doi.org/10.1007/s40993-023-00426-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.FresnelTransition

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Improper Fresnel Tail Asymptotics and Rescaled Fresnel Evaluations (Lemma 3.3)

This module formalizes Lemma 3.3 (`\label{lem:funnyexpint}`) of Section 3
(`\label{sec:integralbounds}`) of Banks (`arXiv:2205.04576`), together with the rescaled full-line
and off-center tail Fresnel evaluations used in the stationary-phase proof of Lemma 3.4:
- **Improper tail convergence** (`tendsto_integral_exp_neg_I_sq_abs_gt`): symmetric improper
  convergence of $\int_{|u| > \lambda} e^{-i u^2}\,du$ to `fresnelNegTailTwo lam`.
- **Repaired Lemma 3.3 identity** (`fresnelNegTailTwo_eq`): integrability of $e^{-i u^2} u^{-2}$
  on $\{u : |u| > \lambda\}$ and exact identity with the factor `Complex.I / 2`.
- **Tail bounds** (`norm_fresnelNegTailTwo_le`, `norm_fresnelNegTailTwo_sub_main_le`): uniform
  $2 / \lambda$ bound and $1 / \lambda^3$ asymptotic approximation.
- **Literal-statement disproof** (`not_literal_lem_funnyexpint`): disproof at $\lambda = 2$ of the
  un-halved source statement with coefficient `Complex.I`.
- **Rescaled Fresnel evaluations** (`tendsto_integral_exp_neg_I_mul_sq`,
  `tendsto_integral_exp_neg_I_mul_sq_off`, `norm_rescaled_fresnel_tail_le`,
  `norm_integral_exp_neg_I_mul_sq_Icc_sub_full_le`): full-line limit
  $e^{-i \pi / 4} \sqrt{\pi / \alpha}$ and off-center tail error bound $2 / (\alpha \Delta)$.

## Main declarations

- `Papers.arxiv_2205_04576.fresnelNegTailTwo`, `fresnelNegTailTwo_def`: two-sided improper
  Fresnel tail $2 (C_\infty(\lambda) - i S_\infty(\lambda))$.
- `Papers.arxiv_2205_04576.tendsto_integral_exp_neg_I_sq_abs_gt`: symmetric improper convergence.
- `Papers.arxiv_2205_04576.fresnelNegTailTwo_eq`: repaired Lemma 3.3 identity.
- `Papers.arxiv_2205_04576.norm_fresnelNegTailTwo_le`, `norm_fresnelNegTailTwo_sub_main_le`:
  $O(\lambda^{-1})$ and $O(\lambda^{-3})$ bounds.
- `Papers.arxiv_2205_04576.not_literal_lem_funnyexpint`: disproof of the un-halved formula.
- `Papers.arxiv_2205_04576.tendsto_integral_exp_neg_I_mul_sq`,
  `tendsto_integral_exp_neg_I_mul_sq_off`, `norm_rescaled_fresnel_tail_le`,
  `norm_integral_exp_neg_I_mul_sq_Icc_sub_full_le`: rescaled Fresnel evaluations for Lemma 3.4.

## Source correspondence

- `RH_versus_GRH_v02-uncommented.tex` (`arXiv:2205.04576`),
  Lemma 3.3 (`\label{lem:funnyexpint}`, lines 408–416) and rescaled Fresnel steps in Lemma 3.4
  (lines 593–620).

## Formalization notes

- Lemma 3.3 (`\label{lem:funnyexpint}`, lines 411–414) states the identity with coefficient `+ i`
  instead of `+ i / 2` on $\int_{|u| > \lambda} e^{-i u^2} u^{-2}\,du$. The repaired identity is
  proved in `fresnelNegTailTwo_eq`, and the literal identity is disproved at $\lambda = 2$ in
  `not_literal_lem_funnyexpint`.
-/

public section

namespace Papers.arxiv_2205_04576

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate Pointwise

/-! ### 1. Two-Sided Improper Fresnel Tail and Convergence -/

/-- Two-sided improper Fresnel tail
$\int_{|u| > \lambda} e^{-i u^2}\,du = 2(C_\infty(\lambda) - i S_\infty(\lambda))$. -/
noncomputable def fresnelNegTailTwo (lam : ℝ) : ℂ :=
  2 * ((Real.fresnelCosTail lam : ℂ) - Complex.I * (Real.fresnelSinTail lam : ℂ))

/-- Defining formula for `fresnelNegTailTwo`. -/
theorem fresnelNegTailTwo_def (lam : ℝ) :
    fresnelNegTailTwo lam =
      2 * ((Real.fresnelCosTail lam : ℂ) - Complex.I * (Real.fresnelSinTail lam : ℂ)) := by
  rfl

private lemma norm_exp_neg_I_sq (u : ℝ) :
    ‖Complex.exp (-Complex.I * (u : ℂ) ^ 2)‖ = 1 := by
  rw [show -Complex.I * (u : ℂ) ^ 2 = ((-(u ^ 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma intervalIntegral_exp_neg_I_sq_eq (a b : ℝ) :
    ∫ u in a..b, Complex.exp (-Complex.I * (u : ℂ) ^ 2) =
      ((∫ u in a..b, Real.cos (u ^ 2) : ℝ) : ℂ) -
        Complex.I * ((∫ u in a..b, Real.sin (u ^ 2) : ℝ) : ℂ) := by
  have hpt : ∀ u : ℝ, Complex.exp (-Complex.I * (u : ℂ) ^ 2) =
      ((Real.cos (u ^ 2) : ℝ) : ℂ) - Complex.I * ((Real.sin (u ^ 2) : ℝ) : ℂ) := fun u ↦ by
    rw [show -Complex.I * (u : ℂ) ^ 2 = ((-(u ^ 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hc : IntervalIntegrable (fun u : ℝ ↦ ((Real.cos (u ^ 2) : ℝ) : ℂ)) volume a b :=
    (by fun_prop : Continuous fun u : ℝ ↦ ((Real.cos (u ^ 2) : ℝ) : ℂ)).intervalIntegrable a b
  have hs : IntervalIntegrable (fun u : ℝ ↦ Complex.I * ((Real.sin (u ^ 2) : ℝ) : ℂ)) volume a b :=
    (by fun_prop : Continuous fun u : ℝ ↦
      Complex.I * ((Real.sin (u ^ 2) : ℝ) : ℂ)).intervalIntegrable a b
  simp_rw [hpt]
  rw [intervalIntegral.integral_sub hc hs, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]

private lemma tendsto_intervalIntegral_exp_neg_I_sq_atTop (a : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ u in a..R, Complex.exp (-Complex.I * (u : ℂ) ^ 2)) atTop
      (𝓝 ((Real.fresnelCosTail a : ℂ) - Complex.I * (Real.fresnelSinTail a : ℂ))) := by
  have hc : Tendsto (fun R : ℝ ↦ ((∫ u in a..R, Real.cos (u ^ 2) : ℝ) : ℂ)) atTop
      (𝓝 (Real.fresnelCosTail a : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (Real.tendsto_intervalIntegral_cos_sq_atTop a)
  have hs : Tendsto (fun R : ℝ ↦ Complex.I * ((∫ u in a..R, Real.sin (u ^ 2) : ℝ) : ℂ)) atTop
      (𝓝 (Complex.I * (Real.fresnelSinTail a : ℂ))) :=
    tendsto_const_nhds.mul
      ((Complex.continuous_ofReal.tendsto _).comp (Real.tendsto_intervalIntegral_sin_sq_atTop a))
  exact (hc.sub hs).congr fun R ↦ (intervalIntegral_exp_neg_I_sq_eq a R).symm

private lemma integral_exp_neg_I_sq_neg_eq (a b : ℝ) :
    ∫ u in (-b)..(-a), Complex.exp (-Complex.I * (u : ℂ) ^ 2) =
      ∫ u in a..b, Complex.exp (-Complex.I * (u : ℂ) ^ 2) := by
  have h := intervalIntegral.integral_comp_neg
    (f := fun u : ℝ ↦ Complex.exp (-Complex.I * (u : ℂ) ^ 2)) (a := -b) (b := -a)
  simp only [neg_neg, Complex.ofReal_neg, neg_sq] at h
  exact h

/-- Symmetric improper convergence of the Fresnel tail integral
$\int_{-R}^{-\lambda} e^{-i u^2}\,du + \int_\lambda^R e^{-i u^2}\,du \to
\mathrm{fresnelNegTailTwo}(\lambda)$ as $R \to +\infty$. -/
theorem tendsto_integral_exp_neg_I_sq_abs_gt (lam : ℝ) :
    Tendsto (fun R : ℝ ↦
      (∫ u in (-R)..(-lam), Complex.exp (-Complex.I * (u : ℂ) ^ 2)) +
        (∫ u in lam..R, Complex.exp (-Complex.I * (u : ℂ) ^ 2)))
      atTop (𝓝 (fresnelNegTailTwo lam)) := by
  have h1 := tendsto_intervalIntegral_exp_neg_I_sq_atTop lam
  have h2 : Tendsto (fun R : ℝ ↦ 2 * ∫ u in lam..R, Complex.exp (-Complex.I * (u : ℂ) ^ 2))
      atTop (𝓝 (fresnelNegTailTwo lam)) := by
    rw [fresnelNegTailTwo_def]
    exact tendsto_const_nhds.mul h1
  refine h2.congr fun R ↦ ?_
  rw [integral_exp_neg_I_sq_neg_eq lam R, two_mul]

/-! ### 2. Repaired Lemma 3.3 Identity and Tail Bounds -/

private lemma hasDerivAt_exp_neg_I_sq_div_pow (m : ℕ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt
      (fun t : ℝ ↦ (Complex.I / (2 * (t : ℂ) ^ (m + 1))) * Complex.exp (-Complex.I * (t : ℂ) ^ 2))
      (Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ m)⁻¹ -
        (((m + 1 : ℕ) : ℂ) * Complex.I / 2) *
          (Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ (m + 2))⁻¹)) u := by
  have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  have hofReal : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt (x := u)
  have hden : HasDerivAt (fun t : ℝ ↦ 2 * (t : ℂ) ^ (m + 1))
      (2 * ((m + 1 : ℕ) : ℂ) * (u : ℂ) ^ m) u := by
    refine ((hofReal.pow (m + 1)).const_mul 2).congr_deriv ?_
    simp only [Nat.add_sub_cancel, mul_one]
    ring
  have hden_ne : 2 * (u : ℂ) ^ (m + 1) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero (m + 1) huc)
  have hfrac : HasDerivAt (fun t : ℝ ↦ Complex.I / (2 * (t : ℂ) ^ (m + 1)))
      (-(Complex.I * (2 * ((m + 1 : ℕ) : ℂ) * (u : ℂ) ^ m)) / (2 * (u : ℂ) ^ (m + 1)) ^ 2) u := by
    have hinv : HasDerivAt (fun t : ℝ ↦ (2 * (t : ℂ) ^ (m + 1))⁻¹)
        (-(2 * ((m + 1 : ℕ) : ℂ) * (u : ℂ) ^ m) / (2 * (u : ℂ) ^ (m + 1)) ^ 2) u :=
      hden.inv hden_ne
    refine ((hinv.const_mul Complex.I).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ (div_eq_mul_inv _ _).symm)).congr_deriv ?_
    ring
  have harg : HasDerivAt (fun t : ℝ ↦ -Complex.I * (t : ℂ) ^ 2) (-2 * Complex.I * (u : ℂ)) u := by
    refine ((hofReal.pow 2).const_mul (-Complex.I)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    ring
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ) ^ 2))
      (-2 * Complex.I * (u : ℂ) * Complex.exp (-Complex.I * (u : ℂ) ^ 2)) u :=
    harg.cexp.congr_deriv (by ring)
  refine (hfrac.mul hexp).congr_deriv ?_
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hp1 : (u : ℂ) ^ (m + 1) = (u : ℂ) ^ m * (u : ℂ) := pow_succ _ _
  have hp2 : (u : ℂ) ^ (m + 2) = (u : ℂ) ^ m * (u : ℂ) ^ 2 := by rw [pow_add]
  rw [hp1, hp2]
  field_simp [huc, h2]
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma integrableOn_exp_neg_I_sq_mul_inv_pow_Ioi {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : 2 ≤ m) :
    IntegrableOn (fun u : ℝ ↦ Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ m)⁻¹)
      (Ioi a) := by
  have hlt : -(m : ℝ) < -1 := by
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hmaj : IntegrableOn (fun u : ℝ ↦ u ^ (-(m : ℝ))) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt hlt ha
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ ↦ Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ m)⁻¹)
      (volume.restrict (Ioi a)) := by
    have hcont : ContinuousOn
        (fun u : ℝ ↦ Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ m)⁻¹) (Ioi a) :=
      ContinuousOn.mul (by fun_prop)
        (ContinuousOn.inv₀ (by fun_prop) fun u (hu : a < u) ↦
          pow_ne_zero m (Complex.ofReal_ne_zero.mpr (ha.trans hu).ne'))
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  refine hmaj.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : a < u)
  have hu_pos : 0 < u := ha.trans hu
  rw [norm_mul, norm_exp_neg_I_sq, one_mul, norm_inv, norm_pow,
    Complex.norm_of_nonneg hu_pos.le, Real.rpow_neg hu_pos.le, Real.rpow_natCast]

private lemma integrableOn_exp_neg_I_sq_mul_inv_sq_abs_gt {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun u : ℝ ↦ Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ 2)⁻¹)
      {u : ℝ | lam < |u|} := by
  have hset : {u : ℝ | lam < |u|} = Iio (-lam) ∪ Ioi lam := by
    ext u
    simp only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, lt_abs, lt_neg]
    tauto
  rw [hset]
  have hpos := integrableOn_exp_neg_I_sq_mul_inv_pow_Ioi hlam (m := 2) le_rfl
  have hneg : IntegrableOn
      (fun u : ℝ ↦ Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ 2)⁻¹) (Iio (-lam)) := by
    have hcomp := hpos.comp_neg
    have hpre : -(Ioi lam : Set ℝ) = Iio (-lam) := by
      ext u; simp
    rw [hpre] at hcomp
    refine hcomp.congr_fun (fun u _ ↦ ?_) measurableSet_Iio
    simp only [Complex.ofReal_neg, neg_sq]
  exact hneg.union hpos

private lemma integral_abs_gt_eq_two_mul_Ioi {lam : ℝ} (hlam : 0 < lam) :
    (∫ u in {u : ℝ | lam < |u|}, Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ 2)⁻¹) =
      2 * ∫ u in Ioi lam, Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ 2)⁻¹ := by
  have hset : {u : ℝ | lam < |u|} = Iio (-lam) ∪ Ioi lam := by
    ext u
    simp only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, lt_abs, lt_neg]
    tauto
  have hdisj : Disjoint (Iio (-lam)) (Ioi lam) := by
    rw [Set.disjoint_left]
    intro u hu1 hu2
    simp only [mem_Iio, mem_Ioi] at hu1 hu2
    linarith
  have hpos := integrableOn_exp_neg_I_sq_mul_inv_pow_Ioi hlam (m := 2) le_rfl
  have hneg : IntegrableOn
      (fun u : ℝ ↦ Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ 2)⁻¹) (Iio (-lam)) := by
    have hcomp := hpos.comp_neg
    have hpre : -(Ioi lam : Set ℝ) = Iio (-lam) := by
      ext u; simp
    rw [hpre] at hcomp
    refine hcomp.congr_fun (fun u _ ↦ ?_) measurableSet_Iio
    simp only [Complex.ofReal_neg, neg_sq]
  rw [hset, setIntegral_union hdisj measurableSet_Ioi hneg hpos]
  have hneg_eq :
      (∫ u in Iio (-lam), Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ 2)⁻¹) =
        ∫ u in Ioi lam, Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ 2)⁻¹ := by
    let f : ℝ → ℂ := fun u ↦ Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ 2)⁻¹
    have hneg_ic : IntegrableOn f (Iic (-lam)) := hneg.congr_set_ae Iio_ae_eq_Iic.symm
    have h1 : Tendsto (fun R : ℝ ↦ ∫ u in (-R)..(-lam), f u) atTop
        (𝓝 (∫ u in Iic (-lam), f u)) :=
      intervalIntegral_tendsto_integral_Iic (-lam) hneg_ic tendsto_neg_atTop_atBot
    have h1' : Tendsto (fun R : ℝ ↦ ∫ u in (-R)..(-lam), f u) atTop
        (𝓝 (∫ u in Iio (-lam), f u)) := by
      rwa [MeasureTheory.integral_Iic_eq_integral_Iio] at h1
    have h2 : Tendsto (fun R : ℝ ↦ ∫ u in lam..R, f u) atTop (𝓝 (∫ u in Ioi lam, f u)) :=
      intervalIntegral_tendsto_integral_Ioi lam hpos tendsto_id
    have heqR : ∀ R : ℝ, (∫ u in (-R)..(-lam), f u) = ∫ u in lam..R, f u := fun R ↦ by
      have h := intervalIntegral.integral_comp_neg (f := f) (a := -R) (b := -lam)
      simp only [f, neg_neg, Complex.ofReal_neg, neg_sq] at h
      exact h
    exact tendsto_nhds_unique (h1'.congr heqR) h2
  rw [hneg_eq, two_mul]

private lemma integral_Ioi_exp_neg_I_sq_inv_pow_ibp {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : 2 ≤ m) :
    (∫ u in Ioi a, Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ m)⁻¹) =
      -(Complex.I / (2 * (a : ℂ) ^ (m + 1))) * Complex.exp (-Complex.I * (a : ℂ) ^ 2) +
        (((m + 1 : ℕ) : ℂ) * Complex.I / 2) *
          ∫ u in Ioi a, Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ (m + 2))⁻¹ := by
  let g : ℝ → ℂ := fun t ↦
    (Complex.I / (2 * (t : ℂ) ^ (m + 1))) * Complex.exp (-Complex.I * (t : ℂ) ^ 2)
  let f₁ : ℝ → ℂ := fun u ↦ Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ m)⁻¹
  let f₂ : ℝ → ℂ := fun u ↦ Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ (m + 2))⁻¹
  have hf₁_int : IntegrableOn f₁ (Ioi a) := integrableOn_exp_neg_I_sq_mul_inv_pow_Ioi ha hm
  have hf₂_int : IntegrableOn f₂ (Ioi a) :=
    integrableOn_exp_neg_I_sq_mul_inv_pow_Ioi ha (by omega)
  have hlim₁ : Tendsto (fun R : ℝ ↦ ∫ u in a..R, f₁ u) atTop (𝓝 (∫ u in Ioi a, f₁ u)) :=
    intervalIntegral_tendsto_integral_Ioi a hf₁_int tendsto_id
  have hlim₂ : Tendsto (fun R : ℝ ↦ ∫ u in a..R, f₂ u) atTop (𝓝 (∫ u in Ioi a, f₂ u)) :=
    intervalIntegral_tendsto_integral_Ioi a hf₂_int tendsto_id
  have hlim_g : Tendsto g atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := (1 / 2 : ℝ))).div_atTop (tendsto_pow_atTop (by omega : m + 1 ≠ 0)))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t (ht : 0 < t)
    dsimp only [g]
    rw [norm_mul, norm_exp_neg_I_sq, mul_one, norm_div, Complex.norm_I, norm_mul, norm_pow,
      show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_of_nonneg ht.le]
    have hEq : 1 / (2 * t ^ (m + 1)) = (1 / 2) / t ^ (m + 1) := by ring
    exact hEq.le
  have hfin : ∀ᶠ R : ℝ in atTop,
      (∫ u in a..R, f₁ u) =
        g R - g a + (((m + 1 : ℕ) : ℂ) * Complex.I / 2) * ∫ u in a..R, f₂ u := by
    filter_upwards [eventually_ge_atTop a] with R hR
    have hpos_uIcc : ∀ u ∈ uIcc a R, 0 < u := fun u hu ↦ by
      rw [uIcc_of_le hR] at hu; exact lt_of_lt_of_le ha hu.1
    have hc₁ : ContinuousOn f₁ (uIcc a R) :=
      ContinuousOn.mul (by fun_prop)
        (ContinuousOn.inv₀ (by fun_prop) fun u hu ↦
          pow_ne_zero m (Complex.ofReal_ne_zero.mpr (hpos_uIcc u hu).ne'))
    have hc₂ : ContinuousOn f₂ (uIcc a R) :=
      ContinuousOn.mul (by fun_prop)
        (ContinuousOn.inv₀ (by fun_prop) fun u hu ↦
          pow_ne_zero (m + 2) (Complex.ofReal_ne_zero.mpr (hpos_uIcc u hu).ne'))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ hasDerivAt_exp_neg_I_sq_div_pow m (hpos_uIcc u hu).ne')
      (hc₁.intervalIntegrable.sub (hc₂.intervalIntegrable.const_mul _))
    rw [intervalIntegral.integral_sub hc₁.intervalIntegrable (hc₂.intervalIntegrable.const_mul _),
      intervalIntegral.integral_const_mul] at hftc
    linear_combination hftc
  have hlim_rhs : Tendsto (fun R : ℝ ↦
      g R - g a + (((m + 1 : ℕ) : ℂ) * Complex.I / 2) * ∫ u in a..R, f₂ u) atTop
      (𝓝 (0 - g a + (((m + 1 : ℕ) : ℂ) * Complex.I / 2) * ∫ u in Ioi a, f₂ u)) :=
    (hlim_g.sub tendsto_const_nhds).add (tendsto_const_nhds.mul hlim₂)
  have heq := tendsto_nhds_unique hlim₁ (hlim_rhs.congr' (hfin.mono fun R hR ↦ hR.symm))
  dsimp only [g, f₁, f₂] at heq
  rw [heq]
  ring

/-- Integration-by-parts identity for the symmetric Fresnel tail: for every $\lambda > 0$,
$u \mapsto e^{-i u^2} u^{-2}$ is integrable on $\{u \in \mathbb{R} : |u| > \lambda\}$ and
$$\mathrm{fresnelNegTailTwo}(\lambda) = \frac{e^{-i \lambda^2}}{i \lambda} +
\frac{i}{2} \int_{|u| > \lambda} e^{-i u^2} u^{-2}\,du.$$ -/
theorem fresnelNegTailTwo_eq {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun u : ℝ ↦ Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ 2)⁻¹)
      {u : ℝ | lam < |u|} ∧
    fresnelNegTailTwo lam =
      Complex.exp (-Complex.I * (lam : ℂ) ^ 2) / (Complex.I * (lam : ℂ)) +
        (Complex.I / 2) * ∫ u in {u : ℝ | lam < |u|},
          Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ 2)⁻¹ := by
  refine ⟨integrableOn_exp_neg_I_sq_mul_inv_sq_abs_gt hlam, ?_⟩
  let g : ℝ → ℂ := fun t ↦
    (Complex.I / (2 * (t : ℂ))) * Complex.exp (-Complex.I * (t : ℂ) ^ 2)
  let f₂ : ℝ → ℂ := fun u ↦ Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ 2)⁻¹
  have hf₂_int : IntegrableOn f₂ (Ioi lam) :=
    integrableOn_exp_neg_I_sq_mul_inv_pow_Ioi hlam (m := 2) le_rfl
  have hlim₁ := tendsto_intervalIntegral_exp_neg_I_sq_atTop lam
  have hlim₂ : Tendsto (fun R : ℝ ↦ ∫ u in lam..R, f₂ u) atTop (𝓝 (∫ u in Ioi lam, f₂ u)) :=
    intervalIntegral_tendsto_integral_Ioi lam hf₂_int tendsto_id
  have hlim_g : Tendsto g atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := (1 / 2 : ℝ))).div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t (ht : 0 < t)
    dsimp only [g]
    rw [norm_mul, norm_exp_neg_I_sq, mul_one, norm_div, Complex.norm_I, norm_mul,
      show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_of_nonneg ht.le]
    have hEq : 1 / (2 * t) = (1 / 2) / t := by ring
    exact hEq.le
  have hfin : ∀ᶠ R : ℝ in atTop,
      (∫ u in lam..R, Complex.exp (-Complex.I * (u : ℂ) ^ 2)) =
        g R - g lam + (Complex.I / 2) * ∫ u in lam..R, f₂ u := by
    filter_upwards [eventually_ge_atTop lam] with R hR
    have hpos_uIcc : ∀ u ∈ uIcc lam R, 0 < u := fun u hu ↦ by
      rw [uIcc_of_le hR] at hu; exact lt_of_lt_of_le hlam hu.1
    have hc₁ : ContinuousOn (fun u : ℝ ↦ Complex.exp (-Complex.I * (u : ℂ) ^ 2)) (uIcc lam R) :=
      (by fun_prop : Continuous fun u : ℝ ↦ Complex.exp (-Complex.I * (u : ℂ) ^ 2)).continuousOn
    have hc₂ : ContinuousOn f₂ (uIcc lam R) :=
      ContinuousOn.mul (by fun_prop)
        (ContinuousOn.inv₀ (by fun_prop) fun u hu ↦
          pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hpos_uIcc u hu).ne'))
    have hderiv : ∀ u ∈ uIcc lam R,
        HasDerivAt g (Complex.exp (-Complex.I * (u : ℂ) ^ 2) - (Complex.I / 2) * f₂ u) u := by
      intro u hu
      have hd := hasDerivAt_exp_neg_I_sq_div_pow 0 (hpos_uIcc u hu).ne'
      simpa only [pow_zero, inv_one, mul_one, zero_add, Nat.cast_one, one_mul, pow_one] using hd
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hc₁.intervalIntegrable.sub (hc₂.intervalIntegrable.const_mul _))
    rw [intervalIntegral.integral_sub hc₁.intervalIntegrable (hc₂.intervalIntegrable.const_mul _),
      intervalIntegral.integral_const_mul] at hftc
    linear_combination hftc
  have hlim_rhs : Tendsto (fun R : ℝ ↦ g R - g lam + (Complex.I / 2) * ∫ u in lam..R, f₂ u) atTop
      (𝓝 (0 - g lam + (Complex.I / 2) * ∫ u in Ioi lam, f₂ u)) :=
    (hlim_g.sub tendsto_const_nhds).add (tendsto_const_nhds.mul hlim₂)
  have hhalf := tendsto_nhds_unique hlim₁ (hlim_rhs.congr' (hfin.mono fun R hR ↦ hR.symm))
  rw [fresnelNegTailTwo_def, hhalf, integral_abs_gt_eq_two_mul_Ioi hlam]
  dsimp only [g, f₂]
  have hlamc : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  field_simp [hlamc, Complex.I_ne_zero]
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma norm_integral_Ioi_exp_neg_I_sq_inv_pow_le {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : 2 ≤ m) :
    ‖∫ u in Ioi a, Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ m)⁻¹‖ ≤
      1 / ((m - 1 : ℕ) * a ^ (m - 1)) := by
  have hm1_pos : (0 : ℝ) < (m - 1 : ℕ) := by exact_mod_cast (by omega : 0 < m - 1)
  have hlt : -(m : ℝ) < -1 := by
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hmaj_int : IntegrableOn (fun u : ℝ ↦ u ^ (-(m : ℝ))) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt hlt ha
  have hnorm_le : ‖∫ u in Ioi a, Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ m)⁻¹‖ ≤
      ∫ u in Ioi a, u ^ (-(m : ℝ)) := by
    refine norm_integral_le_of_norm_le hmaj_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : a < u)
    have hu_pos : 0 < u := ha.trans hu
    rw [norm_mul, norm_exp_neg_I_sq, one_mul, norm_inv, norm_pow,
      Complex.norm_of_nonneg hu_pos.le, Real.rpow_neg hu_pos.le, Real.rpow_natCast]
  have heval : (∫ u in Ioi a, u ^ (-(m : ℝ))) = 1 / ((m - 1 : ℕ) * a ^ (m - 1)) := by
    rw [integral_Ioi_rpow_of_lt hlt ha]
    have hexp : -(m : ℝ) + 1 = -((m - 1 : ℕ) : ℝ) := by
      have hm1 : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : m = m - 1 + 1)
      linarith
    rw [hexp, Real.rpow_neg ha.le, Real.rpow_natCast]
    field_simp [hm1_pos.ne', (pow_pos ha (m - 1)).ne']
  exact hnorm_le.trans_eq heval

/-- **Uniform $O(\lambda^{-1})$ Fresnel tail bound**: for every $\lambda > 0$,
$\|\mathrm{fresnelNegTailTwo}(\lambda)\| \le 2 / \lambda$. -/
theorem norm_fresnelNegTailTwo_le {lam : ℝ} (hlam : 0 < lam) :
    ‖fresnelNegTailTwo lam‖ ≤ 2 / lam := by
  rw [(fresnelNegTailTwo_eq hlam).2, integral_abs_gt_eq_two_mul_Ioi hlam]
  have hmain : ‖Complex.exp (-Complex.I * (lam : ℂ) ^ 2) / (Complex.I * (lam : ℂ))‖ = 1 / lam := by
    rw [norm_div, norm_exp_neg_I_sq, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_of_nonneg hlam.le]
  have hrem : ‖(Complex.I / 2) * (2 * ∫ u in Ioi lam,
      Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ 2)⁻¹)‖ ≤ 1 / lam := by
    rw [show (Complex.I / 2) * (2 * ∫ u in Ioi lam,
        Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ 2)⁻¹) =
        Complex.I * ∫ u in Ioi lam,
          Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ 2)⁻¹ by ring,
      norm_mul, Complex.norm_I, one_mul]
    simpa using norm_integral_Ioi_exp_neg_I_sq_inv_pow_le hlam (m := 2) le_rfl
  calc ‖Complex.exp (-Complex.I * (lam : ℂ) ^ 2) / (Complex.I * (lam : ℂ)) +
          (Complex.I / 2) * (2 * ∫ u in Ioi lam,
            Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ 2)⁻¹)‖
      ≤ ‖Complex.exp (-Complex.I * (lam : ℂ) ^ 2) / (Complex.I * (lam : ℂ))‖ +
          ‖(Complex.I / 2) * (2 * ∫ u in Ioi lam,
            Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ 2)⁻¹)‖ := norm_add_le _ _
    _ ≤ 1 / lam + 1 / lam := by rw [hmain]; gcongr
    _ = 2 / lam := by ring

/-- **$O(\lambda^{-3})$ asymptotic approximation** for `fresnelNegTailTwo`: for every
$\lambda > 0$, $\|\mathrm{fresnelNegTailTwo}(\lambda) - e^{-i \lambda^2} / (i \lambda)\| \le
1 / \lambda^3$. -/
theorem norm_fresnelNegTailTwo_sub_main_le {lam : ℝ} (hlam : 0 < lam) :
    ‖fresnelNegTailTwo lam - Complex.exp (-Complex.I * (lam : ℂ) ^ 2) / (Complex.I * (lam : ℂ))‖ ≤
      1 / lam ^ 3 := by
  have hconj_eq :
      fresnelNegTailTwo lam -
          Complex.exp (-Complex.I * (lam : ℂ) ^ 2) / (Complex.I * (lam : ℂ)) =
        2 * conj (((Real.fresnelCosTail lam : ℂ) + Complex.I * (Real.fresnelSinTail lam : ℂ)) -
          (-Complex.exp (Complex.I * (lam : ℂ) ^ 2) / (2 * Complex.I * (lam : ℂ)))) := by
    rw [fresnelNegTailTwo_def, map_sub, map_add, Complex.conj_ofReal, map_mul, Complex.conj_I,
      Complex.conj_ofReal, map_div₀, map_neg, ← Complex.exp_conj, map_mul, Complex.conj_I,
      map_pow, Complex.conj_ofReal, map_mul, map_mul, map_ofNat, Complex.conj_I,
      Complex.conj_ofReal]
    have hlamc : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    field_simp [hlamc, Complex.I_ne_zero]
    ring
  rw [hconj_eq, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_conj]
  calc 2 * ‖((Real.fresnelCosTail lam : ℂ) + Complex.I * (Real.fresnelSinTail lam : ℂ)) -
          (-Complex.exp (Complex.I * (lam : ℂ) ^ 2) / (2 * Complex.I * (lam : ℂ)))‖
      ≤ 2 * (1 / (2 * lam ^ 3)) :=
        mul_le_mul_of_nonneg_left (Real.norm_fresnelCosTail_add_im_fresnelSinTail_sub_le hlam)
          (by norm_num)
    _ = 1 / lam ^ 3 := by ring

/-! ### 3. Disproof of the Literal Un-Halved Lemma 3.3 Statement -/

/-- **Counterexample to the un-halved Fresnel tail identity**: the coefficient on
$\int_{|u| > \lambda} e^{-i u^2} u^{-2}\,du$ in the integration-by-parts decomposition of
`fresnelNegTailTwo` cannot be `Complex.I` (it must be `Complex.I / 2`), witnessed at
$\lambda = 2$. -/
theorem not_literal_lem_funnyexpint :
    ¬ ∀ lam : ℝ, 0 < lam →
      fresnelNegTailTwo lam =
        Complex.exp (-Complex.I * (lam : ℂ) ^ 2) / (Complex.I * (lam : ℂ)) +
          Complex.I * ∫ u in {u : ℝ | lam < |u|},
            Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ 2)⁻¹ := by
  intro hlit
  have h2 : (0 : ℝ) < 2 := by norm_num
  have htrue := (fresnelNegTailTwo_eq h2).2
  have hbad := hlit 2 h2
  have hzero_abs :
      (∫ u in {u : ℝ | (2 : ℝ) < |u|}, Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ 2)⁻¹) =
        0 := by
    have hdiff : (Complex.I / 2) * ∫ u in {u : ℝ | (2 : ℝ) < |u|},
        Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ 2)⁻¹ = 0 := by
      linear_combination htrue - hbad
    exact (mul_eq_zero.mp hdiff).resolve_left (div_ne_zero Complex.I_ne_zero (by norm_num))
  rw [integral_abs_gt_eq_two_mul_Ioi h2] at hzero_abs
  have hI2_zero :
      (∫ u in Ioi (2 : ℝ), Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ 2)⁻¹) = 0 :=
    (mul_eq_zero.mp hzero_abs).resolve_left (by norm_num)
  have hibp2 := integral_Ioi_exp_neg_I_sq_inv_pow_ibp h2 (m := 2) le_rfl
  have hibp4 := integral_Ioi_exp_neg_I_sq_inv_pow_ibp h2 (m := 4) (by norm_num)
  have hI6_le :
      ‖∫ u in Ioi (2 : ℝ), Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ 6)⁻¹‖ ≤ 1 / 160 := by
    simpa only [show (6 - 1 : ℕ) = 5 by rfl] using
      (norm_integral_Ioi_exp_neg_I_sq_inv_pow_le h2 (m := 6) (by norm_num)).trans_eq (by norm_num)
  have hI4_le :
      ‖∫ u in Ioi (2 : ℝ), Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ 4)⁻¹‖ ≤ 1 / 32 := by
    rw [hibp4]
    have ht1 : ‖-(Complex.I / (2 * ((2 : ℝ) : ℂ) ^ (4 + 1))) *
        Complex.exp (-Complex.I * ((2 : ℝ) : ℂ) ^ 2)‖ = 1 / 64 := by
      rw [norm_mul, norm_neg, norm_exp_neg_I_sq, mul_one, norm_div, Complex.norm_I, norm_mul,
        norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
      norm_num
    have ht2 : ‖(((4 + 1 : ℕ) : ℂ) * Complex.I / 2) *
        ∫ u in Ioi (2 : ℝ), Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ (4 + 2))⁻¹‖ ≤
        1 / 64 := by
      rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_I, mul_one,
        show ‖(2 : ℂ)‖ = 2 by norm_num]
      calc ((4 + 1 : ℕ) : ℝ) / 2 *
              ‖∫ u in Ioi (2 : ℝ), Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ 6)⁻¹‖
          ≤ (5 / 2) * (1 / 160) := by
            have hcast : ((4 + 1 : ℕ) : ℝ) / 2 = 5 / 2 := by norm_num
            rw [hcast]
            exact mul_le_mul_of_nonneg_left hI6_le (by norm_num)
        _ = 1 / 64 := by norm_num
    calc ‖-(Complex.I / (2 * ((2 : ℝ) : ℂ) ^ (4 + 1))) *
              Complex.exp (-Complex.I * ((2 : ℝ) : ℂ) ^ 2) +
            (((4 + 1 : ℕ) : ℂ) * Complex.I / 2) *
              ∫ u in Ioi (2 : ℝ), Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ (4 + 2))⁻¹‖
        ≤ ‖-(Complex.I / (2 * ((2 : ℝ) : ℂ) ^ (4 + 1))) *
              Complex.exp (-Complex.I * ((2 : ℝ) : ℂ) ^ 2)‖ +
          ‖(((4 + 1 : ℕ) : ℂ) * Complex.I / 2) *
              ∫ u in Ioi (2 : ℝ), Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ (4 + 2))⁻¹‖ :=
          norm_add_le _ _
      _ ≤ 1 / 64 + 1 / 64 := by rw [ht1]; gcongr
      _ = 1 / 32 := by norm_num
  have hmain2 :
      ‖-(Complex.I / (2 * ((2 : ℝ) : ℂ) ^ (2 + 1))) *
        Complex.exp (-Complex.I * ((2 : ℝ) : ℂ) ^ 2)‖ = 1 / 16 := by
    rw [norm_mul, norm_neg, norm_exp_neg_I_sq, mul_one, norm_div, Complex.norm_I, norm_mul,
      norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
    norm_num
  have hrem2 :
      ‖(((2 + 1 : ℕ) : ℂ) * Complex.I / 2) *
        ∫ u in Ioi (2 : ℝ), Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ (2 + 2))⁻¹‖ ≤
        3 / 64 := by
    rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_I, mul_one,
      show ‖(2 : ℂ)‖ = 2 by norm_num]
    calc ((2 + 1 : ℕ) : ℝ) / 2 *
            ‖∫ u in Ioi (2 : ℝ), Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ 4)⁻¹‖
        ≤ (3 / 2) * (1 / 32) := by
          have hcast : ((2 + 1 : ℕ) : ℝ) / 2 = 3 / 2 := by norm_num
          rw [hcast]
          exact mul_le_mul_of_nonneg_left hI4_le (by norm_num)
      _ = 3 / 64 := by norm_num
  have hcontra : (1 / 16 : ℝ) ≤ 3 / 64 := by
    rw [hI2_zero] at hibp2
    have heq : -(Complex.I / (2 * ((2 : ℝ) : ℂ) ^ (2 + 1))) *
        Complex.exp (-Complex.I * ((2 : ℝ) : ℂ) ^ 2) =
        -((((2 + 1 : ℕ) : ℂ) * Complex.I / 2) *
          ∫ u in Ioi (2 : ℝ), Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ (2 + 2))⁻¹) := by
      linear_combination -hibp2
    calc (1 / 16 : ℝ)
        = ‖-(Complex.I / (2 * ((2 : ℝ) : ℂ) ^ (2 + 1))) *
            Complex.exp (-Complex.I * ((2 : ℝ) : ℂ) ^ 2)‖ := hmain2.symm
      _ = ‖(((2 + 1 : ℕ) : ℂ) * Complex.I / 2) *
            ∫ u in Ioi (2 : ℝ),
              Complex.exp (-Complex.I * (u : ℂ) ^ 2) * ((u : ℂ) ^ (2 + 2))⁻¹‖ := by
          rw [heq, norm_neg]
      _ ≤ 3 / 64 := hrem2
  norm_num at hcontra

/-! ### 4. Rescaled Full-Line and Off-Center Tail Fresnel Evaluations -/

private lemma fresnelNegTailTwo_zero :
    fresnelNegTailTwo 0 =
      Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) * ((Real.sqrt Real.pi : ℝ) : ℂ) := by
  rw [fresnelNegTailTwo_def, Real.fresnelCosTail_zero, Real.fresnelSinTail_zero]
  rw [show -Complex.I * (Real.pi / 4 : ℂ) = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsqrt_rel : Real.sqrt (Real.pi / 2) = Real.sqrt 2 / 2 * Real.sqrt Real.pi := by
    rw [Real.sqrt_div Real.pi_pos.le]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]
    nlinarith
  rw [hsqrt_rel]
  push_cast
  ring

private lemma intervalIntegral_exp_neg_I_mul_sq_rescale {α : ℝ} (hα : 0 < α) (c a b : ℝ) :
    ∫ u in (c + a)..(c + b), Complex.exp (-Complex.I * (α : ℂ) * ((u - c : ℝ) : ℂ) ^ 2) =
      ((1 / Real.sqrt α : ℝ) : ℂ) *
        ∫ t in (a * Real.sqrt α)..(b * Real.sqrt α), Complex.exp (-Complex.I * (t : ℂ) ^ 2) := by
  set s : ℝ := Real.sqrt α
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hα
  have hshift := intervalIntegral.integral_comp_add_left
    (f := fun u : ℝ ↦ Complex.exp (-Complex.I * (α : ℂ) * ((u - c : ℝ) : ℂ) ^ 2)) c
    (a := a) (b := b)
  simp only [add_sub_cancel_left] at hshift
  rw [← hshift]
  have hscale := intervalIntegral.integral_comp_mul_right
    (f := fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ) ^ 2)) (a := a) (b := b) (c := s) hs_pos.ne'
  have harg_eq : ∀ v : ℝ,
      Complex.exp (-Complex.I * ((v * s : ℝ) : ℂ) ^ 2) =
        Complex.exp (-Complex.I * (α : ℂ) * (v : ℂ) ^ 2) := fun v ↦ by
    congr 1
    have hs2 : (s : ℂ) ^ 2 = (α : ℂ) := by
      exact_mod_cast Real.sq_sqrt hα.le
    push_cast
    linear_combination -Complex.I * (v : ℂ) ^ 2 * hs2
  simp_rw [harg_eq] at hscale
  rw [hscale, Complex.real_smul, one_div]

/-- **Rescaled full-line Fresnel evaluation**: for $\alpha > 0$ and $c \in \mathbb{R}$,
$\int_{c - R}^{c + R} e^{-i \alpha (u - c)^2}\,du \to e^{-i \pi / 4} \sqrt{\pi / \alpha}$ as
$R \to +\infty$. -/
theorem tendsto_integral_exp_neg_I_mul_sq {α : ℝ} (hα : 0 < α) (c : ℝ) :
    Tendsto (fun R : ℝ ↦
      ∫ u in (c - R)..(c + R), Complex.exp (-Complex.I * (α : ℂ) * ((u - c : ℝ) : ℂ) ^ 2))
      atTop (𝓝 (Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) *
        ((Real.sqrt (Real.pi / α) : ℝ) : ℂ))) := by
  set s : ℝ := Real.sqrt α
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hα
  have hscale : Tendsto (fun R : ℝ ↦ R * s) atTop atTop :=
    tendsto_id.atTop_mul_const hs_pos
  have hbase : Tendsto (fun T : ℝ ↦
      ∫ t in (-T)..T, Complex.exp (-Complex.I * (t : ℂ) ^ 2)) atTop
      (𝓝 (fresnelNegTailTwo 0)) := by
    have h0 := (tendsto_const_nhds (x := (2 : ℂ))).mul
      (tendsto_intervalIntegral_exp_neg_I_sq_atTop 0)
    rw [← fresnelNegTailTwo_def] at h0
    refine h0.congr fun T ↦ ?_
    have hcont : Continuous (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ) ^ 2)) := by fun_prop
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-T) 0 (μ := volume))
      (hcont.intervalIntegrable 0 T (μ := volume))
    rw [← hsplit]
    have heven := integral_exp_neg_I_sq_neg_eq 0 T
    rw [neg_zero] at heven
    rw [heven, two_mul]
  have hlim : Tendsto (fun R : ℝ ↦
      ((1 / s : ℝ) : ℂ) * ∫ t in (-(R * s))..(R * s), Complex.exp (-Complex.I * (t : ℂ) ^ 2))
      atTop (𝓝 (((1 / s : ℝ) : ℂ) * fresnelNegTailTwo 0)) :=
    tendsto_const_nhds.mul (hbase.comp hscale)
  have htarget : ((1 / s : ℝ) : ℂ) * fresnelNegTailTwo 0 =
      Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) * ((Real.sqrt (Real.pi / α) : ℝ) : ℂ) := by
    rw [fresnelNegTailTwo_zero, Real.sqrt_div Real.pi_pos.le]
    push_cast
    ring
  rw [htarget] at hlim
  refine hlim.congr fun R ↦ ?_
  have hr := intervalIntegral_exp_neg_I_mul_sq_rescale hα c (-R) R
  simpa [sub_eq_add_neg, neg_mul] using hr.symm

/-- **Rescaled off-center Fresnel tail convergence**: for $\alpha > 0$, $\Delta \in \mathbb{R}$,
and $c \in \mathbb{R}$,
$\int_{c - R}^{c - \Delta} e^{-i \alpha (u - c)^2}\,du +
\int_{c + \Delta}^{c + R} e^{-i \alpha (u - c)^2}\,du \to
\alpha^{-1/2} \mathrm{fresnelNegTailTwo}(\Delta \sqrt{\alpha})$ as $R \to +\infty$. -/
theorem tendsto_integral_exp_neg_I_mul_sq_off {α : ℝ} (hα : 0 < α) (Δ c : ℝ) :
    Tendsto (fun R : ℝ ↦
      (∫ u in (c - R)..(c - Δ), Complex.exp (-Complex.I * (α : ℂ) * ((u - c : ℝ) : ℂ) ^ 2)) +
        (∫ u in (c + Δ)..(c + R), Complex.exp (-Complex.I * (α : ℂ) * ((u - c : ℝ) : ℂ) ^ 2)))
      atTop (𝓝 (((1 / Real.sqrt α : ℝ) : ℂ) * fresnelNegTailTwo (Δ * Real.sqrt α))) := by
  set s : ℝ := Real.sqrt α
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hα
  have hscale : Tendsto (fun R : ℝ ↦ R * s) atTop atTop :=
    tendsto_id.atTop_mul_const hs_pos
  have htail := tendsto_integral_exp_neg_I_sq_abs_gt (Δ * s)
  have hlim := tendsto_const_nhds (x := ((1 / s : ℝ) : ℂ)) |>.mul (htail.comp hscale)
  refine hlim.congr fun R ↦ ?_
  have hL : ∫ u in (c - R)..(c - Δ), Complex.exp (-Complex.I * (α : ℂ) * ((u - c : ℝ) : ℂ) ^ 2) =
      ((1 / s : ℝ) : ℂ) *
        ∫ t in (-(R * s))..(-(Δ * s)), Complex.exp (-Complex.I * (t : ℂ) ^ 2) := by
    have h := intervalIntegral_exp_neg_I_mul_sq_rescale hα c (-R) (-Δ)
    rw [show c + -R = c - R by ring, show c + -Δ = c - Δ by ring,
      show -R * Real.sqrt α = -(R * s) by ring, show -Δ * Real.sqrt α = -(Δ * s) by ring] at h
    exact h
  have hR := intervalIntegral_exp_neg_I_mul_sq_rescale hα c Δ R
  dsimp only [Function.comp_apply]
  rw [hL, hR, mul_add]

/-- **Rescaled Fresnel tail norm bound**: for $\alpha > 0$ and $\Delta > 0$,
$\|\alpha^{-1/2} \mathrm{fresnelNegTailTwo}(\Delta \sqrt{\alpha})\| \le
2 / (\alpha \Delta)$. -/
theorem norm_rescaled_fresnel_tail_le {α Δ : ℝ} (hα : 0 < α) (hΔ : 0 < Δ) :
    ‖((1 / Real.sqrt α : ℝ) : ℂ) * fresnelNegTailTwo (Δ * Real.sqrt α)‖ ≤ 2 / (α * Δ) := by
  have hs_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  rw [norm_mul, Complex.norm_of_nonneg (by positivity)]
  calc (1 / Real.sqrt α) * ‖fresnelNegTailTwo (Δ * Real.sqrt α)‖
      ≤ (1 / Real.sqrt α) * (2 / (Δ * Real.sqrt α)) :=
        mul_le_mul_of_nonneg_left (norm_fresnelNegTailTwo_le (mul_pos hΔ hs_pos)) (by positivity)
    _ = 2 / (α * Δ) := by
        have hsq : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα.le
        field_simp [hs_pos.ne', hΔ.ne', hα.ne']
        nlinarith

/-- **Symmetric interval vs. full-line Fresnel error bound**: for $\alpha > 0$, $\Delta > 0$, and
$c \in \mathbb{R}$,
$\|\int_{c - \Delta}^{c + \Delta} e^{-i \alpha (u - c)^2}\,du -
e^{-i \pi / 4} \sqrt{\pi / \alpha}\| \le 2 / (\alpha \Delta)$. -/
theorem norm_integral_exp_neg_I_mul_sq_Icc_sub_full_le {α Δ : ℝ} (hα : 0 < α) (hΔ : 0 < Δ)
    (c : ℝ) :
    ‖(∫ u in (c - Δ)..(c + Δ), Complex.exp (-Complex.I * (α : ℂ) * ((u - c : ℝ) : ℂ) ^ 2)) -
        Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) * ((Real.sqrt (Real.pi / α) : ℝ) : ℂ)‖ ≤
      2 / (α * Δ) := by
  let f : ℝ → ℂ := fun u ↦ Complex.exp (-Complex.I * (α : ℂ) * ((u - c : ℝ) : ℂ) ^ 2)
  have hf_cont : Continuous f := by fun_prop
  have hfull := tendsto_integral_exp_neg_I_mul_sq hα c
  have hoff := tendsto_integral_exp_neg_I_mul_sq_off hα Δ c
  have hsub : Tendsto (fun R : ℝ ↦ (∫ u in (c - R)..(c + R), f u) - ∫ u in (c - Δ)..(c + Δ), f u)
      atTop
      (𝓝 (Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) * ((Real.sqrt (Real.pi / α) : ℝ) : ℂ) -
        ∫ u in (c - Δ)..(c + Δ), f u)) :=
    hfull.sub tendsto_const_nhds
  have hcongr : ∀ R : ℝ,
      (∫ u in (c - R)..(c + R), f u) - (∫ u in (c - Δ)..(c + Δ), f u) =
        (∫ u in (c - R)..(c - Δ), f u) + (∫ u in (c + Δ)..(c + R), f u) := fun R ↦ by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (c - R) (c - Δ) (μ := volume))
      (hf_cont.intervalIntegrable (c - Δ) (c + Δ) (μ := volume))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (c - R) (c + Δ) (μ := volume))
      (hf_cont.intervalIntegrable (c + Δ) (c + R) (μ := volume))
    linear_combination -h1 - h2
  have heq := tendsto_nhds_unique (hsub.congr hcongr) hoff
  have hneg : (∫ u in (c - Δ)..(c + Δ), f u) -
      Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) * ((Real.sqrt (Real.pi / α) : ℝ) : ℂ) =
      -(((1 / Real.sqrt α : ℝ) : ℂ) * fresnelNegTailTwo (Δ * Real.sqrt α)) := by
    linear_combination -heq
  rw [show (∫ u in (c - Δ)..(c + Δ), Complex.exp (-Complex.I * (α : ℂ) * ((u - c : ℝ) : ℂ) ^ 2)) -
      Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) * ((Real.sqrt (Real.pi / α) : ℝ) : ℂ) =
      -(((1 / Real.sqrt α : ℝ) : ℂ) * fresnelNegTailTwo (Δ * Real.sqrt α)) from hneg, norm_neg]
  exact norm_rescaled_fresnel_tail_le hα hΔ

end Papers.arxiv_2205_04576
