module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay Bhattiprolu, Euiwoong Lee, and Madhur
   Tulsiani, "Separating the NP-Hardness of the Grothendieck Problem from the Little-Grothendieck
   Problem", lipics-itcs-2022-22, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.22. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_itcs_2022_22.Norms
public import Papers.lipics_itcs_2022_22.LTFNoiseStability
public import CslibFrontier.Foundations.BooleanAnalysis.LevelWeight
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.BooleanAnalysis.LevelK
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Probability.Gaussian.CDF
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Foundations.Probability.Gaussian.Stein
import CslibFrontier.Probability.BitString.Rademacher
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Perturbed Regular Linear Threshold Functions (Lemma 2.12)

This module formalizes Section 2.6, Lemma 2.12 of Bhattiprolu–Lee–Tulsiani (ITCS 2022):
for any `λ`-perturbed regular LTF `g` with `‖a‖_{ℓ_2} ≥ 1 / (4 π)` and `‖a‖_{ℓ_∞} ≤ ε`,

1. the disagreement fraction between `g` and `sgn(⟨a, x⟩)` (or `sgn(⟨a, x⟩ - λ f(x))`, or ties
   `⟨a, x⟩ = λ f(x)`) is at most `4 √(2 π) λ + 80 π ε`;
2. the degree-1 Fourier weight satisfies the exact bound
   `W_1(g) ≤ 2 / π + 2^(5/4) π^(1/4) √λ + 20000 √ε`.

## Main results

* `Papers.lipics_itcs_2022_22.perturbedLTF_disagreement_le`: Lemma 2.12, Part 1.
* `Papers.lipics_itcs_2022_22.perturbedLTF_levelWeight_one_le`: Lemma 2.12, Part 2.
-/

public section

namespace Papers.lipics_itcs_2022_22

open Finset MeasureTheory ProbabilityTheory Real Set
open Cslib.BitString
open scoped BigOperators NNReal ENNReal Topology

private noncomputable abbrev Φ : ℝ → ℝ := cdf (gaussianReal 0 1)

/-! ### Part 1: Lemma 2.12 — Disagreement Bound for Perturbed Regular LTFs -/

private lemma abs_coord_le_of_ellPNorm_top {ι : Type*} [Fintype ι] {a : ι → ℝ} {ε : ℝ}
    (h : ellPNorm ⊤ a ≤ ε) (i : ι) : |a i| ≤ ε := by
  rw [ellPNorm_top] at h
  exact (show |a i| ≤ ‖a‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm a i).trans h

private lemma dens_abs_sum_le_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    (dens {x : ι → Bool | |∑ i, a i * signVal (x i)| ≤ t} : ℝ) =
      2 * (dens {x : ι → Bool | ∑ i, a i * signVal (x i) ≤ t} : ℝ) - 1 := by
  have hpt (x : ι → Bool) :
      (if |∑ i, a i * signVal (x i)| ≤ t then (1 : ℝ) else 0) =
        (if ∑ i, a i * signVal (x i) ≤ t then 1 else 0) +
        (if ∑ i, a i * signVal (!x i) ≤ t then 1 else 0) - 1 := by
    have hneg : ∑ i, a i * signVal (!x i) = -(∑ i, a i * signVal (x i)) := by
      simp [signVal_not, Finset.sum_neg_distrib]
    rw [hneg]
    by_cases h1 : ∑ i, a i * signVal (x i) ≤ t <;>
      by_cases h2 : -(∑ i, a i * signVal (x i)) ≤ t
    · have habs : |∑ i, a i * signVal (x i)| ≤ t := abs_le.mpr ⟨by linarith, h1⟩
      simp [habs, h1, h2]
    · have habs : ¬ |∑ i, a i * signVal (x i)| ≤ t := fun h => h2 (by linarith [(abs_le.mp h).1])
      simp [habs, h1, h2]
    · have habs : ¬ |∑ i, a i * signVal (x i)| ≤ t := fun h => h1 (abs_le.mp h).2
      simp [habs, h1, h2]
    · linarith
  have hexp : 𝔼 x : ι → Bool, (if |∑ i, a i * signVal (x i)| ≤ t then (1 : ℝ) else 0) =
      (𝔼 x : ι → Bool, (if ∑ i, a i * signVal (x i) ≤ t then (1 : ℝ) else 0)) +
      (𝔼 x : ι → Bool, (if ∑ i, a i * signVal (!x i) ≤ t then (1 : ℝ) else 0)) - 1 := by
    simp_rw [hpt, Finset.expect_sub_distrib, Finset.expect_add_distrib,
      Finset.expect_const Finset.univ_nonempty]
  have hcomp : 𝔼 x : ι → Bool, (if ∑ i, a i * signVal (!x i) ≤ t then (1 : ℝ) else 0) =
      𝔼 x : ι → Bool, (if ∑ i, a i * signVal (x i) ≤ t then (1 : ℝ) else 0) :=
    Fintype.expect_comp_not (f := fun x : ι → Bool =>
      if ∑ i, a i * signVal (x i) ≤ t then (1 : ℝ) else 0)
  rw [hcomp] at hexp
  simp only [Fintype.expect_boole] at hexp
  linarith

private lemma two_mul_cdf_std_sub_one_le {t : ℝ} (ht : 0 ≤ t) :
    2 * Φ t - 1 ≤ √(2 / π) * t := by
  have hanti := gaussianReal_real_Iic_add_le 0 0 (v := 1) one_ne_zero ht
  rw [zero_add, NNReal.coe_one, mul_one] at hanti
  have h0 : (gaussianReal 0 1).real (Iic 0) = 1 / 2 := by
    rw [← cdf_eq_real, cdf_gaussianReal_zero_zero one_ne_zero]; norm_num
  have hΦ : Φ t = (gaussianReal 0 1).real (Iic t) := cdf_eq_real _ _
  have hsqrt : 2 / √(2 * π) = √(2 / π) := by
    have hpi : 0 < π := Real.pi_pos
    rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2), Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
    have h2 : √2 ≠ 0 := by positivity
    have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    linarith
  rw [h0] at hanti
  rw [hΦ]
  calc 2 * (gaussianReal 0 1).real (Iic t) - 1
      ≤ 2 * (1 / 2 + t / √(2 * π)) - 1 := by linarith
    _ = (2 / √(2 * π)) * t := by ring
    _ = √(2 / π) * t := by rw [hsqrt]

private lemma sum_sq_eq_one_of_ellPNorm_two {ι : Type*} [Fintype ι] {u : ι → ℝ}
    (hu2 : ellPNorm 2 u = 1) : ∑ i, u i ^ 2 = 1 := by
  have h := ellPNorm_two u
  rw [hu2] at h
  have hsq := congrArg (· ^ 2) h.symm
  rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at hsq
  simpa using hsq

private lemma dens_abs_sum_unit_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) {δ t : ℝ}
    (hu2 : ellPNorm 2 u = 1) (hu_inf : ellPNorm ⊤ u ≤ δ) (ht : 0 < t) :
    (dens {x : ι → Bool | |∑ i, u i * signVal (x i)| ≤ t} : ℝ) ≤
      √(2 / π) * t + 20 * δ := by
  rw [dens_abs_sum_le_eq u ht]
  have hu2_pos : 0 < ellPNorm 2 u := by rw [hu2]; norm_num
  have hbe := berryEsseen_rademacher u hu2_pos t
  rw [hu2, div_one, one_pow, div_one] at hbe
  have hu2_sum : ∑ i, u i ^ 2 = 1 := sum_sq_eq_one_of_ellPNorm_two hu2
  have h3 : ellPNorm 3 u ^ 3 ≤ δ := by
    rw [ellPNorm_three_pow_three]
    calc ∑ i, |u i| ^ 3 = ∑ i, |u i| * u i ^ 2 := by
          refine sum_congr rfl fun i _ => ?_; rw [← sq_abs (u i)]; ring
      _ ≤ ∑ i, δ * u i ^ 2 := sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (abs_coord_le_of_ellPNorm_top hu_inf i) (sq_nonneg _)
      _ = δ := by rw [← mul_sum, hu2_sum, mul_one]
  have hle : (dens {x : ι → Bool | ∑ i, u i * signVal (x i) ≤ t} : ℝ) ≤ Φ t + 10 * δ := by
    have := (le_abs_self _).trans hbe
    linarith
  have hcdf := two_mul_cdf_std_sub_one_le ht.le
  linarith

private lemma ellPNorm_two_smul_inv {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : 0 < ellPNorm 2 a) :
    ellPNorm 2 ((ellPNorm 2 a)⁻¹ • a) = 1 := by
  rw [ellPNorm_two]
  have hsum : ∑ i, a i ^ 2 = ellPNorm 2 a ^ 2 := by
    rw [ellPNorm_two, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  have h1 : ∑ i, ((ellPNorm 2 a)⁻¹ • a) i ^ 2 = (ellPNorm 2 a)⁻¹ ^ 2 * ∑ i, a i ^ 2 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
  rw [h1, hsum, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 ha.ne'), Real.sqrt_one]

private lemma ellPNorm_top_smul_inv_le {ι : Type*} [Fintype ι] {a : ι → ℝ} {ε : ℝ}
    (ha : 0 < ellPNorm 2 a) (ha_inf : ellPNorm ⊤ a ≤ ε) :
    ellPNorm ⊤ ((ellPNorm 2 a)⁻¹ • a) ≤ ε / ellPNorm 2 a := by
  rw [ellPNorm_top] at ha_inf ⊢
  rw [pi_norm_le_iff_of_nonneg (div_nonneg ((norm_nonneg a).trans ha_inf) ha.le)]
  intro i
  rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos ha,
    inv_mul_eq_div]
  exact div_le_div_of_nonneg_right
    ((show |a i| ≤ ‖a‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm a i).trans ha_inf) ha.le

private lemma dens_mono_set {α : Type*} [Fintype α]
    {p q : α → Prop} [DecidablePred p] [DecidablePred q] (h : ∀ x, p x → q x) :
    (dens {x : α | p x} : ℝ) ≤ (dens {x : α | q x} : ℝ) := by
  rw [← Fintype.expect_boole, ← Fintype.expect_boole]
  refine Finset.expect_le_expect fun x _ => ?_
  by_cases hp : p x
  · simp [hp, h x hp]
  · by_cases hq : q x <;> simp [hp, hq]

/-- **Lemma 2.12 (Part 1, Disagreement Bound)**: if `‖a‖_{ℓ_2} ≥ 1 / (4 π)`, `‖a‖_{ℓ_∞} ≤ ε`,
`lam ∈ (0, 1)`, and `g(x) = sgn(⟨a, x⟩ - lam · f(x))` whenever `⟨a, x⟩ - lam · f(x) ≠ 0` (for
`{±1}`-valued `f, g`), then the fraction of inputs on which `g(x)` disagrees with `sgn(⟨a, x⟩)`
or with `sgn(⟨a, x⟩ - lam · f(x))`, or on which `⟨a, x⟩ - lam · f(x) = 0`, is at most
`4 √(2 π) lam + 80 π ε`. -/
theorem perturbedLTF_disagreement_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {ε lam : ℝ} (hε : 0 ≤ ε) (hlam : 0 < lam) (_hlam1 : lam < 1)
    (ha2 : 1 / (4 * π) ≤ ellPNorm 2 a) (ha_inf : ellPNorm ⊤ a ≤ ε)
    (f g : (ι → Bool) → ℝ) (hf : ∀ x, |f x| = 1) (_hg : ∀ x, |g x| = 1)
    (hpert : ∀ x, ∑ i, a i * signVal (x i) - lam * f x ≠ 0 →
      g x = sgn (∑ i, a i * signVal (x i) - lam * f x)) :
    (dens {x : ι → Bool |
        g x ≠ ltf a 0 x ∨ g x ≠ sgn (∑ i, a i * signVal (x i) - lam * f x) ∨
          ∑ i, a i * signVal (x i) - lam * f x = 0} : ℝ) ≤
      4 * √(2 * π) * lam + 80 * π * ε := by
  have ha2_pos : 0 < ellPNorm 2 a := lt_of_lt_of_le (by positivity) ha2
  have hsub : (dens {x : ι → Bool |
      g x ≠ ltf a 0 x ∨ g x ≠ sgn (∑ i, a i * signVal (x i) - lam * f x) ∨
        ∑ i, a i * signVal (x i) - lam * f x = 0} : ℝ) ≤
      (dens {x : ι → Bool | |∑ i, a i * signVal (x i)| ≤ lam} : ℝ) := by
    refine dens_mono_set fun x hx => ?_
    by_contra hgt
    push Not at hgt
    have hlf : |lam * f x| = lam := by rw [abs_mul, abs_of_pos hlam, hf x, mul_one]
    have hne : ∑ i, a i * signVal (x i) - lam * f x ≠ 0 := by
      intro heq
      have : |∑ i, a i * signVal (x i)| = |lam * f x| := congrArg abs (sub_eq_zero.mp heq)
      linarith
    have hsgn : sgn (∑ i, a i * signVal (x i) - lam * f x) = ltf a 0 x := by
      rw [ltf_eq, sub_zero]
      rcases lt_or_ge (∑ i, a i * signVal (x i)) 0 with hlt | hge
      · have hlt' : ∑ i, a i * signVal (x i) < -lam := by
          rw [abs_of_neg hlt] at hgt; linarith
        have hlt2 : ∑ i, a i * signVal (x i) - lam * f x < 0 := by
          have := (abs_le.mp hlf.le).1; linarith
        rw [sgn_of_neg hlt2, sgn_of_neg hlt]
      · have hgt' : lam < ∑ i, a i * signVal (x i) := by
          rw [abs_of_nonneg hge] at hgt; linarith
        have hgt2 : 0 ≤ ∑ i, a i * signVal (x i) - lam * f x := by
          have := (abs_le.mp hlf.le).2; linarith
        rw [sgn_of_nonneg hgt2, sgn_of_nonneg hge]
    have hgx := hpert x hne
    rcases hx with h1 | h2 | h3
    · exact h1 (hgx.trans hsgn)
    · exact h2 hgx
    · exact hne h3
  set u : ι → ℝ := (ellPNorm 2 a)⁻¹ • a
  set τ : ℝ := lam / ellPNorm 2 a
  have hτ_pos : 0 < τ := div_pos hlam ha2_pos
  have hu2 : ellPNorm 2 u = 1 := ellPNorm_two_smul_inv ha2_pos
  have hu_inf : ellPNorm ⊤ u ≤ ε / ellPNorm 2 a := ellPNorm_top_smul_inv_le ha2_pos ha_inf
  have heq : (dens {x : ι → Bool | |∑ i, a i * signVal (x i)| ≤ lam} : ℝ) =
      (dens {x : ι → Bool | |∑ i, u i * signVal (x i)| ≤ τ} : ℝ) := by
    congr 1; congr 1; ext x
    have hu_sum : ∑ i, u i * signVal (x i) = (∑ i, a i * signVal (x i)) / ellPNorm 2 a := by
      simp only [u, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, div_mul_eq_mul_div,
        ← Finset.sum_div]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hu_sum, abs_div, abs_of_pos ha2_pos, τ]
    exact (div_le_div_iff_of_pos_right ha2_pos).symm
  refine hsub.trans ?_
  rw [heq]
  refine (dens_abs_sum_unit_le u hu2 hu_inf hτ_pos).trans ?_
  have hinv : (ellPNorm 2 a)⁻¹ ≤ 4 * π := by
    rw [inv_le_comm₀ ha2_pos (by positivity)]
    simpa [one_div] using ha2
  have hτ_le : τ ≤ 4 * π * lam := by
    simp only [τ, div_eq_mul_inv]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hinv hlam.le
  have hδ_le : ε / ellPNorm 2 a ≤ 4 * π * ε := by
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right hinv hε
  have hterm1 : √(2 / π) * τ ≤ 4 * √(2 * π) * lam := by
    have hcoeff : √(2 / π) * (4 * π) = 4 * √(2 * π) := by
      have hpi : 0 < π := Real.pi_pos
      rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2), Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
      have hsq : √π * √π = π := Real.mul_self_sqrt hpi.le
      have hpi_ne : √π ≠ 0 := by positivity
      field_simp
      nlinarith
    calc √(2 / π) * τ ≤ √(2 / π) * (4 * π * lam) :=
          mul_le_mul_of_nonneg_left hτ_le (by positivity)
      _ = (√(2 / π) * (4 * π)) * lam := by ring
      _ = 4 * √(2 * π) * lam := by rw [hcoeff]
  linarith

/-! ### Part 2: Lemma 2.12 — Exact Level-1 Weight Bound for Perturbed Regular LTFs -/

private lemma integral_abs_stdGaussian :
    ∫ z : ℝ, |z| ∂gaussianReal 0 1 = √(2 / π) := by
  have hint_pos : IntegrableOn (fun z : ℝ => z * exp (-(1 / 2 : ℝ) * z ^ 2)) (Ioi 0) volume := by
    have h1 := integrable_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
    exact h1.integrableOn
  have hval_pos : ∫ z in Ioi (0 : ℝ), z * exp (-(1 / 2 : ℝ) * z ^ 2) = 1 := by
    have hderiv (z : ℝ) :
        HasDerivAt (fun t : ℝ => -exp (-(1 / 2 : ℝ) * t ^ 2))
          (z * exp (-(1 / 2 : ℝ) * z ^ 2)) z := by
      have h1 : HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * t ^ 2) (-z) z := by
        simpa using ((hasDerivAt_pow 2 z).const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
      exact (h1.exp.neg).congr_deriv (by ring)
    have htend : Filter.Tendsto (fun t : ℝ => -exp (-(1 / 2 : ℝ) * t ^ 2)) Filter.atTop (𝓝 0) := by
      have hlin : Filter.Tendsto (fun t : ℝ => -(1 / 2 : ℝ) * t ^ 2) Filter.atTop Filter.atBot := by
        have hsq : Filter.Tendsto (fun t : ℝ => t ^ 2) Filter.atTop Filter.atTop :=
          Filter.tendsto_pow_atTop (by norm_num)
        exact Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) hsq
      simpa using (Real.tendsto_exp_atBot.comp hlin).neg
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
      (fun z _ => hderiv z) hint_pos htend
    simpa using hftc
  have heven : ∫ z : ℝ, |z| * gaussianPDFReal 0 1 z =
      2 * ∫ z in Ioi (0 : ℝ), z * gaussianPDFReal 0 1 z := by
    have hsplit : ∫ z : ℝ, |z| * gaussianPDFReal 0 1 z =
        (∫ z in Iic (0 : ℝ), |z| * gaussianPDFReal 0 1 z) +
        (∫ z in Ioi (0 : ℝ), |z| * gaussianPDFReal 0 1 z) := by
      have hi : Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) := by
        simpa [Real.norm_eq_abs] using
          (memLp_one_iff_integrable.mp (memLp_id_gaussianReal (μ := 0) (v := 1) 1).norm)
      have hint_all : Integrable (fun z : ℝ => |z| * gaussianPDFReal 0 1 z) volume := by
        have h := (integrable_gaussianReal_iff_integrable_mul_gaussianPDFReal (μ := 0) (v := 1)
          (g := fun z : ℝ => |z|) one_ne_zero).1 hi
        refine h.congr (ae_of_all _ fun z => by simp [mul_comm])
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_all.integrableOn hint_all.integrableOn, Iic_union_Ioi, setIntegral_univ]
    have hpos_eq : ∫ z in Ioi (0 : ℝ), |z| * gaussianPDFReal 0 1 z =
        ∫ z in Ioi (0 : ℝ), z * gaussianPDFReal 0 1 z :=
      setIntegral_congr_fun measurableSet_Ioi fun z hz => by rw [abs_of_pos hz]
    have hneg_eq : ∫ z in Iic (0 : ℝ), |z| * gaussianPDFReal 0 1 z =
        ∫ z in Ioi (0 : ℝ), z * gaussianPDFReal 0 1 z := by
      have hcomp := integral_comp_neg_Ioi (0 : ℝ) (fun z : ℝ => |z| * gaussianPDFReal 0 1 z)
      rw [neg_zero] at hcomp
      rw [← hcomp]
      refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
      rw [abs_neg, abs_of_pos hz]
      simp [gaussianPDFReal_def]
    linarith
  have hpdf : ∫ z in Ioi (0 : ℝ), z * gaussianPDFReal 0 1 z = (√(2 * π))⁻¹ := by
    have hcongr : ∀ z : ℝ, z * gaussianPDFReal 0 1 z =
        (√(2 * π))⁻¹ * (z * exp (-(1 / 2 : ℝ) * z ^ 2)) := fun z => by
      simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
      have : -z ^ 2 / 2 = -(1 / 2 : ℝ) * z ^ 2 := by ring
      rw [this]; ring
    simp_rw [hcongr]
    rw [integral_const_mul, hval_pos, mul_one]
  have hmeas : ∫ z : ℝ, |z| ∂gaussianReal 0 1 = ∫ z : ℝ, |z| * gaussianPDFReal 0 1 z := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    congr 1; ext z; simp [smul_eq_mul, mul_comm]
  rw [hmeas, heven, hpdf]
  have hpi : 0 < π := Real.pi_pos
  rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2), Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2ne : √2 ≠ 0 := by positivity
  have hpine : √π ≠ 0 := by positivity
  field_simp
  -- done by field_simp? Let's ensure equality cleanly
  nlinarith

private lemma expect_abs_unit_rademacher_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) (hu2 : ellPNorm 2 u = 1) (hu_inf : ellPNorm ⊤ u ≤ δ) :
    |(𝔼 x : ι → Bool, |∑ i, u i * signVal (x i)|) - √(2 / π)| ≤ 22 * √δ := by
  have hu2_sum : ∑ i, u i ^ 2 = 1 := sum_sq_eq_one_of_ellPNorm_two hu2
  set M : ℝ := 1 / √δ
  have hM : 0 < M := by positivity
  have htail (r : ℝ) (hr : 0 ≤ r) : 0 ≤ r - min r M ∧ r - min r M ≤ r ^ 2 / M := by
    refine ⟨sub_nonneg.mpr (min_le_left _ _), ?_⟩
    rcases le_total r M with hle | hge
    · rw [min_eq_left hle, sub_self]; positivity
    · rw [min_eq_right hge, le_div_iff₀ hM]; nlinarith
  -- Step 1: Rademacher truncation error ≤ 1 / M
  have hS2 : 𝔼 x : ι → Bool, (∑ i, u i * signVal (x i)) ^ 2 = 1 := by
    rw [expect_sq_sum_mul_signVal, hu2_sum]
  have hrad_tr : |(𝔼 x : ι → Bool, |∑ i, u i * signVal (x i)|) -
      (𝔼 x : ι → Bool, min |∑ i, u i * signVal (x i)| M)| ≤ 1 / M := by
    rw [← Finset.expect_sub_distrib, abs_of_nonneg (Finset.expect_nonneg fun x _ =>
      (htail _ (abs_nonneg _)).1)]
    calc 𝔼 x : ι → Bool, (|∑ i, u i * signVal (x i)| - min |∑ i, u i * signVal (x i)| M)
        ≤ 𝔼 x : ι → Bool, ((∑ i, u i * signVal (x i)) ^ 2 / M) :=
          Finset.expect_le_expect fun x _ => by
            simpa [sq_abs] using (htail _ (abs_nonneg _)).2
      _ = (𝔼 x : ι → Bool, (∑ i, u i * signVal (x i)) ^ 2) / M := by
          simp_rw [div_eq_mul_inv, ← Finset.expect_mul]
      _ = 1 / M := by rw [hS2]
  -- Step 2: Gaussian truncation error ≤ 1 / M
  have hgauss_int_abs : Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) := by
    simpa [Real.norm_eq_abs] using
      (memLp_one_iff_integrable.mp (memLp_id_gaussianReal (μ := 0) (v := 1) 1).norm)
  have hgauss_int_min : Integrable (fun z : ℝ => min |z| M) (gaussianReal 0 1) := by
    refine (integrable_const M).mono'
      (by fun_prop : Continuous fun z => min |z| M).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg z) hM.le)]
    exact min_le_right _ _
  have hgauss_int_sq : Integrable (fun z : ℝ => z ^ 2 / M) (gaussianReal 0 1) := by
    have h2 : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) := by
      simpa using (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
    exact h2.div_const M
  have hgauss_tr : |√(2 / π) - ∫ z : ℝ, min |z| M ∂gaussianReal 0 1| ≤ 1 / M := by
    rw [← integral_abs_stdGaussian, ← integral_sub hgauss_int_abs hgauss_int_min,
      abs_of_nonneg (integral_nonneg fun z => (htail _ (abs_nonneg _)).1)]
    calc ∫ z : ℝ, (|z| - min |z| M) ∂gaussianReal 0 1
        ≤ ∫ z : ℝ, (z ^ 2 / M) ∂gaussianReal 0 1 :=
          integral_mono (hgauss_int_abs.sub hgauss_int_min) hgauss_int_sq fun z => by
            simpa [sq_abs] using (htail _ (abs_nonneg _)).2
      _ = (∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1) / M := integral_div M _
      _ = 1 / M := by rw [integral_sq_gaussianReal]
  -- Step 3: Compare truncated expectations via layer-cake representation on (0, M]
  have hmin_eq (r : ℝ) (hr : 0 ≤ r) :
      min r M = ∫ t in Ioc (0 : ℝ) M, (1 - if r ≤ t then (1 : ℝ) else 0) := by
    have hcongr : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) M)),
        (1 - if r ≤ t then (1 : ℝ) else 0) = (Ioc 0 (min r M)).indicator (fun _ => (1 : ℝ)) t := by
      have hne : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) M)), t ≠ r := by
        rw [ae_iff]
        have : {t : ℝ | ¬ t ≠ r} = {r} := by ext t; simp
        rw [this, Measure.restrict_apply (measurableSet_singleton r)]
        exact measure_mono_null Set.inter_subset_left (measure_singleton r)
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with t ht htr
      by_cases hlt : t < r
      · have hnot : ¬ r ≤ t := not_le.mpr hlt
        have hmem : t ∈ Ioc 0 (min r M) := ⟨ht.1, le_min hlt.le ht.2⟩
        simp [hnot, hmem]
      · have hle : r ≤ t := not_lt.mp hlt
        have hgt : r < t := lt_of_le_of_ne hle htr.symm
        have hnot : t ∉ Ioc 0 (min r M) := fun hm => not_lt.mpr (hm.2.trans (min_le_left _ _)) hgt
        simp [hle, hnot]
    rw [integral_congr_ae hcongr,
      setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right (min_le_right _ _)),
      setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (le_min hr hM.le)]
  have hrad_cake : 𝔼 x : ι → Bool, min |∑ i, u i * signVal (x i)| M =
      ∫ t in Ioc (0 : ℝ) M, (1 - (dens {x : ι → Bool | |∑ i, u i * signVal (x i)| ≤ t} : ℝ)) := by
    have hpt : ∀ x : ι → Bool, min |∑ i, u i * signVal (x i)| M =
        ∫ t in Ioc (0 : ℝ) M, (1 - if |∑ i, u i * signVal (x i)| ≤ t then (1 : ℝ) else 0) :=
      fun x => hmin_eq _ (abs_nonneg _)
    simp_rw [hpt, Fintype.expect_eq_sum_div_card]
    have hint (x : ι → Bool) :
        IntegrableOn (fun t : ℝ => 1 - if |∑ i, u i * signVal (x i)| ≤ t then (1 : ℝ) else 0)
          (Ioc 0 M) volume := by
      refine (integrableOn_const (C := (1 : ℝ)) (by simp)).sub ?_
      have hm : MeasurableSet {t : ℝ | |∑ i, u i * signVal (x i)| ≤ t} := measurableSet_Ici
      refine (integrableOn_const (C := (1 : ℝ)) (by simp)).mono' ?_ (ae_of_all _ fun t => ?_)
      · exact (measurable_const.ite hm measurable_const).aestronglyMeasurable
      · split_ifs <;> simp
    rw [← MeasureTheory.integral_finsetSum _ fun x _ => hint x, ← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    rw [← Fintype.expect_eq_sum_div_card, Finset.expect_sub_distrib,
      Finset.expect_const Finset.univ_nonempty, Fintype.expect_boole]
  have hgauss_cake : ∫ z : ℝ, min |z| M ∂gaussianReal 0 1 =
      ∫ t in Ioc (0 : ℝ) M, (1 - (2 * Φ t - 1)) := by
    have hpt (z : ℝ) : min |z| M =
        ∫ t in Ioc (0 : ℝ) M, (1 - if |z| ≤ t then (1 : ℝ) else 0) :=
      hmin_eq _ (abs_nonneg _)
    simp_rw [hpt]
    have hF_int : Integrable (fun p : ℝ × ℝ => 1 - if |p.1| ≤ p.2 then (1 : ℝ) else 0)
        ((gaussianReal 0 1).prod (volume.restrict (Ioc 0 M))) := by
      have hmeas : MeasurableSet {p : ℝ × ℝ | |p.1| ≤ p.2} :=
        measurableSet_le (by fun_prop) (by fun_prop)
      refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun p => ?_)
      · exact (measurable_const.sub
          (measurable_const.ite hmeas measurable_const)).aestronglyMeasurable
      · split_ifs <;> norm_num
    rw [integral_integral_swap hF_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have hmeas_z : MeasurableSet {z : ℝ | |z| ≤ t} := by
      have : {z : ℝ | |z| ≤ t} = Icc (-t) t := by ext z; simp [abs_le]
      rw [this]; exact measurableSet_Icc
    rw [integral_sub (integrable_const 1)
      ((integrable_const (1 : ℝ)).mono'
        (measurable_const.ite hmeas_z measurable_const).aestronglyMeasurable
        (ae_of_all _ fun z => by split_ifs <;> simp)),
      integral_const, probReal_univ, one_smul]
    congr 1
    have hind : (fun z : ℝ => if |z| ≤ t then (1 : ℝ) else 0) =
        (Icc (-t) t).indicator (fun _ => (1 : ℝ)) := by
      funext z
      by_cases h : |z| ≤ t
      · simp [h, Set.mem_Icc, abs_le.mp h]
      · have hnot : z ∉ Icc (-t) t := fun hm => h (abs_le.mpr hm)
        simp [h, hnot]
    rw [hind, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one]
    have hsub : Icc (-t) t = Iic t \ Iio (-t) := by
      ext z; simp only [Set.mem_Icc, Set.mem_sdiff, Set.mem_Iic, Set.mem_Iio, not_lt]; tauto
    have hmono : Iio (-t) ⊆ Iic t := fun z hz => le_trans (le_of_lt hz) (by linarith [ht.1])
    have hsym := cdf_gaussianReal_neg (v := 1) one_ne_zero t
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [hsub, measureReal_sdiff (μ := gaussianReal 0 1) hmono measurableSet_Iio,
      ← cdf_eq_real, measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real]
    change Φ t - Φ (-t) = 2 * Φ t - 1
    rw [show Φ (-t) = 1 - Φ t from hsym]
    ring
  -- Step 4: Bound |hrad_cake - hgauss_cake| ≤ 20 * δ * M using Berry–Esseen on (0, M]
  have hcomp_tr : |(𝔼 x : ι → Bool, min |∑ i, u i * signVal (x i)| M) -
      ∫ z : ℝ, min |z| M ∂gaussianReal 0 1| ≤ 20 * δ * M := by
    rw [hrad_cake, hgauss_cake]
    have hint1 : IntegrableOn
        (fun t : ℝ => 1 - (dens {x : ι → Bool | |∑ i, u i * signVal (x i)| ≤ t} : ℝ))
        (Ioc 0 M) volume := by
      refine (integrableOn_const (C := (1 : ℝ)) (by simp)).sub ?_
      have hmono : Monotone (fun t : ℝ =>
          (dens {x : ι → Bool | |∑ i, u i * signVal (x i)| ≤ t} : ℝ)) :=
        fun s t hst => dens_mono_set fun x hx => le_trans hx hst
      exact (integrableOn_const (C := (1 : ℝ)) (by simp)).mono'
        hmono.measurable.aestronglyMeasurable
        (ae_of_all _ fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg (NNRat.cast_nonneg _)]
          exact_mod_cast Finset.dens_le_one)
    have hint2 : IntegrableOn (fun t : ℝ => 1 - (2 * Φ t - 1)) (Ioc 0 M) volume := by
      have hc : Continuous (fun t : ℝ => 1 - (2 * Φ t - 1)) :=
        continuous_const.sub ((continuous_const.mul
          (continuous_cdf_gaussianReal 0 one_ne_zero)).sub continuous_const)
      exact hc.integrableOn_Ioc
    rw [← integral_sub hint1 hint2]
    have hbe_pt (t : ℝ) (ht : 0 < t) :
        |(1 - (dens {x : ι → Bool | |∑ i, u i * signVal (x i)| ≤ t} : ℝ)) -
          (1 - (2 * Φ t - 1))| ≤ 20 * δ := by
      rw [dens_abs_sum_le_eq u ht]
      have hring : (1 - (2 * (dens {x : ι → Bool | ∑ i, u i * signVal (x i) ≤ t} : ℝ) - 1)) -
          (1 - (2 * Φ t - 1)) =
          -2 * ((dens {x : ι → Bool | ∑ i, u i * signVal (x i) ≤ t} : ℝ) - Φ t) := by ring
      rw [hring, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hbe := berryEsseen_rademacher u (by rw [hu2]; norm_num) t
      rw [hu2, div_one, one_pow, div_one] at hbe
      have h3 : ellPNorm 3 u ^ 3 ≤ δ := by
        rw [ellPNorm_three_pow_three]
        calc ∑ i, |u i| ^ 3 = ∑ i, |u i| * u i ^ 2 := by
              refine sum_congr rfl fun i _ => ?_; rw [← sq_abs (u i)]; ring
          _ ≤ ∑ i, δ * u i ^ 2 := sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right (abs_coord_le_of_ellPNorm_top hu_inf i) (sq_nonneg _)
          _ = δ := by rw [← mul_sum, hu2_sum, mul_one]
      linarith
    have hbound := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (0 : ℝ) M)
      (f := fun t : ℝ =>
        (1 - (dens {x : ι → Bool | |∑ i, u i * signVal (x i)| ≤ t} : ℝ)) - (1 - (2 * Φ t - 1)))
      (C := 20 * δ) (by simp) fun t ht => by
        rw [Real.norm_eq_abs]; exact hbe_pt t ht.1
    rw [Real.norm_eq_abs, measureReal_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hM.le] at hbound
    exact hbound
  -- Combine Steps 1, 2, 3 with M = 1 / √δ
  have hM_inv : 1 / M = √δ := by simp [M]
  have hδM : 20 * δ * M = 20 * √δ := by
    simp only [M]
    have hsq : √δ * √δ = δ := Real.mul_self_sqrt hδ.le
    have hne : √δ ≠ 0 := by positivity
    field_simp
    nlinarith
  have htri : |(𝔼 x : ι → Bool, |∑ i, u i * signVal (x i)|) - √(2 / π)| ≤
      |(𝔼 x : ι → Bool, |∑ i, u i * signVal (x i)|) -
        (𝔼 x : ι → Bool, min |∑ i, u i * signVal (x i)| M)| +
      |(𝔼 x : ι → Bool, min |∑ i, u i * signVal (x i)| M) -
        ∫ z : ℝ, min |z| M ∂gaussianReal 0 1| +
      |√(2 / π) - ∫ z : ℝ, min |z| M ∂gaussianReal 0 1| := by
    have h1 := abs_sub_le (𝔼 x : ι → Bool, |∑ i, u i * signVal (x i)|)
      (𝔼 x : ι → Bool, min |∑ i, u i * signVal (x i)| M) (√(2 / π))
    have h2 := abs_sub_le (𝔼 x : ι → Bool, min |∑ i, u i * signVal (x i)| M)
      (∫ z : ℝ, min |z| M ∂gaussianReal 0 1) (√(2 / π))
    rw [abs_sub_comm (∫ z : ℝ, min |z| M ∂gaussianReal 0 1) (√(2 / π))] at h2
    linarith
  linarith

private lemma levelWeight_one_signed_indicator_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Set (ι → Bool)) (hdisj : Disjoint A B) :
    levelWeight 1 (fun x => A.indicator (1 : (ι → Bool) → ℝ) x - B.indicator 1 x) ≤
      2 * (𝔼 x, (A ∪ B).indicator (1 : (ι → Bool) → ℝ) x) ^ 2 *
        log (2 / 𝔼 x, (A ∪ B).indicator (1 : (ι → Bool) → ℝ) x) := by
  set p₁ : ℝ := 𝔼 x, A.indicator (1 : (ι → Bool) → ℝ) x
  set p₂ : ℝ := 𝔼 x, B.indicator (1 : (ι → Bool) → ℝ) x
  set p : ℝ := 𝔼 x, (A ∪ B).indicator (1 : (ι → Bool) → ℝ) x
  have hp₁ : 0 ≤ p₁ := Finset.expect_nonneg fun x _ =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hp₂ : 0 ≤ p₂ := Finset.expect_nonneg fun x _ =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hp_eq : p = p₁ + p₂ := by
    simp only [p, p₁, p₂, ← Finset.expect_add_distrib]
    refine Finset.expect_congr rfl fun x _ => ?_
    exact congrFun (Set.indicator_union_of_disjoint hdisj (1 : (ι → Bool) → ℝ)) x
  have hp : 0 ≤ p := by linarith
  rcases hp.eq_or_lt with hp0 | hp_pos
  · have hp₁0 : p₁ = 0 := by linarith
    have hp₂0 : p₂ = 0 := by linarith
    have hA : ∀ x, A.indicator (1 : (ι → Bool) → ℝ) x = 0 := fun x => by
      by_contra hne
      have hpos : 0 < A.indicator (1 : (ι → Bool) → ℝ) x :=
        lt_of_le_of_ne (Set.indicator_nonneg (fun _ _ => zero_le_one) x) (Ne.symm hne)
      have hsum_pos : 0 < ∑ y : ι → Bool, A.indicator (1 : (ι → Bool) → ℝ) y :=
        Finset.sum_pos' (fun y _ => Set.indicator_nonneg (fun _ _ => zero_le_one) y)
          ⟨x, Finset.mem_univ x, hpos⟩
      have hcard_pos : (0 : ℝ) < Fintype.card (ι → Bool) := by positivity
      have : 0 < p₁ := by
        simp only [p₁, Fintype.expect_eq_sum_div_card]
        exact div_pos hsum_pos hcard_pos
      linarith
    have hB : ∀ x, B.indicator (1 : (ι → Bool) → ℝ) x = 0 := fun x => by
      by_contra hne
      have hpos : 0 < B.indicator (1 : (ι → Bool) → ℝ) x :=
        lt_of_le_of_ne (Set.indicator_nonneg (fun _ _ => zero_le_one) x) (Ne.symm hne)
      have hsum_pos : 0 < ∑ y : ι → Bool, B.indicator (1 : (ι → Bool) → ℝ) y :=
        Finset.sum_pos' (fun y _ => Set.indicator_nonneg (fun _ _ => zero_le_one) y)
          ⟨x, Finset.mem_univ x, hpos⟩
      have hcard_pos : (0 : ℝ) < Fintype.card (ι → Bool) := by positivity
      have : 0 < p₂ := by
        simp only [p₂, Fintype.expect_eq_sum_div_card]
        exact div_pos hsum_pos hcard_pos
      linarith
    have hzero : (fun x => A.indicator (1 : (ι → Bool) → ℝ) x - B.indicator 1 x) = 0 := by
      funext x; simp [hA x, hB x]
    rw [hzero, levelWeight_one]
    simp [fourierCoeff, ← hp0]
  -- Now p > 0: Minkowski on level-1 Fourier vector + sharp Level-1 inequality
  set a : ι → ℝ := fun i => fourierCoeff (A.indicator 1) {i}
  set b : ι → ℝ := fun i => fourierCoeff (B.indicator 1) {i}
  have hsub_fc (i : ι) :
      fourierCoeff (fun x => A.indicator (1 : (ι → Bool) → ℝ) x - B.indicator 1 x) {i} =
        a i - b i := by
    simp only [a, b, fourierCoeff, sub_mul, Finset.expect_sub_distrib]
  have hW_eq : levelWeight 1 (fun x => A.indicator (1 : (ι → Bool) → ℝ) x - B.indicator 1 x) =
      ∑ i, (a i - b i) ^ 2 := by
    rw [levelWeight_one]; exact sum_congr rfl fun i _ => by rw [hsub_fc i]
  have hmink : ∑ i, (a i - b i) ^ 2 ≤ (√(∑ i, a i ^ 2) + √(∑ i, b i ^ 2)) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
    have hcs' : |∑ i, a i * b i| ≤ √(∑ i, a i ^ 2) * √(∑ i, b i ^ 2) := by
      rw [← Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _), ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hcs
    have hneg : -(∑ i, a i * b i) ≤ √(∑ i, a i ^ 2) * √(∑ i, b i ^ 2) :=
      (neg_le_abs _).trans hcs'
    have hexp : ∑ i, (a i - b i) ^ 2 = (∑ i, a i ^ 2) + (∑ i, b i ^ 2) - 2 * ∑ i, a i * b i := by
      have hpt (i : ι) : (a i - b i) ^ 2 = a i ^ 2 + b i ^ 2 - 2 * (a i * b i) := by ring
      simp_rw [hpt, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    rw [hexp, add_sq, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    linarith
  have hW1 : ∑ i, a i ^ 2 ≤ 2 * p₁ ^ 2 * log p₁⁻¹ := by
    simpa only [levelWeight_one, a, p₁] using levelWeight_one_indicator_le A
  have hW2 : ∑ i, b i ^ 2 ≤ 2 * p₂ ^ 2 * log p₂⁻¹ := by
    simpa only [levelWeight_one, b, p₂] using levelWeight_one_indicator_le B
  have hlog1 : 0 ≤ p₁ * log p₁⁻¹ := by
    rcases hp₁.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
    · have hp1_le : p₁ ≤ 1 := by
        calc p₁ ≤ 𝔼 _ : ι → Bool, (1 : ℝ) := Finset.expect_le_expect fun x _ => by
              by_cases hx : x ∈ A <;> simp [hx]
          _ = 1 := Finset.expect_const Finset.univ_nonempty 1
      rw [log_inv]
      exact mul_nonneg hpos.le (neg_nonneg.mpr (Real.log_nonpos hpos.le hp1_le))
  have hlog2 : 0 ≤ p₂ * log p₂⁻¹ := by
    rcases hp₂.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
    · have hp2_le : p₂ ≤ 1 := by
        calc p₂ ≤ 𝔼 _ : ι → Bool, (1 : ℝ) := Finset.expect_le_expect fun x _ => by
              by_cases hx : x ∈ B <;> simp [hx]
          _ = 1 := Finset.expect_const Finset.univ_nonempty 1
      rw [log_inv]
      exact mul_nonneg hpos.le (neg_nonneg.mpr (Real.log_nonpos hpos.le hp2_le))
  have hlogsum : p₁ * log p₁⁻¹ + p₂ * log p₂⁻¹ ≤ p * log (2 / p) := by
    have hterm (q : ℝ) (hq : 0 ≤ q) : q * log q⁻¹ - q * log (2 / p) ≤ p / 2 - q := by
      rcases hq.eq_or_lt with rfl | hq_pos
      · simp; linarith
      · have hlog : log (p / (2 * q)) ≤ p / (2 * q) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have heq : q * log q⁻¹ - q * log (2 / p) = q * log (p / (2 * q)) := by
          rw [← mul_sub, ← Real.log_div (by positivity) (by positivity)]
          congr 2; field_simp
        rw [heq]
        calc q * log (p / (2 * q)) ≤ q * (p / (2 * q) - 1) :=
              mul_le_mul_of_nonneg_left hlog hq_pos.le
          _ = p / 2 - q := by field_simp
    have h1 := hterm p₁ hp₁
    have h2 := hterm p₂ hp₂
    have h3 : (p₁ + p₂) * log (2 / p) = p * log (2 / p) := by rw [hp_eq]
    linarith
  have hcs2 : (√(2 * p₁ ^ 2 * log p₁⁻¹) + √(2 * p₂ ^ 2 * log p₂⁻¹)) ^ 2 ≤
      2 * (p₁ + p₂) * (p₁ * log p₁⁻¹ + p₂ * log p₂⁻¹) := by
    have hr1 : 0 ≤ 2 * p₁ ^ 2 * log p₁⁻¹ := by
      have : 2 * p₁ ^ 2 * log p₁⁻¹ = 2 * p₁ * (p₁ * log p₁⁻¹) := by ring
      rw [this]; exact mul_nonneg (by positivity) hlog1
    have hr2 : 0 ≤ 2 * p₂ ^ 2 * log p₂⁻¹ := by
      have : 2 * p₂ ^ 2 * log p₂⁻¹ = 2 * p₂ * (p₂ * log p₂⁻¹) := by ring
      rw [this]; exact mul_nonneg (by positivity) hlog2
    rw [add_sq, Real.sq_sqrt hr1, Real.sq_sqrt hr2]
    have hcross : 2 * √(2 * p₁ ^ 2 * log p₁⁻¹) * √(2 * p₂ ^ 2 * log p₂⁻¹) ≤
        2 * p₁ * (p₂ * log p₂⁻¹) + 2 * p₂ * (p₁ * log p₁⁻¹) := by
      have hsq_nonneg : 0 ≤ (√(2 * p₁ * (p₂ * log p₂⁻¹)) - √(2 * p₂ * (p₁ * log p₁⁻¹))) ^ 2 :=
        sq_nonneg _
      have ha_nn : 0 ≤ 2 * p₁ * (p₂ * log p₂⁻¹) := mul_nonneg (by positivity) hlog2
      have hb_nn : 0 ≤ 2 * p₂ * (p₁ * log p₁⁻¹) := mul_nonneg (by positivity) hlog1
      rw [sub_sq, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn] at hsq_nonneg
      have hprod : √(2 * p₁ ^ 2 * log p₁⁻¹) * √(2 * p₂ ^ 2 * log p₂⁻¹) =
          √(2 * p₁ * (p₂ * log p₂⁻¹)) * √(2 * p₂ * (p₁ * log p₁⁻¹)) := by
        rw [← Real.sqrt_mul hr1, ← Real.sqrt_mul ha_nn]
        congr 1; ring
      linarith
    nlinarith
  rw [hW_eq]
  refine hmink.trans ?_
  calc (√(∑ i, a i ^ 2) + √(∑ i, b i ^ 2)) ^ 2
      ≤ (√(2 * p₁ ^ 2 * log p₁⁻¹) + √(2 * p₂ ^ 2 * log p₂⁻¹)) ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (add_le_add (Real.sqrt_le_sqrt hW1) (Real.sqrt_le_sqrt hW2)) 2
    _ ≤ 2 * (p₁ + p₂) * (p₁ * log p₁⁻¹ + p₂ * log p₂⁻¹) := hcs2
    _ ≤ 2 * p * (p * log (2 / p)) := by
        rw [← hp_eq]
        exact mul_le_mul_of_nonneg_left hlogsum (by positivity)
    _ = 2 * p ^ 2 * log (2 / p) := by ring

private lemma levelWeight_one_le_one_of_abs_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → ℝ) (hg : ∀ x, |g x| = 1) : levelWeight 1 g ≤ 1 := by
  have hsq : ∀ x, g x ^ 2 = 1 := fun x => by rw [← sq_abs, hg x, one_pow]
  have hsum := sum_levelWeight g
  have hle : levelWeight 1 g ≤ ∑ k ∈ range (Fintype.card ι + 1), levelWeight k g := by
    by_cases h1 : 1 ∈ range (Fintype.card ι + 1)
    · exact Finset.single_le_sum (fun k _ => levelWeight_nonneg k g) h1
    · rw [levelWeight_eq_zero_of_card_lt (by simp at h1; omega)]
      exact sum_nonneg fun k _ => levelWeight_nonneg k g
  calc levelWeight 1 g ≤ ∑ k ∈ range (Fintype.card ι + 1), levelWeight k g := hle
    _ = 𝔼 x, g x ^ 2 := hsum
    _ = 1 := by simp [hsq]

private lemma const_two_five_four_pi_one_four_ge :
    (3.16 : ℝ) ≤ (2 : ℝ) ^ (5 / 4 : ℝ) * π ^ (1 / 4 : ℝ) := by
  have h4 : (3.16 : ℝ) ^ (4 : ℝ) ≤ ((2 : ℝ) ^ (5 / 4 : ℝ) * π ^ (1 / 4 : ℝ)) ^ (4 : ℝ) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul Real.pi_pos.le]
    norm_num
    have hpi : (3.1415 : ℝ) < π := Real.pi_gt_d4
    nlinarith
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (5 / 4 : ℝ) * π ^ (1 / 4 : ℝ) := by positivity
  by_contra hlt
  push Not at hlt
  have : ((2 : ℝ) ^ (5 / 4 : ℝ) * π ^ (1 / 4 : ℝ)) ^ (4 : ℝ) < (3.16 : ℝ) ^ (4 : ℝ) :=
    Real.rpow_lt_rpow hpos hlt (by norm_num)
  linarith

private lemma perturbedLTF_arith_combine {lam ε' τ p : ℝ}
    (hlam : 0 < lam) (hlam_big : lam < 1 / 74)
    (hε'_pos : 0 < ε') (hε'_big : ε' < 1 / 10000)
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 4 * π * lam) (hτ_lt : τ < 0.17)
    (hp_nonneg : 0 ≤ p) (hp_le : p ≤ 4 * √(2 * π) * lam + 20 * ε') :
    4 * √(2 / π) * τ * p + 4 * p ^ 2 * log (2 / p) ≤
      (2 : ℝ) ^ (5 / 4 : ℝ) * π ^ (1 / 4 : ℝ) * √lam + 300 * √ε' := by
  have hpi_lt : π < (3.1416 : ℝ) := Real.pi_lt_d4
  have hC_ge : (3.16 : ℝ) ≤ (2 : ℝ) ^ (5 / 4 : ℝ) * π ^ (1 / 4 : ℝ) :=
    const_two_five_four_pi_one_four_ge
  have hsqrt2pi_lt : √(2 / π) < 0.8 := by
    rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d4]
  have hsqrtε'_lt : √ε' < 0.01 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
  set p₀ : ℝ := 4 * √(2 * π) * lam
  rcases hp_nonneg.eq_or_lt with hp0 | hp_pos
  · rw [← hp0, mul_zero, zero_pow (by norm_num), mul_zero, zero_mul, add_zero]
    positivity
  by_cases hsub : 20 * ε' ≤ 0.05 * p₀
  · have hp_ub : p ≤ 1.05 * p₀ := by linarith only [hp_le, hsub]
    have hsqrt_2pi : √(2 * π) < 2.507 := by rw [Real.sqrt_lt' (by norm_num)]; linarith only [hpi_lt]
    have hp_lin : p ≤ 10.53 * lam := by
      have hp0_eq : p₀ = 4 * √(2 * π) * lam := rfl
      nlinarith only [hp_ub, hp0_eq, hsqrt_2pi, hlam]
    have hterm1 : 4 * √(2 / π) * τ * p ≤ 0.67 * √lam := by
      have hsqrt_lam_lt : √lam < 1 / 8.6 := by
        rw [Real.sqrt_lt' (by norm_num)]; linarith only [hlam_big]
      have hprod : √(2 / π) * √(2 * π) = 2 := by
        rw [← Real.sqrt_mul (by positivity)]
        have : 2 / π * (2 * π) = 4 := by field_simp; ring
        rw [this, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h1 : 4 * √(2 / π) * τ * p ≤ 4 * √(2 / π) * (4 * π * lam) * (1.05 * p₀) := by
        have hA : 0 ≤ 4 * √(2 / π) := by positivity
        have hB : τ * p ≤ (4 * π * lam) * (1.05 * p₀) :=
          mul_le_mul hτ_le hp_ub hp_pos.le (by positivity)
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hB hA
      have h2 : 4 * √(2 / π) * (4 * π * lam) * (1.05 * p₀) = 134.4 * π * lam ^ 2 := by
        simp only [p₀]
        calc 4 * √(2 / π) * (4 * π * lam) * (1.05 * (4 * √(2 * π) * lam))
            = 67.2 * π * (√(2 / π) * √(2 * π)) * lam ^ 2 := by ring
          _ = 134.4 * π * lam ^ 2 := by rw [hprod]; ring
      have hlam2 : lam ^ 2 = (lam * √lam) * √lam := by
        have hsq : √lam * √lam = lam := Real.mul_self_sqrt hlam.le
        nlinarith only [hsq]
      have hcoeff : 134.4 * π * (lam * √lam) ≤ 0.67 := by
        have hprod_lt : lam * √lam < (1 / 74) * (1 / 8.6) :=
          mul_lt_mul'' hlam_big hsqrt_lam_lt hlam.le (Real.sqrt_nonneg _)
        nlinarith only [hprod_lt, hpi_lt, Real.pi_pos, hlam, Real.sqrt_nonneg lam]
      rw [h2, hlam2] at h1
      have h3 : 134.4 * π * (lam * √lam * √lam) = (134.4 * π * (lam * √lam)) * √lam := by ring
      rw [h3] at h1
      nlinarith only [h1, hcoeff, Real.sqrt_nonneg lam]
    have hterm2 : 4 * p ^ 2 * log (2 / p) ≤ 2.00 * √lam := by
      have hy_pos : 0 < 2 / p := by positivity
      have he_gt : (2.7 : ℝ) < exp 1 := by linarith only [Real.exp_one_gt_d9]
      have hlog_sq : log (2 / p) ≤ (2 / 2.7) * √(2 / p) := by
        have h1 : log (√(2 / p) / exp 1) ≤ √(2 / p) / exp 1 - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp] at h1
        have h2 : log (√(2 / p)) ≤ √(2 / p) / 2.7 := by
          have hdiv : √(2 / p) / exp 1 ≤ √(2 / p) / 2.7 :=
            div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num) he_gt.le
          linarith only [h1, hdiv]
        have h3 : log (2 / p) = 2 * log (√(2 / p)) := by
          conv_lhs => rw [← Real.sq_sqrt hy_pos.le]
          rw [Real.log_pow]; norm_num
        have h4 : 2 * (√(2 / p) / 2.7) = (2 / 2.7) * √(2 / p) := by ring
        linarith only [h2, h3, h4]
      have h4p2 : 4 * p ^ 2 * log (2 / p) ≤ (8 * √2 / 2.7) * (p * √p) := by
        have hsq : p ^ 2 * √(2 / p) = √2 * (p * √p) := by
          rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
          have hpp : √p * √p = p := Real.mul_self_sqrt hp_pos.le
          have hpne : √p ≠ 0 := by positivity
          field_simp
          nlinarith only [hpp]
        calc 4 * p ^ 2 * log (2 / p) ≤ 4 * p ^ 2 * ((2 / 2.7) * √(2 / p)) :=
              mul_le_mul_of_nonneg_left hlog_sq (by positivity)
          _ = (8 / 2.7) * (p ^ 2 * √(2 / p)) := by ring
          _ = (8 * √2 / 2.7) * (p * √p) := by rw [hsq]; ring
      have hsqrt2_lt : √2 < 1.415 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hc1 : 8 * √2 / 2.7 ≤ 4.2 := by rw [div_le_iff₀ (by norm_num)]; linarith only [hsqrt2_lt]
      have hsqrt_p : √p ≤ 3.25 * √lam := by
        calc √p ≤ √(10.53 * lam) := Real.sqrt_le_sqrt hp_lin
          _ = √10.53 * √lam := Real.sqrt_mul (by norm_num) lam
          _ ≤ 3.25 * √lam := mul_le_mul_of_nonneg_right
              ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num)) (by positivity)
      have hp_sqp : p * √p ≤ (10.53 * 3.25 / 74) * √lam := by
        calc p * √p ≤ (10.53 * lam) * (3.25 * √lam) :=
              mul_le_mul hp_lin hsqrt_p (Real.sqrt_nonneg _) (by positivity)
          _ = (10.53 * 3.25 * lam) * √lam := by ring
          _ ≤ (10.53 * 3.25 / 74) * √lam :=
              mul_le_mul_of_nonneg_right (by linarith only [hlam_big]) (Real.sqrt_nonneg _)
      have hpsqp_nn : 0 ≤ p * √p := by positivity
      nlinarith only [h4p2, hc1, hp_sqp, hpsqp_nn, Real.sqrt_nonneg lam]
    have hpos_ε' : 0 ≤ 300 * √ε' := by positivity
    nlinarith only [hterm1, hterm2, hC_ge, hpos_ε', Real.sqrt_nonneg lam]
  · push Not at hsub
    have hp_ub : p ≤ 420 * ε' := by linarith only [hp_le, hsub]
    have hε'_to_sqrt : ε' ≤ 0.01 * √ε' := by
      have hsq : √ε' * √ε' = ε' := Real.mul_self_sqrt hε'_pos.le
      nlinarith only [hsq, hsqrtε'_lt, Real.sqrt_nonneg ε']
    have ht1 : 4 * √(2 / π) * τ * p ≤ 230 * √ε' := by
      have hA : 4 * √(2 / π) * τ ≤ 4 * 0.8 * 0.17 := by
        nlinarith only [hsqrt2pi_lt, hτ_lt, hτ_pos, Real.sqrt_nonneg (2 / π)]
      have hB : 4 * √(2 / π) * τ * p ≤ 4 * 0.8 * 0.17 * (420 * ε') :=
        mul_le_mul hA hp_ub hp_pos.le (by positivity)
      linarith only [hB, hε'_to_sqrt, Real.sqrt_nonneg ε']
    have ht2 : 4 * p ^ 2 * log (2 / p) ≤ 34 * √ε' := by
      have hlog : log (2 / p) ≤ 2 / p := by
        linarith only [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 / p)]
      have h1 : 4 * p ^ 2 * log (2 / p) ≤ 8 * p := by
        calc 4 * p ^ 2 * log (2 / p) ≤ 4 * p ^ 2 * (2 / p) :=
              mul_le_mul_of_nonneg_left hlog (by positivity)
          _ = 8 * p := by field_simp; ring
      linarith only [h1, hp_ub, hε'_to_sqrt, Real.sqrt_nonneg ε']
    have hpos_lam : 0 ≤ (2 : ℝ) ^ (5 / 4 : ℝ) * π ^ (1 / 4 : ℝ) * √lam := by positivity
    linarith only [ht1, ht2, hpos_lam, Real.sqrt_nonneg ε']

private lemma perturbedLTF_unit_levelWeight_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) {ε' τ : ℝ} (hε'_pos : 0 < ε') (hε'_big : ε' < 1 / 10000)
    (hτ_pos : 0 < τ) (hτ_lt : τ < 0.17)
    (hu2 : ellPNorm 2 u = 1) (hu_inf : ellPNorm ⊤ u ≤ ε')
    (g : (ι → Bool) → ℝ) (hg : ∀ x, |g x| = 1)
    (hagree : ∀ x, τ < |∑ i, u i * signVal (x i)| → g x = sgn (∑ i, u i * signVal (x i)))
    (hp_lt_half : (dens {x : ι → Bool | |∑ i, u i * signVal (x i)| ≤ τ} : ℝ) < 0.2) :
    let p : ℝ := (dens {x : ι → Bool | |∑ i, u i * signVal (x i)| ≤ τ} : ℝ)
    levelWeight 1 g ≤
      2 / π + 4 * √(2 / π) * τ * p + 4 * p ^ 2 * log (2 / p) + 921 * √ε' := by
  intro p
  have hpi_gt : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hpi_lt : π < (3.1416 : ℝ) := Real.pi_lt_d4
  have hu2_sum : ∑ i, u i ^ 2 = 1 := sum_sq_eq_one_of_ellPNorm_two hu2
  have hp_nonneg : 0 ≤ p := NNRat.cast_nonneg _
  let S : (ι → Bool) → ℝ := fun x => ∑ i, u i * signVal (x i)
  let E : Set (ι → Bool) := {x | |S x| ≤ τ}
  let E_pos : Set (ι → Bool) := {x | |S x| ≤ τ ∧ g x = 1}
  let E_neg : Set (ι → Bool) := {x | |S x| ≤ τ ∧ g x = -1}
  let g_out : (ι → Bool) → ℝ := fun x => (ltf u (-τ) x + (-ltf u (-τ) (fun i => !x i))) / 2
  let g_in : (ι → Bool) → ℝ := fun x =>
    E_pos.indicator (1 : (ι → Bool) → ℝ) x - E_neg.indicator 1 x
  have hg_out_eq (x : ι → Bool) :
      g_out x = if |S x| ≤ τ then 0 else sgn (S x) := by
    have hSneg : S (fun i => !x i) = -S x := by
      simp [S, signVal_not, Finset.sum_neg_distrib]
    simp only [g_out, ltf_eq, sub_neg_eq_add]
    change (sgn (S x + τ) + -sgn (S (fun i => !x i) + τ)) / 2 = _
    rw [hSneg]
    by_cases hle : |S x| ≤ τ
    · simp only [hle, ↓reduceIte]
      have h := abs_le.mp hle
      rw [sgn_of_nonneg (by linarith), sgn_of_nonneg (by linarith)]; ring
    · simp only [hle, ↓reduceIte]
      push Not at hle
      rcases lt_or_ge (S x) 0 with hlt | hge
      · have : S x < -τ := by rw [abs_of_neg hlt] at hle; linarith
        rw [sgn_of_neg (by linarith), sgn_of_nonneg (by linarith), sgn_of_neg hlt]; ring
      · have : τ < S x := by rw [abs_of_nonneg hge] at hle; linarith
        rw [sgn_of_nonneg (by linarith), sgn_of_neg (by linarith), sgn_of_nonneg hge]; ring
  have hg_decomp (x : ι → Bool) : g x = g_out x + g_in x := by
    rw [hg_out_eq]
    by_cases hle : |S x| ≤ τ
    · simp only [hle, ↓reduceIte, zero_add]
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp (hg x) with h1 | h1
      · have hp1 : x ∈ E_pos := ⟨hle, h1⟩
        have hn1 : x ∉ E_neg := fun h => by linarith only [h.2, h1]
        simp [g_in, hp1, hn1, h1]
      · have hn1 : x ∈ E_neg := ⟨hle, h1⟩
        have hp1 : x ∉ E_pos := fun h => by linarith only [h.2, h1]
        simp [g_in, hp1, hn1, h1]
    · simp only [hle, ↓reduceIte]
      have hp1 : x ∉ E_pos := fun h => hle h.1
      have hn1 : x ∉ E_neg := fun h => hle h.1
      simp only [g_in, indicator_of_notMem hp1, indicator_of_notMem hn1, sub_self, add_zero]
      exact hagree x (lt_of_not_ge hle)
  let v : ι → ℝ := fun i => fourierCoeff g {i}
  let w : ι → ℝ := fun i => fourierCoeff g_out {i}
  let d : ι → ℝ := fun i => fourierCoeff g_in {i}
  have hv_eq (i : ι) : v i = w i + d i := by
    simp only [v, w, d, fourierCoeff]
    simp_rw [hg_decomp, add_mul, Finset.expect_add_distrib]
  have hw_eq (i : ι) : w i = fourierCoeff (ltf u (-τ)) {i} := by
    simp only [w, g_out, fourierCoeff, chi_singleton]
    have hcomp : 𝔼 x : ι → Bool, (-ltf u (-τ) (fun j => !x j)) * signVal (x i) =
        𝔼 x : ι → Bool, ltf u (-τ) x * signVal (x i) := by
      rw [← Fintype.expect_comp_not (f := fun x : ι → Bool => ltf u (-τ) x * signVal (x i))]
      refine Finset.expect_congr rfl fun x _ => by simp [signVal_not]
    have hlin : 𝔼 x : ι → Bool,
          ((ltf u (-τ) x + -ltf u (-τ) (fun j => !x j)) / 2) * signVal (x i) =
        ((𝔼 x : ι → Bool, ltf u (-τ) x * signVal (x i)) +
          𝔼 x : ι → Bool, (-ltf u (-τ) (fun j => !x j)) * signVal (x i)) / 2 := by
      have h1 : ∀ x : ι → Bool,
          ((ltf u (-τ) x + -ltf u (-τ) (fun j => !x j)) / 2) * signVal (x i) =
          (ltf u (-τ) x * signVal (x i) + (-ltf u (-τ) (fun j => !x j)) * signVal (x i)) / 2 :=
        fun x => by ring
      simp_rw [h1, div_eq_mul_inv, ← Finset.expect_mul, Finset.expect_add_distrib]
    rw [hlin, hcomp]; ring
  have hpar_eq (h : (ι → Bool) → ℝ) :
      ∑ i, fourierCoeff h {i} * u i = 𝔼 x : ι → Bool, h x * S x := by
    simp only [fourierCoeff, chi_singleton, S]
    have h1 : ∑ i, (𝔼 x : ι → Bool, h x * signVal (x i)) * u i =
        ∑ i, 𝔼 x : ι → Bool, h x * (u i * signVal (x i)) := by
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.expect_mul]
      refine Finset.expect_congr rfl fun x _ => by ring
    rw [h1, ← Finset.expect_sum_comm]
    refine Finset.expect_congr rfl fun x _ => by rw [Finset.mul_sum]
  have hpyth (z : ι → ℝ) :
      ∑ i, z i ^ 2 = (∑ i, z i * u i) ^ 2 + ∑ i, (z i - (∑ j, z j * u j) * u i) ^ 2 := by
    set c := ∑ j, z j * u j
    have : ∑ i, (z i - c * u i) ^ 2 =
        (∑ i, z i ^ 2) - 2 * c * (∑ i, z i * u i) + c ^ 2 * ∑ i, u i ^ 2 := by
      simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib]
      have h1 : ∑ i, 2 * z i * (c * u i) = 2 * c * ∑ i, z i * u i := by
        rw [mul_sum]; refine sum_congr rfl fun i _ => by ring
      have h2 : ∑ i, (c * u i) ^ 2 = c ^ 2 * ∑ i, u i ^ 2 := by
        rw [mul_sum]; refine sum_congr rfl fun i _ => by ring
      rw [h1, h2]
    rw [this, hu2_sum]; ring
  have hES := expect_abs_unit_rademacher_sub_le u hε'_pos hu2 hu_inf
  have hES_ub : 𝔼 x : ι → Bool, |S x| ≤ √(2 / π) + 22 * √ε' := by
    linarith [(le_abs_self _).trans hES]
  have hES_lb : √(2 / π) - 22 * √ε' ≤ 𝔼 x : ι → Bool, |S x| := by
    linarith [(neg_le_abs _).trans hES]
  have hsqrt2pi_lt : √(2 / π) < 0.8 := by
    rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ Real.pi_pos]; linarith
  have hsqrt2pi_gt : (0.79 : ℝ) < √(2 / π) := by
    rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ Real.pi_pos]; linarith
  have hsqrtε'_lt : √ε' < 0.01 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
  let v_par : ℝ := ∑ i, v i * u i
  have hv_par_sq : v_par ^ 2 ≤ 2 / π + 41 * √ε' := by
    have habs : |v_par| ≤ 𝔼 x : ι → Bool, |S x| := by
      have hvp : v_par = 𝔼 x : ι → Bool, g x * S x := hpar_eq g
      rw [hvp]
      calc |𝔼 x : ι → Bool, g x * S x|
          ≤ 𝔼 x : ι → Bool, |g x * S x| := by
            simp only [Fintype.expect_eq_sum_div_card]
            have hpos : (0 : ℝ) < Fintype.card (ι → Bool) := by positivity
            rw [abs_div, abs_of_pos hpos]
            exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hpos.le
        _ = 𝔼 x : ι → Bool, |S x| :=
            Finset.expect_congr rfl fun x _ => by rw [abs_mul, hg x, one_mul]
    have h1 : |v_par| ≤ √(2 / π) + 22 * √ε' := habs.trans hES_ub
    have hsq : v_par ^ 2 ≤ (√(2 / π) + 22 * √ε') ^ 2 := by
      rw [← sq_abs v_par]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hsq2 : (√(2 / π) + 22 * √ε') ^ 2 = 2 / π + 44 * √(2 / π) * √ε' + 484 * (√ε') ^ 2 := by
      rw [add_sq, Real.sq_sqrt (by positivity)]; ring
    have hε'sq : (√ε') ^ 2 ≤ 0.01 * √ε' := by
      nlinarith only [hsqrtε'_lt, Real.sqrt_nonneg ε']
    nlinarith only [hsq, hsq2, hε'sq, hsqrt2pi_lt, Real.sqrt_nonneg ε']
  let w_par : ℝ := ∑ i, w i * u i
  let w_perp : ι → ℝ := fun i => w i - w_par * u i
  have hw_perp_sq : ∑ i, w_perp i ^ 2 ≤ 2 * √(2 / π) * τ * p + 440 * √ε' := by
    have hW_out : ∑ i, w i ^ 2 ≤ 2 / π + 400 * √ε' := by
      have h1 := shiftedLTF_levelWeight_one_le u hε'_pos.le hu2 hu_inf (-τ)
      rw [levelWeight_one] at h1
      exact (sum_congr rfl fun i _ => by rw [hw_eq i]).le.trans h1
    have hw_par_lb : √(2 / π) - 22 * √ε' - τ * p ≤ w_par := by
      have hwp : w_par = 𝔼 x : ι → Bool, g_out x * S x := hpar_eq g_out
      rw [hwp]
      have hdiff : ∀ x : ι → Bool, |S x| - g_out x * S x ≤
          τ * (if |S x| ≤ τ then (1 : ℝ) else 0) := fun x => by
        rw [hg_out_eq]
        by_cases hle : |S x| ≤ τ
        · simp [hle]
        · simp only [hle, ↓reduceIte, mul_zero]
          rcases lt_or_ge (S x) 0 with hlt | hge
          · rw [sgn_of_neg hlt, abs_of_neg hlt]; linarith
          · rw [sgn_of_nonneg hge, abs_of_nonneg hge]; linarith
      have hexp : (𝔼 x : ι → Bool, |S x|) - (𝔼 x : ι → Bool, g_out x * S x) ≤ τ * p := by
        rw [← Finset.expect_sub_distrib]
        calc 𝔼 x : ι → Bool, (|S x| - g_out x * S x)
            ≤ 𝔼 x : ι → Bool, (τ * (if |S x| ≤ τ then (1 : ℝ) else 0)) :=
              Finset.expect_le_expect fun x _ => hdiff x
          _ = τ * p := by rw [← Finset.mul_expect, Fintype.expect_boole]
      linarith only [hES_lb, hexp]
    have hw_par_pos : 0 ≤ √(2 / π) - (22 * √ε' + τ * p) := by
      nlinarith only [hsqrt2pi_gt, hsqrtε'_lt, hτ_lt, hp_lt_half, hτ_pos, hp_nonneg]
    have hw_par_sq : 2 / π - 2 * √(2 / π) * (22 * √ε' + τ * p) ≤ w_par ^ 2 := by
      have h1 : (√(2 / π) - (22 * √ε' + τ * p)) ^ 2 ≤ w_par ^ 2 :=
        pow_le_pow_left₀ hw_par_pos (by linarith only [hw_par_lb]) 2
      have h2 : (√(2 / π) - (22 * √ε' + τ * p)) ^ 2 =
          2 / π - 2 * √(2 / π) * (22 * √ε' + τ * p) + (22 * √ε' + τ * p) ^ 2 := by
        rw [sub_sq, Real.sq_sqrt (by positivity)]
      nlinarith only [h1, h2, sq_nonneg (22 * √ε' + τ * p)]
    have hpy : ∑ i, w i ^ 2 = w_par ^ 2 + ∑ i, w_perp i ^ 2 := hpyth w
    nlinarith only [hW_out, hw_par_sq, hpy, hsqrt2pi_lt, Real.sqrt_nonneg ε']
  let d_par : ℝ := ∑ i, d i * u i
  let d_perp : ι → ℝ := fun i => d i - d_par * u i
  have hd_perp_sq : ∑ i, d_perp i ^ 2 ≤ 2 * p ^ 2 * log (2 / p) := by
    have hle1 : ∑ i, d_perp i ^ 2 ≤ ∑ i, d i ^ 2 := by
      have hpy : ∑ i, d i ^ 2 = d_par ^ 2 + ∑ i, d_perp i ^ 2 := hpyth d
      nlinarith only [hpy, sq_nonneg d_par]
    have hdisj : Disjoint E_pos E_neg := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have h1 : g x = 1 := hx1.2
      have h2 : g x = -1 := hx2.2
      linarith only [h1, h2]
    have hunion : E_pos ∪ E_neg = E := by
      ext x
      simp only [mem_union, E_pos, E_neg, E, mem_ofPred_eq]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp (hg x) with h1 | h1
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr ⟨h, h1⟩
    have hp_ind : 𝔼 x : ι → Bool, (E_pos ∪ E_neg).indicator (1 : (ι → Bool) → ℝ) x = p := by
      rw [hunion]
      simp only [p, ← Fintype.expect_boole]
      refine Finset.expect_congr rfl fun x _ => ?_
      by_cases hx : |S x| ≤ τ <;> simp [E, S, hx]
    have hW_in := levelWeight_one_signed_indicator_le E_pos E_neg hdisj
    rw [hp_ind, levelWeight_one] at hW_in
    exact hle1.trans (by simpa only [d, g_in] using hW_in)
  let v_perp : ι → ℝ := fun i => v i - v_par * u i
  have hv_perp_eq (i : ι) : v_perp i = w_perp i + d_perp i := by
    have hsum : v_par = w_par + d_par := by
      simp only [v_par, w_par, d_par, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by rw [hv_eq j]; ring
    simp only [v_perp, w_perp, d_perp, hv_eq i, hsum]; ring
  have hv_perp_sq : ∑ i, v_perp i ^ 2 ≤
      4 * √(2 / π) * τ * p + 4 * p ^ 2 * log (2 / p) + 880 * √ε' := by
    have hyoung : ∑ i, v_perp i ^ 2 ≤ 2 * ∑ i, w_perp i ^ 2 + 2 * ∑ i, d_perp i ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [hv_perp_eq i]; nlinarith only [sq_nonneg (w_perp i - d_perp i)]
    linarith only [hyoung, hw_perp_sq, hd_perp_sq]
  rw [levelWeight_one]
  have hpy : ∑ i, v i ^ 2 = v_par ^ 2 + ∑ i, v_perp i ^ 2 := hpyth v
  change ∑ i, v i ^ 2 ≤ _
  linarith only [hpy, hv_par_sq, hv_perp_sq]

/-- **Lemma 2.12 (Part 2, Exact Level-1 Weight Bound)**: under the exact hypotheses of Lemma 2.12
(`‖a‖_{ℓ_2} ≥ 1 / (4 π)`, `‖a‖_{ℓ_∞} ≤ ε`, `lam ∈ (0, 1)`, `{±1}`-valued `f, g` with
`g(x) = sgn(⟨a, x⟩ - lam · f(x))` whenever `⟨a, x⟩ - lam · f(x) ≠ 0`), the degree-1 Fourier weight
satisfies `W_1(g) ≤ 2 / π + 2^(5/4) π^(1/4) √lam + 20000 √ε`. -/
theorem perturbedLTF_levelWeight_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {ε lam : ℝ} (hε : 0 ≤ ε) (hlam : 0 < lam) (_hlam1 : lam < 1)
    (ha2 : 1 / (4 * π) ≤ ellPNorm 2 a) (ha_inf : ellPNorm ⊤ a ≤ ε)
    (f g : (ι → Bool) → ℝ) (hf : ∀ x, |f x| = 1) (hg : ∀ x, |g x| = 1)
    (hpert : ∀ x, ∑ i, a i * signVal (x i) - lam * f x ≠ 0 →
      g x = sgn (∑ i, a i * signVal (x i) - lam * f x)) :
    levelWeight 1 g ≤ 2 / π + (2 : ℝ) ^ (5 / 4 : ℝ) * π ^ (1 / 4 : ℝ) * √lam + 20000 * √ε := by
  have hW1_le_one : levelWeight 1 g ≤ 1 := levelWeight_one_le_one_of_abs_eq_one g hg
  have hpi_lt : π < (3.1416 : ℝ) := Real.pi_lt_d4
  have hC_ge : (3.16 : ℝ) ≤ (2 : ℝ) ^ (5 / 4 : ℝ) * π ^ (1 / 4 : ℝ) :=
    const_two_five_four_pi_one_four_ge
  by_cases hlam_big : 1 / 74 ≤ lam
  · have hsqrt_lam : (0.116 : ℝ) ≤ √lam := by
      rw [Real.le_sqrt (by norm_num) hlam.le]; nlinarith
    have h2pi : (0.6366 : ℝ) ≤ 2 / π := by rw [le_div_iff₀ Real.pi_pos]; linarith
    have hterm : (0.3665 : ℝ) ≤ (2 : ℝ) ^ (5 / 4 : ℝ) * π ^ (1 / 4 : ℝ) * √lam := by nlinarith
    have hsqrt_ε : 0 ≤ 20000 * √ε := by positivity
    linarith
  push Not at hlam_big
  set ε' : ℝ := 4 * π * ε
  have hsqrt_ε'_le : √ε' ≤ 4 * √ε := by
    calc √(4 * π * ε) = √(4 * π) * √ε := Real.sqrt_mul (by positivity) ε
      _ ≤ √16 * √ε := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (by positivity)
      _ = 4 * √ε := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  by_cases hε'_big : 1 / 10000 ≤ ε'
  · have hsq : (1 / 100 : ℝ) ≤ √ε' := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; linarith
    have h20000 : 1 ≤ 20000 * √ε := by linarith
    have hpos1 : 0 ≤ 2 / π := by positivity
    have hpos2 : 0 ≤ (2 : ℝ) ^ (5 / 4 : ℝ) * π ^ (1 / 4 : ℝ) * √lam := by positivity
    linarith
  push Not at hε'_big
  have ha2_pos : 0 < ellPNorm 2 a := lt_of_lt_of_le (by positivity) ha2
  have hε_pos : 0 < ε := by
    by_contra h0
    have hε0 : ε = 0 := le_antisymm (not_lt.mp h0) hε
    have ha0 : a = 0 := funext fun i => abs_nonpos_iff.mp (by
      simpa [hε0] using abs_coord_le_of_ellPNorm_top ha_inf i)
    have : ellPNorm 2 a = 0 := by rw [ha0, ellPNorm_two]; simp
    linarith
  have hε'_pos : 0 < ε' := by positivity
  set u : ι → ℝ := (ellPNorm 2 a)⁻¹ • a
  set τ : ℝ := lam / ellPNorm 2 a
  have hτ_pos : 0 < τ := div_pos hlam ha2_pos
  have hu2 : ellPNorm 2 u = 1 := ellPNorm_two_smul_inv ha2_pos
  have hinv_le : (ellPNorm 2 a)⁻¹ ≤ 4 * π := by
    rw [inv_le_comm₀ ha2_pos (by positivity)]; simpa [one_div] using ha2
  have hu_inf : ellPNorm ⊤ u ≤ ε' :=
    (ellPNorm_top_smul_inv_le ha2_pos ha_inf).trans (by
      rw [div_eq_mul_inv, mul_comm]; exact mul_le_mul_of_nonneg_right hinv_le hε)
  have hτ_le : τ ≤ 4 * π * lam := by
    simp only [τ, div_eq_mul_inv]; rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hinv_le hlam.le
  have hτ_lt : τ < 0.17 := by nlinarith
  set p : ℝ := (dens {x : ι → Bool | |∑ i, u i * signVal (x i)| ≤ τ} : ℝ)
  have hp_nonneg : 0 ≤ p := NNRat.cast_nonneg _
  have hp_le : p ≤ 4 * √(2 * π) * lam + 20 * ε' := by
    have h1 := dens_abs_sum_unit_le u hu2 hu_inf hτ_pos
    have hcoeff : √(2 / π) * (4 * π) = 4 * √(2 * π) := by
      rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2), Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
      have hsq : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
      have hne : √π ≠ 0 := by positivity
      field_simp; nlinarith
    have h2 : √(2 / π) * τ ≤ 4 * √(2 * π) * lam := by
      calc √(2 / π) * τ ≤ √(2 / π) * (4 * π * lam) :=
            mul_le_mul_of_nonneg_left hτ_le (by positivity)
        _ = (√(2 / π) * (4 * π)) * lam := by ring
        _ = 4 * √(2 * π) * lam := by rw [hcoeff]
    linarith
  have hp_lt_half : p < 0.2 := by
    have hsqrt_2pi : √(2 * π) < 2.51 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
    nlinarith
  have hagree : ∀ x, τ < |∑ i, u i * signVal (x i)| → g x = sgn (∑ i, u i * signVal (x i)) := by
    intro x hgt
    have hax : ∑ i, a i * signVal (x i) = ellPNorm 2 a * ∑ i, u i * signVal (x i) := by
      simp only [u, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
      rw [← mul_assoc, mul_inv_cancel₀ ha2_pos.ne', one_mul]
    have hgt' : lam < |∑ i, a i * signVal (x i)| := by
      rw [hax, abs_mul, abs_of_pos ha2_pos]
      have := (div_lt_iff₀ ha2_pos).mp hgt
      linarith
    have hlf : |lam * f x| = lam := by rw [abs_mul, abs_of_pos hlam, hf x, mul_one]
    have hne : ∑ i, a i * signVal (x i) - lam * f x ≠ 0 := by
      intro heq
      have : |∑ i, a i * signVal (x i)| = |lam * f x| := congrArg abs (sub_eq_zero.mp heq)
      linarith
    rw [hpert x hne]
    rcases lt_or_ge (∑ i, u i * signVal (x i)) 0 with hlt | hge
    · have hax_lt : ∑ i, a i * signVal (x i) < -lam := by
        have : ∑ i, a i * signVal (x i) < 0 := by rw [hax]; exact mul_neg_of_pos_of_neg ha2_pos hlt
        rw [abs_of_neg this] at hgt'; linarith
      have := (abs_le.mp hlf.le).1
      rw [sgn_of_neg (by linarith), sgn_of_neg hlt]
    · have hax_gt : lam < ∑ i, a i * signVal (x i) := by
        have : 0 ≤ ∑ i, a i * signVal (x i) := by rw [hax]; exact mul_nonneg ha2_pos.le hge
        rw [abs_of_nonneg this] at hgt'; linarith
      have := (abs_le.mp hlf.le).2
      rw [sgn_of_nonneg (by linarith), sgn_of_nonneg hge]
  have hunit := perturbedLTF_unit_levelWeight_one_le u hε'_pos hε'_big hτ_pos hτ_lt hu2 hu_inf g
    hg hagree hp_lt_half
  have hcomb := perturbedLTF_arith_combine hlam hlam_big hε'_pos hε'_big hτ_pos hτ_le hτ_lt
    hp_nonneg hp_le
  have h1221 : 921 * √ε' + 300 * √ε' ≤ 20000 * √ε := by
    linarith only [hsqrt_ε'_le, Real.sqrt_nonneg ε]
  linarith only [hunit, hcomb, h1221]

end Papers.lipics_itcs_2022_22
