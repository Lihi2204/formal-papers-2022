module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Qi, "An efficient numerical algorithm
   for the moment neural activation", arXiv:2212.01480 (v1), https://arxiv.org/abs/2212.01480.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Papers.arxiv_2212_01480.DawsonFunctions

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# Asymptotic Expansions of the Dawson-Like Special Functions

Asymptotic expansions and error estimates for the four Dawson-like functions $g, h, G, H$ in the
mean-dominant input current regime ($x \to -\infty$ and $x \to +\infty$).

## Main declarations

- `Papers.«arxiv-2212.01480».dawsonGAsympSum`, `Papers.«arxiv-2212.01480».dawsonGAsympSum_def`,
  `Papers.«arxiv-2212.01480».abs_dawsonG_sub_asymp_lt`,
  `Papers.«arxiv-2212.01480».isBigO_dawsonG_sub_asymp`,
  `Papers.«arxiv-2212.01480».isBigO_dawsonG_sub_four_terms`: arbitrary-order and four-term
  asymptotic expansion of $g(x)$ as $x \to -\infty$.
- `Papers.«arxiv-2212.01480».tendsto_dawsonIntG_add_half_log`,
  `Papers.«arxiv-2212.01480».isBigO_dawsonIntG_sub_asymp`: Euler–Mascheroni logarithmic limit and
  $\mathcal{O}(x^{-8})$ asymptotic expansion of $G(x)$ as $x \to -\infty$.
- `Papers.«arxiv-2212.01480».dawsonHCoeff`, `Papers.«arxiv-2212.01480».dawsonHAsympSum`,
  `Papers.«arxiv-2212.01480».dawsonHAsympSum_def`,
  `Papers.«arxiv-2212.01480».isBigO_dawsonH_sub_asymp`,
  `Papers.«arxiv-2212.01480».isBigO_dawsonH_sub_seven_terms`: recursive coefficients and
  arbitrary-order / seven-term asymptotic expansion of $h(x)$ as $x \to -\infty$.
- `Papers.«arxiv-2212.01480».dawsonIntHAsympSum`,
  `Papers.«arxiv-2212.01480».dawsonIntHAsympSum_def`,
  `Papers.«arxiv-2212.01480».isBigO_dawsonIntH_sub_asymp`: arbitrary-order asymptotic expansion of
  $H(x)$ as $x \to -\infty$.
- `Papers.«arxiv-2212.01480».tendsto_dawsonIntG_neg_div_erfi_atTop`,
  `Papers.«arxiv-2212.01480».tendsto_dawsonIntH_div_sq_erfi_atTop`,
  `Papers.«arxiv-2212.01480».tendsto_dawsonIntH_div_asymp_atTop`: leading-order asymptotic
  equivalences at $+\infty$.

## Source correspondence

- `algorithms/fast_dawson.tex` (`arXiv:2212.01480v1`):
  - Section 3.1, display equation for $g(x)$ as $x \to -\infty$: `dawsonGAsympSum`,
    `abs_dawsonG_sub_asymp_lt`, `isBigO_dawsonG_sub_asymp`, `isBigO_dawsonG_sub_four_terms`.
  - `\label{eq:G_asym_neg}`: `tendsto_dawsonIntG_add_half_log`, `isBigO_dawsonIntG_sub_asymp`.
  - `\label{eq:h_asym_neg}`: `dawsonHCoeff`, `dawsonHAsympSum`, `isBigO_dawsonH_sub_asymp`,
    `isBigO_dawsonH_sub_seven_terms`.
  - `\label{eq:H_asym_neg}`: `dawsonIntHAsympSum`, `isBigO_dawsonIntH_sub_asymp`.
  - Section 3.1, display equation for $H(x)$ as $x \to +\infty$:
    `tendsto_dawsonIntH_div_asymp_atTop`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped Nat Topology

namespace Papers.arxiv_2212_01480

/-! ### Shared negative-axis tail integration helpers -/

private theorem continuousOn_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {t : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr fun x _ ↦ by simp [Finset.sum_insert ha]

private theorem tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atBot (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) atBot (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert ha, add_zero] using h1.add h2

private theorem tendsto_exp_neg_sq_atBot :
    Tendsto (fun u : ℝ ↦ Real.exp (-u ^ 2)) atBot (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ ↦ (-u) ^ 2) atBot atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_neg_atBot_atTop
  have h0 : Tendsto (fun u : ℝ ↦ -u ^ 2) atBot atBot :=
    (tendsto_neg_atTop_atBot.comp h1).congr fun u ↦ by simp
  exact Real.tendsto_exp_atBot.comp h0

private theorem integrableOn_Iic_neg_of_Ioi {f : ℝ → ℝ} {a : ℝ}
    (hf : IntegrableOn f (Set.Ioi (-a))) :
    IntegrableOn (fun u : ℝ ↦ f (-u)) (Set.Iic a) := by
  have hmp : MeasurePreserving (fun u : ℝ ↦ -u) volume volume :=
    Measure.measurePreserving_neg volume
  have hpre : (fun u : ℝ ↦ -u) ⁻¹' (Set.Ioi (-a)) = Set.Iio a := by
    ext u
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
    constructor <;> intro h <;> linarith
  have hio : IntegrableOn (fun u : ℝ ↦ f (-u)) (Set.Iio a) := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).mpr hf
  rw [← Set.Iio_union_right]
  exact hio.union (integrableOn_singleton (hx := by simp))

private theorem integrableOn_inv_neg_pow_Iic {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : x < 0) :
    IntegrableOn (fun u : ℝ ↦ 1 / (-u) ^ k) (Set.Iic x) := by
  have hx' : 0 < -x := neg_pos.mpr hx
  have hbase : IntegrableOn (fun t : ℝ ↦ 1 / (-x) ^ (k - 2) * (1 / t ^ 2)) (Set.Ioi (-x)) := by
    have hmul : IntegrableOn (fun t : ℝ ↦ 1 / (-x) ^ (k - 2) * t ^ (-2 : ℝ)) (Set.Ioi (-x)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hx').const_mul
        (1 / (-x) ^ (k - 2))
    refine hmul.congr_fun (fun t (ht : -x < t) ↦ ?_) measurableSet_Ioi
    have ht' : 0 < t := lt_trans hx' ht
    dsimp only
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht'.le, Real.rpow_natCast,
      ← one_div]
  have hioi : IntegrableOn (fun t : ℝ ↦ 1 / t ^ k) (Set.Ioi (-x)) := by
    refine hbase.mono' (by fun_prop : Measurable fun t : ℝ ↦ 1 / t ^ k).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : -x < t)
    have ht' : 0 < t := lt_trans hx' ht
    rw [Real.norm_of_nonneg (by positivity)]
    have hpow : (-x) ^ (k - 2) ≤ t ^ (k - 2) := pow_le_pow_left₀ hx'.le ht.le _
    calc
      1 / t ^ k = 1 / (t ^ (k - 2) * t ^ 2) := by rw [← pow_add, Nat.sub_add_cancel hk]
      _ ≤ 1 / ((-x) ^ (k - 2) * t ^ 2) := by gcongr
      _ = 1 / (-x) ^ (k - 2) * (1 / t ^ 2) := by ring
  simpa [neg_neg] using integrableOn_Iic_neg_of_Ioi (a := x) (by simpa [neg_neg] using hioi)

private theorem integral_Iic_inv_neg_pow_succ {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x < 0) :
    ∫ u in Set.Iic x, 1 / (-u) ^ (m + 1) = 1 / ((m : ℝ) * (-x) ^ m) := by
  have hx' : 0 < -x := neg_pos.mpr hx
  let F : ℝ → ℝ := fun u ↦ 1 / ((m : ℝ) * (-u) ^ m)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hF_deriv : ∀ u ∈ Set.Iic x, HasDerivAt F (1 / (-u) ^ (m + 1)) u := fun u (hu : u ≤ x) ↦ by
    have hu' : 0 < -u := by linarith
    have h1 : HasDerivAt (fun s : ℝ ↦ (m : ℝ) * (-s) ^ m)
        (-(m : ℝ) * ((m : ℝ) * (-u) ^ (m - 1))) u :=
      (((hasDerivAt_neg u).pow m).const_mul (m : ℝ)).congr_deriv (by ring)
    have hfeq : F = (fun s : ℝ ↦ (m : ℝ) * (-s) ^ m)⁻¹ := by ext s; simp [F, one_div]
    rw [hfeq]
    refine (h1.inv (by positivity : (m : ℝ) * (-u) ^ m ≠ 0)).congr_deriv ?_
    have hpow1 : (-u) ^ m = (-u) ^ (m - 1) * (-u) := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    have hpow2 : (-u) ^ (m + 1) = (-u) ^ (m - 1) * (-u) ^ 2 := by
      rw [← pow_add, show (m - 1) + 2 = m + 1 by omega]
    rw [hpow1, hpow2]; field_simp [hm_ne, hu'.ne']
  have hF_bot : Tendsto F atBot (𝓝 0) := by
    have hden : Tendsto (fun u : ℝ ↦ (m : ℝ) * (-u) ^ m) atBot atTop :=
      Tendsto.const_mul_atTop (by positivity)
        ((tendsto_pow_atTop (by omega)).comp tendsto_neg_atBot_atTop)
    simpa [F] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden
  have hftc := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto' hF_deriv
    (integrableOn_inv_neg_pow_Iic (by omega : 2 ≤ m + 1) hx) hF_bot
  simpa [F] using hftc

private theorem integrableOn_neg_mul_exp_neg_sq_Iic (x : ℝ) :
    IntegrableOn (fun u : ℝ ↦ (-u) * Real.exp (-u ^ 2)) (Set.Iic x) := by
  have hmul := integrable_rpow_mul_exp_neg_mul_sq one_pos (by norm_num : (-1 : ℝ) < 1)
  have heq : (fun u : ℝ ↦ -(u ^ (1 : ℝ) * Real.exp (-1 * u ^ 2))) =
      fun u : ℝ ↦ (-u) * Real.exp (-u ^ 2) := by ext u; simp
  rw [← heq]; exact hmul.neg.integrableOn

private theorem integral_Iic_neg_mul_exp_neg_sq (x : ℝ) :
    ∫ u in Set.Iic x, (-u) * Real.exp (-u ^ 2) = 1 / 2 * Real.exp (-x ^ 2) := by
  let A : ℝ → ℝ := fun u ↦ 1 / 2 * Real.exp (-u ^ 2)
  have hA_deriv : ∀ u ∈ Set.Iic x, HasDerivAt A ((-u) * Real.exp (-u ^ 2)) u := fun u _ ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2)) (Real.exp (-u ^ 2) * (-2 * u)) u :=
      ((hasDerivAt_pow 2 u).neg.exp).congr_deriv (by simp)
    exact (hexp.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hA_bot : Tendsto A atBot (𝓝 0) := by
    simpa [A] using tendsto_exp_neg_sq_atBot.const_mul (1 / 2 : ℝ)
  have hftc := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto' hA_deriv
    (integrableOn_neg_mul_exp_neg_sq_Iic x) hA_bot
  simpa [A] using hftc

/-! ### 1. Asymptotic expansion of `dawsonG` as `x → -∞` -/

/-- The `M`-term asymptotic partial sum of `dawsonG x` as `x → -∞`. -/
@[expose] def dawsonGAsympSum (M : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range M,
    (-1 : ℝ) ^ (n + 1) * (((2 * n - 1)‼ : ℝ) / ((2 : ℝ) ^ (n + 1) * x ^ (2 * n + 1)))

/-- Defining formula for `dawsonGAsympSum`. -/
theorem dawsonGAsympSum_def (M : ℕ) (x : ℝ) :
    dawsonGAsympSum M x =
      ∑ n ∈ Finset.range M,
        (-1 : ℝ) ^ (n + 1) * (((2 * n - 1)‼ : ℝ) / ((2 : ℝ) ^ (n + 1) * x ^ (2 * n + 1))) := rfl

private theorem dawsonGAsympSum_eq_erfcAsympSum (M : ℕ) {x : ℝ} (hx : x ≠ 0) :
    dawsonGAsympSum M x =
      Real.sqrt Real.pi / 2 * Real.exp (x ^ 2) * TauCeti.Real.erfcAsympSum M (-x) := by
  rw [dawsonGAsympSum_def, TauCeti.Real.erfcAsympSum_def, neg_sq, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [TauCeti.Real.erfcAsympCoeff_def]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hexp : Real.exp (x ^ 2) * Real.exp (-x ^ 2) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hneg_even : (-x) ^ (2 * n) = x ^ (2 * n) := by rw [pow_mul, neg_sq, ← pow_mul]
  have hp1 : (-1 : ℝ) ^ (n + 1) = (-1 : ℝ) ^ n * (-1) := pow_succ _ n
  have hp2 : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n * 2 := pow_succ _ n
  rw [hneg_even, hp1, hp2, pow_succ x (2 * n)]
  calc
    (-1 : ℝ) ^ n * -1 * (((2 * n - 1)‼ : ℝ) / ((2 : ℝ) ^ n * 2 * (x ^ (2 * n) * x)))
      = (1 / (2 * (-x))) * ((-1 : ℝ) ^ n * (((2 * n - 1)‼ : ℝ) / (2 : ℝ) ^ n) / x ^ (2 * n)) := by
          field_simp [hx]
    _ = (Real.sqrt Real.pi / Real.sqrt Real.pi) * (Real.exp (x ^ 2) * Real.exp (-x ^ 2)) /
          (2 * (-x)) *
          ((-1 : ℝ) ^ n * (((2 * n - 1)‼ : ℝ) / (2 : ℝ) ^ n) / x ^ (2 * n)) := by
          rw [div_self hpi, hexp, one_mul]
    _ = Real.sqrt Real.pi / 2 * Real.exp (x ^ 2) *
          (Real.exp (-x ^ 2) / (Real.sqrt Real.pi * -x) *
            ((-1 : ℝ) ^ n * (((2 * n - 1)‼ : ℝ) / (2 : ℝ) ^ n) / x ^ (2 * n))) := by ring

/-- Quantitative enveloping error bound for `dawsonG x - dawsonGAsympSum M x` when `x < 0`. -/
theorem abs_dawsonG_sub_asymp_lt (M : ℕ) {x : ℝ} (hx : x < 0) :
    |dawsonG x - dawsonGAsympSum M x| <
      TauCeti.Real.erfcAsympCoeff M / (2 * (-x) ^ (2 * M + 1)) := by
  have hx' : 0 < -x := neg_pos.mpr hx
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hexp_pos : 0 < Real.exp (x ^ 2) := Real.exp_pos _
  have hfactor_pos : 0 < Real.sqrt Real.pi / 2 * Real.exp (x ^ 2) := by positivity
  have hdiff : dawsonG x - dawsonGAsympSum M x =
      Real.sqrt Real.pi / 2 * Real.exp (x ^ 2) *
        (TauCeti.Real.erfc (-x) - TauCeti.Real.erfcAsympSum M (-x)) := by
    rw [dawsonG_eq_erfc, dawsonGAsympSum_eq_erfcAsympSum M hx.ne]; ring
  rw [hdiff, abs_mul, abs_of_pos hfactor_pos]
  have herfc := TauCeti.Real.abs_erfc_sub_erfcAsympSum_lt M hx'
  rw [neg_sq] at herfc
  have hexp1 : Real.exp (x ^ 2) * Real.exp (-x ^ 2) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    Real.sqrt Real.pi / 2 * Real.exp (x ^ 2) *
        |TauCeti.Real.erfc (-x) - TauCeti.Real.erfcAsympSum M (-x)|
      < Real.sqrt Real.pi / 2 * Real.exp (x ^ 2) *
          (Real.exp (-x ^ 2) / (Real.sqrt Real.pi * -x) *
            (TauCeti.Real.erfcAsympCoeff M / (-x) ^ (2 * M))) := by gcongr
    _ = (Real.sqrt Real.pi / Real.sqrt Real.pi) * (Real.exp (x ^ 2) * Real.exp (-x ^ 2)) *
          TauCeti.Real.erfcAsympCoeff M / (2 * (-x * (-x) ^ (2 * M))) := by ring
    _ = TauCeti.Real.erfcAsympCoeff M / (2 * (-x) ^ (2 * M + 1)) := by
          rw [div_self hpi_pos.ne', hexp1, one_mul, one_mul, pow_succ' (-x) (2 * M)]

/-- Arbitrary-order big-`O` asymptotic expansion of `dawsonG x` as `x → -∞`. -/
theorem isBigO_dawsonG_sub_asymp (M : ℕ) :
    (fun x : ℝ ↦ dawsonG x - dawsonGAsympSum M x) =O[atBot]
      (fun x : ℝ ↦ (1 : ℝ) / (-x) ^ (2 * M + 1)) := by
  refine Asymptotics.isBigO_iff.2 ⟨TauCeti.Real.erfcAsympCoeff M / 2, ?_⟩
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  have hx' : 0 < -x := neg_pos.mpr hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact (abs_dawsonG_sub_asymp_lt M hx).le.trans_eq (by ring)

private theorem dawsonGAsympSum_four (x : ℝ) :
    dawsonGAsympSum 4 x = -1 / (2 * x) + 1 / (4 * x ^ 3) - 3 / (8 * x ^ 5) + 15 / (16 * x ^ 7) := by
  simp only [dawsonGAsympSum_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add]
  norm_num [Nat.doubleFactorial]; ring

/-- Four-term big-`O` asymptotic expansion of `dawsonG x` as `x → -∞`. -/
theorem isBigO_dawsonG_sub_four_terms :
    (fun x : ℝ ↦
      dawsonG x - (-1 / (2 * x) + 1 / (4 * x ^ 3) - 3 / (8 * x ^ 5) + 15 / (16 * x ^ 7))) =O[atBot]
      (fun x : ℝ ↦ (1 : ℝ) / (-x) ^ 9) := by
  simpa only [← dawsonGAsympSum_four] using isBigO_dawsonG_sub_asymp 4

/-! ### 2. Asymptotic expansion of `dawsonIntG` as `x → -∞` -/

private theorem dawsonG_neg_eq_integral_Ioi {t : ℝ} (ht : 0 < t) :
    dawsonG (-t) = ∫ w in Set.Ioi (0 : ℝ), Real.exp (-w) / (2 * Real.sqrt (t ^ 2 + w)) := by
  have hcomp : ∫ u in Set.Iic (-t), Real.exp (-u ^ 2) = ∫ v in Set.Ioi t, Real.exp (-v ^ 2) := by
    have h := integral_comp_neg_Iic (-t) (fun v : ℝ ↦ Real.exp (-v ^ 2))
    simpa [neg_neg, neg_sq] using h
  have h1 : dawsonG (-t) = ∫ v in Set.Ioi t, Real.exp (-(v ^ 2 - t ^ 2)) := by
    rw [dawsonG_def, neg_sq, hcomp, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    rw [← Real.exp_add]; congr 1; ring
  let phi : ℝ → ℝ := fun w ↦ Real.sqrt (t ^ 2 + w)
  have hphi_im : phi '' Set.Ioi (0 : ℝ) = Set.Ioi t := by
    ext v; simp only [phi, Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨w, hw, hv⟩; rw [← hv, Real.lt_sqrt ht.le]; linarith
    · intro hv; refine ⟨v ^ 2 - t ^ 2, by nlinarith, ?_⟩
      have : t ^ 2 + (v ^ 2 - t ^ 2) = v ^ 2 := by ring
      rw [this, Real.sqrt_sq (lt_trans ht hv).le]
  have hphi_inj : Set.InjOn phi (Set.Ioi (0 : ℝ)) := by
    intro w₁ (hw₁ : 0 < w₁) w₂ (hw₂ : 0 < w₂) heq
    have hsq := congrArg (fun z : ℝ ↦ z ^ 2) heq
    dsimp [phi] at hsq
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    linarith
  have hphi_deriv : ∀ w ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt phi (1 / (2 * Real.sqrt (t ^ 2 + w))) (Set.Ioi 0) w :=
    fun w (hw : 0 < w) ↦
      (((hasDerivAt_id w).const_add (t ^ 2)).sqrt
        (by dsimp [id]; linarith [sq_nonneg t])).hasDerivWithinAt.congr_deriv
        (by simp only [id_eq])
  rw [h1, ← hphi_im, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hphi_deriv hphi_inj]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun w (hw : 0 < w) ↦ ?_
  dsimp [phi]; rw [abs_of_nonneg (by positivity), Real.sq_sqrt (by positivity)]
  have hexp : Real.exp (-(t ^ 2 + w - t ^ 2)) = Real.exp (-w) := by congr 1; ring
  rw [hexp]; ring

private theorem integrableOn_exp_neg_div_two_sqrt_Ioi :
    IntegrableOn (fun w : ℝ ↦ Real.exp (-w) / (2 * Real.sqrt w)) (Set.Ioi 0) := by
  have h1 : IntegrableOn (fun w : ℝ ↦ Real.exp (-w) / (2 * Real.sqrt w)) (Set.Ioc 0 1) := by
    have hrpow : IntegrableOn (fun w : ℝ ↦ (1 / 2 : ℝ) * w ^ (-1 / 2 : ℝ)) (Set.Ioc 0 1) :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
        (by norm_num : (-1 : ℝ) < -1 / 2)).1).const_mul (1 / 2)
    refine hrpow.mono' (by fun_prop : Measurable fun w : ℝ ↦
      Real.exp (-w) / (2 * Real.sqrt w)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with w (hw : w ∈ Set.Ioc 0 1)
    rw [Real.norm_of_nonneg (by positivity), Real.sqrt_eq_rpow,
      show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hw.1.le,
      ← div_eq_mul_inv, div_div]
    exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith [hw.1]))
      (mul_nonneg zero_le_two (Real.rpow_nonneg hw.1.le _))
  have h2 : IntegrableOn (fun w : ℝ ↦ Real.exp (-w) / (2 * Real.sqrt w)) (Set.Ioi 1) := by
    have hexp_int : IntegrableOn (fun w : ℝ ↦ Real.exp (-w)) (Set.Ioi 1) := by
      simpa using exp_neg_integrableOn_Ioi (a := (1 : ℝ)) (b := 1) one_pos
    refine hexp_int.mono'
      (by fun_prop : Measurable fun w : ℝ ↦
        Real.exp (-w) / (2 * Real.sqrt w)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 1 < w)
    rw [Real.norm_of_nonneg (by positivity)]
    have hsq : 1 ≤ Real.sqrt w := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hw.le
    exact div_le_self (Real.exp_pos _).le (by linarith)
  simpa [Set.Ioc_union_Ioi_eq_Ioi zero_le_one] using h1.union h2

private theorem integral_Ioc_inv_sqrt_sq_add {X w : ℝ} (hw : 0 < w) :
    ∫ t in (0 : ℝ)..X, 1 / Real.sqrt (t ^ 2 + w) =
      Real.log (X + Real.sqrt (X ^ 2 + w)) - 1 / 2 * Real.log w := by
  let F : ℝ → ℝ := fun t ↦ Real.log (t + Real.sqrt (t ^ 2 + w))
  have hpos : ∀ t : ℝ, 0 < t + Real.sqrt (t ^ 2 + w) := fun t ↦ by
    rcases le_or_gt 0 t with ht | ht
    · linarith [Real.sqrt_pos.mpr (by positivity : 0 < t ^ 2 + w)]
    · have hlt : -t < Real.sqrt (t ^ 2 + w) := by rw [Real.lt_sqrt (by linarith)]; nlinarith
      linarith
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) X, HasDerivAt F (1 / Real.sqrt (t ^ 2 + w)) t := fun t _ ↦ by
    have hs_pos : 0 < Real.sqrt (t ^ 2 + w) := Real.sqrt_pos.mpr (by positivity)
    have hsq_deriv : HasDerivAt (fun s : ℝ ↦ Real.sqrt (s ^ 2 + w))
        ((2 * t) / (2 * Real.sqrt (t ^ 2 + w))) t :=
      (((hasDerivAt_pow 2 t).add_const w).sqrt (by positivity)).congr_deriv (by ring)
    have hsum_deriv : HasDerivAt (fun s : ℝ ↦ s + Real.sqrt (s ^ 2 + w))
        (1 + (2 * t) / (2 * Real.sqrt (t ^ 2 + w))) t :=
      (hasDerivAt_id t).add hsq_deriv
    refine (hsum_deriv.log (hpos t).ne').congr_deriv ?_
    field_simp [hs_pos.ne', (hpos t).ne']; ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ 1 / Real.sqrt (t ^ 2 + w)) volume 0 X :=
    (Continuous.div continuous_const (by fun_prop) fun t ↦
      (Real.sqrt_pos.mpr (by positivity)).ne').intervalIntegrable 0 X
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]; rw [zero_pow two_ne_zero, zero_add, zero_add, Real.sqrt_eq_rpow w, Real.log_rpow hw]

private theorem dawsonIntG_neg_eq_integral {X : ℝ} (hX : 0 < X) :
    dawsonIntG (-X) =
      -(∫ w in Set.Ioi (0 : ℝ),
        Real.exp (-w) / 2 * (Real.log (X + Real.sqrt (X ^ 2 + w)) - 1 / 2 * Real.log w)) := by
  have hcomp : dawsonIntG (-X) = -∫ t in (0 : ℝ)..X, dawsonG (-t) := by
    rw [dawsonIntG_def, intervalIntegral.integral_symm (-X) 0]
    congr 1
    simp [intervalIntegral.integral_comp_neg]
  rw [hcomp]; congr 1
  have hcongr : ∫ t in (0 : ℝ)..X, dawsonG (-t) =
      ∫ t in (0 : ℝ)..X, ∫ w in Set.Ioi (0 : ℝ), Real.exp (-w) / (2 * Real.sqrt (t ^ 2 + w)) := by
    rw [intervalIntegral.integral_of_le hX.le, intervalIntegral.integral_of_le hX.le]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun _ ht ↦
      dawsonG_neg_eq_integral_Ioi ht.1
  rw [hcongr]
  have hdom_prod : Integrable
      (Function.uncurry fun (_ : ℝ) (w : ℝ) ↦ Real.exp (-w) / (2 * Real.sqrt w))
      ((volume.restrict (Set.uIoc 0 X)).prod (volume.restrict (Set.Ioi 0))) := by
    have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Set.uIoc 0 X)) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    exact (h1.mul_prod integrableOn_exp_neg_div_two_sqrt_Ioi).congr
      (Filter.Eventually.of_forall fun p ↦ by simp [Function.uncurry])
  have hint_prod : Integrable
      (Function.uncurry fun (t : ℝ) (w : ℝ) ↦ Real.exp (-w) / (2 * Real.sqrt (t ^ 2 + w)))
      ((volume.restrict (Set.uIoc 0 X)).prod (volume.restrict (Set.Ioi 0))) := by
    refine hdom_prod.mono' (by fun_prop : Measurable fun p : ℝ × ℝ ↦
      Real.exp (-p.2) / (2 * Real.sqrt (p.1 ^ 2 + p.2))).aestronglyMeasurable ?_
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_le (by fun_prop) (by fun_prop))]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 0 < w)
    dsimp [Function.uncurry]
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [sq_nonneg t])) zero_le_two)
  rw [MeasureTheory.intervalIntegral_integral_swap hint_prod]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun w (hw : 0 < w) ↦ ?_
  have hmul : (fun t : ℝ ↦ Real.exp (-w) / (2 * Real.sqrt (t ^ 2 + w))) =
      fun t : ℝ ↦ (Real.exp (-w) / 2) * (1 / Real.sqrt (t ^ 2 + w)) := by ext t; ring
  rw [hmul, intervalIntegral.integral_const_mul, integral_Ioc_inv_sqrt_sq_add hw]

private theorem integrableOn_log_mul_exp_neg_Ioi :
    IntegrableOn (fun w : ℝ ↦ Real.log w * Real.exp (-w)) (Set.Ioi 0) := by
  have h1 : IntegrableOn (fun w : ℝ ↦ Real.log w * Real.exp (-w)) (Set.Ioc 0 1) := by
    refine (intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := 1)).1.norm.mono'
      (by fun_prop : Measurable fun w : ℝ ↦ Real.log w * Real.exp (-w)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with w (hw : w ∈ Set.Ioc 0 1)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (by linarith [hw.1]))
  have h2 : IntegrableOn (fun w : ℝ ↦ Real.log w * Real.exp (-w)) (Set.Ioi 1) := by
    refine ((exp_neg_integrableOn_Ioi (1 : ℝ) (b := 1 / 2) (by norm_num)).const_mul 2).mono'
      (by fun_prop : Measurable fun w : ℝ ↦ Real.log w * Real.exp (-w)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 1 < w)
    have hlog_nn : 0 ≤ Real.log w := Real.log_nonneg hw.le
    rw [Real.norm_of_nonneg (mul_nonneg hlog_nn (Real.exp_pos _).le)]
    have hlog_le : Real.log w ≤ w :=
      (Real.log_le_sub_one_of_pos (by linarith [hw])).trans (by linarith)
    have hw_le : w ≤ 2 * Real.exp (w / 2) := by linarith [Real.add_one_le_exp (w / 2)]
    have hexp_eq : Real.exp (w / 2) * Real.exp (-w) = Real.exp (-(1 / 2 : ℝ) * w) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      Real.log w * Real.exp (-w) ≤ w * Real.exp (-w) := by gcongr
      _ ≤ (2 * Real.exp (w / 2)) * Real.exp (-w) := by gcongr
      _ = 2 * Real.exp (-(1 / 2 : ℝ) * w) := by rw [mul_assoc, hexp_eq]
  simpa [Set.Ioc_union_Ioi_eq_Ioi zero_le_one] using h1.union h2

private theorem sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
  have hsq : Real.sqrt a ^ 2 + Real.sqrt b ^ 2 = a + b := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]

/-- Euler–Mascheroni logarithmic asymptotic limit of `dawsonIntG` as `x → -∞`:
`lim_{x → -∞} (G(x) + (1 / 2) * log (-2 * x)) = -(1 / 4) * γ`. -/
theorem tendsto_dawsonIntG_add_half_log :
    Tendsto (fun x : ℝ ↦ dawsonIntG x + 1 / 2 * Real.log (-2 * x)) atBot
      (𝓝 (-(1 / 4 : ℝ) * Real.eulerMascheroniConstant)) := by
  suffices htop : Tendsto (fun X : ℝ ↦ dawsonIntG (-X) + 1 / 2 * Real.log (2 * X)) atTop
      (𝓝 (-(1 / 4 : ℝ) * Real.eulerMascheroniConstant)) by
    refine (htop.comp tendsto_neg_atBot_atTop).congr fun x ↦ ?_
    dsimp [Function.comp_def]; rw [neg_neg, show 2 * -x = -2 * x by ring]
  let Q : ℝ → ℝ → ℝ := fun X w ↦ (X + Real.sqrt (X ^ 2 + w)) / (2 * X)
  let F : ℝ → ℝ → ℝ := fun X w ↦ Real.exp (-w) / 2 * (1 / 2 * Real.log w - Real.log (Q X w))
  let f : ℝ → ℝ := fun w ↦ Real.exp (-w) / 2 * (1 / 2 * Real.log w)
  let bound : ℝ → ℝ := fun w ↦ Real.exp (-w) / 2 * (1 / 2 * |Real.log w| + Real.sqrt w / 2)
  have hQ_pos : ∀ {X w : ℝ}, 0 < X → 0 < w → 1 < Q X w := fun {X w} hX hw ↦ by
    dsimp [Q]; rw [one_lt_div (by positivity)]
    have hlt : X < Real.sqrt (X ^ 2 + w) := by rw [Real.lt_sqrt hX.le]; linarith
    linarith
  have hQ_le : ∀ {X w : ℝ}, 1 ≤ X → 0 < w → Q X w ≤ 1 + Real.sqrt w / 2 := fun {X w} hX hw ↦ by
    have hX_pos : 0 < X := by linarith
    have hsqrt : Real.sqrt (X ^ 2 + w) ≤ X + Real.sqrt w :=
      (sqrt_add_le_sqrt_add_sqrt (sq_nonneg X) hw.le).trans_eq (by rw [Real.sqrt_sq hX_pos.le])
    dsimp [Q]
    calc
      (X + Real.sqrt (X ^ 2 + w)) / (2 * X) ≤ (X + (X + Real.sqrt w)) / (2 * X) := by gcongr
      _ = 1 + Real.sqrt w / (2 * X) := by field_simp [hX_pos.ne']; ring
      _ ≤ 1 + Real.sqrt w / 2 := by gcongr; linarith
  have hbound_int : IntegrableOn bound (Set.Ioi 0) := by
    have h1 :
        IntegrableOn (fun w : ℝ ↦ Real.exp (-w) / 2 * (1 / 2 * |Real.log w|)) (Set.Ioi 0) := by
      have heq : (fun w : ℝ ↦ Real.exp (-w) / 2 * (1 / 2 * |Real.log w|)) =
          fun w : ℝ ↦ (1 / 4 : ℝ) * ‖Real.log w * Real.exp (-w)‖ := by
        ext w; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; ring
      rw [heq]; exact integrableOn_log_mul_exp_neg_Ioi.norm.const_mul (1 / 4)
    have h2 : IntegrableOn (fun w : ℝ ↦ Real.exp (-w) / 2 * (Real.sqrt w / 2)) (Set.Ioi 0) := by
      refine ((exp_neg_integrableOn_Ioi (0 : ℝ) (b := 1 / 2)
          (by norm_num)).const_mul (1 / 2)).mono'
        (by fun_prop : Measurable fun w : ℝ ↦
          Real.exp (-w) / 2 * (Real.sqrt w / 2)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 0 < w)
      rw [Real.norm_of_nonneg (by positivity)]
      have hsq : Real.sqrt w ≤ 2 * Real.exp (w / 2) := by
        have h1' : Real.sqrt w ≤ 1 + w / 2 := by
          nlinarith [Real.sq_sqrt hw.le, sq_nonneg (Real.sqrt w - 1)]
        linarith [Real.add_one_le_exp (w / 2)]
      have hexp_eq : Real.exp (w / 2) * Real.exp (-w) = Real.exp (-(1 / 2 : ℝ) * w) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        Real.exp (-w) / 2 * (Real.sqrt w / 2)
          ≤ Real.exp (-w) / 2 * (2 * Real.exp (w / 2) / 2) := by gcongr
        _ = (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * w) := by rw [← hexp_eq]; ring
    exact (IntegrableOn.add h1 h2).congr_fun (fun w _ ↦ by dsimp [bound]; ring) measurableSet_Ioi
  have hF_meas : ∀ {X : ℝ}, 0 < X → AEStronglyMeasurable (F X) (volume.restrict (Set.Ioi 0)) := by
    intro X hX
    refine ContinuousOn.aestronglyMeasurable (fun w (hw : 0 < w) ↦ ?_) measurableSet_Ioi
    have hq : 0 < Q X w := lt_trans zero_lt_one (hQ_pos hX hw)
    exact (Continuous.continuousWithinAt (by fun_prop)).mul
      ((ContinuousWithinAt.mul continuousWithinAt_const
        (Real.continuousAt_log hw.ne').continuousWithinAt).sub
        ((Real.continuousAt_log hq.ne').tendsto.comp
          (by fun_prop : Continuous fun s : ℝ ↦ Q X s).continuousWithinAt))
  have hF_dom : ∀ {X : ℝ}, 1 ≤ X →
      ∀ᵐ w : ℝ ∂volume.restrict (Set.Ioi 0), ‖F X w‖ ≤ bound w := by
    intro X hX; have hX_pos : 0 < X := by linarith
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 0 < w)
    have hq1 : 1 < Q X w := hQ_pos hX_pos hw
    have hlog_pos : 0 ≤ Real.log (Q X w) := Real.log_nonneg hq1.le
    have hlog_le : Real.log (Q X w) ≤ Real.sqrt w / 2 :=
      (Real.log_le_log (lt_trans zero_lt_one hq1) (hQ_le hX hw)).trans
        ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith))
    dsimp [F, bound]; rw [abs_mul, abs_of_pos (by positivity : 0 < Real.exp (-w) / 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      |1 / 2 * Real.log w - Real.log (Q X w)|
        ≤ |1 / 2 * Real.log w| + |Real.log (Q X w)| := abs_sub _ _
      _ = 1 / 2 * |Real.log w| + Real.log (Q X w) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hlog_pos]
      _ ≤ 1 / 2 * |Real.log w| + Real.sqrt w / 2 := by linarith
  have hF_lim : Tendsto (fun X : ℝ ↦ ∫ w in Set.Ioi (0 : ℝ), F X w) atTop
      (𝓝 (∫ w in Set.Ioi (0 : ℝ), f w)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (f := f) bound
      (eventually_ge_atTop (1 : ℝ) |>.mono fun X hX ↦ hF_meas (by linarith))
      (eventually_ge_atTop (1 : ℝ) |>.mono fun X hX ↦ hF_dom hX) hbound_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 0 < w)
    have hQ_lim : Tendsto (fun X : ℝ ↦ Q X w) atTop (𝓝 1) := by
      have heq : ∀ᶠ X : ℝ in atTop, 1 / 2 + Real.sqrt (1 + w / X ^ 2) / 2 = Q X w := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
        have hsq : Real.sqrt (X ^ 2 + w) = X * Real.sqrt (1 + w / X ^ 2) := by
          have : X ^ 2 + w = X ^ 2 * (1 + w / X ^ 2) := by field_simp [hX.ne']
          rw [this, Real.sqrt_mul (sq_nonneg X), Real.sqrt_sq hX.le]
        dsimp [Q]; rw [hsq]; field_simp [hX.ne']
      refine Tendsto.congr' heq ?_
      have hinv : Tendsto (fun X : ℝ ↦ w / X ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      have hsum : Tendsto (fun X : ℝ ↦ 1 + w / X ^ 2) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
      have hsqrt : Tendsto (fun X : ℝ ↦ Real.sqrt (1 + w / X ^ 2)) atTop (𝓝 1) := by
        simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp hsum
      have hadd := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add (hsqrt.div_const 2)
      rwa [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at hadd
    have hlog_lim : Tendsto (fun X : ℝ ↦ Real.log (Q X w)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hQ_lim
    dsimp [F, f]
    simpa using ((tendsto_const_nhds (x := 1 / 2 * Real.log w)).sub hlog_lim).const_mul
      (Real.exp (-w) / 2)
  have hev_eq : ∀ᶠ X : ℝ in atTop,
      ∫ w in Set.Ioi (0 : ℝ), F X w = dawsonIntG (-X) + 1 / 2 * Real.log (2 * X) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    have hX_pos : 0 < X := by linarith
    have h2X_ne : 2 * X ≠ 0 := (mul_pos two_pos hX_pos).ne'
    have hint_const : IntegrableOn (fun w : ℝ ↦ Real.exp (-w) / 2 * Real.log (2 * X))
        (Set.Ioi 0) := by
      have hexp0 : IntegrableOn (fun w : ℝ ↦ Real.exp (-w)) (Set.Ioi 0) := by
        simpa using exp_neg_integrableOn_Ioi (a := (0 : ℝ)) (b := 1) one_pos
      exact (hexp0.div_const 2).mul_const (Real.log (2 * X))
    have hpoint : ∀ w ∈ Set.Ioi (0 : ℝ),
        F X w = Real.exp (-w) / 2 * Real.log (2 * X) -
          Real.exp (-w) / 2 * (Real.log (X + Real.sqrt (X ^ 2 + w)) - 1 / 2 * Real.log w) := by
      intro w (hw : 0 < w); dsimp [F, Q]
      have hpos1 : 0 < X + Real.sqrt (X ^ 2 + w) := by
        linarith [Real.sqrt_pos.mpr (by positivity : 0 < X ^ 2 + w)]
      rw [Real.log_div hpos1.ne' h2X_ne]; ring
    have hint_diff : IntegrableOn
        (fun w : ℝ ↦
          Real.exp (-w) / 2 * (Real.log (X + Real.sqrt (X ^ 2 + w)) - 1 / 2 * Real.log w))
        (Set.Ioi 0) := by
      have hint_F : IntegrableOn (F X) (Set.Ioi 0) := hbound_int.mono' (hF_meas hX_pos) (hF_dom hX)
      refine (hint_const.sub hint_F).congr_fun (fun w hw ↦ ?_) measurableSet_Ioi
      dsimp only [Pi.sub_apply]
      rw [hpoint w hw]; ring
    have hconst_val : ∫ w in Set.Ioi (0 : ℝ), Real.exp (-w) / 2 * Real.log (2 * X) =
        1 / 2 * Real.log (2 * X) := by
      have heq : (fun w : ℝ ↦ Real.exp (-w) / 2 * Real.log (2 * X)) =
          fun w : ℝ ↦ (1 / 2 * Real.log (2 * X)) * Real.exp (-w) := by ext w; ring
      rw [heq, MeasureTheory.integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpoint,
      MeasureTheory.integral_sub hint_const hint_diff, hconst_val,
      dawsonIntG_neg_eq_integral hX_pos]
    ring
  have hf_val : ∫ w in Set.Ioi (0 : ℝ), f w = -(1 / 4 : ℝ) * Real.eulerMascheroniConstant := by
    have heq : f = fun w : ℝ ↦ (1 / 4 : ℝ) * (Real.log w * Real.exp (-w)) := by
      ext w; dsimp [f]; ring
    rw [heq, MeasureTheory.integral_const_mul, Real.eulerMascheroniConstant_eq_neg_integral_log]
    ring
  rw [hf_val] at hF_lim
  exact hF_lim.congr' hev_eq

private theorem hasDerivAt_dawsonIntG_asymp {x : ℝ} (hx : x < 0) :
    HasDerivAt
      (fun t : ℝ ↦
        -(1 / 4 : ℝ) * Real.eulerMascheroniConstant - 1 / 2 * Real.log (-2 * t) -
          1 / (8 * t ^ 2) + 3 / (32 * t ^ 4) - 5 / (32 * t ^ 6))
      (dawsonGAsympSum 4 x) x := by
  have hx_ne : x ≠ 0 := hx.ne
  have hlog : HasDerivAt (fun t : ℝ ↦ 1 / 2 * Real.log (-2 * t)) (1 / (2 * x)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) x := by
      simpa using (hasDerivAt_id x).const_mul (-2 : ℝ)
    refine ((h1.log (by linarith : -2 * x ≠ 0)).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    field_simp [hx_ne]
  have hp2 : HasDerivAt (fun t : ℝ ↦ 1 / (8 * t ^ 2)) (-1 / (4 * x ^ 3)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 8 * t ^ 2) (16 * x) x :=
      (((hasDerivAt_pow 2 x).const_mul 8)).congr_deriv (by simp; ring)
    have hfeq : (fun t : ℝ ↦ 1 / (8 * t ^ 2)) = (fun t : ℝ ↦ 8 * t ^ 2)⁻¹ := by
      ext t; simp [one_div]
    rw [hfeq]; refine (h1.inv (by positivity)).congr_deriv ?_; field_simp [hx_ne]; ring
  have hp4 : HasDerivAt (fun t : ℝ ↦ 3 / (32 * t ^ 4)) (-3 / (8 * x ^ 5)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 32 * t ^ 4) (128 * x ^ 3) x :=
      (((hasDerivAt_pow 4 x).const_mul 32)).congr_deriv (by simp; ring)
    have hfeq : (fun t : ℝ ↦ 3 / (32 * t ^ 4)) = fun t : ℝ ↦ 3 * (32 * t ^ 4)⁻¹ := by
      ext t; simp [div_eq_mul_inv]
    rw [hfeq]
    refine ((h1.inv (by positivity)).const_mul 3).congr_deriv ?_; field_simp [hx_ne]; ring
  have hp6 : HasDerivAt (fun t : ℝ ↦ 5 / (32 * t ^ 6)) (-15 / (16 * x ^ 7)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 32 * t ^ 6) (192 * x ^ 5) x :=
      (((hasDerivAt_pow 6 x).const_mul 32)).congr_deriv (by simp; ring)
    have hfeq : (fun t : ℝ ↦ 5 / (32 * t ^ 6)) = fun t : ℝ ↦ 5 * (32 * t ^ 6)⁻¹ := by
      ext t; simp [div_eq_mul_inv]
    rw [hfeq]
    refine ((h1.inv (by positivity)).const_mul 5).congr_deriv ?_; field_simp [hx_ne]; ring
  refine ((((hlog.const_sub (-(1 / 4 : ℝ) * Real.eulerMascheroniConstant)).sub hp2).add
    hp4).sub hp6).congr_deriv ?_
  rw [dawsonGAsympSum_four]; ring

/-- Asymptotic expansion
`G(x) = -γ/4 - (1/2) log(-2x) - 1/(8x^2) + 3/(32x^4) - 5/(32x^6) + O(x^{-8})` as `x → -∞`. -/
theorem isBigO_dawsonIntG_sub_asymp :
    (fun x : ℝ ↦
      dawsonIntG x -
        (-(1 / 4 : ℝ) * Real.eulerMascheroniConstant - 1 / 2 * Real.log (-2 * x) -
          1 / (8 * x ^ 2) + 3 / (32 * x ^ 4) - 5 / (32 * x ^ 6))) =O[atBot]
      (fun x : ℝ ↦ (1 : ℝ) / (-x) ^ 8) := by
  let P : ℝ → ℝ := fun x ↦
    -(1 / 4 : ℝ) * Real.eulerMascheroniConstant - 1 / 2 * Real.log (-2 * x) -
      1 / (8 * x ^ 2) + 3 / (32 * x ^ 4) - 5 / (32 * x ^ 6)
  let R : ℝ → ℝ := fun x ↦ dawsonIntG x - P x
  have hR_bot : Tendsto R atBot (𝓝 0) := by
    have heq : R = fun x : ℝ ↦
        (dawsonIntG x + 1 / 2 * Real.log (-2 * x) - -(1 / 4 : ℝ) * Real.eulerMascheroniConstant) +
          1 / (8 * x ^ 2) - 3 / (32 * x ^ 4) + 5 / (32 * x ^ 6) := by ext x; dsimp [R, P]; ring
    rw [heq]
    have hlog_lim : Tendsto (fun x : ℝ ↦
        dawsonIntG x + 1 / 2 * Real.log (-2 * x) - -(1 / 4 : ℝ) * Real.eulerMascheroniConstant)
        atBot (𝓝 0) := by
      simpa using tendsto_dawsonIntG_add_half_log.sub_const
        (-(1 / 4 : ℝ) * Real.eulerMascheroniConstant)
    have hneg_top : Tendsto (fun x : ℝ ↦ -x) atBot atTop := tendsto_neg_atBot_atTop
    have hp2 : Tendsto (fun x : ℝ ↦ 1 / (8 * x ^ 2)) atBot (𝓝 0) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 8)
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hneg_top))).congr
        fun x ↦ by simp only [Function.comp_apply]; ring
    have hp4 : Tendsto (fun x : ℝ ↦ 3 / (32 * x ^ 4)) atBot (𝓝 0) :=
      ((tendsto_const_nhds (x := (3 : ℝ))).div_atTop
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 32)
          ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp hneg_top))).congr
        fun x ↦ by simp only [Function.comp_apply]; ring
    have hp6 : Tendsto (fun x : ℝ ↦ 5 / (32 * x ^ 6)) atBot (𝓝 0) :=
      ((tendsto_const_nhds (x := (5 : ℝ))).div_atTop
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 32)
          ((tendsto_pow_atTop (by norm_num : 6 ≠ 0)).comp hneg_top))).congr
        fun x ↦ by simp only [Function.comp_apply]; ring
    simpa using ((hlog_lim.add hp2).sub hp4).add hp6
  refine Asymptotics.isBigO_iff.2 ⟨105 / 256, ?_⟩
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  have hx' : 0 < -x := neg_pos.mpr hx
  have hbound_pt : ∀ u ≤ x, ‖dawsonG u - dawsonGAsympSum 4 u‖ ≤ 105 / (32 * (-u) ^ 9) := by
    intro u hu
    rw [Real.norm_eq_abs]
    have hlt := abs_dawsonG_sub_asymp_lt 4 (lt_of_le_of_lt hu hx)
    have hc4 : TauCeti.Real.erfcAsympCoeff 4 = 105 / 16 := by
      simp only [TauCeti.Real.erfcAsympCoeff_succ, TauCeti.Real.erfcAsympCoeff_zero]; norm_num
    rw [hc4] at hlt
    linarith [show (105 / 16 : ℝ) / (2 * (-u) ^ (2 * 4 + 1)) = 105 / (32 * (-u) ^ 9) by ring]
  have hdom : IntegrableOn (fun u : ℝ ↦ 105 / (32 * (-u) ^ 9)) (Set.Iic x) := by
    have heq : (fun u : ℝ ↦ 105 / (32 * (-u) ^ 9)) =
        fun u : ℝ ↦ (105 / 32 : ℝ) * (1 / (-u) ^ 9) := by ext u; ring
    rw [heq]; exact (integrableOn_inv_neg_pow_Iic (by norm_num : 2 ≤ 9) hx).const_mul (105 / 32)
  have hint_R' : IntegrableOn (fun u : ℝ ↦ dawsonG u - dawsonGAsympSum 4 u) (Set.Iic x) := by
    have hcont : ContinuousOn (fun u : ℝ ↦ dawsonG u - dawsonGAsympSum 4 u) (Set.Iic x) := by
      intro u hu
      refine continuous_dawsonG.continuousWithinAt.sub ?_
      exact (continuousOn_finset_sum_real _ _ fun n _ ↦ ContinuousOn.mul continuousOn_const
        (ContinuousOn.div continuousOn_const (by fun_prop) fun s (hs : s ≤ x) ↦
          mul_ne_zero (pow_ne_zero _ two_ne_zero)
            (pow_ne_zero _ (lt_of_le_of_lt hs hx).ne))) u hu
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Iic) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu; exact hbound_pt u hu
  have hftc := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto'
    (fun u (hu : u ≤ x) ↦ (hasDerivAt_dawsonIntG u).sub (hasDerivAt_dawsonIntG_asymp (by linarith)))
    hint_R' hR_bot
  rw [sub_zero] at hftc
  have hRx : R x = ∫ u in Set.Iic x, (dawsonG u - dawsonGAsympSum 4 u) := hftc.symm
  have hnorm_le : ‖R x‖ ≤ 105 / (256 * (-x) ^ 8) := by
    rw [hRx]
    calc
      ‖∫ u in Set.Iic x, (dawsonG u - dawsonGAsympSum 4 u)‖
        ≤ ∫ u in Set.Iic x, 105 / (32 * (-u) ^ 9) :=
          norm_integral_le_of_norm_le hdom
            (ae_restrict_mem measurableSet_Iic |>.mono fun u hu ↦ hbound_pt u hu)
      _ = (105 / 32 : ℝ) * ∫ u in Set.Iic x, 1 / (-u) ^ (8 + 1) := by
          rw [← MeasureTheory.integral_const_mul]
          exact MeasureTheory.setIntegral_congr_fun measurableSet_Iic fun _ _ ↦ by ring
      _ = 105 / (256 * (-x) ^ 8) := by
          rw [integral_Iic_inv_neg_pow_succ (by norm_num : 1 ≤ 8) hx]; push_cast; ring
  change ‖R x‖ ≤ 105 / 256 * ‖(1 : ℝ) / (-x) ^ 8‖
  rw [Real.norm_of_nonneg (div_nonneg zero_le_one (pow_nonneg hx'.le 8))]
  exact hnorm_le.trans_eq (by ring)

/-! ### 3. Asymptotic expansion of `dawsonH` as `x → -∞` -/

/-- Convolution coefficients `c_n` in the asymptotic expansion of `g(x)^2` as `x → -∞`. -/
@[expose] def dawsonGSqCoeff (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n *
    ∑ j ∈ Finset.range (n + 1),
      TauCeti.Real.erfcAsympCoeff j * TauCeti.Real.erfcAsympCoeff (n - j) / 4

/-- Recursive coefficients `a_n` in `h(x) ~ ∑ a_n / x^{2n+3}` as `x → -∞`. -/
@[expose] def dawsonHCoeff : ℕ → ℝ
  | 0 => -1 / 8
  | n + 1 => -((2 * (n : ℝ) + 3) * dawsonHCoeff n + dawsonGSqCoeff (n + 1)) / 2

/-- Coefficient `a_0 = -1 / 8` in `eq:h_asym_neg`. -/
@[simp]
theorem dawsonHCoeff_zero : dawsonHCoeff 0 = -1 / 8 := rfl

private theorem dawsonHCoeff_succ (n : ℕ) :
    dawsonHCoeff (n + 1) = -((2 * (n : ℝ) + 3) * dawsonHCoeff n + dawsonGSqCoeff (n + 1)) / 2 := rfl

private theorem dawsonGSqCoeff_val :
    dawsonGSqCoeff 1 = -1 / 4 ∧ dawsonGSqCoeff 2 = 7 / 16 ∧ dawsonGSqCoeff 3 = -9 / 8 ∧
      dawsonGSqCoeff 4 = 249 / 64 ∧ dawsonGSqCoeff 5 = -1095 / 64 ∧
      dawsonGSqCoeff 6 = 23535 / 256 := by
  simp only [dawsonGSqCoeff, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    TauCeti.Real.erfcAsympCoeff_succ, TauCeti.Real.erfcAsympCoeff_zero]
  norm_num

/-- Coefficient `a_1 = 5 / 16` in `eq:h_asym_neg`. -/
@[simp]
theorem dawsonHCoeff_one : dawsonHCoeff 1 = 5 / 16 := by
  rw [dawsonHCoeff_succ, dawsonHCoeff_zero, dawsonGSqCoeff_val.1]; norm_num

/-- Coefficient `a_2 = -1` in `eq:h_asym_neg`. -/
@[simp]
theorem dawsonHCoeff_two : dawsonHCoeff 2 = -1 := by
  rw [dawsonHCoeff_succ, dawsonHCoeff_one, dawsonGSqCoeff_val.2.1]; norm_num

/-- Coefficient `a_3 = 65 / 16` in `eq:h_asym_neg`. -/
@[simp]
theorem dawsonHCoeff_three : dawsonHCoeff 3 = 65 / 16 := by
  rw [dawsonHCoeff_succ, dawsonHCoeff_two, dawsonGSqCoeff_val.2.2.1]; norm_num

/-- Coefficient `a_4 = -2589 / 128` in `eq:h_asym_neg`. -/
@[simp]
theorem dawsonHCoeff_four : dawsonHCoeff 4 = -2589 / 128 := by
  rw [dawsonHCoeff_succ, dawsonHCoeff_three, dawsonGSqCoeff_val.2.2.2.1]; norm_num

/-- Coefficient `a_5 = 30669 / 256` in `eq:h_asym_neg`. -/
@[simp]
theorem dawsonHCoeff_five : dawsonHCoeff 5 = 30669 / 256 := by
  rw [dawsonHCoeff_succ, dawsonHCoeff_four, dawsonGSqCoeff_val.2.2.2.2.1]; norm_num

/-- Coefficient `a_6 = -52779 / 64` in `eq:h_asym_neg`. -/
@[simp]
theorem dawsonHCoeff_six : dawsonHCoeff 6 = -52779 / 64 := by
  rw [dawsonHCoeff_succ, dawsonHCoeff_five, dawsonGSqCoeff_val.2.2.2.2.2]; norm_num

/-- The `M`-term asymptotic partial sum of `dawsonH x` as `x → -∞`. -/
@[expose] def dawsonHAsympSum (M : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range M, dawsonHCoeff n / x ^ (2 * n + 3)

/-- Defining formula for `dawsonHAsympSum`. -/
theorem dawsonHAsympSum_def (M : ℕ) (x : ℝ) :
    dawsonHAsympSum M x = ∑ n ∈ Finset.range M, dawsonHCoeff n / x ^ (2 * n + 3) := rfl

private def dawsonHAsympTailCoeff : ℕ → ℝ
  | 0 => 0
  | k + 1 => -((2 * (k : ℝ) + 3) * dawsonHCoeff k)

private theorem hasDerivAt_dawsonHAsympSum (M : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (dawsonHAsympSum M)
      (2 * x * dawsonHAsympSum M x +
        (∑ n ∈ Finset.range M, dawsonGSqCoeff n / x ^ (2 * n + 2)) +
        dawsonHAsympTailCoeff M / x ^ (2 * M + 2)) x := by
  induction M with
  | zero =>
    have h0 : dawsonHAsympSum 0 = fun _ ↦ 0 := by ext t; simp [dawsonHAsympSum_def]
    rw [h0]; simpa [dawsonHAsympTailCoeff] using hasDerivAt_const x (0 : ℝ)
  | succ k ih =>
    have hsplit : dawsonHAsympSum (k + 1) =
        fun t : ℝ ↦ dawsonHAsympSum k t + dawsonHCoeff k / t ^ (2 * k + 3) := by
      ext t; simp [dawsonHAsympSum_def, Finset.sum_range_succ]
    have hterm_deriv : HasDerivAt (fun t : ℝ ↦ dawsonHCoeff k / t ^ (2 * k + 3))
        (dawsonHAsympTailCoeff (k + 1) / x ^ (2 * (k + 1) + 2)) x := by
      have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (2 * k + 3))
          (((2 * k + 3 : ℕ) : ℝ) * x ^ (2 * k + 2)) x := hasDerivAt_pow (2 * k + 3) x
      have hfeq : (fun t : ℝ ↦ dawsonHCoeff k / t ^ (2 * k + 3)) =
          fun t : ℝ ↦ dawsonHCoeff k * (t ^ (2 * k + 3))⁻¹ := by
        ext t; simp [div_eq_mul_inv]
      rw [hfeq]
      refine ((hpow.inv (pow_ne_zero _ hx)).const_mul (dawsonHCoeff k)).congr_deriv ?_
      dsimp [dawsonHAsympTailCoeff]
      have hxp2 : x ^ (2 * (k + 1) + 2) = x ^ (2 * k + 2) * x ^ 2 := by
        rw [← pow_add, show 2 * k + 2 + 2 = 2 * (k + 1) + 2 by ring]
      rw [pow_succ x (2 * k + 2), hxp2]; push_cast; field_simp [hx]
    rw [hsplit]
    refine (ih.add hterm_deriv).congr_deriv ?_
    have hrec : dawsonHAsympTailCoeff k - 2 * dawsonHCoeff k = dawsonGSqCoeff k := by
      cases k with
      | zero =>
        simp [dawsonHAsympTailCoeff, dawsonHCoeff_zero, dawsonGSqCoeff,
          TauCeti.Real.erfcAsympCoeff_zero]; norm_num
      | succ m => dsimp [dawsonHAsympTailCoeff]; rw [dawsonHCoeff_succ]; ring
    have hx_cancel : 2 * x * (dawsonHCoeff k / x ^ (2 * k + 3)) =
        2 * dawsonHCoeff k / x ^ (2 * k + 2) := by
      rw [pow_succ x (2 * k + 2)]; field_simp [hx]
    have hsum1 : ∑ n ∈ Finset.range (k + 1), dawsonGSqCoeff n / x ^ (2 * n + 2) =
        (∑ n ∈ Finset.range k, dawsonGSqCoeff n / x ^ (2 * n + 2)) +
          dawsonGSqCoeff k / x ^ (2 * k + 2) := Finset.sum_range_succ _ k
    dsimp only
    rw [hsum1, mul_add, ← hrec]
    linear_combination -hx_cancel

private theorem isBigO_dawsonG_sq_sub_asymp (M : ℕ) :
    (fun x : ℝ ↦ (dawsonG x) ^ 2 - ∑ n ∈ Finset.range M, dawsonGSqCoeff n / x ^ (2 * n + 2))
      =O[atBot] (fun x : ℝ ↦ (1 : ℝ) / (-x) ^ (2 * M + 2)) := by
  let gCoeff : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ (n + 1) * (TauCeti.Real.erfcAsympCoeff n / 2)
  have hgSum_eq : ∀ x : ℝ, dawsonGAsympSum M x =
      ∑ n ∈ Finset.range M, gCoeff n / x ^ (2 * n + 1) := fun x ↦ by
    rw [dawsonGAsympSum_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp [gCoeff]; rw [TauCeti.Real.erfcAsympCoeff_def, pow_succ (2 : ℝ) n]; ring
  let B_G : ℝ := ∑ n ∈ Finset.range M, |gCoeff n|
  have hgSum_bound : ∀ {x : ℝ}, x ≤ -1 → |dawsonGAsympSum M x| ≤ B_G / (-x) := fun {x} hx ↦ by
    have hx' : 1 ≤ -x := by linarith
    rw [hgSum_eq]
    calc
      |∑ n ∈ Finset.range M, gCoeff n / x ^ (2 * n + 1)|
        ≤ ∑ n ∈ Finset.range M, |gCoeff n / x ^ (2 * n + 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.range M, |gCoeff n| / (-x) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [abs_div, abs_pow, abs_of_neg (by linarith : x < 0)]
          have hpow : (-x) ^ 1 ≤ (-x) ^ (2 * n + 1) := pow_le_pow_right₀ hx' (by omega)
          rw [pow_one] at hpow
          exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hpow
      _ = B_G / (-x) := by rw [← Finset.sum_div]
  obtain ⟨C₁, hC₁⟩ := Asymptotics.isBigO_iff.mp (isBigO_dawsonG_sub_asymp M)
  have hpart1 : (fun x : ℝ ↦ (dawsonG x) ^ 2 - (dawsonGAsympSum M x) ^ 2) =O[atBot]
      (fun x : ℝ ↦ (1 : ℝ) / (-x) ^ (2 * M + 2)) := by
    refine Asymptotics.isBigO_iff.2 ⟨max C₁ 0 * (1 / 2 + B_G), ?_⟩
    filter_upwards [hC₁, eventually_le_atBot (-1 : ℝ)] with x hxC (hx1 : x ≤ -1)
    have hx_neg : x < 0 := by linarith
    have hx' : 0 < -x := neg_pos.mpr hx_neg
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    have hdiff_sq : (dawsonG x) ^ 2 - (dawsonGAsympSum M x) ^ 2 =
        (dawsonG x - dawsonGAsympSum M x) * (dawsonG x + dawsonGAsympSum M x) := by ring
    rw [hdiff_sq, abs_mul]
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hxC
    have hsub_le : |dawsonG x - dawsonGAsympSum M x| ≤ max C₁ 0 * (1 / (-x) ^ (2 * M + 1)) :=
      hxC.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hsum_le : |dawsonG x + dawsonGAsympSum M x| ≤ (1 / 2 + B_G) / (-x) := by
      have hg_abs : |dawsonG x| ≤ (1 / 2) / (-x) := by
        rw [abs_of_pos (dawsonG_pos x)]
        exact (dawsonG_lt_inv_two_mul_neg hx_neg).le.trans_eq (by ring)
      exact (abs_add_le _ _).trans ((add_le_add hg_abs (hgSum_bound hx1)).trans_eq (by ring))
    calc
      |dawsonG x - dawsonGAsympSum M x| * |dawsonG x + dawsonGAsympSum M x|
        ≤ (max C₁ 0 * (1 / (-x) ^ (2 * M + 1))) * ((1 / 2 + B_G) / (-x)) :=
          mul_le_mul hsub_le hsum_le (abs_nonneg _) (by positivity)
      _ = max C₁ 0 * (1 / 2 + B_G) * (1 / (-x) ^ (2 * M + 2)) := by
          rw [pow_succ (-x) (2 * M + 1)]; ring
  let B_tail : ℝ := ∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p ↦ ¬ p.1 + p.2 < M),
    |gCoeff p.1 * gCoeff p.2|
  have hpart2 : (fun x : ℝ ↦
      (dawsonGAsympSum M x) ^ 2 - ∑ n ∈ Finset.range M, dawsonGSqCoeff n / x ^ (2 * n + 2))
      =O[atBot] (fun x : ℝ ↦ (1 : ℝ) / (-x) ^ (2 * M + 2)) := by
    refine Asymptotics.isBigO_iff.2 ⟨B_tail, ?_⟩
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with x (hx1 : x ≤ -1)
    have hx_neg : x < 0 := by linarith
    have hx' : 1 ≤ -x := by linarith
    have hsq_expand : (dawsonGAsympSum M x) ^ 2 =
        ∑ p ∈ Finset.range M ×ˢ Finset.range M,
          (gCoeff p.1 * gCoeff p.2) / x ^ (2 * (p.1 + p.2) + 2) := by
      rw [hgSum_eq, sq, Finset.sum_mul_sum,
        ← Finset.sum_product (s := Finset.range M) (t := Finset.range M)
          (f := fun p : ℕ × ℕ ↦
            (gCoeff p.1 / x ^ (2 * p.1 + 1)) * (gCoeff p.2 / x ^ (2 * p.2 + 1)))]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hexp : x ^ (2 * p.1 + 1) * x ^ (2 * p.2 + 1) = x ^ (2 * (p.1 + p.2) + 2) := by
        rw [← pow_add]; congr 1; omega
      rw [div_mul_div_comm, hexp]
    rw [hsq_expand, ← Finset.sum_filter_add_sum_filter_not (Finset.range M ×ˢ Finset.range M)
      (fun p ↦ p.1 + p.2 < M)]
    have hlow : ∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p ↦ p.1 + p.2 < M),
        (gCoeff p.1 * gCoeff p.2) / x ^ (2 * (p.1 + p.2) + 2) =
        ∑ n ∈ Finset.range M, dawsonGSqCoeff n / x ^ (2 * n + 2) := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range M) (g := fun p : ℕ × ℕ ↦ p.1 + p.2)
        (fun p hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnM : n < M := Finset.mem_range.mp hn
      have hfib : ∑ p ∈ ((Finset.range M ×ˢ Finset.range M).filter (fun p ↦ p.1 + p.2 < M)).filter
          (fun p ↦ p.1 + p.2 = n), (gCoeff p.1 * gCoeff p.2) / x ^ (2 * (p.1 + p.2) + 2) =
          ∑ j ∈ Finset.range (n + 1), (gCoeff j * gCoeff (n - j)) / x ^ (2 * n + 2) := by
        refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
        · intro p hp; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hp).2; omega)
        · intro p₁ hp₁ p₂ hp₂ h12
          have := (Finset.mem_filter.mp hp₁).2; have := (Finset.mem_filter.mp hp₂).2
          ext
          · exact h12
          · omega
        · intro j hj; have := Finset.mem_range.mp hj
          refine ⟨(j, n - j), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
        · intro p hp; have := (Finset.mem_filter.mp hp).2
          rw [this, show p.2 = n - p.1 by omega]
      rw [hfib, ← Finset.sum_div]; congr 1
      dsimp [dawsonGSqCoeff, gCoeff]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow_sign : (-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ (n - j + 1) = (-1 : ℝ) ^ n := by
        rw [← pow_add, show j + 1 + (n - j + 1) = n + 2 by omega, pow_add]; norm_num
      calc
        (-1 : ℝ) ^ (j + 1) * (TauCeti.Real.erfcAsympCoeff j / 2) *
            ((-1 : ℝ) ^ (n - j + 1) * (TauCeti.Real.erfcAsympCoeff (n - j) / 2))
          = ((-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ (n - j + 1)) *
              (TauCeti.Real.erfcAsympCoeff j * TauCeti.Real.erfcAsympCoeff (n - j) / 4) := by ring
        _ = (-1 : ℝ) ^ n *
              (TauCeti.Real.erfcAsympCoeff j * TauCeti.Real.erfcAsympCoeff (n - j) / 4) := by
              rw [hpow_sign]
    rw [hlow, add_sub_cancel_left, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    calc
      |∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p ↦ ¬ p.1 + p.2 < M),
          (gCoeff p.1 * gCoeff p.2) / x ^ (2 * (p.1 + p.2) + 2)|
        ≤ ∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p ↦ ¬ p.1 + p.2 < M),
            |(gCoeff p.1 * gCoeff p.2) / x ^ (2 * (p.1 + p.2) + 2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p ↦ ¬ p.1 + p.2 < M),
            |gCoeff p.1 * gCoeff p.2| / (-x) ^ (2 * M + 2) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hge : M ≤ p.1 + p.2 := not_lt.mp (Finset.mem_filter.mp hp).2
          rw [abs_div, abs_pow, abs_of_neg hx_neg]
          exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
            (pow_le_pow_right₀ hx' (by omega))
      _ = B_tail * (1 / (-x) ^ (2 * M + 2)) := by rw [← Finset.sum_div, mul_one_div]
  simpa using hpart1.add hpart2

/-- Arbitrary-order big-`O` asymptotic expansion of `dawsonH x` as `x → -∞`. -/
theorem isBigO_dawsonH_sub_asymp (M : ℕ) :
    (fun x : ℝ ↦ dawsonH x - dawsonHAsympSum M x) =O[atBot]
      (fun x : ℝ ↦ (1 : ℝ) / (-x) ^ (2 * M + 3)) := by
  let R : ℝ → ℝ := fun x ↦ dawsonH x - dawsonHAsympSum M x
  let G : ℝ → ℝ := fun x ↦
    (dawsonG x) ^ 2 - (∑ n ∈ Finset.range M, dawsonGSqCoeff n / x ^ (2 * n + 2)) -
      dawsonHAsympTailCoeff M / x ^ (2 * M + 2)
  have hG_bigO : G =O[atBot] (fun x : ℝ ↦ (1 : ℝ) / (-x) ^ (2 * M + 2)) := by
    have htail : (fun x : ℝ ↦ dawsonHAsympTailCoeff M / x ^ (2 * M + 2)) =O[atBot]
        (fun x : ℝ ↦ (1 : ℝ) / (-x) ^ (2 * M + 2)) := by
      refine Asymptotics.isBigO_iff.2 ⟨|dawsonHAsympTailCoeff M|, ?_⟩
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
      have hx' : 0 < -x := neg_pos.mpr hx
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_neg hx,
        Real.norm_of_nonneg (div_nonneg zero_le_one (pow_nonneg hx'.le _)), mul_one_div]
    simpa [G] using (isBigO_dawsonG_sq_sub_asymp M).sub htail
  obtain ⟨C, hC_ev⟩ := Asymptotics.isBigO_iff.mp hG_bigO
  obtain ⟨x₀, hx₀⟩ := eventually_atBot.mp hC_ev
  let B : ℝ := max C 0
  have hR_bot : Tendsto R atBot (𝓝 0) := by
    have hH_bot : Tendsto dawsonH atBot (𝓝 0) := by
      refine squeeze_zero_norm' (α := ℝ) ?_
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 8)
            ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_neg_atBot_atTop)))
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
      rw [Real.norm_of_nonneg (dawsonH_pos x).le]
      exact (dawsonH_le_of_neg hx).trans_eq (by simp [Function.comp_apply])
    have hP_bot : Tendsto (dawsonHAsympSum M) atBot (𝓝 0) := by
      rw [funext (dawsonHAsympSum_def M)]
      refine tendsto_finset_sum_zero _ _ fun n _ ↦ ?_
      refine squeeze_zero_norm' ?_
        ((tendsto_const_nhds (x := |dawsonHCoeff n|)).div_atTop
          ((tendsto_pow_atTop (n := 2 * n + 3) (by omega)).comp tendsto_neg_atBot_atTop))
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
      dsimp only [Function.comp_apply]
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_neg hx]
    simpa [R] using hH_bot.sub hP_bot
  refine Asymptotics.isBigO_iff.2 ⟨B / 2, ?_⟩
  filter_upwards [eventually_le_atBot (min x₀ (-1))] with x hx
  have hxx₀ : x ≤ x₀ := le_trans hx (min_le_left _ _)
  have hx1 : x ≤ -1 := le_trans hx (min_le_right _ _)
  have hx_neg : x < 0 := by linarith
  have hx' : 0 < -x := neg_pos.mpr hx_neg
  let E : ℝ → ℝ := fun u ↦ Real.exp (-u ^ 2) * R u
  let Dom : ℝ → ℝ := fun u ↦ (B / (-x) ^ (2 * M + 3)) * ((-u) * Real.exp (-u ^ 2))
  have hbound_pt : ∀ u ≤ x, ‖Real.exp (-u ^ 2) * G u‖ ≤ Dom u := by
    intro u hu
    have hu_neg : u < 0 := lt_of_le_of_lt hu hx_neg
    have hu' : 0 < -u := neg_pos.mpr hu_neg
    have hGu := hx₀ u (le_trans hu hxx₀)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hGu
    have hGu' : |G u| ≤ B / (-u) ^ (2 * M + 2) := by
      rw [mul_one_div] at hGu
      exact hGu.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    dsimp [Dom]
    have hpow_le : (-x) ^ (2 * M + 3) ≤ (-u) ^ (2 * M + 3) :=
      pow_le_pow_left₀ hx'.le (neg_le_neg hu) _
    calc
      Real.exp (-u ^ 2) * |G u|
        ≤ Real.exp (-u ^ 2) * (B / (-u) ^ (2 * M + 2)) := by gcongr
      _ = B * ((-u) * Real.exp (-u ^ 2)) / (-u) ^ (2 * M + 3) := by
          rw [pow_succ (-u) (2 * M + 2)]; field_simp [hu'.ne', hu_neg.ne]
      _ ≤ B * ((-u) * Real.exp (-u ^ 2)) / (-x) ^ (2 * M + 3) := by gcongr
      _ = (B / (-x) ^ (2 * M + 3)) * ((-u) * Real.exp (-u ^ 2)) := by ring
  have hint_Dom : IntegrableOn Dom (Set.Iic x) :=
    (integrableOn_neg_mul_exp_neg_sq_Iic x).const_mul (B / (-x) ^ (2 * M + 3))
  have hint_EG : IntegrableOn (fun u : ℝ ↦ Real.exp (-u ^ 2) * G u) (Set.Iic x) := by
    have hcont : ContinuousOn (fun u : ℝ ↦ Real.exp (-u ^ 2) * G u) (Set.Iic x) := by
      intro u hu
      refine (Continuous.continuousWithinAt (by fun_prop)).mul ?_
      dsimp [G]
      refine ((continuous_dawsonG.pow 2).continuousWithinAt.sub ?_).sub ?_
      · exact (continuousOn_finset_sum_real _ _ fun n _ ↦ ContinuousOn.div continuousOn_const
          (by fun_prop) fun s (hs : s ≤ x) ↦ pow_ne_zero _ (lt_of_le_of_lt hs hx_neg).ne) u hu
      · exact ContinuousOn.div continuousOn_const (by fun_prop)
          (fun s (hs : s ≤ x) ↦ pow_ne_zero _ (lt_of_le_of_lt hs hx_neg).ne) u hu
    refine hint_Dom.mono' (hcont.aestronglyMeasurable measurableSet_Iic) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu; exact hbound_pt u hu
  have hE_deriv :
      ∀ u ∈ Set.Iic x, HasDerivAt E (Real.exp (-u ^ 2) * G u) u := fun u (hu : u ≤ x) ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2)) (Real.exp (-u ^ 2) * (-2 * u)) u :=
      ((hasDerivAt_pow 2 u).neg.exp).congr_deriv (by simp)
    have hR_d : HasDerivAt R (2 * u * R u + G u) u :=
      ((hasDerivAt_dawsonH u).sub
        (hasDerivAt_dawsonHAsympSum M (lt_of_le_of_lt hu hx_neg).ne)).congr_deriv
          (by dsimp [R, G]; ring)
    exact (hexp.mul hR_d).congr_deriv (by dsimp [R]; ring)
  have hftc := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto' hE_deriv hint_EG
    (by simpa [E] using tendsto_exp_neg_sq_atBot.mul hR_bot)
  rw [sub_zero] at hftc
  have hEx : E x = ∫ u in Set.Iic x, Real.exp (-u ^ 2) * G u := hftc.symm
  have hE_le :
      |Real.exp (-x ^ 2) * R x| ≤ (B / (-x) ^ (2 * M + 3)) * (1 / 2 * Real.exp (-x ^ 2)) := by
    change ‖E x‖ ≤ _
    rw [hEx, ← integral_Iic_neg_mul_exp_neg_sq x, ← MeasureTheory.integral_const_mul]
    exact norm_integral_le_of_norm_le hint_Dom
      (ae_restrict_mem measurableSet_Iic |>.mono fun u hu ↦ hbound_pt u hu)
  rw [abs_mul, abs_of_pos (Real.exp_pos _)] at hE_le
  have hR_le : |R x| ≤ B / 2 * (1 / (-x) ^ (2 * M + 3)) :=
    le_of_mul_le_mul_left (hE_le.trans_eq (by ring)) (Real.exp_pos (-x ^ 2))
  change ‖R x‖ ≤ B / 2 * ‖(1 : ℝ) / (-x) ^ (2 * M + 3)‖
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (div_nonneg zero_le_one (pow_nonneg hx'.le _))]
  exact hR_le

private theorem dawsonHAsympSum_seven (x : ℝ) :
    dawsonHAsympSum 7 x =
      -1 / (8 * x ^ 3) + 5 / (16 * x ^ 5) - 1 / x ^ 7 + 65 / (16 * x ^ 9) -
        2589 / (128 * x ^ 11) + 30669 / (256 * x ^ 13) - 52779 / (64 * x ^ 15) := by
  simp only [dawsonHAsympSum_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, dawsonHCoeff_zero, dawsonHCoeff_one, dawsonHCoeff_two, dawsonHCoeff_three,
    dawsonHCoeff_four, dawsonHCoeff_five, dawsonHCoeff_six]
  ring

/-- Seven-term big-`O` asymptotic expansion of `dawsonH x` as `x → -∞`. -/
theorem isBigO_dawsonH_sub_seven_terms :
    (fun x : ℝ ↦
      dawsonH x -
        (-1 / (8 * x ^ 3) + 5 / (16 * x ^ 5) - 1 / x ^ 7 + 65 / (16 * x ^ 9) -
          2589 / (128 * x ^ 11) + 30669 / (256 * x ^ 13) - 52779 / (64 * x ^ 15))) =O[atBot]
      (fun x : ℝ ↦ (1 : ℝ) / (-x) ^ 17) := by
  simpa only [← dawsonHAsympSum_seven] using isBigO_dawsonH_sub_asymp 7

/-! ### 4. Asymptotic expansion of `dawsonIntH` as `x → -∞` -/

/-- The `M`-term asymptotic partial sum of `dawsonIntH x` as `x → -∞`. -/
@[expose] def dawsonIntHAsympSum (M : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range M, (-dawsonHCoeff n / (2 * (n : ℝ) + 2)) / x ^ (2 * n + 2)

/-- Defining formula for `dawsonIntHAsympSum`. -/
theorem dawsonIntHAsympSum_def (M : ℕ) (x : ℝ) :
    dawsonIntHAsympSum M x =
      ∑ n ∈ Finset.range M, (-dawsonHCoeff n / (2 * (n : ℝ) + 2)) / x ^ (2 * n + 2) := rfl

private theorem hasDerivAt_dawsonIntHAsympSum (M : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (dawsonIntHAsympSum M) (dawsonHAsympSum M x) x := by
  rw [funext (dawsonIntHAsympSum_def M), dawsonHAsympSum_def]
  refine HasDerivAt.fun_sum fun n _ ↦ ?_
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (2 * n + 2))
      (((2 * n + 2 : ℕ) : ℝ) * x ^ (2 * n + 1)) x := hasDerivAt_pow (2 * n + 2) x
  have hfeq : (fun t : ℝ ↦ (-dawsonHCoeff n / (2 * (n : ℝ) + 2)) / t ^ (2 * n + 2)) =
      fun t : ℝ ↦ (-dawsonHCoeff n / (2 * (n : ℝ) + 2)) * (t ^ (2 * n + 2))⁻¹ := by
    ext t; simp [div_eq_mul_inv]
  rw [hfeq]
  refine ((hpow.inv (pow_ne_zero _ hx)).const_mul _).congr_deriv ?_
  have hxp2 : x ^ (2 * n + 3) = x ^ (2 * n + 1) * x ^ 2 := by rw [← pow_add]
  have hden : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
  rw [pow_succ x (2 * n + 1), hxp2]; push_cast; field_simp [hx, hden]

/-- Arbitrary-order big-`O` asymptotic expansion of `dawsonIntH x` as `x → -∞`. -/
theorem isBigO_dawsonIntH_sub_asymp (M : ℕ) :
    (fun x : ℝ ↦ dawsonIntH x - dawsonIntHAsympSum M x) =O[atBot]
      (fun x : ℝ ↦ (1 : ℝ) / (-x) ^ (2 * M + 2)) := by
  let R : ℝ → ℝ := fun x ↦ dawsonIntH x - dawsonIntHAsympSum M x
  have hR_bot : Tendsto R atBot (𝓝 0) := by
    have hP_bot : Tendsto (dawsonIntHAsympSum M) atBot (𝓝 0) := by
      rw [funext (dawsonIntHAsympSum_def M)]
      refine tendsto_finset_sum_zero _ _ fun n _ ↦ ?_
      refine squeeze_zero_norm' ?_
        ((tendsto_const_nhds (x := |-dawsonHCoeff n / (2 * (n : ℝ) + 2)|)).div_atTop
          ((tendsto_pow_atTop (n := 2 * n + 2) (by omega)).comp tendsto_neg_atBot_atTop))
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
      dsimp only [Function.comp_apply]
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_neg hx]
    simpa [R] using tendsto_dawsonIntH_atBot.sub hP_bot
  obtain ⟨C, hC_ev⟩ := Asymptotics.isBigO_iff.mp (isBigO_dawsonH_sub_asymp M)
  obtain ⟨x₀, hx₀⟩ := eventually_atBot.mp hC_ev
  let B : ℝ := max C 0
  refine Asymptotics.isBigO_iff.2 ⟨B / (2 * (M : ℝ) + 2), ?_⟩
  filter_upwards [eventually_le_atBot (min x₀ (-1))] with x hx
  have hxx₀ : x ≤ x₀ := le_trans hx (min_le_left _ _)
  have hx1 : x ≤ -1 := le_trans hx (min_le_right _ _)
  have hx_neg : x < 0 := by linarith
  have hx' : 0 < -x := neg_pos.mpr hx_neg
  have hbound_pt : ∀ u ≤ x, ‖dawsonH u - dawsonHAsympSum M u‖ ≤ B * (1 / (-u) ^ (2 * M + 3)) := by
    intro u hu
    have hu' : 0 < -u := neg_pos.mpr (lt_of_le_of_lt hu hx_neg)
    have hHu := hx₀ u (le_trans hu hxx₀)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hHu
    exact hHu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hdom : IntegrableOn (fun u : ℝ ↦ B * (1 / (-u) ^ (2 * M + 3))) (Set.Iic x) :=
    (integrableOn_inv_neg_pow_Iic (by omega : 2 ≤ 2 * M + 3) hx_neg).const_mul B
  have hint_R' : IntegrableOn (fun u : ℝ ↦ dawsonH u - dawsonHAsympSum M u) (Set.Iic x) := by
    have hcont : ContinuousOn (fun u : ℝ ↦ dawsonH u - dawsonHAsympSum M u) (Set.Iic x) := by
      intro u hu
      refine continuous_dawsonH.continuousWithinAt.sub ?_
      rw [funext (dawsonHAsympSum_def M)]
      exact (continuousOn_finset_sum_real _ _ fun n _ ↦ ContinuousOn.div continuousOn_const
        (by fun_prop) fun s (hs : s ≤ x) ↦ pow_ne_zero _ (lt_of_le_of_lt hs hx_neg).ne) u hu
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Iic) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu; exact hbound_pt u hu
  have hftc := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto'
    (fun u (hu : u ≤ x) ↦
      (hasDerivAt_dawsonIntH u).sub (hasDerivAt_dawsonIntHAsympSum M (lt_of_le_of_lt hu hx_neg).ne))
    hint_R' hR_bot
  rw [sub_zero] at hftc
  have hRx : R x = ∫ u in Set.Iic x, (dawsonH u - dawsonHAsympSum M u) := hftc.symm
  have hR_le : ‖R x‖ ≤ (B / (2 * (M : ℝ) + 2)) * (1 / (-x) ^ (2 * M + 2)) := by
    rw [hRx]
    calc
      ‖∫ u in Set.Iic x, (dawsonH u - dawsonHAsympSum M u)‖
        ≤ ∫ u in Set.Iic x, B * (1 / (-u) ^ (2 * M + 3)) :=
          norm_integral_le_of_norm_le hdom
            (ae_restrict_mem measurableSet_Iic |>.mono fun u hu ↦ hbound_pt u hu)
      _ = B * ∫ u in Set.Iic x, 1 / (-u) ^ ((2 * M + 2) + 1) :=
          MeasureTheory.integral_const_mul B _
      _ = (B / (2 * (M : ℝ) + 2)) * (1 / (-x) ^ (2 * M + 2)) := by
          rw [integral_Iic_inv_neg_pow_succ (by omega : 1 ≤ 2 * M + 2) hx_neg]
          have hden : (2 * (M : ℝ) + 2) ≠ 0 := by positivity
          push_cast; field_simp [hx'.ne', hden]
  change ‖R x‖ ≤ B / (2 * (M : ℝ) + 2) * ‖(1 : ℝ) / (-x) ^ (2 * M + 2)‖
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (div_nonneg zero_le_one (pow_nonneg hx'.le _))]
  exact hR_le

/-! ### 5. Leading asymptotic behavior of `dawsonIntH` as `x → +∞` -/

private theorem erfi_ge_cube_div_three {x : ℝ} (hx : 0 ≤ x) :
    2 / (3 * Real.sqrt Real.pi) * x ^ 3 ≤ Real.erfi x := by
  have hint : x ^ 3 / 3 ≤ ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2) := by
    have h1 : ∫ t in (0 : ℝ)..x, t ^ 2 = x ^ 3 / 3 := by
      simp only [integral_pow, zero_pow (by norm_num : 2 + 1 ≠ 0), sub_zero]
      norm_num
    rw [← h1]
    exact intervalIntegral.integral_mono_on hx
      ((by fun_prop : Continuous fun t : ℝ ↦ t ^ 2).intervalIntegrable 0 x)
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (t ^ 2)).intervalIntegrable 0 x)
      fun t _ ↦ by linarith [Real.add_one_le_exp (t ^ 2)]
  rw [Real.erfi_def]
  calc
    2 / (3 * Real.sqrt Real.pi) * x ^ 3 = 2 / Real.sqrt Real.pi * (x ^ 3 / 3) := by ring
    _ ≤ 2 / Real.sqrt Real.pi * ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2) := by gcongr

/-- At `+∞`, the negative-argument primitive `dawsonIntG (-x)` is negligible compared
to `erfi x`. -/
theorem tendsto_dawsonIntG_neg_div_erfi_atTop :
    Tendsto (fun x : ℝ ↦ dawsonIntG (-x) / Real.erfi x) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_
    ((tendsto_const_nhds (x := (3 * Real.pi / 4 : ℝ))).div_atTop
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have herfi_pos : 0 < Real.erfi x := Real.erfi_pos hx
  have hG_bound : |dawsonIntG (-x)| ≤ Real.sqrt Real.pi / 2 * x := by
    rw [dawsonIntG_def, ← Real.norm_eq_abs, intervalIntegral.integral_of_ge (by linarith : -x ≤ 0),
      norm_neg]
    calc
      ‖∫ u in Set.Ioc (-x) 0, dawsonG u‖
        ≤ ∫ _ in Set.Ioc (-x) 0, Real.sqrt Real.pi / 2 :=
          norm_integral_le_of_norm_le (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
            rw [Real.norm_of_nonneg (dawsonG_pos u).le]; exact dawsonG_le_sqrt_pi_div_two hu.2)
      _ = Real.sqrt Real.pi / 2 * x := by
          simp [Real.volume_real_Ioc_of_le (by linarith : -x ≤ 0), mul_comm]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos herfi_pos]
  have hcube := erfi_ge_cube_div_three hx.le
  calc
    |dawsonIntG (-x)| / Real.erfi x
      ≤ (Real.sqrt Real.pi / 2 * x) / (2 / (3 * Real.sqrt Real.pi) * x ^ 3) := by gcongr
    _ = (3 * (Real.sqrt Real.pi * Real.sqrt Real.pi) / 4) / x ^ 2 := by
          field_simp [hx.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']; ring
    _ = (3 * Real.pi / 4) / x ^ 2 := by rw [Real.mul_self_sqrt Real.pi_pos.le]

/-- Leading asymptotic equivalence `H(x) / ((π^2 / 8) * (erfi x)^2) → 1` as `x → +∞`. -/
theorem tendsto_dawsonIntH_div_sq_erfi_atTop :
    Tendsto (fun x : ℝ ↦ dawsonIntH x / (Real.pi ^ 2 / 8 * (Real.erfi x) ^ 2)) atTop (𝓝 1) := by
  let N : ℝ → ℝ := dawsonIntH
  let D : ℝ → ℝ := fun x ↦ Real.pi ^ 2 / 8 * (Real.erfi x) ^ 2
  let D' : ℝ → ℝ := fun x ↦ Real.pi / 2 * Real.sqrt Real.pi * Real.exp (x ^ 2) * Real.erfi x
  have hD_deriv : ∀ x : ℝ, HasDerivAt D (D' x) x := fun x ↦ by
    refine (((Real.hasDerivAt_erfi x).pow 2).const_mul (Real.pi ^ 2 / 8)).congr_deriv ?_
    dsimp [D']
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hpi_sq : Real.pi ^ 2 / Real.sqrt Real.pi = Real.pi * Real.sqrt Real.pi := by
      rw [div_eq_iff hpi, mul_assoc, Real.mul_self_sqrt Real.pi_pos.le, sq]
    calc
      Real.pi ^ 2 / 8 * (2 * Real.erfi x ^ (2 - 1) * (2 / Real.sqrt Real.pi * Real.exp (x ^ 2)))
        = (Real.pi ^ 2 / Real.sqrt Real.pi) / 2 * Real.exp (x ^ 2) * Real.erfi x := by
            simp only [Nat.add_one_sub_one, pow_one]; ring
      _ = Real.pi / 2 * Real.sqrt Real.pi * Real.exp (x ^ 2) * Real.erfi x := by rw [hpi_sq]; ring
  have hderiv_ratio : Tendsto (fun x : ℝ ↦ dawsonH x / D' x) atTop (𝓝 1) := by
    have heq : ∀ᶠ x : ℝ in atTop,
        dawsonH x / D' x =
          1 + (1 / 2 * Real.log 2 + 2 * dawsonIntG (-x)) / (Real.pi / 2 * Real.erfi x) -
            dawsonH (-x) / D' x := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have herfi_ne : Real.erfi x ≠ 0 := (Real.erfi_pos hx).ne'
      have hD'_ne : D' x ≠ 0 := by dsimp [D']; positivity
      rw [dawsonH_pos_eq x, dawsonIntG_pos_eq x]; dsimp [D']; field_simp [herfi_ne, hD'_ne]; ring
    refine Tendsto.congr' (EventuallyEq.symm heq) ?_
    have hterm1 : Tendsto (fun x : ℝ ↦
        (1 / 2 * Real.log 2 + 2 * dawsonIntG (-x)) / (Real.pi / 2 * Real.erfi x)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ (1 / 2 * Real.log 2) / (Real.pi / 2 * Real.erfi x))
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Tendsto.const_mul_atTop (half_pos Real.pi_pos) Real.tendsto_erfi_atTop)
      have h2 : Tendsto (fun x : ℝ ↦ (2 / (Real.pi / 2)) * (dawsonIntG (-x) / Real.erfi x))
          atTop (𝓝 0) := by
        simpa using tendsto_dawsonIntG_neg_div_erfi_atTop.const_mul (2 / (Real.pi / 2))
      have heq' : (fun x : ℝ ↦
          (1 / 2 * Real.log 2 + 2 * dawsonIntG (-x)) / (Real.pi / 2 * Real.erfi x)) =
          fun x : ℝ ↦ (1 / 2 * Real.log 2) / (Real.pi / 2 * Real.erfi x) +
            (2 / (Real.pi / 2)) * (dawsonIntG (-x) / Real.erfi x) := by ext x; ring
      rw [heq']; simpa using h1.add h2
    have hterm2 : Tendsto (fun x : ℝ ↦ dawsonH (-x) / D' x) atTop (𝓝 0) := by
      have hdenom_pos : (0 : ℝ) < Real.pi / 2 * Real.sqrt Real.pi := by positivity
      refine squeeze_zero_norm' ?_
        (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 8)
            (tendsto_pow_atTop (by norm_num : 3 ≠ 0)))).div_atTop
          (Tendsto.const_mul_atTop hdenom_pos Real.tendsto_erfi_atTop))
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hD'_pos : 0 < D' x := by dsimp [D']; have := Real.erfi_pos hx; positivity
      rw [Real.norm_of_nonneg (div_nonneg (dawsonH_pos _).le hD'_pos.le)]
      have hH_le := dawsonH_le_of_neg (neg_lt_zero.mpr hx); rw [neg_neg] at hH_le
      have hD'_ge : Real.pi / 2 * Real.sqrt Real.pi * Real.erfi x ≤ D' x := by
        dsimp [D']
        have hexp1 : 1 ≤ Real.exp (x ^ 2) := Real.one_le_exp (sq_nonneg x)
        have hpos' : 0 ≤ Real.pi / 2 * Real.sqrt Real.pi * Real.erfi x := by
          have := Real.erfi_pos hx; positivity
        nlinarith
      exact div_le_div₀ (by positivity) hH_le (by
        have := Real.erfi_pos hx; positivity) hD'_ge
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hterm1).sub hterm2
  have hD_top : Tendsto D atTop atTop :=
    Tendsto.const_mul_atTop (by positivity)
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp Real.tendsto_erfi_atTop)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨X₀, hX₀⟩ := Metric.tendsto_atTop.mp hderiv_ratio (ε / 2) (half_pos hε)
  let X₁ : ℝ := max X₀ 1
  have hX₁_pos : 0 < X₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hDX₁_pos : 0 < D X₁ := by dsimp [D]; have := Real.erfi_pos hX₁_pos; positivity
  obtain ⟨X₂, hX₂⟩ := Metric.tendsto_atTop.mp
    (tendsto_const_nhds (x := N X₁ - D X₁) |>.div_atTop hD_top) (ε / 2) (half_pos hε)
  refine ⟨max (X₁ + 1) X₂, fun x hx ↦ ?_⟩
  have hx1 : X₁ < x := lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) hx)
  have hx2 : X₂ ≤ x := le_trans (le_max_right _ _) hx
  have herfi_x_pos : 0 < Real.erfi x := Real.erfi_pos (lt_trans hX₁_pos hx1)
  have hDx_pos : 0 < D x := by dsimp [D]; positivity
  have hD_lt : D X₁ < D x := by
    dsimp [D]
    have hsq : Real.erfi X₁ ^ 2 < Real.erfi x ^ 2 := by
      nlinarith [Real.strictMono_erfi hx1, Real.erfi_pos hX₁_pos, herfi_x_pos]
    nlinarith [sq_pos_of_pos Real.pi_pos, hsq]
  have hD_sub_pos : 0 < D x - D X₁ := sub_pos.mpr hD_lt
  obtain ⟨c, hc, hcmvt⟩ := exists_ratio_hasDerivAt_eq_ratio_slope N dawsonH hx1
    continuous_dawsonIntH.continuousOn (fun t _ ↦ hasDerivAt_dawsonIntH t)
    D D' (by fun_prop : Continuous D).continuousOn (fun t _ ↦ hD_deriv t)
  have hDc'_pos : 0 < D' c := by
    dsimp [D']; have := Real.erfi_pos (lt_trans hX₁_pos hc.1); positivity
  have hslope_eq : (N x - N X₁) / (D x - D X₁) = dawsonH c / D' c := by
    rw [div_eq_div_iff hD_sub_pos.ne' hDc'_pos.ne']; linarith
  have hslope_dist := hX₀ c (le_trans (le_max_left _ _) hc.1.le)
  rw [Real.dist_eq, ← hslope_eq] at hslope_dist
  have htail_dist := hX₂ x hx2; rw [Real.dist_eq, sub_zero] at htail_dist
  have hdecomp : N x / D x - 1 =
      (1 - D X₁ / D x) * ((N x - N X₁) / (D x - D X₁) - 1) + (N X₁ - D X₁) / D x := by
    field_simp [hDx_pos.ne', hD_sub_pos.ne']; ring
  have hfac_nonneg : 0 ≤ 1 - D X₁ / D x := by rw [sub_nonneg, div_le_one hDx_pos]; exact hD_lt.le
  have hfac_le_one : 1 - D X₁ / D x ≤ 1 := by linarith [div_nonneg hDX₁_pos.le hDx_pos.le]
  rw [Real.dist_eq, hdecomp]
  calc
    |(1 - D X₁ / D x) * ((N x - N X₁) / (D x - D X₁) - 1) + (N X₁ - D X₁) / D x|
      ≤ (1 - D X₁ / D x) * |(N x - N X₁) / (D x - D X₁) - 1| + |(N X₁ - D X₁) / D x| := by
          simpa [abs_mul, abs_of_nonneg hfac_nonneg] using abs_add_le
            ((1 - D X₁ / D x) * ((N x - N X₁) / (D x - D X₁) - 1)) ((N X₁ - D X₁) / D x)
    _ ≤ 1 * (ε / 2) + |(N X₁ - D X₁) / D x| := by gcongr
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

/-- Leading-order asymptotic equivalence for `dawsonIntH x` as `x → +∞`:
`H(x) / ((π^2 / 32) * (erfi x - 1) * (erfc (-x))^2 * erfi x) → 1`. -/
theorem tendsto_dawsonIntH_div_asymp_atTop :
    Tendsto
      (fun x : ℝ ↦
        dawsonIntH x /
          (Real.pi ^ 2 / 32 * (Real.erfi x - 1) * (TauCeti.Real.erfc (-x)) ^ 2 * Real.erfi x))
      atTop (𝓝 1) := by
  have hratio : Tendsto
      (fun x : ℝ ↦
        (Real.pi ^ 2 / 8 * (Real.erfi x) ^ 2) /
          (Real.pi ^ 2 / 32 * (Real.erfi x - 1) * (TauCeti.Real.erfc (-x)) ^ 2 * Real.erfi x))
      atTop (𝓝 1) := by
    have heq : ∀ᶠ x : ℝ in atTop,
        4 / ((1 - 1 / Real.erfi x) * (TauCeti.Real.erfc (-x)) ^ 2) =
          (Real.pi ^ 2 / 8 * (Real.erfi x) ^ 2) /
            (Real.pi ^ 2 / 32 * (Real.erfi x - 1) *
              (TauCeti.Real.erfc (-x)) ^ 2 * Real.erfi x) := by
      filter_upwards [Real.tendsto_erfi_atTop.eventually (eventually_gt_atTop (1 : ℝ))] with x hx
      have herfi_ne : Real.erfi x ≠ 0 := by linarith
      have herfi_sub_ne : Real.erfi x - 1 ≠ 0 := by linarith
      have herfc_ne : TauCeti.Real.erfc (-x) ≠ 0 := (TauCeti.Real.erfc_pos _).ne'
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [herfi_ne, herfi_sub_ne, herfc_ne, hpi_ne]; ring
    refine Tendsto.congr' heq ?_
    have hfac1 : Tendsto (fun x : ℝ ↦ 1 - 1 / Real.erfi x) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop Real.tendsto_erfi_atTop)
    have herfc_neg : Tendsto (fun x : ℝ ↦ TauCeti.Real.erfc (-x)) atTop (𝓝 2) := by
      have heq' : (fun x : ℝ ↦ TauCeti.Real.erfc (-x)) = fun x : ℝ ↦ 2 - TauCeti.Real.erfc x := by
        ext x; exact TauCeti.Real.erfc_neg x
      rw [heq']; simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub TauCeti.Real.tendsto_erfc_atTop
    have hden : Tendsto
        (fun x : ℝ ↦ (1 - 1 / Real.erfi x) * (TauCeti.Real.erfc (-x)) ^ 2) atTop (𝓝 4) := by
      simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using hfac1.mul (herfc_neg.pow 2)
    have hlim : Tendsto
        (fun x : ℝ ↦ (4 : ℝ) / ((1 - 1 / Real.erfi x) * (TauCeti.Real.erfc (-x)) ^ 2))
        atTop (𝓝 (4 / 4)) :=
      (tendsto_const_nhds (x := (4 : ℝ))).div hden (by norm_num)
    rwa [show (4 : ℝ) / 4 = 1 by norm_num] at hlim
  have hev_prod : ∀ᶠ x : ℝ in atTop,
      (dawsonIntH x / (Real.pi ^ 2 / 8 * (Real.erfi x) ^ 2)) *
        ((Real.pi ^ 2 / 8 * (Real.erfi x) ^ 2) /
          (Real.pi ^ 2 / 32 * (Real.erfi x - 1) * (TauCeti.Real.erfc (-x)) ^ 2 * Real.erfi x)) =
      dawsonIntH x /
        (Real.pi ^ 2 / 32 * (Real.erfi x - 1) * (TauCeti.Real.erfc (-x)) ^ 2 * Real.erfi x) := by
    filter_upwards [Real.tendsto_erfi_atTop.eventually (eventually_gt_atTop (1 : ℝ))] with x hx
    have hD_ne : Real.pi ^ 2 / 8 * (Real.erfi x) ^ 2 ≠ 0 := by
      have : 0 < Real.erfi x := by linarith
      positivity
    rw [div_mul_div_cancel₀ hD_ne]
  simpa using (tendsto_dawsonIntH_div_sq_erfi_atTop.mul hratio).congr' hev_prod

end Papers.arxiv_2212_01480
