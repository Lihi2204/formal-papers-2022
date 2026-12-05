module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aldo Gardini, Fedele Greco, Carlo
   Trivisano, "Design and Structure Dependent Priors for Scale Parameters in Latent Gaussian
   Models", arXiv:2212.09544 (v1), https://arxiv.org/abs/2212.09544, DOI:
   https://doi.org/10.1214/24-BA1454. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09544.HypergeometricAndDSDNorm

import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Integral Helpers for the DSD Prior Integral Equation

Formalizes real-integral and Lebesgue-integral kernel identities for Tricomi's `U` and Euler-Beta
kernels used in proving Theorem 3.1 of Gardini, Greco, and Trivisano
(`arXiv:2212.09544v1`) under standard Lean axioms.

## Main results

* `lintegral_rpow_neg_eq_laplace`, `lintegral_rpow_mul_exp_neg_div`,
  `lintegral_beta_one_add_mul`, `lintegral_kummerU_kernel`: `ENNReal`-valued kernel integrals.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_09544

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology

/-- Real part of `Complex.kummerU` for real parameters expressed as a real Laplace integral. -/
lemma kummerU_ofReal_re_eq {a b x : ℝ} :
    (Complex.kummerU (a : ℂ) (b : ℂ) (x : ℂ)).re =
      (Real.Gamma a)⁻¹ *
        ∫ t in Ioi (0 : ℝ), Real.exp (-x * t) * t ^ (a - 1) * (1 + t) ^ (b - a - 1) := by
  have hint :
      ∫ t in Ioi (0 : ℝ),
          Complex.exp (-(x : ℂ) * (t : ℂ)) * (t : ℂ) ^ ((a : ℂ) - 1) *
            (1 + (t : ℂ)) ^ ((b : ℂ) - (a : ℂ) - 1) =
        ((∫ t in Ioi (0 : ℝ),
          Real.exp (-x * t) * t ^ (a - 1) * (1 + t) ^ (b - a - 1) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := ht
    have h1 : Complex.exp (-(x : ℂ) * (t : ℂ)) = ((Real.exp (-x * t) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have h2 : (t : ℂ) ^ ((a : ℂ) - 1) = ((t ^ (a - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow ht0.le]; push_cast; rfl
    have h3 : (1 + (t : ℂ)) ^ ((b : ℂ) - (a : ℂ) - 1) =
        (((1 + t) ^ (b - a - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (by linarith : 0 ≤ 1 + t)]; push_cast; rfl
    rw [h1, h2, h3]; push_cast; rfl
  rw [Complex.kummerU_def, Complex.Gamma_ofReal, ← Complex.ofReal_inv, hint,
    Complex.re_ofReal_mul, Complex.ofReal_re]

private lemma integrableOn_tricomi_real {a c z : ℝ} (ha : 0 < a) (hz : 0 < z) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-z * y) * y ^ (a - 1) * (1 + y) ^ (c - a - 1))
      (Ioi 0) := by
  let N : ℕ := Nat.ceil (max (c - a - 1) 0)
  have hN : c - a - 1 ≤ (N : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  have hsum_int : IntegrableOn
      (fun y : ℝ ↦ ∑ k ∈ Finset.range (N + 1),
        (N.choose k : ℝ) * (y ^ ((a + k) - 1) * Real.exp (-(z * y)))) (Ioi 0) := by
    suffices ∀ M : ℕ, IntegrableOn
        (fun y : ℝ ↦ ∑ k ∈ Finset.range M,
          (N.choose k : ℝ) * (y ^ ((a + k) - 1) * Real.exp (-(z * y)))) (Ioi 0) from this (N + 1)
    intro M; induction M with
    | zero => simp
    | succ M ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add
          ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by positivity) hz).const_mul _)
  refine hsum_int.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy0 : 0 < y := hy
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1y : (1 + y) ^ (c - a - 1) ≤ (1 + y) ^ N := by
    rw [← Real.rpow_natCast (1 + y) N]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) hN
  have hpow : (1 + y) ^ N = ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * y ^ k := by
    rw [add_comm 1 y, add_pow y 1 N]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  calc Real.exp (-z * y) * y ^ (a - 1) * (1 + y) ^ (c - a - 1)
      ≤ Real.exp (-z * y) * y ^ (a - 1) * (1 + y) ^ N := by gcongr
    _ = ∑ k ∈ Finset.range (N + 1),
          (N.choose k : ℝ) * (y ^ ((a + k) - 1) * Real.exp (-(z * y))) := by
        rw [hpow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk : y ^ (a - 1) * y ^ k = y ^ ((a + k) - 1) := by
          rw [← Real.rpow_natCast y k, ← Real.rpow_add hy0]; congr 1; ring
        calc Real.exp (-z * y) * y ^ (a - 1) * (↑(N.choose k) * y ^ k)
            = ↑(N.choose k) * ((y ^ (a - 1) * y ^ k) * Real.exp (-(z * y))) := by
              rw [neg_mul]; ring
          _ = _ := by rw [hk]

/-- `ENNReal` Laplace-integral representation of `r ^ (-a)`. -/
lemma lintegral_rpow_neg_eq_laplace {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ENNReal.ofReal (r ^ (-a)) =
      ENNReal.ofReal (Real.Gamma a)⁻¹ *
        ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (w ^ (a - 1) * Real.exp (-(r * w))) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr
  rw [one_div, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le] at h
  have hof := ofReal_integral_eq_lintegral_ofReal
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha hr)
    ((ae_restrict_mem measurableSet_Ioi).mono fun w hw ↦ by have : 0 < w := hw; positivity)
  have hΓ : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  rw [h, ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)] at hof
  rw [← hof, mul_left_comm, ← ENNReal.ofReal_mul (inv_nonneg.mpr hΓ.le),
    inv_mul_cancel₀ hΓ.ne', ENNReal.ofReal_one, mul_one]

/-- `ENNReal` inverse-gamma integral `∫⁻ s > 0, s ^ (-(a + 1)) * exp (-r / s)`. -/
lemma lintegral_rpow_mul_exp_neg_div {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (-(a + 1)) * Real.exp (-(r / s)))) =
      ENNReal.ofReal (r ^ (-a) * Real.Gamma a) := by
  have h := TauCeti.integral_rpow_mul_exp_neg_div_Ioi ha hr
  rw [one_div, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le] at h
  have hof := ofReal_integral_eq_lintegral_ofReal
    (TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi ha hr)
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ by have : 0 < s := hs; positivity)
  rw [h] at hof; exact hof.symm

private lemma integral_beta_one_add_mul {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) :
    ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) * (1 + u * t) ^ (-(a + b)) =
      ProbabilityTheory.beta a b * (1 + u) ^ (-a) := by
  let ψ : ℝ → ℝ := fun r ↦ r / (1 + u * (1 - r))
  have himg : ψ '' Ioo 0 1 = Ioo 0 1 := by
    ext t; constructor
    · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩
      have hD : 0 < 1 + u * (1 - r) := by nlinarith
      exact ⟨div_pos hr0 hD, (div_lt_one hD).mpr (by nlinarith)⟩
    · intro ⟨ht0, ht1⟩
      have hdenom : 1 + u * t > 0 := by positivity
      have hnum_lt : t * (1 + u) < 1 + u * t := by linarith
      refine ⟨t * (1 + u) / (1 + u * t),
        ⟨div_pos (mul_pos ht0 (by linarith)) hdenom, (div_lt_one hdenom).mpr hnum_lt⟩, ?_⟩
      have hdenom2 : 1 + u * (1 - t * (1 + u) / (1 + u * t)) =
          (1 + u) / (1 + u * t) := by
        field_simp [hdenom.ne']; ring
      dsimp only [ψ]
      rw [hdenom2, div_div_div_cancel_right₀ hdenom.ne', mul_div_cancel_right₀ _ (by linarith)]
  have hanti : StrictMonoOn ψ (Ioo 0 1) := by
    intro r₁ hr₁ r₂ hr₂ hlt; dsimp only [ψ]
    rw [div_lt_div_iff₀ (by nlinarith [hr₁.1, hr₁.2]) (by nlinarith [hr₂.1, hr₂.2])]
    nlinarith [hu, hr₁.1, hr₁.2, hr₂.1, hr₂.2]
  have hderiv : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt ψ ((1 + u) / (1 + u * (1 - r)) ^ 2) (Ioo 0 1) r := by
    intro r hr
    have hD : 1 + u * (1 - r) ≠ 0 := by nlinarith [hr.1, hr.2]
    have hd1 : HasDerivAt (fun x : ℝ ↦ 1 + u * (1 - x)) (-u) r := by
      simpa using (((hasDerivAt_id r).const_sub (1 : ℝ)).const_mul u).const_add (1 : ℝ)
    refine HasDerivAt.hasDerivWithinAt (((hasDerivAt_id r).fun_div hd1 hD).congr_deriv ?_)
    simp only [id_eq]
    rw [div_eq_div_iff (sq_pos_of_pos (by nlinarith [hr.1, hr.2])).ne'
      (sq_pos_of_pos (by nlinarith [hr.1, hr.2])).ne']; ring
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hanti.injOn,
    ← TauCeti.integral_rpow_mul_one_sub_rpow ha hb,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    mul_comm, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hr0 : 0 < r := hr.1
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have h1u : 0 < 1 + u := by linarith
  have hD : 0 < 1 + u * (1 - r) := by positivity
  have h1t : 1 - ψ r = (1 + u) * (1 - r) / (1 + u * (1 - r)) := by
    dsimp only [ψ]; field_simp [hD.ne']; ring
  have h1ut : 1 + u * ψ r = (1 + u) / (1 + u * (1 - r)) := by
    dsimp only [ψ]; field_simp [hD.ne']; ring
  rw [smul_eq_mul, abs_of_pos (div_pos h1u (sq_pos_of_pos hD)), h1t, h1ut]
  dsimp only [ψ]
  rw [Real.div_rpow hr0.le hD.le, Real.div_rpow (mul_pos h1u h1r).le hD.le,
    Real.mul_rpow h1u.le h1r.le, Real.div_rpow h1u.le hD.le]
  have hD_sq : (1 + u * (1 - r)) ^ (2 : ℕ) = (1 + u * (1 - r)) ^ (2 : ℝ) := by norm_cast
  rw [hD_sq]
  have hD_pow : (1 + u * (1 - r)) ^ (a - 1) * (1 + u * (1 - r)) ^ (b - 1) *
      (1 + u * (1 - r)) ^ (2 : ℝ) = (1 + u * (1 - r)) ^ (a + b) := by
    rw [← Real.rpow_add hD, ← Real.rpow_add hD]; congr 1; ring
  have h1u_pow : (1 + u) ^ (b - 1) * (1 + u) ^ (-(a + b)) * (1 + u) = (1 + u) ^ (-a) := by
    nth_rw 3 [← Real.rpow_one (1 + u)]
    rw [← Real.rpow_add h1u, ← Real.rpow_add h1u]; congr 1; ring
  have hD_neg : ((1 + u * (1 - r)) ^ (-(a + b)))⁻¹ = (1 + u * (1 - r)) ^ (a + b) := by
    rw [← Real.rpow_neg hD.le, neg_neg]
  calc (1 + u) / (1 + u * (1 - r)) ^ (2 : ℝ) *
        (r ^ (a - 1) / (1 + u * (1 - r)) ^ (a - 1) *
          ((1 + u) ^ (b - 1) * (1 - r) ^ (b - 1) / (1 + u * (1 - r)) ^ (b - 1)) *
          ((1 + u) ^ (-(a + b)) / (1 + u * (1 - r)) ^ (-(a + b))))
      = r ^ (a - 1) * (1 - r) ^ (b - 1) *
          ((1 + u) ^ (b - 1) * (1 + u) ^ (-(a + b)) * (1 + u)) *
          ((1 + u * (1 - r)) ^ (-(a + b)))⁻¹ /
          ((1 + u * (1 - r)) ^ (a - 1) * (1 + u * (1 - r)) ^ (b - 1) *
            (1 + u * (1 - r)) ^ (2 : ℝ)) := by ring
    _ = _ := by
        rw [h1u_pow, hD_pow, hD_neg]; field_simp [(Real.rpow_pos_of_pos hD (a + b)).ne']

/-- `ENNReal` weighted Euler-Beta integral
`∫⁻ t ∈ (0, 1), t^(a-1) (1-t)^(b-1) (1 + u t)^(-(a+b))`. -/
lemma lintegral_beta_one_add_mul {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) :
    (∫⁻ t in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (t ^ (a - 1) * (1 - t) ^ (b - 1) * (1 + u * t) ^ (-(a + b)))) =
      ENNReal.ofReal (ProbabilityTheory.beta a b * (1 + u) ^ (-a)) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 + u * t) ^ (-(a + b))) (uIcc 0 1) := by
    intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht
    have hpos : 0 < 1 + u * t := by nlinarith [ht.1]
    exact ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).rpow_const
      (Or.inl hpos.ne')).continuousWithinAt
  have hint := (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hb ⟨le_rfl, zero_le_one⟩
    ⟨zero_le_one, le_rfl⟩).mul_continuousOn hcont
  have hof := ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint)
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
      have : 0 ≤ 1 + u * t := by nlinarith [ht.1]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _)
        (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)) (Real.rpow_nonneg this _))
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_beta_one_add_mul ha hb hu] at hof
  exact hof.symm

/-- `ENNReal` Kummer-`U` kernel integral `∫⁻ w > 0, w^(a-1) exp(-w) (1 + w / z)^(c - a - 1)`. -/
lemma lintegral_kummerU_kernel {a c z : ℝ} (ha : 0 < a) (hz : 0 < z) :
    (∫⁻ w in Ioi (0 : ℝ),
        ENNReal.ofReal (w ^ (a - 1) * Real.exp (-w) * (1 + w / z) ^ (c - a - 1))) =
      ENNReal.ofReal (z ^ a * Real.Gamma a *
        (Complex.kummerU (a : ℂ) (c : ℂ) (z : ℂ)).re) := by
  have himg : (fun y : ℝ ↦ z * y) '' Ioi 0 = Ioi 0 := by
    ext w; constructor
    · rintro ⟨y, hy, rfl⟩; exact mul_pos hz hy
    · intro hw; exact ⟨w / z, div_pos hw hz, mul_div_cancel₀ w hz.ne'⟩
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul (f := fun y : ℝ ↦ z * y)
    measurableSet_Ioi
    (fun y _ ↦ (((hasDerivAt_id y).const_mul z).congr_deriv (mul_one z)).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ hz.ne' h)]
  have hcongr :
      (∫⁻ y in Ioi (0 : ℝ),
          ENNReal.ofReal |z| * ENNReal.ofReal ((z * y) ^ (a - 1) *
            Real.exp (-(z * y)) * (1 + z * y / z) ^ (c - a - 1))) =
        ENNReal.ofReal (z ^ a) *
          ∫⁻ y in Ioi (0 : ℝ),
            ENNReal.ofReal (Real.exp (-z * y) * y ^ (a - 1) * (1 + y) ^ (c - a - 1)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hy0 : 0 < y := hy
    rw [abs_of_pos hz, ← ENNReal.ofReal_mul hz.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [Real.mul_rpow hz.le hy0.le, mul_div_cancel_left₀ y hz.ne']
    have hza : z * z ^ (a - 1) = z ^ a := by
      nth_rw 1 [← Real.rpow_one z]; rw [← Real.rpow_add hz]; congr 1; ring
    calc z * (z ^ (a - 1) * y ^ (a - 1) * Real.exp (-(z * y)) * (1 + y) ^ (c - a - 1))
        = (z * z ^ (a - 1)) * (Real.exp (-z * y) * y ^ (a - 1) * (1 + y) ^ (c - a - 1)) := by
          ring_nf
      _ = _ := by rw [hza]
  have hof := ofReal_integral_eq_lintegral_ofReal (integrableOn_tricomi_real ha hz (c := c))
    ((ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ by have : 0 < y := hy; positivity)
  have hkU' : (∫ y in Ioi (0 : ℝ), Real.exp (-z * y) * y ^ (a - 1) * (1 + y) ^ (c - a - 1)) =
      Real.Gamma a * (Complex.kummerU (a : ℂ) (c : ℂ) (z : ℂ)).re := by
    rw [kummerU_ofReal_re_eq (b := c), mul_inv_cancel_left₀ (Real.Gamma_pos_of_pos ha).ne']
  rw [hkU'] at hof
  rw [hcongr, ← hof, ← ENNReal.ofReal_mul (Real.rpow_nonneg hz.le _), mul_assoc]

end Papers.arxiv_2212_09544
