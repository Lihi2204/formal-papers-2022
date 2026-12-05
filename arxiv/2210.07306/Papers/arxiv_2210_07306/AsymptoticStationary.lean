module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Kuyanov and Alexey Slizkov,
   "Feynman checkers: number-theoretic properties", arXiv:2210.07306 (main.tex),
   https://arxiv.org/abs/2210.07306v1 (Reviews in Mathematical Physics, 2023,
   DOI: https://doi.org/10.1142/S0129055X23500228). Original paper copyright (c) 2022-2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied. See
   README.md. -/

public import PaperLib.Analysis.Asymptotics.MorseStationaryPhase
public import PaperLib.Analysis.Fourier.DiracWalkFourier
public import Papers.arxiv_2210_07306.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Stationary-Phase Window Bound for the Dirac Walk Fourier Integral

Uniform stationary-phase oscillatory integral estimate on `[p_m, p_p] ⊂ (-π / 2, π / 2)` for
the Feynman checkers Fourier kernel (§2, Proposition 4,
`arXiv:2210.07306v1`, citing `[Theorem 2]{SU-22}`).

Main declarations: `asymptoticPhase`, `asymptoticPhaseDeriv1`, `asymptoticAmp`,
`asymptoticBoundaryTerm` (with `_def` lemmas), and `stationary_window_oscillatory_bound`.
Source discrepancies: none in this module.
-/

public section

namespace Papers.arxiv_2210_07306

open Filter MeasureTheory Set

/-! ### Public phase, amplitude, and boundary-term definitions -/

/-- Stationary-phase exponent `ω(μ, p) - v p` associated with velocity `v` and mass `μ`. -/
noncomputable def asymptoticPhase (μ v p : ℝ) : ℝ := Fourier.diracWalkDispersion μ p - v * p

theorem asymptoticPhase_def (μ v p : ℝ) :
    asymptoticPhase μ v p = Fourier.diracWalkDispersion μ p - v * p := by rfl

/-- Momentum derivative `sin p / √(μ² + sin² p) - v` of `asymptoticPhase μ v p`. -/
noncomputable def asymptoticPhaseDeriv1 (μ v p : ℝ) : ℝ :=
  Real.sin p / Real.sqrt (μ ^ 2 + Real.sin p ^ 2) - v

theorem asymptoticPhaseDeriv1_def (μ v p : ℝ) :
    asymptoticPhaseDeriv1 μ v p = Real.sin p / Real.sqrt (μ ^ 2 + Real.sin p ^ 2) - v := by rfl

/-- Fourier amplitude `μ / (π √(μ² + sin² p))` appearing in the stationary-phase integral. -/
noncomputable def asymptoticAmp (μ p : ℝ) : ℂ :=
  ((μ / (Real.pi * Real.sqrt (μ ^ 2 + Real.sin p ^ 2)) : ℝ) : ℂ)

theorem asymptoticAmp_def (μ p : ℝ) :
    asymptoticAmp μ p = ((μ / (Real.pi * Real.sqrt (μ ^ 2 + Real.sin p ^ 2)) : ℝ) : ℂ) := by rfl

/-- Exact `O(T⁻¹)` boundary integration-by-parts term at momentum `p`. -/
noncomputable def asymptoticBoundaryTerm (μ v T p : ℝ) : ℂ :=
  asymptoticAmp μ p * Complex.exp (Complex.I * ((T * asymptoticPhase μ v p : ℝ) : ℂ)) /
    (Complex.I * (T : ℂ) * (asymptoticPhaseDeriv1 μ v p : ℂ))

theorem asymptoticBoundaryTerm_def (μ v T p : ℝ) :
    asymptoticBoundaryTerm μ v T p =
      asymptoticAmp μ p * Complex.exp (Complex.I * ((T * asymptoticPhase μ v p : ℝ) : ℂ)) /
        (Complex.I * (T : ℂ) * (asymptoticPhaseDeriv1 μ v p : ℂ)) := by rfl

/-! ### Elementary hyperbolic and velocity-domain bounds -/

private lemma abs_sum_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a + b| ≤ A + B :=
  (abs_add_le a b).trans (add_le_add ha hb)
private lemma abs_mul_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg a).trans ha)
private lemma abs_smul_le {c x B : ℝ} (hc : 0 ≤ c) (hx : |x| ≤ B) : |c * x| ≤ c * B := by
  rw [abs_mul, abs_of_nonneg hc]; exact mul_le_mul_of_nonneg_left hx hc

private lemma cosh_le_two {u : ℝ} (hu : |u| ≤ 1) : Real.cosh u ≤ 2 := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have h1 : Real.exp |u| < 3 :=
    (Real.exp_le_exp.mpr hu).trans_lt (Real.exp_one_lt_d9.trans (by norm_num))
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg u))]

private lemma abs_sinh_le_two_mul {u : ℝ} (hu : |u| ≤ 1) : |Real.sinh u| ≤ 2 * |u| := by
  simpa [Real.norm_eq_abs] using (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 2) (fun x _ ↦ (Real.hasDerivAt_sinh x).hasDerivWithinAt) (fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos x)]; exact cosh_le_two (abs_le.mpr hx))
    (by norm_num : (0 : ℝ) ∈ Icc (-1) 1) (abs_le.mp hu)

private lemma abs_cosh_sub_one_le {u : ℝ} (hu : |u| ≤ 1) : |Real.cosh u - 1| ≤ 2 * u ^ 2 := by
  have hsh := pow_le_pow_left₀ (abs_nonneg _) (abs_sinh_le_two_mul hu) 2
  rw [sq_abs, mul_pow, sq_abs] at hsh; rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_cosh u))]
  nlinarith [Real.one_le_cosh u, Real.cosh_sq' u]

private lemma rapidity_domain_setup {δ μ v : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hμ0 : 0 < μ)
    (hv : |v| < 1 / Real.sqrt (1 + μ ^ 2) - δ) :
    let ξ₀ := Real.log ((1 + v) / Real.sqrt (1 - v ^ 2))
    δ < 1 - (1 + μ ^ 2) * v ^ 2 ∧ δ < 1 - v ^ 2 ∧ |v| < 1 ∧
      Real.cosh ξ₀ = 1 / Real.sqrt (1 - v ^ 2) ∧ Real.sinh ξ₀ = v / Real.sqrt (1 - v ^ 2) := by
  set s := Real.sqrt (1 + μ ^ 2)
  have hs1 : 1 < s := Real.sqrt_one.symm.trans_lt
    (Real.sqrt_lt_sqrt zero_le_one (by nlinarith [sq_pos_of_ne_zero hμ0.ne']))
  have hs0 := zero_lt_one.trans hs1; have h1s := (div_lt_one hs0).mpr hs1
  have hmul : |v| * s < 1 - δ := by
    have h1 := mul_lt_mul_of_pos_right hv hs0; rw [sub_mul, one_div_mul_cancel hs0.ne'] at h1
    nlinarith [le_mul_of_one_le_right hδ0.le hs1.le]
  have hsq : v ^ 2 * (1 + μ ^ 2) < (1 - δ) ^ 2 := by
    have : v ^ 2 * (1 + μ ^ 2) = (|v| * s) ^ 2 := by
      rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
    nlinarith [mul_nonneg (abs_nonneg v) hs0.le, show 0 ≤ 1 - δ by linarith]
  have hv1 : |v| < 1 := (by linarith); have h1v : 0 < 1 - v ^ 2 := by nlinarith [abs_lt.mp hv1]
  have hs' := Real.sqrt_pos.mpr h1v; set ξ₀ := Real.log ((1 + v) / Real.sqrt (1 - v ^ 2))
  have hexp : Real.exp ξ₀ = (1 + v) / Real.sqrt (1 - v ^ 2) :=
    Real.exp_log (div_pos (by linarith [abs_lt.mp hv1]) hs')
  have hneg : Real.exp (-ξ₀) = (1 - v) / Real.sqrt (1 - v ^ 2) := by
    rw [Real.exp_neg, hexp, inv_div]; have := Real.sq_sqrt h1v.le
    field_simp [hs'.ne', show 1 + v ≠ 0 by linarith [abs_lt.mp hv1]]; nlinarith
  exact ⟨by nlinarith, by nlinarith [sq_nonneg μ, sq_nonneg v], hv1,
    by rw [Real.cosh_eq, hexp, hneg]; field_simp [hs'.ne']; ring,
    by rw [Real.sinh_eq, hexp, hneg]; field_simp [hs'.ne']; ring⟩

/-! ### Rapidity coordinate, derivatives, and uniform bounds -/

private noncomputable def rapS (μ ξ₀ u : ℝ) : ℝ := μ * Real.sinh (ξ₀ + u)
private noncomputable def rapC (μ ξ₀ u : ℝ) : ℝ := μ * Real.cosh (ξ₀ + u)
private noncomputable def rapH (μ ξ₀ u : ℝ) : ℝ := (1 - rapS μ ξ₀ u ^ 2) ^ (-(1 / 2 : ℝ))
private noncomputable def rapH1 (μ ξ₀ u : ℝ) : ℝ := rapS μ ξ₀ u * rapC μ ξ₀ u * rapH μ ξ₀ u ^ 3
private noncomputable def rapH2 (μ ξ₀ u : ℝ) : ℝ := (rapC μ ξ₀ u ^ 2 + rapS μ ξ₀ u ^ 2) *
  rapH μ ξ₀ u ^ 3 + 3 * rapS μ ξ₀ u ^ 2 * rapC μ ξ₀ u ^ 2 * rapH μ ξ₀ u ^ 5
private noncomputable def rapH3 (μ ξ₀ u : ℝ) : ℝ := 4 * rapS μ ξ₀ u * rapC μ ξ₀ u *
  rapH μ ξ₀ u ^ 3 + 9 * rapS μ ξ₀ u * rapC μ ξ₀ u * (rapC μ ξ₀ u ^ 2 + rapS μ ξ₀ u ^ 2) *
  rapH μ ξ₀ u ^ 5 + 15 * rapS μ ξ₀ u ^ 3 * rapC μ ξ₀ u ^ 3 * rapH μ ξ₀ u ^ 7
private noncomputable def rapH4 (μ ξ₀ u : ℝ) : ℝ :=
  4 * (rapC μ ξ₀ u ^ 2 + rapS μ ξ₀ u ^ 2) * rapH μ ξ₀ u ^ 3 + (9 * (rapC μ ξ₀ u ^ 2 +
    rapS μ ξ₀ u ^ 2) ^ 2 + 48 * rapS μ ξ₀ u ^ 2 * rapC μ ξ₀ u ^ 2) * rapH μ ξ₀ u ^ 5 +
    90 * rapS μ ξ₀ u ^ 2 * rapC μ ξ₀ u ^ 2 * (rapC μ ξ₀ u ^ 2 + rapS μ ξ₀ u ^ 2) *
    rapH μ ξ₀ u ^ 7 + 105 * rapS μ ξ₀ u ^ 4 * rapC μ ξ₀ u ^ 4 * rapH μ ξ₀ u ^ 9
private noncomputable def rapPsi (μ v ξ₀ u : ℝ) : ℝ :=
  asymptoticPhase μ v (Real.arcsin (rapS μ ξ₀ u)) / μ
private noncomputable def rapPsi1 (μ v ξ₀ u : ℝ) : ℝ :=
  Real.sqrt (1 - v ^ 2) * (Real.sinh u * rapH μ ξ₀ u)
private noncomputable def rapPsi2 (μ v ξ₀ u : ℝ) : ℝ :=
  Real.sqrt (1 - v ^ 2) * (Real.cosh u * rapH μ ξ₀ u + Real.sinh u * rapH1 μ ξ₀ u)
private noncomputable def rapPsi3 (μ v ξ₀ u : ℝ) : ℝ := Real.sqrt (1 - v ^ 2) *
  (Real.sinh u * rapH μ ξ₀ u + (2 * (Real.cosh u * rapH1 μ ξ₀ u) + Real.sinh u * rapH2 μ ξ₀ u))
private noncomputable def rapPsi4 (μ v ξ₀ u : ℝ) : ℝ := Real.sqrt (1 - v ^ 2) *
  (Real.cosh u * rapH μ ξ₀ u + (3 * (Real.sinh u * rapH1 μ ξ₀ u) +
    (3 * (Real.cosh u * rapH2 μ ξ₀ u) + Real.sinh u * rapH3 μ ξ₀ u)))
private noncomputable def rapPsi5 (μ v ξ₀ u : ℝ) : ℝ := Real.sqrt (1 - v ^ 2) *
  (Real.sinh u * rapH μ ξ₀ u + 4 * Real.cosh u * rapH1 μ ξ₀ u +
    6 * Real.sinh u * rapH2 μ ξ₀ u + 4 * Real.cosh u * rapH3 μ ξ₀ u + Real.sinh u * rapH4 μ ξ₀ u)
private noncomputable def rapDivPi (f : ℝ → ℝ) (u : ℝ) : ℂ := ((f u / Real.pi : ℝ) : ℂ)

private lemma rapC_sq_eq (μ ξ₀ u : ℝ) : rapC μ ξ₀ u ^ 2 = μ ^ 2 + rapS μ ξ₀ u ^ 2 := by
  dsimp [rapC, rapS]; rw [mul_pow, mul_pow, Real.cosh_sq']; ring

private lemma rapS_zero_sq {μ v ξ₀ : ℝ} (h1v0 : 0 < 1 - v ^ 2)
    (hsinh : Real.sinh ξ₀ = v / Real.sqrt (1 - v ^ 2)) :
    1 - rapS μ ξ₀ 0 ^ 2 = (1 - (1 + μ ^ 2) * v ^ 2) / (1 - v ^ 2) := by
  dsimp [rapS]; rw [add_zero, hsinh, mul_div_assoc', div_pow, Real.sq_sqrt h1v0.le]
  field_simp [h1v0.ne']; ring

private lemma rapPsi2_zero_eq {μ v ξ₀ : ℝ} (h1m0 : 0 < 1 - (1 + μ ^ 2) * v ^ 2)
    (h1v0 : 0 < 1 - v ^ 2) (hsinh : Real.sinh ξ₀ = v / Real.sqrt (1 - v ^ 2)) :
    rapH μ ξ₀ 0 = Real.sqrt (1 - v ^ 2) / Real.sqrt (1 - (1 + μ ^ 2) * v ^ 2) ∧
      rapPsi2 μ v ξ₀ 0 = (1 - v ^ 2) / Real.sqrt (1 - (1 + μ ^ 2) * v ^ 2) := by
  have hH0 : rapH μ ξ₀ 0 = Real.sqrt (1 - v ^ 2) / Real.sqrt (1 - (1 + μ ^ 2) * v ^ 2) := by
    dsimp [rapH]; rw [rapS_zero_sq h1v0 hsinh, Real.rpow_neg (div_pos h1m0 h1v0).le,
      ← Real.sqrt_eq_rpow, Real.sqrt_div h1m0.le, inv_div]
  refine ⟨hH0, by dsimp [rapPsi2]; rw [Real.cosh_zero, Real.sinh_zero, one_mul, zero_mul,
    add_zero, hH0, ← mul_div_assoc, Real.mul_self_sqrt h1v0.le]⟩

private lemma rap_window_bounds {δ μ v ξ₀ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (h1m : δ < 1 - (1 + μ ^ 2) * v ^ 2) (h1v : δ < 1 - v ^ 2)
    (hsinh : Real.sinh ξ₀ = v / Real.sqrt (1 - v ^ 2)) :
    ∀ u ∈ Icc (-(δ / 20)) (δ / 20), δ / 2 < 1 - rapS μ ξ₀ u ^ 2 ∧ |rapS μ ξ₀ u| < 1 ∧
      0 < rapC μ ξ₀ u ∧ rapC μ ξ₀ u ≤ Real.sqrt 2 ∧ 1 ≤ rapH μ ξ₀ u ∧
      rapH μ ξ₀ u ≤ (δ / 2) ^ (-(1 / 2 : ℝ)) := by
  intro u hu; have hu_abs := abs_le.mpr hu; have hu1 : |u| ≤ 1 := hu_abs.trans (by linarith)
  have h1S0 : δ < 1 - rapS μ ξ₀ 0 ^ 2 := by
    rw [rapS_zero_sq (hδ0.trans h1v) hsinh, lt_div_iff₀ (hδ0.trans h1v)]; nlinarith [sq_nonneg v]
  have hS0 : |rapS μ ξ₀ 0| < 1 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have hC0_abs : |rapC μ ξ₀ 0| ≤ 3 / 2 := by
    rw [abs_of_pos (show 0 < rapC μ ξ₀ 0 from mul_pos hμ0 (Real.cosh_pos _))]
    nlinarith [show rapC μ ξ₀ 0 ^ 2 < 2 by rw [rapC_sq_eq]; nlinarith [sq_abs (rapS μ ξ₀ 0)]]
  have hdiff : |rapS μ ξ₀ u - rapS μ ξ₀ 0| ≤ δ / 5 := by
    rw [show rapS μ ξ₀ u - rapS μ ξ₀ 0 = rapS μ ξ₀ 0 * (Real.cosh u - 1) +
      rapC μ ξ₀ 0 * Real.sinh u by dsimp [rapS, rapC]; rw [add_zero, Real.sinh_add]; ring]
    nlinarith [abs_sum_le (abs_mul_le hS0.le (abs_cosh_sub_one_le hu1))
      (abs_mul_le hC0_abs (abs_sinh_le_two_mul hu1)), abs_nonneg u,
      show u ^ 2 ≤ (δ / 20) ^ 2 by nlinarith [abs_le.mp hu_abs]]
  have h1Su : δ / 2 < 1 - rapS μ ξ₀ u ^ 2 := by
    nlinarith [abs_le.mp hdiff, abs_le.mp hS0.le, sq_nonneg (rapS μ ξ₀ u - rapS μ ξ₀ 0)]
  have hCu : 0 < rapC μ ξ₀ u := mul_pos hμ0 (Real.cosh_pos _)
  exact ⟨h1Su, abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, hCu, (Real.sqrt_sq hCu.le).symm.trans_le
      (Real.sqrt_le_sqrt (by rw [rapC_sq_eq]; nlinarith [sq_abs (rapS μ ξ₀ u)])),
    (Real.one_rpow (-(1 / 2 : ℝ))).symm.trans_le (Real.rpow_le_rpow_of_nonpos (by linarith)
      (by linarith [sq_nonneg (rapS μ ξ₀ u)]) (by norm_num)),
    Real.rpow_le_rpow_of_nonpos (by positivity) h1Su.le (by norm_num)⟩

private lemma hasDerivAt_rapS (μ ξ₀ u : ℝ) : HasDerivAt (rapS μ ξ₀) (rapC μ ξ₀ u) u :=
  (((Real.hasDerivAt_sinh (ξ₀ + u)).comp u ((hasDerivAt_id u).const_add ξ₀)).const_mul
    μ).congr_deriv (by dsimp [rapC]; ring)
private lemma hasDerivAt_rapC (μ ξ₀ u : ℝ) : HasDerivAt (rapC μ ξ₀) (rapS μ ξ₀ u) u :=
  (((Real.hasDerivAt_cosh (ξ₀ + u)).comp u ((hasDerivAt_id u).const_add ξ₀)).const_mul
    μ).congr_deriv (by dsimp [rapS]; ring)

private lemma hasDerivAt_rapH {μ ξ₀ u : ℝ} (hpos : 0 < 1 - rapS μ ξ₀ u ^ 2) :
    HasDerivAt (rapH μ ξ₀) (rapH1 μ ξ₀ u) u := by
  refine ((Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hpos.ne')).comp u
    ((hasDerivAt_const u 1).sub ((hasDerivAt_rapS μ ξ₀ u).pow 2))).congr_deriv ?_
  have hpow : rapH μ ξ₀ u ^ 3 = (1 - rapS μ ξ₀ u ^ 2) ^ (-(1 / 2 : ℝ) - 1) := by
    dsimp [rapH]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hpos.le]; congr 1; norm_num
  dsimp [rapH1]; rw [hpow]; simp; ring

private lemma hasDerivAt_pMap_and_rapPsi {μ v ξ₀ u : ℝ} (hμ : 0 < μ) (hv : |v| < 1)
    (hcosh : Real.cosh ξ₀ = 1 / Real.sqrt (1 - v ^ 2))
    (hsinh : Real.sinh ξ₀ = v / Real.sqrt (1 - v ^ 2)) (hS : |rapS μ ξ₀ u| < 1) :
    HasDerivAt (fun x ↦ Real.arcsin (rapS μ ξ₀ x)) (rapC μ ξ₀ u * rapH μ ξ₀ u) u ∧
      asymptoticPhaseDeriv1 μ v (Real.arcsin (rapS μ ξ₀ u)) =
        Real.sinh u / (Real.cosh ξ₀ * Real.cosh (ξ₀ + u)) ∧
      HasDerivAt (rapPsi μ v ξ₀) (rapPsi1 μ v ξ₀ u) u := by
  have hSb := abs_lt.mp hS; have h1S : 0 < 1 - rapS μ ξ₀ u ^ 2 := (by nlinarith [hSb.1, hSb.2])
  have hpMap : HasDerivAt (fun x ↦ Real.arcsin (rapS μ ξ₀ x)) (rapC μ ξ₀ u * rapH μ ξ₀ u) u :=
    ((Real.hasDerivAt_arcsin hSb.1.ne' hSb.2.ne).comp u (hasDerivAt_rapS μ ξ₀ u)).congr_deriv
      (by dsimp [rapH]; rw [Real.rpow_neg h1S.le, Real.sqrt_eq_rpow, one_div, one_div]; ring)
  have hCu : 0 < rapC μ ξ₀ u := mul_pos hμ (Real.cosh_pos _)
  have hderiv1 : asymptoticPhaseDeriv1 μ v (Real.arcsin (rapS μ ξ₀ u)) =
      Real.sinh u / (Real.cosh ξ₀ * Real.cosh (ξ₀ + u)) := by
    rw [asymptoticPhaseDeriv1, Real.sin_arcsin hSb.1.le hSb.2.le, ← rapC_sq_eq, Real.sqrt_sq hCu.le,
      show v = Real.sinh ξ₀ / Real.cosh ξ₀ by rw [hsinh, hcosh]; field_simp
        [(Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp hv] : 0 < 1 - v ^ 2)).ne']]
    dsimp [rapS, rapC]; have hsub := (Real.sinh_sub (ξ₀ + u) ξ₀).symm
    rw [add_sub_cancel_left] at hsub
    field_simp [hμ.ne', (Real.cosh_pos ξ₀).ne', (Real.cosh_pos (ξ₀ + u)).ne']
    linear_combination hsub
  have hasymp : HasDerivAt (asymptoticPhase μ v)
      (asymptoticPhaseDeriv1 μ v (Real.arcsin (rapS μ ξ₀ u))) (Real.arcsin (rapS μ ξ₀ u)) := by
    set q := Real.arcsin (rapS μ ξ₀ u); set s := Real.sqrt (1 + μ ^ 2)
    have hs1 : 1 < s := Real.sqrt_one.symm.trans_lt
      (Real.sqrt_lt_sqrt zero_le_one (by nlinarith [sq_pos_of_ne_zero hμ.ne']))
    have hs0 := zero_lt_one.trans hs1
    have hcb := abs_lt.mp (show |Real.cos q / s| < 1 by
      rw [abs_div, abs_of_pos hs0, div_lt_one hs0]; exact (Real.abs_cos_le_one q).trans_lt hs1)
    rw [show asymptoticPhase μ v = fun t ↦ Real.arccos (Real.cos t / s) - v * t from
      funext fun t ↦ by rw [asymptoticPhase_def, Fourier.diracWalkDispersion_def]]
    refine (((Real.hasDerivAt_arccos hcb.1.ne' hcb.2.ne).comp q
      ((Real.hasDerivAt_cos q).div_const s)).sub ((hasDerivAt_id q).const_mul v)).congr_deriv ?_
    rw [show Real.sqrt (1 - (Real.cos q / s) ^ 2) = Real.sqrt (μ ^ 2 + Real.sin q ^ 2) / s by
      rw [← Real.sqrt_sq hs0.le, ← Real.sqrt_div (by positivity), div_pow,
        Real.sq_sqrt (by positivity), show s ^ 2 = 1 + μ ^ 2 from Real.sq_sqrt (by positivity)]
      congr 1; field_simp; linarith [Real.sin_sq_add_cos_sq q], asymptoticPhaseDeriv1]
    field_simp [hs0.ne', (Real.sqrt_pos.mpr (by positivity : 0 < μ ^ 2 + Real.sin q ^ 2)).ne']
  refine ⟨hpMap, hderiv1, ?_⟩; unfold rapPsi
  refine ((hasymp.comp u hpMap).div_const μ).congr_deriv ?_; dsimp [rapPsi1, rapC]
  rw [hderiv1, show Real.sqrt (1 - v ^ 2) = 1 / Real.cosh ξ₀ by rw [hcosh, one_div_one_div]]
  field_simp [hμ.ne', (Real.cosh_pos ξ₀).ne', (Real.cosh_pos (ξ₀ + u)).ne']

private lemma hasDerivAt_rapPsi_and_G {μ v ξ₀ u : ℝ} (hpos : 0 < 1 - rapS μ ξ₀ u ^ 2) :
    HasDerivAt (rapPsi1 μ v ξ₀) (rapPsi2 μ v ξ₀ u) u ∧
      HasDerivAt (rapPsi2 μ v ξ₀) (rapPsi3 μ v ξ₀ u) u ∧
      HasDerivAt (rapPsi3 μ v ξ₀) (rapPsi4 μ v ξ₀ u) u ∧
      HasDerivAt (rapPsi4 μ v ξ₀) (rapPsi5 μ v ξ₀ u) u ∧
      HasDerivAt (rapDivPi (rapH μ ξ₀)) (rapDivPi (rapH1 μ ξ₀) u) u ∧
      HasDerivAt (rapDivPi (rapH1 μ ξ₀)) (rapDivPi (rapH2 μ ξ₀) u) u ∧
      HasDerivAt (rapDivPi (rapH2 μ ξ₀)) (rapDivPi (rapH3 μ ξ₀) u) u := by
  have hs := Real.hasDerivAt_sinh u; have hc := Real.hasDerivAt_cosh u
  have hS := hasDerivAt_rapS μ ξ₀ u; have hC := hasDerivAt_rapC μ ξ₀ u
  have hS2 := hS.pow 2; have hC2 := hC.pow 2; have h0 := hasDerivAt_rapH hpos
  have hHp : ∀ {k : ℕ}, 1 ≤ k → HasDerivAt (fun x ↦ rapH μ ξ₀ x ^ k)
      ((k : ℝ) * rapS μ ξ₀ u * rapC μ ξ₀ u * rapH μ ξ₀ u ^ (k + 2)) u := fun {k} hk ↦
    (h0.pow k).congr_deriv (by dsimp [rapH1]; rw [show (k : ℝ) * rapH μ ξ₀ u ^ (k - 1) *
      (rapS μ ξ₀ u * rapC μ ξ₀ u * rapH μ ξ₀ u ^ 3) = (k : ℝ) * rapS μ ξ₀ u * rapC μ ξ₀ u *
        (rapH μ ξ₀ u ^ (k - 1) * rapH μ ξ₀ u ^ 3) by ring, ← pow_add,
      show k - 1 + 3 = k + 2 by omega])
  have hH3 := hHp (k := 3) (by decide); have hH5 := hHp (k := 5) (by decide)
  have h1 : HasDerivAt (rapH1 μ ξ₀) (rapH2 μ ξ₀ u) u :=
    ((hS.mul hC).mul hH3).congr_deriv (by dsimp [rapH2]; ring)
  have h2 : HasDerivAt (rapH2 μ ξ₀) (rapH3 μ ξ₀ u) u := (((hC2.add hS2).mul hH3).add
    (((hS2.const_mul 3).mul hC2).mul hH5)).congr_deriv (by dsimp [rapH3]; ring)
  have h3 : HasDerivAt (rapH3 μ ξ₀) (rapH4 μ ξ₀ u) u := (((((hS.const_mul 4).mul hC).mul
    hH3).add ((((hS.const_mul 9).mul hC).mul (hC2.add hS2)).mul hH5)).add
    (((hS.pow 3 |>.const_mul 15).mul (hC.pow 3)).mul (hHp (k := 7) (by decide)))).congr_deriv
      (by dsimp [rapH4]; ring)
  let c := Real.sqrt (1 - v ^ 2)
  have hof : ∀ {f f' : ℝ → ℝ}, HasDerivAt f (f' u) u → HasDerivAt (rapDivPi f) (rapDivPi f' u) u :=
    fun hf ↦ ((hf.div_const Real.pi).ofReal_comp).congr_deriv rfl
  exact ⟨(hs.mul h0).const_mul c, (((hc.mul h0).add (hs.mul h1)).const_mul c).congr_deriv
      (by dsimp [rapPsi3, c]; ring), (((hs.mul h0).add (((hc.mul h1).const_mul 2).add
      (hs.mul h2))).const_mul c).congr_deriv (by dsimp [rapPsi4, c]; ring),
    (((hc.mul h0).add (((hs.mul h1).const_mul 3).add (((hc.mul h2).const_mul 3).add
      (hs.mul h3)))).const_mul c).congr_deriv (by dsimp [rapPsi5, c]; ring), hof h0, hof h1, hof h2⟩

/-! ### Uniform stationary-phase constant and derivative bounds -/

private noncomputable def windowHMax (δ : ℝ) : ℝ := (δ / 2) ^ (-(1 / 2 : ℝ))
private noncomputable def windowMspConst (δ κ : ℝ) : ℝ :=
  let Hmax := windowHMax δ; let H1Max := 2 * Hmax ^ 3; let H2Max := 17 * Hmax ^ 5
  let H3Max := 218 * Hmax ^ 7; let H4Max := 3917 * Hmax ^ 9
  Asymptotics.morseStationaryPhaseConst κ (δ ^ (3 / 2 : ℝ) / 4) (2 * Hmax + 2 * H1Max)
    (2 * Hmax + 4 * H1Max + 2 * H2Max) (2 * Hmax + 6 * H1Max + 6 * H2Max + 2 * H3Max)
    (2 * Hmax + 8 * H1Max + 12 * H2Max + 8 * H3Max + 2 * H4Max)
    (Hmax / Real.pi) (H1Max / Real.pi) (H2Max / Real.pi) (H3Max / Real.pi) (-(δ / 20)) (δ / 20)

private lemma exists_uniform_windowMspConst {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ C > 0, ∀ κ ∈ Icc (δ ^ (3 / 2 : ℝ) / 4) (1 / Real.sqrt δ), windowMspConst δ κ ≤ C := by
  set κ₀ := δ ^ (3 / 2 : ℝ) / 4; have hκ₀ : 0 < κ₀ := (by positivity)
  have hHmax : 0 < windowHMax δ := (by dsimp [windowHMax]; positivity)
  have hcont : ContinuousOn (windowMspConst δ) (Icc κ₀ (1 / Real.sqrt δ)) := fun κ hκ ↦ by
    have hκ_pos := lt_of_lt_of_le hκ₀ hκ.1; unfold windowMspConst
    simp_rw [Asymptotics.morseStationaryPhaseConst_def, neg_neg]; fun_prop (disch := positivity)
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.bddAbove_image hcont
  exact ⟨max 1 C₁, by positivity, fun κ hκ ↦ (hC₁ (mem_image_of_mem _ hκ)).trans (le_max_right _ _)⟩

private lemma rap_deriv_bounds {δ μ v ξ₀ u : ℝ} (hδ0 : 0 < δ) (h1v : δ < 1 - v ^ 2)
    (hwin : δ / 2 < 1 - rapS μ ξ₀ u ^ 2 ∧ |rapS μ ξ₀ u| < 1 ∧ 0 < rapC μ ξ₀ u ∧
      rapC μ ξ₀ u ≤ Real.sqrt 2 ∧ 1 ≤ rapH μ ξ₀ u ∧ rapH μ ξ₀ u ≤ windowHMax δ)
    (hu : u ∈ Icc (-(δ / 20)) (δ / 20)) :
    let Hmax := windowHMax δ; let H1Max := 2 * Hmax ^ 3; let H2Max := 17 * Hmax ^ 5
    let H3Max := 218 * Hmax ^ 7; let H4Max := 3917 * Hmax ^ 9
    (|rapH μ ξ₀ u| ≤ Hmax ∧ |rapH1 μ ξ₀ u| ≤ H1Max ∧ |rapH2 μ ξ₀ u| ≤ H2Max ∧
        |rapH3 μ ξ₀ u| ≤ H3Max) ∧
      (δ ^ (3 / 2 : ℝ) / 4 ≤ rapPsi2 μ v ξ₀ u ∧ rapPsi2 μ v ξ₀ u ≤ 2 * Hmax + 2 * H1Max ∧
        |rapPsi3 μ v ξ₀ u| ≤ 2 * Hmax + 4 * H1Max + 2 * H2Max ∧
        |rapPsi4 μ v ξ₀ u| ≤ 2 * Hmax + 6 * H1Max + 6 * H2Max + 2 * H3Max ∧
        |rapPsi5 μ v ξ₀ u| ≤ 2 * Hmax + 8 * H1Max + 12 * H2Max + 8 * H3Max + 2 * H4Max) := by
  obtain ⟨h1Su, hS, hC_pos, hC_le, hH_ge, hH_le⟩ := hwin
  set Hmax := windowHMax δ; set S := rapS μ ξ₀ u; set C := rapC μ ξ₀ u; set H := rapH μ ξ₀ u
  have hH_pos := lt_of_lt_of_le zero_lt_one hH_ge
  have hH : |H| ≤ Hmax := (abs_of_pos hH_pos).symm ▸ hH_le
  have hHp : ∀ {a b : ℕ}, a ≤ b → H ^ a ≤ Hmax ^ b := fun hab ↦
    (pow_le_pow_left₀ hH_pos.le hH_le _).trans (pow_le_pow_right₀ (hH_ge.trans hH_le) hab)
  have hS1 := hS.le; have hS2 : S ^ 2 ≤ 1 := (by nlinarith [abs_le.mp hS1])
  have hC2 : C ≤ 2 := (by nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)])
  have hC2' : C ^ 2 ≤ 4 := (by nlinarith); have hS4 : S ^ 4 ≤ 1 := (by nlinarith [sq_nonneg S])
  have hC4 : C ^ 4 ≤ 16 := (by nlinarith [sq_nonneg C])
  have hSC : |S * C| ≤ 2 := (abs_mul_le hS1 ((abs_of_pos hC_pos).symm ▸ hC2)).trans_eq (by ring)
  have hH1 : |rapH1 μ ξ₀ u| ≤ 2 * Hmax ^ 3 :=
    (abs_mul_le hSC ((abs_of_pos (pow_pos hH_pos 3)).symm ▸ hHp le_rfl)).trans_eq rfl
  have hH2 : |rapH2 μ ξ₀ u| ≤ 17 * Hmax ^ 5 := by
    rw [rapH2, abs_of_nonneg (by positivity)]
    exact (by gcongr; exact hHp (by decide) :
      _ ≤ (4 + 1) * Hmax ^ 5 + 3 * 1 * 4 * Hmax ^ 5).trans_eq (by ring)
  have hH3 : |rapH3 μ ξ₀ u| ≤ 218 * Hmax ^ 7 := by
    rw [show rapH3 μ ξ₀ u = S * C * (4 * H ^ 3 + 9 * (C ^ 2 + S ^ 2) * H ^ 5 + 15 * S ^ 2 * C ^ 2
      * H ^ 7) by dsimp [rapH3, S, C, H]; ring, abs_mul, abs_of_nonneg (show 0 ≤ 4 * H ^ 3 +
        9 * (C ^ 2 + S ^ 2) * H ^ 5 + 15 * S ^ 2 * C ^ 2 * H ^ 7 by positivity)]
    exact (by gcongr <;> exact hHp (by decide) :
      _ ≤ 2 * (4 * Hmax ^ 7 + 9 * (4 + 1) * Hmax ^ 7 + 15 * 1 * 4 * Hmax ^ 7)).trans_eq (by ring)
  have hH4 : |rapH4 μ ξ₀ u| ≤ 3917 * Hmax ^ 9 := by
    rw [rapH4, abs_of_nonneg (by positivity)]
    exact (by gcongr <;> exact hHp (by decide) : _ ≤ 4 * (4 + 1) * Hmax ^ 9 + (9 * (4 + 1) ^ 2 +
      48 * 1 * 4) * Hmax ^ 9 + 90 * 1 * 4 * (4 + 1) * Hmax ^ 9 + 105 * 1 * 16 * Hmax ^ 9
      ).trans_eq (by ring)
  have hu1 : |u| ≤ 1 := (abs_le.mpr hu).trans (by nlinarith [sq_nonneg v])
  have hsh : |Real.sinh u| ≤ 2 := (abs_sinh_le_two_mul hu1).trans (by linarith [abs_le.mpr hu])
  have hch : |Real.cosh u| ≤ 2 := (abs_of_pos (Real.cosh_pos u)).symm ▸ cosh_le_two hu1
  have hs1v : Real.sqrt (1 - v ^ 2) ≤ 1 :=
    (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg v] : 1 - v ^ 2 ≤ 1)).trans_eq Real.sqrt_one
  have hcurv_lo : δ ^ (3 / 2 : ℝ) / 4 ≤ rapPsi2 μ v ξ₀ u := by
    have h1S : 0 < 1 - S ^ 2 := lt_trans (by positivity) h1Su
    have hH_sq : H ^ 2 * (1 - S ^ 2) = 1 := by
      dsimp [H, rapH]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h1S.le]
      norm_num [Real.rpow_neg_one]; exact inv_mul_cancel₀ h1S.ne'
    have hbr : δ / 4 ≤ Real.cosh u * (1 - S ^ 2) + Real.sinh u * (S * C) := by
      have := mul_le_mul (Real.one_le_cosh u) h1Su.le (by positivity) (by positivity)
      have hrem := (abs_mul_le ((abs_sinh_le_two_mul hu1).trans (by linarith [abs_le.mpr hu]) :
        |Real.sinh u| ≤ 2 * (δ / 20)) hSC).trans_eq (show 2 * (δ / 20) * 2 = δ / 5 by ring)
      linarith [(abs_le.mp hrem).1]
    have hκ0 : δ ^ (3 / 2 : ℝ) / 4 = Real.sqrt δ * (δ / 4) := by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hδ0,
        Real.rpow_one]; ring
    dsimp [rapPsi2]; rw [show Real.cosh u * H + Real.sinh u * rapH1 μ ξ₀ u = H ^ 3 *
      (Real.cosh u * (1 - S ^ 2) + Real.sinh u * (S * C)) by
        dsimp [rapH1, S, C, H]; linear_combination -Real.cosh u * H * hH_sq, hκ0]
    exact mul_le_mul (Real.sqrt_le_sqrt h1v.le) (by nlinarith [one_le_pow₀ hH_ge (n := 3)])
      (by positivity) (Real.sqrt_nonneg _)
  have h1s : ∀ {x B : ℝ}, |x| ≤ B → |Real.sqrt (1 - v ^ 2) * x| ≤ B := fun hx ↦ by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul hs1v hx (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hA := @abs_sum_le; have hM := @abs_mul_le; have hK := @abs_smul_le
  exact ⟨⟨hH, hH1, hH2, hH3⟩, hcurv_lo, (le_abs_self _).trans (h1s (hA (hM hch hH) (hM hsh hH1))),
    h1s ((hA (hM hsh hH) (hA (hK (by norm_num) (hM hch hH1)) (hM hsh hH2))).trans_eq (by ring)),
    h1s ((hA (hM hch hH) (hA (hK (by norm_num) (hM hsh hH1)) (hA (hK (by norm_num) (hM hch hH2))
      (hM hsh hH3)))).trans_eq (by ring)), h1s ((hA (hA (hA (hA (hM hsh hH) (hM (hK (by norm_num)
      hch) hH1)) (hM (hK (by norm_num) hsh) hH2)) (hM (hK (by norm_num) hch) hH3))
      (hM hsh hH4)).trans_eq (by ring))⟩

/-! ### Window endpoint, leading, and boundary identities -/

private lemma window_endpoint_bounds {δ μ v ξ₀ : ℝ} (hδ0 : 0 < δ) (hμ0 : 0 < μ)
    (h1v : δ < 1 - v ^ 2) (hcosh : Real.cosh ξ₀ = 1 / Real.sqrt (1 - v ^ 2))
    (hsinh : Real.sinh ξ₀ = v / Real.sqrt (1 - v ^ 2)) (hv1 : |v| < 1)
    (hS_lt : ∀ u ∈ Icc (-(δ / 20)) (δ / 20), |rapS μ ξ₀ u| < 1)
    (hderiv : ∀ u ∈ Icc (-(δ / 20)) (δ / 20), asymptoticPhaseDeriv1 μ v
        (Real.arcsin (rapS μ ξ₀ u)) = Real.sinh u / (Real.cosh ξ₀ * Real.cosh (ξ₀ + u))) :
    -Real.pi / 2 < Real.arcsin (rapS μ ξ₀ (-(δ / 20))) ∧
      Real.arcsin (rapS μ ξ₀ (-(δ / 20))) < Real.arcsin (rapS μ ξ₀ (δ / 20)) ∧
      Real.arcsin (rapS μ ξ₀ (δ / 20)) < Real.pi / 2 ∧
      asymptoticPhaseDeriv1 μ v (Real.arcsin (rapS μ ξ₀ (-(δ / 20)))) ≤ -δ ^ 2 / 80 ∧
      δ ^ 2 / 80 ≤ asymptoticPhaseDeriv1 μ v (Real.arcsin (rapS μ ξ₀ (δ / 20))) := by
  set r := δ / 20; have h1v0 := hδ0.trans h1v; have hr : 0 < r := (by positivity)
  have hm : -r ∈ Icc (-r) r := ⟨le_rfl, by linarith⟩
  have hp : r ∈ Icc (-r) r := ⟨by linarith, le_rfl⟩
  have hs := div_lt_div_of_pos_left zero_lt_one (Real.sqrt_pos.mpr hδ0)
    (Real.sqrt_lt_sqrt hδ0.le h1v)
  have hcs1 : Real.cosh ξ₀ < 1 / Real.sqrt δ := hcosh ▸ hs
  have hcs2 : |Real.sinh ξ₀| < 1 / Real.sqrt δ := by
    rw [hsinh, abs_div, abs_of_pos (Real.sqrt_pos.mpr h1v0)]
    exact (div_lt_div_of_pos_right hv1 (Real.sqrt_pos.mpr h1v0)).trans hs
  have h_bd : ∀ u ∈ Icc (-r) r, δ ^ 2 / 80 ≤ Real.sinh r / (Real.cosh ξ₀ * Real.cosh (ξ₀ + u)) :=
    fun u hu ↦ by
      have hu1 : |u| ≤ 1 := (abs_le.mpr hu).trans (by dsimp [r]; nlinarith [sq_nonneg v])
      have hsh : Real.cosh (ξ₀ + u) ≤ 4 / Real.sqrt δ := by
        have := mul_le_mul hcs1.le (cosh_le_two hu1) (Real.cosh_pos u).le (by positivity)
        have h2 := abs_mul_le hcs2.le ((abs_sinh_le_two_mul hu1).trans (by linarith : 2 * |u| ≤ 2))
        linarith [Real.cosh_add ξ₀ u, (abs_le.mp h2).2,
          show 1 / Real.sqrt δ * 2 + 1 / Real.sqrt δ * 2 = 4 / Real.sqrt δ by ring]
      rw [show δ ^ 2 / 80 = (δ / 20) / (4 / δ) by field_simp; norm_num]
      refine (div_le_div_of_nonneg_left (by positivity) (mul_pos (Real.cosh_pos _)
        (Real.cosh_pos _)) ((mul_le_mul hcs1.le hsh (Real.cosh_pos _).le (by positivity)
          ).trans_eq (by rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hδ0.le]))).trans ?_
      exact div_le_div_of_nonneg_right (by
        simpa [r] using Real.sinh_sub_id_strictMono.monotone hr.le) (by positivity)
  have hSm := abs_lt.mp (hS_lt (-r) hm); have hSp := abs_lt.mp (hS_lt r hp)
  exact ⟨(show -Real.pi / 2 = Real.arcsin (-1) by simp [neg_div]) ▸ Real.arcsin_lt_arcsin le_rfl
      hSm.1 hSm.2.le, Real.arcsin_lt_arcsin hSm.1.le (mul_lt_mul_of_pos_left
      (Real.sinh_strictMono (by linarith)) hμ0) hSp.2.le, Real.arcsin_one.symm ▸
      Real.arcsin_lt_arcsin hSp.1.le hSp.2 le_rfl,
    by rw [hderiv (-r) hm, Real.sinh_neg, neg_div]; linarith [h_bd (-r) hm],
    by rw [hderiv r hp]; exact h_bd r hp⟩

private lemma window_leading_term_eq {μ v ξ₀ T : ℝ} (hμ0 : 0 < μ) (hT : 0 < T)
    (h1m0 : 0 < 1 - (1 + μ ^ 2) * v ^ 2) (h1v0 : 0 < 1 - v ^ 2)
    (hcosh : Real.cosh ξ₀ = 1 / Real.sqrt (1 - v ^ 2))
    (hsinh : Real.sinh ξ₀ = v / Real.sqrt (1 - v ^ 2)) (hS0 : |rapS μ ξ₀ 0| < 1) :
    let κ := rapPsi2 μ v ξ₀ 0; let Λ := μ * T
    (μ : ℂ) * (rapDivPi (rapH μ ξ₀) 0 * (Real.sqrt (2 * Real.pi / (Λ * κ)) : ℂ) *
        Complex.exp (Complex.I * ((Λ * rapPsi μ v ξ₀ 0 + Real.pi / 4 : ℝ) : ℂ))) =
      ((Real.sqrt (2 * μ / (Real.pi * T)) *
          (1 - (1 + μ ^ 2) * v ^ 2) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((T * (Real.arcsin (μ / Real.sqrt ((1 + μ ^ 2) * (1 - v ^ 2))) -
          v * Real.arcsin (μ * v / Real.sqrt (1 - v ^ 2))) + Real.pi / 4 : ℝ) : ℂ)) := by
  dsimp only; set p0 := Real.arcsin (rapS μ ξ₀ 0); have hsA := (Real.sqrt_pos.mpr h1m0).ne'
  obtain ⟨hH0_eq, hκ_eq⟩ := rapPsi2_zero_eq h1m0 h1v0 hsinh
  have hcoeff : μ * (rapH μ ξ₀ 0 / Real.pi) * Real.sqrt (2 * Real.pi / ((μ * T) * rapPsi2 μ v ξ₀ 0))
      = Real.sqrt (2 * μ / (Real.pi * T)) * (1 - (1 + μ ^ 2) * v ^ 2) ^ (-(1 / 4 : ℝ)) := by
    rw [hH0_eq, hκ_eq]; refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      show ((1 - (1 + μ ^ 2) * v ^ 2) ^ (-(1 / 4 : ℝ))) ^ 2 = (Real.sqrt (1 - (1 + μ ^ 2) *
        v ^ 2))⁻¹ by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h1m0.le, show -(1 / 4 : ℝ) *
          (2 : ℕ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg h1m0.le, ← Real.sqrt_eq_rpow],
      div_pow, div_pow, Real.sq_sqrt h1v0.le, Real.sq_sqrt h1m0.le]
    field_simp [hμ0.ne', hT.ne', Real.pi_ne_zero, h1v0.ne', h1m0.ne', hsA]
    rw [show 1 - v ^ 2 * (1 + μ ^ 2) = 1 - (1 + μ ^ 2) * v ^ 2 by ring]
    nth_rw 2 [← Real.sq_sqrt h1m0.le]; field_simp [hsA]
  have hp0_disp : Fourier.diracWalkDispersion μ p0 =
      Real.arcsin (μ / Real.sqrt ((1 + μ ^ 2) * (1 - v ^ 2))) := by
    have hcos_nonneg : 0 ≤ Real.cos p0 / Real.sqrt (1 + μ ^ 2) := by
      dsimp [p0]; rw [Real.cos_arcsin]; positivity
    rw [← Real.arcsin_sin ((by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ 0).trans
      (Fourier.diracWalkDispersion_pos hμ0.ne' p0).le) (by
        rw [Fourier.diracWalkDispersion_def, Real.arccos_le_pi_div_two]; exact hcos_nonneg),
      Fourier.sin_diracWalkDispersion]
    congr 1; rw [Real.sin_arcsin (abs_lt.mp hS0).1.le (abs_lt.mp hS0).2.le, ← rapC_sq_eq,
      Real.sqrt_div (by positivity), Real.sqrt_sq (show 0 < rapC μ ξ₀ 0 from
        mul_pos hμ0 (Real.cosh_pos _)).le, show rapC μ ξ₀ 0 = μ / Real.sqrt (1 - v ^ 2) by
        dsimp [rapC]; rw [add_zero, hcosh, mul_one_div], Real.sqrt_mul (by positivity)]
    field_simp [(Real.sqrt_pos.mpr h1v0).ne',
      (Real.sqrt_pos.mpr (by positivity : 0 < 1 + μ ^ 2)).ne']
  rw [show (μ * T) * rapPsi μ v ξ₀ 0 + Real.pi / 4 = T * (Real.arcsin (μ / Real.sqrt ((1 + μ ^ 2) *
      (1 - v ^ 2))) - v * Real.arcsin (μ * v / Real.sqrt (1 - v ^ 2))) + Real.pi / 4 by
    dsimp [rapPsi]; change (μ * T) * ((Fourier.diracWalkDispersion μ p0 - v * p0) / μ) + _ = _
    rw [hp0_disp, show p0 = Real.arcsin (μ * v / Real.sqrt (1 - v ^ 2)) by
      dsimp [p0, rapS]; rw [add_zero, hsinh, mul_div_assoc'], mul_comm μ T, mul_assoc,
      mul_div_cancel₀ _ hμ0.ne']]
  dsimp [rapDivPi]; rw [← mul_assoc]; congr 1; rw [← mul_assoc]; exact_mod_cast hcoeff

private lemma window_boundary_term_eq {μ v ξ₀ T u : ℝ} (hμ0 : 0 < μ) (hT : 0 < T)
    (h1v0 : 0 < 1 - v ^ 2) (hcosh : Real.cosh ξ₀ = 1 / Real.sqrt (1 - v ^ 2))
    (hCu_pos : 0 < rapC μ ξ₀ u) (hHu_pos : 0 < rapH μ ξ₀ u)
    (hsq_p : Real.sqrt (μ ^ 2 + Real.sin (Real.arcsin (rapS μ ξ₀ u)) ^ 2) = rapC μ ξ₀ u)
    (hderiv1 : asymptoticPhaseDeriv1 μ v (Real.arcsin (rapS μ ξ₀ u)) =
      Real.sinh u / (Real.cosh ξ₀ * Real.cosh (ξ₀ + u))) (hu0 : u ≠ 0) :
    (μ : ℂ) * (rapDivPi (rapH μ ξ₀) u * Complex.exp (Complex.I *
        (((μ * T) * rapPsi μ v ξ₀ u : ℝ) : ℂ)) / (Complex.I * ((μ * T : ℝ) : ℂ) *
        (rapPsi1 μ v ξ₀ u : ℂ))) = asymptoticBoundaryTerm μ v T (Real.arcsin (rapS μ ξ₀ u)) := by
  set p := Real.arcsin (rapS μ ξ₀ u); have hsh := Real.sinh_ne_zero.mpr hu0
  have hdp_ne : asymptoticPhaseDeriv1 μ v p ≠ 0 :=
    hderiv1 ▸ div_ne_zero hsh (mul_pos (Real.cosh_pos _) (Real.cosh_pos _)).ne'
  have hpsi1_ne : rapPsi1 μ v ξ₀ u ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr h1v0).ne' (mul_ne_zero hsh hHu_pos.ne')
  have hrel : (μ : ℂ) * (rapPsi1 μ v ξ₀ u : ℂ) = (asymptoticPhaseDeriv1 μ v p : ℂ) *
      ((rapC μ ξ₀ u : ℂ) * (rapH μ ξ₀ u : ℂ)) := by
    exact_mod_cast show μ * rapPsi1 μ v ξ₀ u =
        asymptoticPhaseDeriv1 μ v p * (rapC μ ξ₀ u * rapH μ ξ₀ u) by
      dsimp [rapPsi1, rapC]; rw [hderiv1, show Real.sqrt (1 - v ^ 2) = 1 / Real.cosh ξ₀ by
        rw [hcosh, one_div_one_div]]
      field_simp [(Real.cosh_pos ξ₀).ne', (Real.cosh_pos (ξ₀ + u)).ne']
  rw [asymptoticBoundaryTerm_def, asymptoticAmp_def, hsq_p, show (μ * T) * rapPsi μ v ξ₀ u =
    T * asymptoticPhase μ v p by dsimp [rapPsi, p]; field_simp [hμ0.ne']]
  dsimp [rapDivPi]; have hne : ∀ {x : ℝ}, x ≠ 0 → (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
  push_cast; field_simp [Complex.I_ne_zero, hne hμ0.ne', hne hT.ne', hne Real.pi_ne_zero,
    hne hCu_pos.ne', hne hHu_pos.ne', hne hdp_ne, hne hpsi1_ne]; linear_combination -hrel

/-! ### Main stationary-window oscillatory integral theorem -/

/-- Uniform stationary-phase oscillatory integral bound on a rapidity-centered window
`[p_m, p_p] ⊂ (-π / 2, π / 2)` for `0 < δ < 1`, `0 < μ ≤ 1`, `|v| < 1 / √(1 + μ²) - δ`, and
`T > C₀ / μ`, with constants `C₀, C > 0` depending solely on `δ`. -/
theorem stationary_window_oscillatory_bound
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C₀ > 0, ∃ C > 0,
      ∀ {μ v T : ℝ}, 0 < μ → μ ≤ 1 →
        |v| < 1 / Real.sqrt (1 + μ ^ 2) - δ → C₀ / μ < T →
        ∃ p_m p_p : ℝ,
          -Real.pi / 2 < p_m ∧ p_m < p_p ∧ p_p < Real.pi / 2 ∧
            asymptoticPhaseDeriv1 μ v p_m ≤ -δ ^ 2 / 80 ∧
            δ ^ 2 / 80 ≤ asymptoticPhaseDeriv1 μ v p_p ∧
            ‖(∫ p in p_m..p_p,
                asymptoticAmp μ p *
                  Complex.exp (Complex.I * ((T * asymptoticPhase μ v p : ℝ) : ℂ))) -
              (((Real.sqrt (2 * μ / (Real.pi * T)) *
                  (1 - (1 + μ ^ 2) * v ^ 2) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((T *
                  (Real.arcsin (μ / Real.sqrt ((1 + μ ^ 2) * (1 - v ^ 2))) -
                    v * Real.arcsin (μ * v / Real.sqrt (1 - v ^ 2))) +
                  Real.pi / 4 : ℝ) : ℂ)) +
                asymptoticBoundaryTerm μ v T p_p -
                asymptoticBoundaryTerm μ v T p_m)‖ ≤
              C / (Real.sqrt μ * T ^ (3 / 2 : ℝ)) := by
  set r := δ / 20; set κ₀ := δ ^ (3 / 2 : ℝ) / 4; set C₀ := 2 / κ₀
  obtain ⟨C, hC_pos, hC_bd⟩ := exists_uniform_windowMspConst hδ0
  refine ⟨C₀, by positivity, C, hC_pos, fun {μ v T} hμ0 hμ1 hv hT ↦ ?_⟩
  set ξ₀ := Real.log ((1 + v) / Real.sqrt (1 - v ^ 2))
  obtain ⟨h1m, h1v, hv1, hcosh, hsinh⟩ := rapidity_domain_setup hδ0 hδ1 hμ0 hv
  set pMap := fun u ↦ Real.arcsin (rapS μ ξ₀ u); set p_m := pMap (-r); set p_p := pMap r
  have h1v0 := hδ0.trans h1v; have h1m0 := hδ0.trans h1m; have hr_pos : 0 < r := (by positivity)
  have h0_mem : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr_pos.le⟩
  have hwin := rap_window_bounds hδ0 hδ1 hμ0 hμ1 h1m h1v hsinh
  have h1S_pos : ∀ u ∈ Icc (-r) r, 0 < 1 - rapS μ ξ₀ u ^ 2 :=
    fun u hu ↦ lt_trans (by positivity) (hwin u hu).1
  have hderiv_at : ∀ u ∈ Icc (-r) r, HasDerivAt pMap (rapC μ ξ₀ u * rapH μ ξ₀ u) u ∧
      asymptoticPhaseDeriv1 μ v (pMap u) = Real.sinh u / (Real.cosh ξ₀ * Real.cosh (ξ₀ + u)) ∧
      HasDerivAt (rapPsi μ v ξ₀) (rapPsi1 μ v ξ₀ u) u := fun u hu ↦
    hasDerivAt_pMap_and_rapPsi hμ0 hv1 hcosh hsinh (hwin u hu).2.1
  obtain ⟨hpm_lo, hpm_lt_pp, hpp_hi, hdp_m, hdp_p⟩ := window_endpoint_bounds hδ0 hμ0 h1v hcosh
    hsinh hv1 (fun u hu ↦ (hwin u hu).2.1) (fun u hu ↦ (hderiv_at u hu).2.1)
  have hsq_p : ∀ u ∈ Icc (-r) r, Real.sqrt (μ ^ 2 + Real.sin (pMap u) ^ 2) = rapC μ ξ₀ u :=
    fun u hu ↦ by rw [Real.sin_arcsin (abs_lt.mp (hwin u hu).2.1).1.le
      (abs_lt.mp (hwin u hu).2.1).2.le, ← rapC_sq_eq, Real.sqrt_sq (hwin u hu).2.2.1.le]
  set Λ := μ * T; have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) hT.le
  have hint_chg : (∫ p in p_m..p_p, asymptoticAmp μ p * Complex.exp (Complex.I *
      ((T * asymptoticPhase μ v p : ℝ) : ℂ))) = (μ : ℂ) * ∫ u in (-r)..r,
      rapDivPi (rapH μ ξ₀) u * Complex.exp (Complex.I * ((Λ * rapPsi μ v ξ₀ u : ℝ) : ℂ)) := by
    have hr_le : -r ≤ r := (by linarith)
    rw [← intervalIntegral.integral_deriv_smul_comp (fun u hu ↦ (hderiv_at u
        (uIcc_of_le hr_le ▸ hu)).1) (fun u hu ↦ ((hasDerivAt_rapC μ ξ₀ u).continuousAt.mul
          (hasDerivAt_rapH (h1S_pos u (uIcc_of_le hr_le ▸ hu))).continuousAt).continuousWithinAt)
        (by unfold asymptoticAmp asymptoticPhase
            have := Fourier.continuous_diracWalkDispersion μ
            fun_prop (disch := intro p; positivity)), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_; rw [uIcc_of_le hr_le] at hu
    have hCu_pos : 0 < rapC μ ξ₀ u := (hwin u hu).2.2.1
    rw [Function.comp_apply, asymptoticAmp_def, show T * asymptoticPhase μ v (pMap u) =
      Λ * rapPsi μ v ξ₀ u by dsimp [rapPsi, Λ, pMap]; field_simp [hμ0.ne']]
    dsimp [rapDivPi]; rw [← mul_assoc]; symm; rw [← mul_assoc]; congr 1
    exact_mod_cast (by rw [hsq_p u hu]; field_simp [hCu_pos.ne', Real.pi_ne_zero] :
      μ * (rapH μ ξ₀ u / Real.pi) = (rapC μ ξ₀ u * rapH μ ξ₀ u : ℝ) *
        (μ / (Real.pi * Real.sqrt (μ ^ 2 + Real.sin (pMap u) ^ 2))))
  have hB := fun u hu ↦ rap_deriv_bounds (v := v) hδ0 h1v (hwin u hu) hu
  have hH_cont : ContinuousOn (rapH μ ξ₀) (Icc (-r) r) :=
    fun u hu ↦ (hasDerivAt_rapH (h1S_pos u hu)).continuousAt.continuousWithinAt
  have hPsi5_cont : ContinuousOn (rapPsi5 μ v ξ₀) (Icc (-r) r) :=
    (by unfold rapPsi5 rapH4 rapH3 rapH2 rapH1 rapS rapC; fun_prop)
  have hG3_cont : ContinuousOn (rapDivPi (rapH3 μ ξ₀)) (Icc (-r) r) :=
    (by unfold rapDivPi rapH3 rapS rapC; fun_prop)
  have hG_bd : ∀ {f : ℝ → ℝ} {M : ℝ}, (∀ u ∈ Icc (-r) r, |f u| ≤ M) →
      ∀ u ∈ Icc (-r) r, ‖rapDivPi f u‖ ≤ M / Real.pi := fun hf u hu ↦ by
    rw [rapDivPi, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos Real.pi_pos]
    exact div_le_div_of_nonneg_right (hf u hu) Real.pi_pos.le
  set κ := rapPsi2 μ v ξ₀ 0; have hκ_ge : κ₀ ≤ κ := (hB 0 h0_mem).2.1
  have hκ_le : κ ≤ 1 / Real.sqrt δ := by
    dsimp [κ]; rw [(rapPsi2_zero_eq h1m0 h1v0 hsinh).2]
    exact (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg v]) (Real.sqrt_nonneg _)).trans
      (div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr hδ0) (Real.sqrt_le_sqrt h1m.le))
  have hΛ_ge : 2 / κ ≤ Λ := by
    have := div_le_div_of_nonneg_left zero_le_two (by positivity) hκ_ge
    have : C₀ < Λ := (by dsimp [Λ]; rw [mul_comm]; exact (div_lt_iff₀ hμ0).mp hT)
    linarith
  have hd := fun u hu ↦ hasDerivAt_rapPsi_and_G (v := v) (h1S_pos u hu)
  have hmsp := Asymptotics.norm_integral_cexp_phase_sub_stationary_le (neg_lt_zero.mpr hr_pos)
    hr_pos rfl (by positivity) (by simp [rapPsi1]) hΛ_ge (fun u hu ↦ (hderiv_at u hu).2.2)
    (fun u hu ↦ (hd u hu).1) (fun u hu ↦ (hd u hu).2.1) (fun u hu ↦ (hd u hu).2.2.1)
    (fun u hu ↦ (hd u hu).2.2.2.1) hPsi5_cont (fun u hu ↦ (hB u hu).2.1)
    (fun u hu ↦ (hB u hu).2.2.1) (fun u hu ↦ (hB u hu).2.2.2.1) (fun u hu ↦ (hB u hu).2.2.2.2.1)
    (fun u hu ↦ (hB u hu).2.2.2.2.2) (fun u hu ↦ (hd u hu).2.2.2.2.1)
    (fun u hu ↦ (hd u hu).2.2.2.2.2.1) (fun u hu ↦ (hd u hu).2.2.2.2.2.2) hG3_cont
    (hG_bd fun u hu ↦ (hB u hu).1.1) (hG_bd fun u hu ↦ (hB u hu).1.2.1)
    (hG_bd fun u hu ↦ (hB u hu).1.2.2.1) (hG_bd fun u hu ↦ (hB u hu).1.2.2.2)
  have hbd := fun {u} (hu : u ∈ Icc (-r) r) (hu0 : u ≠ 0) ↦ window_boundary_term_eq hμ0 hT_pos
    h1v0 hcosh (hwin u hu).2.2.1 (lt_of_lt_of_le zero_lt_one (hwin u hu).2.2.2.2.1) (hsq_p u hu)
    (hderiv_at u hu).2.1 hu0
  refine ⟨p_m, p_p, hpm_lo, hpm_lt_pp, hpp_hi, hdp_m, hdp_p, ?_⟩
  have hfact : ∀ A B C₁ D : ℂ, (μ : ℂ) * A - ((μ : ℂ) * B + (μ : ℂ) * C₁ - (μ : ℂ) * D) =
      (μ : ℂ) * (A - (B + C₁ - D)) := fun _ _ _ _ ↦ by ring
  rw [hint_chg, ← window_leading_term_eq hμ0 hT_pos h1m0 h1v0 hcosh hsinh (hwin 0 h0_mem).2.1,
    ← hbd ⟨by linarith, le_rfl⟩ hr_pos.ne', ← hbd ⟨le_rfl, by linarith⟩
    (neg_ne_zero.mpr hr_pos.ne'), hfact, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hμ0]
  have hmsp_c := hC_bd κ ⟨hκ_ge, hκ_le⟩; unfold windowMspConst at hmsp_c
  have hscale : μ * (C / Λ ^ (3 / 2 : ℝ)) = C / (Real.sqrt μ * T ^ (3 / 2 : ℝ)) := by
    dsimp [Λ]; rw [Real.mul_rpow hμ0.le hT_pos.le, Real.sqrt_eq_rpow,
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hμ0, Real.rpow_one]
    field_simp [hμ0.ne', (Real.rpow_pos_of_pos hμ0 _).ne', (Real.rpow_pos_of_pos hT_pos _).ne']
  exact (mul_le_mul_of_nonneg_left (hmsp.trans (div_le_div_of_nonneg_right hmsp_c
    (by positivity))) hμ0.le).trans_eq hscale

end Papers.arxiv_2210_07306
