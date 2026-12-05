module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syed Husain, Friedrich Littmann,
   "Concentration inequalities for Paley-Wiener spaces", arXiv:2210.10029,
   https://arxiv.org/abs/2210.10029. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_10029.LaplaceBessel

import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Reciprocal Ball-Kernel Fourier Transform and Sign Alternation of Coefficients (Lemma 2)

Construction of the continuous reciprocal `(𝓕 (ballKernel d α))⁻¹` on `{x | 2π α ‖x‖ < j_{d/2}(1)}`
and proof of Lemma 2 from Section 4 of Husain and Littmann,
*Concentration inequalities for Paley–Wiener spaces* (`arXiv:2210.10029`):

* `ballFourierInvIntegrand`: continuous reciprocal `(𝓕 (ballKernel d α) x)⁻¹` on
  `{x | 2 * π * α * ‖x‖ < j_{d/2}(1)}`, extended continuously at `x = 0` by
  `2^(d/2) Γ(d/2 + 1) / ((2π)^(d/2) α^d)`.
* `ballFourierInvIntegrand_eq_laplace` and `ballFourierInvIntegrand_eq_fourier_inv`: Laplace
  representation via Lemma 1 and pointwise reciprocal identity `(𝓕 (ballKernel d α) ξ)⁻¹`.
* `HAlpha` and `HAlpha_sign` (Lemma 2): Fourier coefficients of `(𝓕 (ballKernel d α))⁻¹` on
  `[-lam, lam]^d` alternate in sign as `HAlpha d α lam n = (-1)^(∑ j, n j) * ‖HAlpha d α lam n‖`.

## Main declarations

* `Papers.«arxiv-2210.10029».toLp_preimage_freqCube`,
  `Papers.«arxiv-2210.10029».norm_mul_le_first_zero`
* `Papers.«arxiv-2210.10029».ballFourierInvIntegrand`,
  `Papers.«arxiv-2210.10029».ballFourierInvIntegrand_eq_laplace`,
  `Papers.«arxiv-2210.10029».ballFourierInvIntegrand_eq_fourier_inv`
* `Papers.«arxiv-2210.10029».HAlpha`, `Papers.«arxiv-2210.10029».HAlpha_def`,
  `Papers.«arxiv-2210.10029».HAlpha_sign`

## Source correspondence (`Reconstruction_theorems_v4.tex`)

* Section 4 (lines 396–402): `ballFourierInvIntegrand`, `HAlpha`.
* Section 4, Lemma 2 (lines 404–420): `HAlpha_sign`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric ContinuousLinearMap
open scoped Convolution ENNReal FourierTransform Pointwise Real RealInnerProductSpace Topology

namespace Papers.arxiv_2210_10029

/-! ### 1. Reciprocal Fourier Transform of the Ball Kernel and Laplace Representation -/

private lemma neg_one_zpow_add_self (m : ℤ) : ((-1 : ℂ) ^ m) * ((-1 : ℂ) ^ m) = 1 := by
  rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, zpow_mul]
  norm_num

/-- Preimage of `freqCube d lam` under `WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)`. -/
theorem toLp_preimage_freqCube (d : ℕ) (lam : ℝ) :
    (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' freqCube d lam =
      Set.univ.pi (fun _ : Fin d ↦ Icc (-lam) lam) := by
  ext u
  simp only [mem_preimage, mem_freqCube_iff, Set.mem_pi, mem_univ, forall_true_left, mem_Icc]

/-- Strict Bessel-zero bound `2 * π * α * ‖x‖ < j_{d/2}(1)` on `freqCube d lam` whenever
`2 * π * √d * α * lam < j_{d/2}(1)`. -/
theorem norm_mul_le_first_zero {d : ℕ} {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hsmall : 2 * π * √(d : ℝ) * α * lam < Real.besselJOrderZero ((d : ℝ) / 2) 1)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ freqCube d lam) :
    2 * π * α * ‖x‖ < Real.besselJOrderZero ((d : ℝ) / 2) 1 := by
  have hn := norm_le_sqrt_mul_of_mem_freqCube hlam.le hx
  calc 2 * π * α * ‖x‖ ≤ 2 * π * α * (√(d : ℝ) * lam) := by gcongr
    _ = 2 * π * √(d : ℝ) * α * lam := by ring
    _ < Real.besselJOrderZero ((d : ℝ) / 2) 1 := hsmall

/-- Continuous reciprocal `(𝓕 (ballKernel d α) x)⁻¹` on `{x | 2 * π * α * ‖x‖ < j_{d/2}(1)}`,
defined at `x = 0` by its continuous limit `2^(d/2) Γ(d/2 + 1) / ((2π)^(d/2) α^d)`. -/
def ballFourierInvIntegrand (d : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if x = 0 then
    2 ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2 + 1) / ((2 * π) ^ ((d : ℝ) / 2) * α ^ d)
  else
    ‖x‖ ^ ((d : ℝ) / 2) /
      (α ^ ((d : ℝ) / 2) * Real.besselJ ((d : ℝ) / 2) (2 * π * α * ‖x‖))

@[simp]
theorem ballFourierInvIntegrand_zero (d : ℕ) (α : ℝ) :
    ballFourierInvIntegrand d α 0 =
      2 ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2 + 1) / ((2 * π) ^ ((d : ℝ) / 2) * α ^ d) :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

theorem ballFourierInvIntegrand_of_ne_zero {d : ℕ} {α : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ≠ 0) :
    ballFourierInvIntegrand d α x =
      ‖x‖ ^ ((d : ℝ) / 2) /
        (α ^ ((d : ℝ) / 2) * Real.besselJ ((d : ℝ) / 2) (2 * π * α * ‖x‖)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hx

private lemma besselJNormalized_zero {p : ℝ} (hp : -1 < p) :
    Real.besselJNormalized p 0 = 1 := by
  have hprod := Complex.hasProd_besselJNormalized hp 0
  have heq : (fun k : ℕ ↦ 1 - (0 : ℂ) / ((Real.besselJOrderZero p (k + 1) : ℂ) ^ 2)) =
      fun _ ↦ (1 : ℂ) := by ext k; simp
  rw [heq] at hprod
  rw [Real.besselJNormalized_eq_re]
  simpa using congrArg Complex.re (hprod.unique hasProd_one)

/-- For every `x` with `2 * π * α * ‖x‖ < j_{d/2}(1)`, `ballFourierInvIntegrand d α x` admits
the unified Laplace representation `(2π)^{-d/2} α^{-d} ∫_{-∞}^0 exp(-4π² α² ‖x‖² t) G(t) dt`. -/
theorem ballFourierInvIntegrand_eq_laplace {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α)
    {G : ℝ → ℝ}
    (hG_eq : ∀ y : ℝ, |y| < Real.besselJOrderZero ((d : ℝ) / 2) 1 →
      2 ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2 + 1) /
        Real.besselJNormalized ((d : ℝ) / 2) (y ^ 2) =
        ∫ t in Iic (0 : ℝ), Real.exp (-y ^ 2 * t) * G t)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : 2 * π * α * ‖x‖ < Real.besselJOrderZero ((d : ℝ) / 2) 1) :
    ballFourierInvIntegrand d α x =
      ((2 * π) ^ ((d : ℝ) / 2) * α ^ d)⁻¹ *
        ∫ t in Iic (0 : ℝ), Real.exp (-4 * π ^ 2 * α ^ 2 * ‖x‖ ^ 2 * t) * G t := by
  let p : ℝ := (d : ℝ) / 2
  have hp : -1 < p := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp [p]; linarith
  by_cases hx0 : x = 0
  · subst hx0
    have h0 := hG_eq 0 (by simpa using Real.besselJOrderZero_pos hp le_rfl)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_mul,
      Real.exp_zero, one_mul] at h0
    rw [besselJNormalized_zero hp, div_one] at h0
    simp only [ballFourierInvIntegrand, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_mul, Real.exp_zero, one_mul]
    rw [← h0]; ring
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let y : ℝ := 2 * π * α * ‖x‖
    have hy_pos : 0 < y := by positivity
    have hy_sq : -4 * π ^ 2 * α ^ 2 * ‖x‖ ^ 2 = -y ^ 2 := by dsimp [y]; ring
    have hG_y := hG_eq y (by rwa [abs_of_pos hy_pos])
    have hJ := Real.besselJ_eq_rpow_mul_besselJNormalized hp y
    have hJ_pos : 0 < Real.besselJ p y := Real.besselJ_pos_of_pos_of_lt_first_zero hp hy_pos hx
    have hF_pos : 0 < Real.besselJNormalized p (y ^ 2) := by
      have hG_pos := Real.Gamma_pos_of_pos (by linarith : 0 < p + 1)
      have h2_pos := Real.rpow_pos_of_pos (half_pos hy_pos) p
      rw [hJ] at hJ_pos
      exact (mul_pos_iff_of_pos_left (div_pos h2_pos hG_pos)).mp hJ_pos
    have hy_rpow : y ^ p = (2 * π) ^ p * α ^ p * ‖x‖ ^ p := by
      dsimp [y]
      rw [show 2 * π * α * ‖x‖ = (2 * π * α) * ‖x‖ by ring,
        Real.mul_rpow (by positivity) hx_pos.le, Real.mul_rpow (by positivity) hα.le]
    have hα_d : α ^ d = α ^ p * α ^ p := by
      rw [← Real.rpow_natCast α d, ← Real.rpow_add hα]; congr 1; dsimp [p]; ring
    simp only [ballFourierInvIntegrand, hx0, ↓reduceIte, hy_sq, ← hG_y]
    change ‖x‖ ^ p / (α ^ p * Real.besselJ p y) =
      ((2 * π) ^ p * α ^ d)⁻¹ * (2 ^ p * Real.Gamma (p + 1) / Real.besselJNormalized p (y ^ 2))
    rw [hJ, Real.div_rpow hy_pos.le zero_le_two p, hy_rpow, hα_d]
    field_simp [(Real.rpow_pos_of_pos two_pos p).ne',
      (Real.rpow_pos_of_pos (by positivity : 0 < 2 * π) p).ne',
      (Real.rpow_pos_of_pos hα p).ne',
      (Real.Gamma_pos_of_pos (by linarith : 0 < p + 1)).ne', hF_pos.ne']

/-- Pointwise identity `(ballFourierInvIntegrand d α ξ : ℂ) = (𝓕 (ballKernel d α) ξ)⁻¹`
for all `ξ` with `2 * π * α * ‖ξ‖ < j_{d/2}(1)`. -/
theorem ballFourierInvIntegrand_eq_fourier_inv {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α)
    {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : 2 * π * α * ‖ξ‖ < Real.besselJOrderZero ((d : ℝ) / 2) 1) :
    (ballFourierInvIntegrand d α ξ : ℂ) =
      (𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ (ballKernel d α x : ℂ)) ξ)⁻¹ := by
  by_cases hξ0 : ξ = 0
  · subst hξ0
    rw [fourier_ballKernel_zero, volume_real_ball_zero d hα]
    simp only [ballFourierInvIntegrand, ↓reduceIte, ← Complex.ofReal_inv]
    congr 1
    have h2pi : (2 * π) ^ ((d : ℝ) / 2) = 2 ^ ((d : ℝ) / 2) * √π ^ d := by
      rw [Real.mul_rpow zero_le_two Real.pi_pos.le, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast (π ^ ((1 : ℝ) / 2)) d, ← Real.rpow_mul Real.pi_pos.le]
      congr 2; ring
    rw [h2pi]
    field_simp [(Real.rpow_pos_of_pos two_pos _).ne',
      pow_ne_zero d (Real.sqrt_pos.mpr Real.pi_pos).ne',
      pow_ne_zero d hα.ne', (Real.Gamma_pos_of_pos (by positivity)).ne']
  · rw [fourier_ballKernel_ne_zero hd hα hξ0]
    simp only [ballFourierInvIntegrand, hξ0, ↓reduceIte, ← Complex.ofReal_inv, inv_div]

/-! ### 2. One-Dimensional Cosine Sign Lemma and Lemma 2 (`HAlpha_sign`) -/

private lemma integral_cos_half_split {a : ℝ} (r : ℕ) (m : ℕ) (hm : 1 ≤ m) :
    (-1 : ℝ) ^ r *
        ∫ u in ((r : ℝ) / (m : ℝ))..(((r : ℝ) + 1) / (m : ℝ)),
          Real.exp (a * u ^ 2) * Real.cos (π * (m : ℝ) * u) =
      (1 / (m : ℝ)) * ∫ w in (0 : ℝ)..(1 / 2 : ℝ),
        (Real.exp (a * (((r : ℝ) + w) / (m : ℝ)) ^ 2) -
          Real.exp (a * (((r : ℝ) + 1 - w) / (m : ℝ)) ^ 2)) * Real.cos (π * w) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hsub1 : ∫ u in ((r : ℝ) / (m : ℝ))..(((r : ℝ) + 1) / (m : ℝ)),
        Real.exp (a * u ^ 2) * Real.cos (π * (m : ℝ) * u) =
      (1 / (m : ℝ)) * ∫ s in (0 : ℝ)..(1 : ℝ),
        Real.exp (a * (((r : ℝ) + s) / (m : ℝ)) ^ 2) *
          Real.cos (π * (m : ℝ) * (((r : ℝ) + s) / (m : ℝ))) := by
    have h := intervalIntegral.integral_comp_mul_add
      (fun u : ℝ ↦ Real.exp (a * u ^ 2) * Real.cos (π * (m : ℝ) * u))
      (a := (0 : ℝ)) (b := (1 : ℝ)) (c := (1 / (m : ℝ))) (d := (r : ℝ) / (m : ℝ))
      (one_div_ne_zero hm_ne)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one, one_div, inv_inv] at h
    rw [show (m : ℝ)⁻¹ + (r : ℝ) / (m : ℝ) = ((r : ℝ) + 1) / (m : ℝ) by field_simp [hm_ne]; ring]
      at h
    have hmul : ∫ u in ((r : ℝ) / (m : ℝ))..(((r : ℝ) + 1) / (m : ℝ)),
          Real.exp (a * u ^ 2) * Real.cos (π * (m : ℝ) * u) =
        (1 / (m : ℝ)) * ((m : ℝ) * ∫ u in ((r : ℝ) / (m : ℝ))..(((r : ℝ) + 1) / (m : ℝ)),
          Real.exp (a * u ^ 2) * Real.cos (π * (m : ℝ) * u)) := by
      rw [one_div, ← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul]
    rw [hmul, ← h]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [show (m : ℝ)⁻¹ * s + (r : ℝ) / (m : ℝ) = ((r : ℝ) + s) / (m : ℝ) by
      field_simp [hm_ne]; ring]
  have hcos_shift : ∀ s : ℝ,
      Real.cos (π * (m : ℝ) * (((r : ℝ) + s) / (m : ℝ))) =
        (-1 : ℝ) ^ r * Real.cos (π * s) := fun s ↦ by
    rw [show π * (m : ℝ) * (((r : ℝ) + s) / (m : ℝ)) = π * s + (r : ℕ) * π by
        field_simp [hm_ne]; ring,
      Real.cos_add_nat_mul_pi, mul_comm]
  have hsplit_half : ∫ s in (0 : ℝ)..(1 : ℝ),
        Real.exp (a * (((r : ℝ) + s) / (m : ℝ)) ^ 2) * Real.cos (π * s) =
      ∫ w in (0 : ℝ)..(1 / 2 : ℝ),
        (Real.exp (a * (((r : ℝ) + w) / (m : ℝ)) ^ 2) -
          Real.exp (a * (((r : ℝ) + 1 - w) / (m : ℝ)) ^ 2)) * Real.cos (π * w) := by
    have hint1 : IntervalIntegrable
        (fun s : ℝ ↦ Real.exp (a * (((r : ℝ) + s) / (m : ℝ)) ^ 2) * Real.cos (π * s))
        volume 0 (1 / 2) := (by fun_prop : Continuous _).intervalIntegrable 0 (1 / 2)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1
      ((by fun_prop : Continuous _).intervalIntegrable (1 / 2) 1)]
    have hrefl : ∫ s in (1 / 2 : ℝ)..(1 : ℝ),
          Real.exp (a * (((r : ℝ) + s) / (m : ℝ)) ^ 2) * Real.cos (π * s) =
        ∫ w in (0 : ℝ)..(1 / 2 : ℝ),
          -(Real.exp (a * (((r : ℝ) + 1 - w) / (m : ℝ)) ^ 2) * Real.cos (π * w)) := by
      have h := intervalIntegral.integral_comp_sub_left
        (fun s : ℝ ↦ Real.exp (a * (((r : ℝ) + s) / (m : ℝ)) ^ 2) * Real.cos (π * s)) (1 : ℝ)
        (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
      norm_num at h; rw [← h]
      refine intervalIntegral.integral_congr fun w _ ↦ ?_
      rw [show π * (1 - w) = π - π * w by ring, Real.cos_pi_sub]; ring_nf
    rw [hrefl, ← intervalIntegral.integral_add hint1
      ((by fun_prop : Continuous _).intervalIntegrable 0 (1 / 2))]
    refine intervalIntegral.integral_congr fun w _ ↦ by ring
  rw [hsub1]; simp_rw [hcos_shift]
  rw [← mul_assoc, mul_comm ((-1 : ℝ) ^ r) (1 / (m : ℝ)), mul_assoc,
    ← intervalIntegral.integral_const_mul]
  have hsign_sq : ∀ s : ℝ,
      (-1 : ℝ) ^ r * (Real.exp (a * (((r : ℝ) + s) / (m : ℝ)) ^ 2) *
        ((-1 : ℝ) ^ r * Real.cos (π * s))) =
      Real.exp (a * (((r : ℝ) + s) / (m : ℝ)) ^ 2) * Real.cos (π * s) := fun s ↦ by
    have hr2 : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    linear_combination (Real.exp (a * (((r : ℝ) + s) / (m : ℝ)) ^ 2) * Real.cos (π * s)) * hr2
  simp_rw [hsign_sq]; rw [hsplit_half]

private lemma exp_sq_diff_nonneg_and_mono {a y₁ y₂ h : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y₁)
    (hy12 : y₁ ≤ y₂) (hh : 0 ≤ h) :
    0 ≤ Real.exp (a * (y₁ + h) ^ 2) - Real.exp (a * y₁ ^ 2) ∧
      Real.exp (a * (y₁ + h) ^ 2) - Real.exp (a * y₁ ^ 2) ≤
        Real.exp (a * (y₂ + h) ^ 2) - Real.exp (a * y₂ ^ 2) := by
  have hftc : ∀ y : ℝ, Real.exp (a * (y + h) ^ 2) - Real.exp (a * y ^ 2) =
      ∫ τ in (0 : ℝ)..h, 2 * a * (y + τ) * Real.exp (a * (y + τ) ^ 2) := fun y ↦ by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun τ : ℝ ↦ Real.exp (a * (y + τ) ^ 2))
      (f' := fun τ : ℝ ↦ 2 * a * (y + τ) * Real.exp (a * (y + τ) ^ 2))
      (fun τ _ ↦ by
        have hd1 : HasDerivAt (fun s : ℝ ↦ y + s) 1 τ := (hasDerivAt_id' τ).const_add y
        have hd2 : HasDerivAt (fun s : ℝ ↦ a * (y + s) ^ 2) (2 * a * (y + τ)) τ := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using (hd1.pow 2).const_mul a
        simpa [mul_comm] using hd2.exp)
      ((by fun_prop : Continuous _).intervalIntegrable 0 h)
    simpa using h.symm
  rw [hftc y₁, hftc y₂]
  refine ⟨intervalIntegral.integral_nonneg hh fun τ hτ ↦ by have := hτ.1; positivity, ?_⟩
  refine intervalIntegral.integral_mono_on hh
    ((by fun_prop : Continuous _).intervalIntegrable 0 h)
    ((by fun_prop : Continuous _).intervalIntegrable 0 h) fun τ hτ ↦ ?_
  have hτ0 : 0 ≤ τ := hτ.1
  have hsq : (y₁ + τ) ^ 2 ≤ (y₂ + τ) ^ 2 := by nlinarith
  exact mul_le_mul (by nlinarith)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsq ha)) (Real.exp_pos _).le (by nlinarith)

private lemma alternating_sum_nonneg_of_monotone {d : ℕ → ℝ} (hd0 : 0 ≤ d 0)
    (hd_mono : ∀ r : ℕ, d r ≤ d (r + 1)) :
    ∀ m : ℕ, 0 ≤ (-1 : ℝ) ^ (m + 1) * ∑ r ∈ Finset.range m, (-1 : ℝ) ^ r * d r
  | 0 => by simp
  | 1 => by simpa using hd0
  | m + 2 => by
    have ih := alternating_sum_nonneg_of_monotone hd0 hd_mono m
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : (-1 : ℝ) ^ (m + 2 + 1) = (-1 : ℝ) ^ (m + 1) := by
      rw [show m + 2 + 1 = (m + 1) + 2 from by omega, pow_add, neg_one_sq, mul_one]
    have h2 : (-1 : ℝ) ^ (m + 2 + 1) * (-1 : ℝ) ^ m = -1 := by
      rw [h1, ← pow_add, show m + 1 + m = 2 * m + 1 from by omega, pow_add, pow_mul,
        neg_one_sq, one_pow, pow_one, one_mul]
    have h3 : (-1 : ℝ) ^ (m + 2 + 1) * (-1 : ℝ) ^ (m + 1) = 1 := by
      rw [h1, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hstep : (-1 : ℝ) ^ (m + 2 + 1) *
          ((∑ r ∈ Finset.range m, (-1 : ℝ) ^ r * d r) + (-1 : ℝ) ^ m * d m +
            (-1 : ℝ) ^ (m + 1) * d (m + 1)) =
        (-1 : ℝ) ^ (m + 1) * (∑ r ∈ Finset.range m, (-1 : ℝ) ^ r * d r) +
          (d (m + 1) - d m) := by
      calc _ = (-1 : ℝ) ^ (m + 1) * (∑ r ∈ Finset.range m, (-1 : ℝ) ^ r * d r) +
              ((-1 : ℝ) ^ (m + 2 + 1) * (-1 : ℝ) ^ m) * d m +
              ((-1 : ℝ) ^ (m + 2 + 1) * (-1 : ℝ) ^ (m + 1)) * d (m + 1) := by rw [h1]; ring
        _ = _ := by rw [h2, h3]; ring
    rw [hstep]; exact add_nonneg ih (sub_nonneg.mpr (hd_mono m))

/-- **One-dimensional convex-even cosine sign lemma**: for `lam > 0`, `b ≥ 0`, and `k : ℤ`,
`(-1)^k ∫_{-lam}^{lam} exp(b v²) cos(π k v / lam) dv ≥ 0`. -/
private lemma oneDim_cos_sign {lam b : ℝ} (hlam : 0 < lam) (hb : 0 ≤ b) (k : ℤ) :
    0 ≤ (-1 : ℝ) ^ k *
      ∫ v in (-lam)..lam, Real.exp (b * v ^ 2) * Real.cos (π * (k : ℝ) * v / lam) := by
  have heven : ∫ v in (-lam)..lam, Real.exp (b * v ^ 2) * Real.cos (π * (k : ℝ) * v / lam) =
      2 * lam * ∫ u in (0 : ℝ)..(1 : ℝ),
        Real.exp ((b * lam ^ 2) * u ^ 2) * Real.cos (π * (k : ℝ) * u) := by
    have h0 : ∫ v in (-lam)..(0 : ℝ), Real.exp (b * v ^ 2) * Real.cos (π * (k : ℝ) * v / lam) =
        ∫ v in (0 : ℝ)..lam, Real.exp (b * v ^ 2) * Real.cos (π * (k : ℝ) * v / lam) := by
      have h := intervalIntegral.integral_comp_neg
        (fun v : ℝ ↦ Real.exp (b * v ^ 2) * Real.cos (π * (k : ℝ) * v / lam))
        (a := (-lam)) (b := (0 : ℝ))
      simp only [neg_zero, neg_neg] at h; rw [← h]
      refine intervalIntegral.integral_congr fun v _ ↦ ?_
      rw [neg_sq, show π * (k : ℝ) * -v / lam = -(π * (k : ℝ) * v / lam) by ring, Real.cos_neg]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) (-lam) 0)
      ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) 0 lam), h0, ← two_mul]
    have hscale := intervalIntegral.integral_comp_mul_left
      (fun v : ℝ ↦ Real.exp (b * v ^ 2) * Real.cos (π * (k : ℝ) * v / lam)) hlam.ne'
      (a := (0 : ℝ)) (b := (1 : ℝ))
    simp only [smul_eq_mul, mul_zero, mul_one] at hscale
    have hmul : 2 * ∫ v in (0 : ℝ)..lam, Real.exp (b * v ^ 2) * Real.cos (π * (k : ℝ) * v / lam) =
        2 * lam * (lam⁻¹ * ∫ v in (0 : ℝ)..lam,
          Real.exp (b * v ^ 2) * Real.cos (π * (k : ℝ) * v / lam)) := by
      rw [mul_assoc 2 lam, ← mul_assoc lam, mul_inv_cancel₀ hlam.ne', one_mul]
    rw [hmul, ← hscale]
    congr 1
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [show π * (k : ℝ) * (lam * u) / lam = π * (k : ℝ) * u by field_simp [hlam.ne']]; ring_nf
  rw [heven, ← mul_assoc, mul_comm ((-1 : ℝ) ^ k) (2 * lam), mul_assoc]
  refine mul_nonneg (by positivity) ?_
  let a : ℝ := b * lam ^ 2
  have ha : 0 ≤ a := by positivity
  let m : ℕ := k.natAbs
  have hm_sign : (-1 : ℝ) ^ k = (-1 : ℝ) ^ m := by
    rcases Int.natAbs_eq k with hk | hk
    · rw [hk, zpow_natCast]
    · rw [hk, zpow_neg, zpow_natCast]
      change ((-1 : ℝ) ^ m)⁻¹ = (-1 : ℝ) ^ m
      obtain ⟨r, hr⟩ | ⟨r, hr⟩ := Nat.even_or_odd m
      · rw [hr, ← two_mul, pow_mul, neg_one_sq, one_pow, inv_one]
      · rw [hr, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, inv_neg, inv_one]
  have hcos_abs : ∀ u : ℝ, Real.cos (π * (k : ℝ) * u) = Real.cos (π * (m : ℝ) * u) := fun u ↦ by
    rcases Int.natAbs_eq k with hk | hk
    · have hk' : (k : ℝ) = (m : ℝ) := congrArg Int.cast hk
      rw [hk']
    · have hk' : (k : ℝ) = -(m : ℝ) := by rw [hk, Int.cast_neg]; rfl
      rw [hk', show π * -(m : ℝ) * u = -(π * (m : ℝ) * u) by ring, Real.cos_neg]
  rw [hm_sign]; simp_rw [hcos_abs]
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · rw [hm0]
    simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one]
    exact intervalIntegral.integral_nonneg zero_le_one fun u _ ↦ (Real.exp_pos _).le
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    let d_seq : ℕ → ℝ := fun r ↦
      (1 / (m : ℝ)) * ∫ w in (0 : ℝ)..(1 / 2 : ℝ),
        (Real.exp (a * (((r : ℝ) + 1 - w) / (m : ℝ)) ^ 2) -
          Real.exp (a * (((r : ℝ) + w) / (m : ℝ)) ^ 2)) * Real.cos (π * w)
    have hd_nonneg : ∀ r : ℕ, 0 ≤ d_seq r := fun r ↦ by
      dsimp [d_seq]
      refine mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg (by norm_num) fun w hw ↦ ?_)
      have hcos : 0 ≤ Real.cos (π * w) := Real.cos_nonneg_of_mem_Icc
        ⟨by nlinarith [hw.1, Real.pi_pos], by nlinarith [hw.2, Real.pi_pos]⟩
      have harg_le : (((r : ℝ) + w) / (m : ℝ)) ^ 2 ≤ (((r : ℝ) + 1 - w) / (m : ℝ)) ^ 2 := by
        have h1 : 0 ≤ ((r : ℝ) + w) / (m : ℝ) := by have := hw.1; positivity
        have h2 : ((r : ℝ) + w) / (m : ℝ) ≤ ((r : ℝ) + 1 - w) / (m : ℝ) :=
          div_le_div_of_nonneg_right (by linarith [hw.2]) hm_pos.le
        nlinarith
      exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left harg_le ha))) hcos
    have hd_mono : ∀ r : ℕ, d_seq r ≤ d_seq (r + 1) := fun r ↦ by
      dsimp [d_seq]
      refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by norm_num)
        ((by fun_prop : Continuous _).intervalIntegrable 0 (1 / 2))
        ((by fun_prop : Continuous _).intervalIntegrable 0 (1 / 2)) fun w hw ↦ ?_) (by positivity)
      have hcos : 0 ≤ Real.cos (π * w) := Real.cos_nonneg_of_mem_Icc
        ⟨by nlinarith [hw.1, Real.pi_pos], by nlinarith [hw.2, Real.pi_pos]⟩
      have hstep := exp_sq_diff_nonneg_and_mono ha
        (y₁ := ((r : ℝ) + w) / (m : ℝ)) (y₂ := (((r + 1 : ℕ) : ℝ) + w) / (m : ℝ))
        (h := (1 - 2 * w) / (m : ℝ)) (by have := hw.1; positivity)
        (div_le_div_of_nonneg_right (by push_cast; linarith) hm_pos.le)
        (div_nonneg (by linarith [hw.2]) hm_pos.le)
      rw [show ((r : ℝ) + w) / (m : ℝ) + (1 - 2 * w) / (m : ℝ) =
            ((r : ℝ) + 1 - w) / (m : ℝ) by ring,
        show (((r + 1 : ℕ) : ℝ) + w) / (m : ℝ) + (1 - 2 * w) / (m : ℝ) =
          (((r + 1 : ℕ) : ℝ) + 1 - w) / (m : ℝ) by push_cast; ring] at hstep
      exact mul_le_mul_of_nonneg_right hstep.2 hcos
    have hpart : ∫ u in (0 : ℝ)..(1 : ℝ),
          Real.exp (a * u ^ 2) * Real.cos (π * (m : ℝ) * u) =
        ∑ r ∈ Finset.range m, ∫ u in ((r : ℝ) / (m : ℝ))..(((r : ℝ) + 1) / (m : ℝ)),
          Real.exp (a * u ^ 2) * Real.cos (π * (m : ℝ) * u) := by
      have hsum := intervalIntegral.sum_integral_adjacent_intervals
        (f := fun u : ℝ ↦ Real.exp (a * u ^ 2) * Real.cos (π * (m : ℝ) * u))
        (a := fun r : ℕ ↦ (r : ℝ) / (m : ℝ)) (n := m)
        (fun k _ ↦ (by fun_prop : Continuous _).intervalIntegrable (μ := volume) _ _)
      simpa [div_self hm_ne] using hsum.symm
    rw [hpart, Finset.mul_sum]
    have hterm : ∀ r ∈ Finset.range m,
        (-1 : ℝ) ^ m * ∫ u in ((r : ℝ) / (m : ℝ))..(((r : ℝ) + 1) / (m : ℝ)),
          Real.exp (a * u ^ 2) * Real.cos (π * (m : ℝ) * u) =
        (-1 : ℝ) ^ (m + 1) * ((-1 : ℝ) ^ r * d_seq r) := fun r _ ↦ by
      have hc := integral_cos_half_split (a := a) r m hm
      have hd_neg : (1 / (m : ℝ)) * ∫ w in (0 : ℝ)..(1 / 2 : ℝ),
            (Real.exp (a * (((r : ℝ) + w) / (m : ℝ)) ^ 2) -
              Real.exp (a * (((r : ℝ) + 1 - w) / (m : ℝ)) ^ 2)) * Real.cos (π * w) =
          -d_seq r := by
        dsimp [d_seq]; rw [← mul_neg, ← intervalIntegral.integral_neg]
        congr 1; refine intervalIntegral.integral_congr fun w _ ↦ by ring
      have hr2 : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      calc (-1 : ℝ) ^ m * ∫ u in ((r : ℝ) / (m : ℝ))..(((r : ℝ) + 1) / (m : ℝ)),
              Real.exp (a * u ^ 2) * Real.cos (π * (m : ℝ) * u)
          = (-1 : ℝ) ^ m * ((-1 : ℝ) ^ r * ((-1 : ℝ) ^ r *
              ∫ u in ((r : ℝ) / (m : ℝ))..(((r : ℝ) + 1) / (m : ℝ)),
                Real.exp (a * u ^ 2) * Real.cos (π * (m : ℝ) * u))) := by
              rw [← mul_assoc ((-1 : ℝ) ^ r), hr2, one_mul]
        _ = (-1 : ℝ) ^ (m + 1) * ((-1 : ℝ) ^ r * d_seq r) := by rw [hc, hd_neg, pow_succ]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    exact alternating_sum_nonneg_of_monotone (hd_nonneg 0) hd_mono m

/-- Fourier coefficients `H_α(n)` of `(𝓕 (ballKernel d α))⁻¹` on `[-lam, lam]^d`. -/
@[expose] def HAlpha (d : ℕ) (α lam : ℝ) (n : Fin d → ℤ) : ℂ :=
  ((1 / (2 * lam)) ^ d : ℂ) *
    ∫ x in freqCube d lam,
      (ballFourierInvIntegrand d α x : ℂ) *
        Real.fourierChar (-⟪WithLp.toLp 2 (fun j : Fin d ↦ (n j : ℝ) / (2 * lam)), x⟫)

theorem HAlpha_def (d : ℕ) (α lam : ℝ) (n : Fin d → ℤ) :
    HAlpha d α lam n =
      ((1 / (2 * lam)) ^ d : ℂ) *
        ∫ x in freqCube d lam,
          (ballFourierInvIntegrand d α x : ℂ) *
            Real.fourierChar (-⟪WithLp.toLp 2 (fun j : Fin d ↦ (n j : ℝ) / (2 * lam)), x⟫) :=
  rfl

/-- **Lemma 2** (`Reconstruction_theorems_v4.tex`, Section 4): for `1 ≤ d`, `0 < α`, `0 < lam`,
and `2 * π * √d * α * lam < j_{d/2}(1)`, the Fourier coefficients `HAlpha d α lam n` alternate in
sign: `HAlpha d α lam n = (-1)^(∑ j, n j) * ‖HAlpha d α lam n‖`. -/
theorem HAlpha_sign {d : ℕ} (hd : 1 ≤ d) {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hsmall : 2 * π * √(d : ℝ) * α * lam < Real.besselJOrderZero ((d : ℝ) / 2) 1)
    (n : Fin d → ℤ) :
    HAlpha d α lam n = ((-1 : ℂ) ^ (∑ j : Fin d, n j)) * (‖HAlpha d α lam n‖ : ℂ) := by
  let p : ℝ := (d : ℝ) / 2
  have hp : -1 < p := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp [p]; linarith
  obtain ⟨G, hG_meas, hG_nn, _, _, hG_int_on, hG_eq⟩ := exists_laplace_besselJNormalized_inv hp
  let R_max : ℝ := 2 * π * √(d : ℝ) * α * lam
  have hG_R : IntegrableOn (fun t : ℝ ↦ Real.exp (-R_max ^ 2 * t) * G t) (Iic (0 : ℝ)) :=
    hG_int_on R_max (by rw [abs_of_pos (by dsimp [R_max]; positivity)]; exact hsmall)
  let c_scale : ℝ := ((2 * π) ^ p * α ^ d)⁻¹
  let Φ_1d : Fin d → ℝ → ℝ → ℂ := fun j t v ↦
    ((Real.exp (-4 * π ^ 2 * α ^ 2 * v ^ 2 * t) : ℝ) : ℂ) *
      Real.fourierChar (-(((n j : ℝ) / (2 * lam)) * v))
  have h_1d_eval : ∀ (j : Fin d) (t : ℝ),
      (∫ v in Icc (-lam) lam, Φ_1d j t v) =
        ((∫ v in (-lam)..lam, Real.exp (-4 * π ^ 2 * α ^ 2 * v ^ 2 * t) *
          Real.cos (π * (n j : ℝ) * v / lam) : ℝ) : ℂ) := fun j t ↦ by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have hsplit_fun : (fun v : ℝ ↦ Φ_1d j t v) =
        fun v : ℝ ↦
          ((Real.exp (-4 * π ^ 2 * α ^ 2 * v ^ 2 * t) *
            Real.cos (π * (n j : ℝ) * v / lam) : ℝ) : ℂ) +
          (((Real.exp (-4 * π ^ 2 * α ^ 2 * v ^ 2 * t) *
            Real.sin (π * (n j : ℝ) * v / lam) : ℝ) : ℂ) * (-Complex.I)) := by
      ext v; dsimp [Φ_1d]
      rw [Real.fourierChar_apply,
        show 2 * π * -((n j : ℝ) / (2 * lam) * v) = -(π * (n j : ℝ) * v / lam) by
          field_simp [hlam.ne'],
        Complex.ofReal_neg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring
    have hodd : ∫ v in (-lam)..lam,
        Real.exp (-4 * π ^ 2 * α ^ 2 * v ^ 2 * t) * Real.sin (π * (n j : ℝ) * v / lam) = 0 := by
      have h0 : ∫ v in (-lam)..(0 : ℝ),
            Real.exp (-4 * π ^ 2 * α ^ 2 * v ^ 2 * t) * Real.sin (π * (n j : ℝ) * v / lam) =
          -(∫ v in (0 : ℝ)..lam,
            Real.exp (-4 * π ^ 2 * α ^ 2 * v ^ 2 * t) * Real.sin (π * (n j : ℝ) * v / lam)) := by
        have h := intervalIntegral.integral_comp_neg
          (fun v : ℝ ↦ Real.exp (-4 * π ^ 2 * α ^ 2 * v ^ 2 * t) *
            Real.sin (π * (n j : ℝ) * v / lam)) (a := (-lam)) (b := (0 : ℝ))
        simp only [neg_zero, neg_neg] at h; rw [← h, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun v _ ↦ ?_
        rw [neg_sq, show π * (n j : ℝ) * -v / lam = -(π * (n j : ℝ) * v / lam) by ring,
          Real.sin_neg]; ring
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((by fun_prop : Continuous _).intervalIntegrable (-lam) 0)
        ((by fun_prop : Continuous _).intervalIntegrable 0 lam), h0, neg_add_cancel]
    rw [hsplit_fun, intervalIntegral.integral_add
        ((by fun_prop : Continuous _).intervalIntegrable (-lam) lam)
        ((by fun_prop : Continuous _).intervalIntegrable (-lam) lam),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal, hodd, Complex.ofReal_zero, zero_mul, add_zero]
  have h_cube_factor : ∀ t : ℝ,
      (∫ x in freqCube d lam,
        ((Real.exp (-4 * π ^ 2 * α ^ 2 * ‖x‖ ^ 2 * t) : ℝ) : ℂ) *
          Real.fourierChar (-⟪WithLp.toLp 2 (fun j : Fin d ↦ (n j : ℝ) / (2 * lam)), x⟫)) =
      ∏ j : Fin d, ((∫ v in (-lam)..lam, Real.exp (-4 * π ^ 2 * α ^ 2 * v ^ 2 * t) *
        Real.cos (π * (n j : ℝ) * v / lam) : ℝ) : ℂ) := fun t ↦ by
    have hpre : (∫ x in freqCube d lam,
        ((Real.exp (-4 * π ^ 2 * α ^ 2 * ‖x‖ ^ 2 * t) : ℝ) : ℂ) *
          Real.fourierChar (-⟪WithLp.toLp 2 (fun j : Fin d ↦ (n j : ℝ) / (2 * lam)), x⟫)) =
      ∫ u : Fin d → ℝ in Set.univ.pi (fun _ : Fin d ↦ Icc (-lam) lam),
        ∏ j : Fin d, Φ_1d j t (u j) := by
      rw [← (PiLp.volume_preserving_toLp (Fin d)).setIntegral_preimage_emb
        ((PiLp.continuousLinearEquiv 2 ℝ
          (fun _ : Fin d ↦ ℝ)).symm.toHomeomorph.isOpenEmbedding.measurableEmbedding),
        toLp_preimage_freqCube]
      refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun u _ ↦ ?_
      dsimp [Φ_1d]
      rw [show ‖WithLp.toLp 2 u‖ ^ 2 = ∑ j : Fin d, (u j) ^ 2 by
          rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs],
        show ⟪WithLp.toLp 2 (fun j : Fin d ↦ (n j : ℝ) / (2 * lam)), WithLp.toLp 2 u⟫ =
          ∑ j : Fin d, ((n j : ℝ) / (2 * lam)) * u j by simp [PiLp.inner_apply, mul_comm]]
      simp only [Real.fourierChar_apply, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul,
        Real.exp_sum, Complex.ofReal_sum, Complex.exp_sum, Complex.ofReal_prod,
        Finset.prod_mul_distrib]
    rw [hpre]
    change ∫ u : Fin d → ℝ in Set.univ.pi (fun _ : Fin d ↦ Icc (-lam) lam),
      ∏ j : Fin d, Φ_1d j t (u j) ∂(Measure.pi fun _ : Fin d ↦ volume) = _
    rw [Measure.restrict_pi_pi, MeasureTheory.integral_fintype_prod_eq_prod]
    exact Finset.prod_congr rfl fun j _ ↦ h_1d_eval j t
  let μ_x : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (freqCube d lam)
  let μ_t : Measure ℝ := volume.restrict (Iic (0 : ℝ))
  have hfreq_fin : μ_x univ < ⊤ := by
    dsimp [μ_x]
    rw [Measure.restrict_apply_univ,
      ← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
        (measurableSet_freqCube d lam).nullMeasurableSet, toLp_preimage_freqCube, volume_pi_pi]
    exact ENNReal.prod_lt_top fun _ _ ↦ by simp [Real.volume_Icc]
  have : IsFiniteMeasure μ_x := ⟨hfreq_fin⟩
  let F_joint : EuclideanSpace ℝ (Fin d) × ℝ → ℂ := fun q ↦
    ((Real.exp (-4 * π ^ 2 * α ^ 2 * ‖q.1‖ ^ 2 * q.2) * G q.2 : ℝ) : ℂ) *
      Real.fourierChar (-⟪WithLp.toLp 2 (fun j : Fin d ↦ (n j : ℝ) / (2 * lam)), q.1⟫)
  have hc2 : Continuous fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      (Real.fourierChar (-⟪WithLp.toLp 2 (fun j : Fin d ↦ (n j : ℝ) / (2 * lam)), q.1⟫) : ℂ) :=
    continuous_induced_dom.comp (Real.continuous_fourierChar.comp (by fun_prop))
  have hmem_prod : ∀ᵐ q ∂(μ_x.prod μ_t), q ∈ freqCube d lam ×ˢ Iic (0 : ℝ) := by
    dsimp [μ_x, μ_t]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem ((measurableSet_freqCube d lam).prod measurableSet_Iic)
  have hF_joint_int : Integrable F_joint (μ_x.prod μ_t) := by
    refine (hG_R.integrable.comp_snd (μ := μ_x)).mono' (Measurable.aestronglyMeasurable ?_) ?_
    · exact (Complex.measurable_ofReal.comp
        ((Real.measurable_exp.comp
          ((continuous_const.mul (continuous_norm.comp continuous_fst |>.pow 2)).mul
            continuous_snd).measurable).mul
          (hG_meas.comp measurable_snd))).mul hc2.measurable
    · filter_upwards [hmem_prod] with q hq
      have hsq_le : ‖q.1‖ ^ 2 ≤ (√(d : ℝ) * lam) ^ 2 := by
        have := norm_le_sqrt_mul_of_mem_freqCube hlam.le hq.1
        nlinarith [norm_nonneg q.1, Real.sqrt_nonneg (d : ℝ)]
      have hexp_le : -4 * π ^ 2 * α ^ 2 * ‖q.1‖ ^ 2 * q.2 ≤ -R_max ^ 2 * q.2 := by
        have hcoeff : 4 * π ^ 2 * α ^ 2 * ‖q.1‖ ^ 2 ≤ R_max ^ 2 := by
          rw [show R_max ^ 2 = 4 * π ^ 2 * α ^ 2 * (√(d : ℝ) * lam) ^ 2 by dsimp [R_max]; ring]
          exact mul_le_mul_of_nonneg_left hsq_le (by positivity)
        have : q.2 ≤ 0 := hq.2; nlinarith
      dsimp [F_joint]
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hG_nn q.2))]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_le) (hG_nn q.2)
  have hH_laplace : HAlpha d α lam n =
      ((1 / (2 * lam)) ^ d * c_scale : ℂ) *
        ∫ t in Iic (0 : ℝ),
          ((G t * ∏ j : Fin d, ∫ v in (-lam)..lam,
            Real.exp (-4 * π ^ 2 * α ^ 2 * v ^ 2 * t) *
              Real.cos (π * (n j : ℝ) * v / lam) : ℝ) : ℂ) := by
    rw [HAlpha_def]
    have hinner_x : ∀ x ∈ freqCube d lam,
        (ballFourierInvIntegrand d α x : ℂ) *
          Real.fourierChar (-⟪WithLp.toLp 2 (fun j : Fin d ↦ (n j : ℝ) / (2 * lam)), x⟫) =
        (c_scale : ℂ) * ∫ t in Iic (0 : ℝ), F_joint (x, t) := fun x hx ↦ by
      rw [ballFourierInvIntegrand_eq_laplace hd hα hG_eq (norm_mul_le_first_zero hα hlam hsmall hx),
        Complex.ofReal_mul, mul_assoc]
      congr 1
      dsimp [F_joint]
      rw [← integral_complex_ofReal, ← integral_mul_const]
    rw [setIntegral_congr_fun (measurableSet_freqCube d lam) hinner_x, integral_const_mul,
      ← mul_assoc]
    congr 1
    rw [integral_integral_swap hF_joint_int]
    refine setIntegral_congr_fun measurableSet_Iic fun t _ ↦ ?_
    have hpull : (∫ x in freqCube d lam, F_joint (x, t)) =
        (G t : ℂ) * ∫ x in freqCube d lam,
          ((Real.exp (-4 * π ^ 2 * α ^ 2 * ‖x‖ ^ 2 * t) : ℝ) : ℂ) *
            Real.fourierChar (-⟪WithLp.toLp 2 (fun j : Fin d ↦ (n j : ℝ) / (2 * lam)), x⟫) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_freqCube d lam) fun x _ ↦ ?_
      dsimp [F_joint]; rw [Complex.ofReal_mul]; ring
    rw [hpull, h_cube_factor t, Complex.ofReal_mul, Complex.ofReal_prod]
  let S_real : ℝ :=
    ((1 / (2 * lam)) ^ d * c_scale) *
      ∫ t in Iic (0 : ℝ),
        (-1 : ℝ) ^ (∑ j : Fin d, n j) *
          (G t * ∏ j : Fin d, ∫ v in (-lam)..lam,
            Real.exp (-4 * π ^ 2 * α ^ 2 * v ^ 2 * t) *
              Real.cos (π * (n j : ℝ) * v / lam))
  have hzpow_sum : ∀ s : Finset (Fin d),
      (-1 : ℝ) ^ (∑ j ∈ s, n j) = ∏ j ∈ s, (-1 : ℝ) ^ (n j) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha,
        zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ih]
  have hS_nonneg : 0 ≤ S_real := by
    dsimp [S_real]
    refine mul_nonneg (by dsimp [c_scale]; positivity)
      (setIntegral_nonneg measurableSet_Iic fun t (ht : t ≤ 0) ↦ ?_)
    have hnonpos : -4 * π ^ 2 * α ^ 2 ≤ 0 := by
      have hpos : 0 ≤ 4 * π ^ 2 * α ^ 2 := by positivity
      linarith
    have hprod_nn : 0 ≤ ∏ j : Fin d, ((-1 : ℝ) ^ (n j) * ∫ v in (-lam)..lam,
        Real.exp (-4 * π ^ 2 * α ^ 2 * v ^ 2 * t) *
          Real.cos (π * (n j : ℝ) * v / lam)) := by
      refine Finset.prod_nonneg fun j _ ↦ ?_
      have h1 := oneDim_cos_sign hlam (mul_nonneg_of_nonpos_of_nonpos hnonpos ht) (n j)
      have h1_eq : ∫ v in (-lam)..lam,
          Real.exp (-4 * π ^ 2 * α ^ 2 * t * v ^ 2) * Real.cos (π * (n j : ℝ) * v / lam) =
        ∫ v in (-lam)..lam,
          Real.exp (-4 * π ^ 2 * α ^ 2 * v ^ 2 * t) * Real.cos (π * (n j : ℝ) * v / lam) :=
        intervalIntegral.integral_congr fun v _ ↦ by ring_nf
      rwa [h1_eq] at h1
    calc (-1 : ℝ) ^ (∑ j : Fin d, n j) *
          (G t * ∏ j : Fin d, ∫ v in (-lam)..lam,
            Real.exp (-4 * π ^ 2 * α ^ 2 * v ^ 2 * t) *
              Real.cos (π * (n j : ℝ) * v / lam))
        = G t * ∏ j : Fin d, ((-1 : ℝ) ^ (n j) * ∫ v in (-lam)..lam,
            Real.exp (-4 * π ^ 2 * α ^ 2 * v ^ 2 * t) *
              Real.cos (π * (n j : ℝ) * v / lam)) := by
          rw [hzpow_sum Finset.univ, mul_left_comm, ← Finset.prod_mul_distrib]
      _ ≥ 0 := mul_nonneg (hG_nn t) hprod_nn
  have hsign_H : ((-1 : ℂ) ^ (∑ j : Fin d, n j)) * HAlpha d α lam n = (S_real : ℂ) := by
    rw [hH_laplace]; dsimp [S_real]
    rw [Complex.ofReal_mul, ← integral_complex_ofReal, mul_left_comm,
      ← integral_const_mul ((-1 : ℂ) ^ (∑ j : Fin d, n j))]
    congr 1
    · push_cast; ring
    · refine setIntegral_congr_fun measurableSet_Iic fun t _ ↦ ?_
      simp only [Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_neg, Complex.ofReal_one]
  have hnorm_H : ‖HAlpha d α lam n‖ = S_real := by
    have h1 := congrArg norm hsign_H
    rwa [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hS_nonneg] at h1
  rw [hnorm_H, ← hsign_H, ← mul_assoc, neg_one_zpow_add_self, one_mul]

end Papers.arxiv_2210_10029

end
