module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lautzenheiser, "A Note on Fourier
   Eigenfunctions in Four Dimensions", arXiv:2208.14534, https://arxiv.org/abs/2208.14534.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14534.QuasiModularPairing

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.MDifferentiable
import Papers.arxiv_2208_14534.QuasiModularContour

/-!
# Tempered-Distribution $-1$ Fourier Eigenfunction Theorem for $b$ and $f_-$

This module establishes the strip decay estimates and contour deformations for the quasi-modular
Gaussian pairing representation constructed in `QuasiModularPairing`, and proves that both
`bTemperedDist` and `fMinusTemperedDist` are $-1$ eigenfunctions of the Fourier transform on
$\mathcal{S}'(\mathbb{R}^4, \mathbb{C})$, under standard Lean axioms.

## Main declarations

* `bDist_fourier_eq_neg`: Schwartz-pairing identity `bDist (𝓕 ψ) = -bDist ψ`.
* `fourier_bTemperedDist`: the $-1$ Fourier eigenfunction theorem $\widehat{b} = -b$ in
  $\mathcal{S}'(\mathbb{R}^4, \mathbb{C})$.
* `fourier_fMinusTemperedDist`: the $-1$ Fourier eigenfunction theorem $\widehat{f_-} = -f_-$ in
  $\mathcal{S}'(\mathbb{R}^4, \mathbb{C})$.

## Source correspondence

Formalizes the $-1$ Fourier eigenfunction identity $\widehat{b} = -b$ of Section 3
(`modularv4.tex`, `arXiv:2208.14534`) for $d = 4$ and $\phi = E_2$, stated rigorously in the
space of tempered distributions $\mathcal{S}'(\mathbb{R}^4, \mathbb{C})$ because of the $r^{-2}$
origin singularity of $b$.

## Formalization notes

See `README.md#formalization-notes` (Section 3 discrepancies: missing factor of $i$ in $b(r)$
and failure of Schwartz/$L^1$ regularity due to the $r^{-2}$ origin singularity and $r^{-4}$ tail,
repaired here in $\mathcal{S}'(\mathbb{R}^4, \mathbb{C})$).
-/

public section

namespace Papers.arxiv_2208_14534

open Complex MeasureTheory Metric Set UpperHalfPlane
open scoped Real Topology

/-! ### Part 4: Unbounded strip decay and contour deformation -/

private lemma quasiModular_pair_sub_bound
    (ψ ψ' : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ)
    (hinv : ∀ z : ℂ, 0 < z.im → gaussPairing ψ z = -(1 / z ^ 2) * gaussPairing ψ' (-1 / z)) :
    ∃ c₀ : ℂ, ∃ C : ℝ, ∀ z ∈ Set.uIcc (0 : ℝ) 1 ×ℂ Set.Ici (1 : ℝ),
      ‖E2C (-1 / (z - 1)) * gaussPairing ψ z - E2C (-1 / z) * gaussPairing ψ (z - 1) -
        4 * c₀ / z‖ ≤ C / z.im ^ 2 := by
  obtain ⟨c₀, c₁, C_G, hC_G, hG⟩ := gaussPairing_inv_expansion ψ ψ' hinv
  obtain ⟨C_E, hC_E, hE⟩ := norm_E2C_sub_one_le zero_lt_one
  let M_ψ : ℝ := ∫ y : EuclideanSpace ℝ (Fin 4), ‖ψ y‖
  have hM_ψ : 0 ≤ M_ψ := integral_nonneg fun _ ↦ norm_nonneg _
  let C_E1 : ℝ := 64 * C_E / Real.pi ^ 4
  let α : ℂ := 6 / (Real.pi * Complex.I)
  let C_num : ℝ := 48 * ‖c₀‖ + 112 * ‖c₀‖ * ‖α‖ + 496 * ‖c₁‖ + 240 * ‖c₁‖ * ‖α‖
  let C : ℝ := 2 * (C_E1 * M_ψ) + 2 * ((4 + 12 / Real.pi) * C_G) + C_num
  refine ⟨c₀, C, fun z hz ↦ ?_⟩
  rcases Complex.mem_reProdIm.mp hz with ⟨hz_re, hz_im⟩
  rw [Set.uIcc_of_le zero_le_one] at hz_re
  set t : ℝ := z.im
  have ht1 : 1 ≤ t := hz_im
  have ht_pos : 0 < t := by positivity
  have ht_le_z : t ≤ ‖z‖ := (le_abs_self t).trans (Complex.abs_im_le_norm z)
  have hz_le_2t : ‖z‖ ≤ 2 * t := by
    have h1 := Complex.norm_le_abs_re_add_abs_im z
    have hre : |z.re| ≤ 1 := abs_le.mpr ⟨by linarith [hz_re.1], hz_re.2⟩
    have him : |z.im| = t := abs_of_pos ht_pos
    linarith
  have hz1_im : (z - 1).im = t := by simp [t]
  have ht_le_z1 : t ≤ ‖z - 1‖ := by
    have h := (le_abs_self (z - 1).im).trans (Complex.abs_im_le_norm (z - 1))
    rwa [hz1_im] at h
  have hz1_le_2t : ‖z - 1‖ ≤ 2 * t := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (z - 1)
    have hre : |(z - 1).re| ≤ 1 :=
      abs_le.mpr ⟨by simp; linarith [hz_re.1], by simp; linarith [hz_re.2]⟩
    have him : |(z - 1).im| = t := by simp [t, abs_of_pos ht_pos]
    linarith
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le ht_pos ht_le_z)
  have hz1_ne : z - 1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le ht_pos ht_le_z1)
  let R₁ : ℂ → ℂ := fun w ↦ E2C (-1 / w) - (w ^ 2 + α * w)
  have hR₁_bound : ∀ w : ℂ, 1 ≤ w.im → ‖w‖ ≤ 2 * w.im → ‖R₁ w‖ ≤ C_E1 / w.im ^ 2 := by
    intro w hw1 hw2
    have hw_pos : 0 < w.im := by positivity
    rw [show R₁ w = w ^ 2 * (E2C w - 1) by simp [R₁, α, E2C_neg_one_div hw_pos]; ring,
      norm_mul, norm_pow]
    have hE_w := hE w hw1
    have hexp : Real.exp (-2 * Real.pi * w.im) ≤ 256 / (2 * Real.pi * w.im) ^ 4 := by
      simpa [neg_mul] using exp_neg_le_div_pow_four (by positivity : 0 < 2 * Real.pi * w.im)
    have h4 : ‖w‖ ^ 2 ≤ 4 * w.im ^ 2 := by nlinarith [norm_nonneg w]
    calc ‖w‖ ^ 2 * ‖E2C w - 1‖
        ≤ (4 * w.im ^ 2) * (C_E * (256 / (2 * Real.pi * w.im) ^ 4)) := by
            gcongr; exact hE_w.trans (mul_le_mul_of_nonneg_left hexp hC_E)
      _ = C_E1 / w.im ^ 2 := by
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          have hw0 : w.im ≠ 0 := hw_pos.ne'
          simp only [C_E1]; field_simp; ring
  have hRz : ‖R₁ z‖ ≤ C_E1 / t ^ 2 := hR₁_bound z ht1 hz_le_2t
  have hRz1 : ‖R₁ (z - 1)‖ ≤ C_E1 / t ^ 2 := by
    simpa [hz1_im] using
      hR₁_bound (z - 1) (by simp [hz1_im, ht1]) (by simpa [hz1_im] using hz1_le_2t)
  let P : ℂ → ℂ := fun w ↦ w ^ 2 + α * w
  have hP_bound : ∀ w : ℂ, ‖w‖ ≤ 2 * t → ‖P w‖ ≤ (4 + 12 / Real.pi) * t ^ 2 := by
    intro w hw
    have hα : ‖α‖ = 6 / Real.pi := by
      simp [α, Complex.norm_real, Complex.norm_I, Real.norm_of_nonneg Real.pi_pos.le]
    have ht_sq : t ≤ t ^ 2 := le_self_pow₀ ht1 (by norm_num)
    calc ‖w ^ 2 + α * w‖ ≤ ‖w‖ ^ 2 + ‖α‖ * ‖w‖ :=
          (norm_add_le _ _).trans (by rw [norm_pow, norm_mul])
      _ ≤ (2 * t) ^ 2 + (6 / Real.pi) * (2 * t) := by rw [hα]; gcongr
      _ = 4 * t ^ 2 + (12 / Real.pi) * t := by ring
      _ ≤ 4 * t ^ 2 + (12 / Real.pi) * t ^ 2 := by gcongr
      _ = (4 + 12 / Real.pi) * t ^ 2 := by ring
  let r_ψ : ℂ → ℂ := fun w ↦ gaussPairing ψ w - (-c₀ / w ^ 2 + c₁ / w ^ 3)
  have hrz : ‖r_ψ z‖ ≤ C_G / t ^ 4 := by
    rw [show r_ψ z = gaussPairing ψ z + c₀ / z ^ 2 - c₁ / z ^ 3 by simp only [r_ψ]; ring]
    exact hG z ht1
  have hrz1 : ‖r_ψ (z - 1)‖ ≤ C_G / t ^ 4 := by
    rw [show r_ψ (z - 1) = gaussPairing ψ (z - 1) + c₀ / (z - 1) ^ 2 - c₁ / (z - 1) ^ 3 by
      simp only [r_ψ]; ring]
    simpa [hz1_im] using hG (z - 1) (by simp [hz1_im, ht1])
  let rat : ℂ := P (z - 1) * (-c₀ / z ^ 2 + c₁ / z ^ 3) -
    P z * (-c₀ / (z - 1) ^ 2 + c₁ / (z - 1) ^ 3) - 4 * c₀ / z
  have hrat_eq : rat = ((-c₀ * z * (z - 1) * (-2 * z ^ 2 + 1) -
      c₀ * α * z * (z - 1) * (-3 * z ^ 2 + 3 * z - 1)) +
      (c₁ * (-5 * z ^ 4 + 10 * z ^ 3 - 10 * z ^ 2 + 5 * z - 1) +
      c₁ * α * (-4 * z ^ 3 + 6 * z ^ 2 - 4 * z + 1))) / (z ^ 3 * (z - 1) ^ 3) := by
    simp only [rat, P]; field_simp; ring
  have hrat_bound : ‖rat‖ ≤ C_num / t ^ 2 := by
    rw [hrat_eq, norm_div]
    have hz_ge1 : 1 ≤ ‖z‖ := le_trans ht1 ht_le_z
    have hz_pow2 : ∀ k : ℕ, k ≤ 2 → ‖z‖ ^ k ≤ (2 * t) ^ 2 := fun k hk ↦
      (pow_le_pow_right₀ hz_ge1 hk).trans (pow_le_pow_left₀ (norm_nonneg _) hz_le_2t 2)
    have hz_pow4 : ∀ k : ℕ, k ≤ 4 → ‖z‖ ^ k ≤ (2 * t) ^ 4 := fun k hk ↦
      (pow_le_pow_right₀ hz_ge1 hk).trans (pow_le_pow_left₀ (norm_nonneg _) hz_le_2t 4)
    have ht_sq_ge1 : 1 ≤ t ^ 2 := by nlinarith
    have ht_pow4_ge1 : 1 ≤ t ^ 4 := by nlinarith
    have hpoly1 : ‖-2 * z ^ 2 + 1‖ ≤ 12 * t ^ 2 := by
      have htri := norm_add_le (-2 * z ^ 2) 1
      simp only [norm_mul, norm_neg, Complex.norm_ofNat, norm_pow, norm_one] at htri
      have h2 := hz_pow2 2 (by norm_num)
      linarith
    have hpoly2 : ‖-3 * z ^ 2 + 3 * z - 1‖ ≤ 28 * t ^ 2 := by
      have ht1' := norm_sub_le (-3 * z ^ 2 + 3 * z) 1
      have ht2' := norm_add_le (-3 * z ^ 2) (3 * z)
      simp only [norm_mul, norm_neg, Complex.norm_ofNat, norm_pow, norm_one] at ht1' ht2'
      have h1 : ‖z‖ ≤ (2 * t) ^ 2 := by simpa using hz_pow2 1 (by norm_num)
      have h2 := hz_pow2 2 (by norm_num)
      linarith
    have hpoly3 : ‖-5 * z ^ 4 + 10 * z ^ 3 - 10 * z ^ 2 + 5 * z - 1‖ ≤ 496 * t ^ 4 := by
      have ht1' := norm_sub_le (-5 * z ^ 4 + 10 * z ^ 3 - 10 * z ^ 2 + 5 * z) 1
      have ht2' := norm_add_le (-5 * z ^ 4 + 10 * z ^ 3 - 10 * z ^ 2) (5 * z)
      have ht3' := norm_sub_le (-5 * z ^ 4 + 10 * z ^ 3) (10 * z ^ 2)
      have ht4' := norm_add_le (-5 * z ^ 4) (10 * z ^ 3)
      simp only [norm_mul, norm_neg, norm_pow, norm_one, Complex.norm_ofNat] at ht1' ht2' ht3' ht4'
      have h1 : ‖z‖ ≤ (2 * t) ^ 4 := by simpa using hz_pow4 1 (by norm_num)
      have h2 := hz_pow4 2 (by norm_num)
      have h3 := hz_pow4 3 (by norm_num)
      have h4 := hz_pow4 4 (by norm_num)
      linarith
    have hpoly4 : ‖-4 * z ^ 3 + 6 * z ^ 2 - 4 * z + 1‖ ≤ 240 * t ^ 4 := by
      have ht1' := norm_add_le (-4 * z ^ 3 + 6 * z ^ 2 - 4 * z) 1
      have ht2' := norm_sub_le (-4 * z ^ 3 + 6 * z ^ 2) (4 * z)
      have ht3' := norm_add_le (-4 * z ^ 3) (6 * z ^ 2)
      simp only [norm_mul, norm_neg, norm_pow, norm_one, Complex.norm_ofNat] at ht1' ht2' ht3'
      have h1 : ‖z‖ ≤ (2 * t) ^ 4 := by simpa using hz_pow4 1 (by norm_num)
      have h2 := hz_pow4 2 (by norm_num)
      have h3 := hz_pow4 3 (by norm_num)
      linarith
    have hzz1 : ‖z‖ * ‖z - 1‖ ≤ 4 * t ^ 2 := by nlinarith [norm_nonneg z, norm_nonneg (z - 1)]
    have hnum_le : ‖(-c₀ * z * (z - 1) * (-2 * z ^ 2 + 1) -
        c₀ * α * z * (z - 1) * (-3 * z ^ 2 + 3 * z - 1)) +
        (c₁ * (-5 * z ^ 4 + 10 * z ^ 3 - 10 * z ^ 2 + 5 * z - 1) +
        c₁ * α * (-4 * z ^ 3 + 6 * z ^ 2 - 4 * z + 1))‖ ≤ C_num * t ^ 4 := by
      have htri1 := norm_add_le
        (-c₀ * z * (z - 1) * (-2 * z ^ 2 + 1) - c₀ * α * z * (z - 1) * (-3 * z ^ 2 + 3 * z - 1))
        (c₁ * (-5 * z ^ 4 + 10 * z ^ 3 - 10 * z ^ 2 + 5 * z - 1) +
          c₁ * α * (-4 * z ^ 3 + 6 * z ^ 2 - 4 * z + 1))
      have htri2 := norm_sub_le (-c₀ * z * (z - 1) * (-2 * z ^ 2 + 1))
        (c₀ * α * z * (z - 1) * (-3 * z ^ 2 + 3 * z - 1))
      have htri3 := norm_add_le (c₁ * (-5 * z ^ 4 + 10 * z ^ 3 - 10 * z ^ 2 + 5 * z - 1))
        (c₁ * α * (-4 * z ^ 3 + 6 * z ^ 2 - 4 * z + 1))
      have ht1_le : ‖-c₀ * z * (z - 1) * (-2 * z ^ 2 + 1)‖ ≤ 48 * ‖c₀‖ * t ^ 4 := by
        rw [norm_mul, norm_mul, norm_mul, norm_neg]
        calc ‖c₀‖ * ‖z‖ * ‖z - 1‖ * ‖-2 * z ^ 2 + 1‖
            = ‖c₀‖ * (‖z‖ * ‖z - 1‖) * ‖-2 * z ^ 2 + 1‖ := by ring
          _ ≤ ‖c₀‖ * (4 * t ^ 2) * (12 * t ^ 2) := by gcongr
          _ = 48 * ‖c₀‖ * t ^ 4 := by ring
      have ht2_le : ‖c₀ * α * z * (z - 1) * (-3 * z ^ 2 + 3 * z - 1)‖ ≤
          112 * ‖c₀‖ * ‖α‖ * t ^ 4 := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul]
        calc ‖c₀‖ * ‖α‖ * ‖z‖ * ‖z - 1‖ * ‖-3 * z ^ 2 + 3 * z - 1‖
            = ‖c₀‖ * ‖α‖ * (‖z‖ * ‖z - 1‖) * ‖-3 * z ^ 2 + 3 * z - 1‖ := by ring
          _ ≤ ‖c₀‖ * ‖α‖ * (4 * t ^ 2) * (28 * t ^ 2) := by gcongr
          _ = 112 * ‖c₀‖ * ‖α‖ * t ^ 4 := by ring
      have ht3_le : ‖c₁ * (-5 * z ^ 4 + 10 * z ^ 3 - 10 * z ^ 2 + 5 * z - 1)‖ ≤
          496 * ‖c₁‖ * t ^ 4 := by
        rw [norm_mul]
        calc ‖c₁‖ * ‖-5 * z ^ 4 + 10 * z ^ 3 - 10 * z ^ 2 + 5 * z - 1‖
            ≤ ‖c₁‖ * (496 * t ^ 4) := by gcongr
          _ = 496 * ‖c₁‖ * t ^ 4 := by ring
      have ht4_le : ‖c₁ * α * (-4 * z ^ 3 + 6 * z ^ 2 - 4 * z + 1)‖ ≤
          240 * ‖c₁‖ * ‖α‖ * t ^ 4 := by
        rw [norm_mul, norm_mul]
        calc ‖c₁‖ * ‖α‖ * ‖-4 * z ^ 3 + 6 * z ^ 2 - 4 * z + 1‖
            ≤ ‖c₁‖ * ‖α‖ * (240 * t ^ 4) := by gcongr
          _ = 240 * ‖c₁‖ * ‖α‖ * t ^ 4 := by ring
      calc _ ≤ 48 * ‖c₀‖ * t ^ 4 + 112 * ‖c₀‖ * ‖α‖ * t ^ 4 +
            496 * ‖c₁‖ * t ^ 4 + 240 * ‖c₁‖ * ‖α‖ * t ^ 4 := by linarith
        _ = C_num * t ^ 4 := by simp only [C_num]; ring
    have hden_ge : t ^ 6 ≤ ‖z ^ 3 * (z - 1) ^ 3‖ := by
      rw [norm_mul, norm_pow, norm_pow]
      calc t ^ 6 = t ^ 3 * t ^ 3 := by ring
        _ ≤ ‖z‖ ^ 3 * ‖z - 1‖ ^ 3 := by gcongr
    calc ‖(-c₀ * z * (z - 1) * (-2 * z ^ 2 + 1) -
          c₀ * α * z * (z - 1) * (-3 * z ^ 2 + 3 * z - 1)) +
          (c₁ * (-5 * z ^ 4 + 10 * z ^ 3 - 10 * z ^ 2 + 5 * z - 1) +
          c₁ * α * (-4 * z ^ 3 + 6 * z ^ 2 - 4 * z + 1))‖ / ‖z ^ 3 * (z - 1) ^ 3‖
        ≤ (C_num * t ^ 4) / t ^ 6 :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = C_num / t ^ 2 := by field_simp
  have hdecomp : E2C (-1 / (z - 1)) * gaussPairing ψ z - E2C (-1 / z) * gaussPairing ψ (z - 1) -
      4 * c₀ / z = (R₁ (z - 1) * gaussPairing ψ z - R₁ z * gaussPairing ψ (z - 1)) +
        (P (z - 1) * r_ψ z - P z * r_ψ (z - 1)) + rat := by
    simp only [R₁, P, r_ψ, rat]; ring
  rw [hdecomp]
  have hGz : ‖gaussPairing ψ z‖ ≤ M_ψ := norm_gaussPairing_le ψ ht_pos.le
  have hGz1 : ‖gaussPairing ψ (z - 1)‖ ≤ M_ψ :=
    norm_gaussPairing_le ψ (by rw [hz1_im]; exact ht_pos.le)
  have hT1 : ‖R₁ (z - 1) * gaussPairing ψ z‖ ≤ (C_E1 * M_ψ) / t ^ 2 := by
    rw [norm_mul]
    calc ‖R₁ (z - 1)‖ * ‖gaussPairing ψ z‖ ≤ (C_E1 / t ^ 2) * M_ψ :=
          mul_le_mul hRz1 hGz (norm_nonneg _) (by positivity)
      _ = (C_E1 * M_ψ) / t ^ 2 := by ring
  have hT2 : ‖R₁ z * gaussPairing ψ (z - 1)‖ ≤ (C_E1 * M_ψ) / t ^ 2 := by
    rw [norm_mul]
    calc ‖R₁ z‖ * ‖gaussPairing ψ (z - 1)‖ ≤ (C_E1 / t ^ 2) * M_ψ :=
          mul_le_mul hRz hGz1 (norm_nonneg _) (by positivity)
      _ = (C_E1 * M_ψ) / t ^ 2 := by ring
  have hT3 : ‖P (z - 1) * r_ψ z‖ ≤ ((4 + 12 / Real.pi) * C_G) / t ^ 2 := by
    rw [norm_mul]
    calc ‖P (z - 1)‖ * ‖r_ψ z‖ ≤ ((4 + 12 / Real.pi) * t ^ 2) * (C_G / t ^ 4) :=
          mul_le_mul (hP_bound (z - 1) hz1_le_2t) hrz (norm_nonneg _) (by positivity)
      _ = ((4 + 12 / Real.pi) * C_G) / t ^ 2 := by field_simp
  have hT4 : ‖P z * r_ψ (z - 1)‖ ≤ ((4 + 12 / Real.pi) * C_G) / t ^ 2 := by
    rw [norm_mul]
    calc ‖P z‖ * ‖r_ψ (z - 1)‖ ≤ ((4 + 12 / Real.pi) * t ^ 2) * (C_G / t ^ 4) :=
          mul_le_mul (hP_bound z hz_le_2t) hrz1 (norm_nonneg _) (by positivity)
      _ = ((4 + 12 / Real.pi) * C_G) / t ^ 2 := by field_simp
  have ht1' := norm_add_le
    ((R₁ (z - 1) * gaussPairing ψ z - R₁ z * gaussPairing ψ (z - 1)) +
      (P (z - 1) * r_ψ z - P z * r_ψ (z - 1))) rat
  have ht2' := norm_add_le
    (R₁ (z - 1) * gaussPairing ψ z - R₁ z * gaussPairing ψ (z - 1))
    (P (z - 1) * r_ψ z - P z * r_ψ (z - 1))
  have ht3' := norm_sub_le (R₁ (z - 1) * gaussPairing ψ z) (R₁ z * gaussPairing ψ (z - 1))
  have ht4' := norm_sub_le (P (z - 1) * r_ψ z) (P z * r_ψ (z - 1))
  calc ‖(R₁ (z - 1) * gaussPairing ψ z - R₁ z * gaussPairing ψ (z - 1)) +
        (P (z - 1) * r_ψ z - P z * r_ψ (z - 1)) + rat‖
      ≤ (C_E1 * M_ψ) / t ^ 2 + (C_E1 * M_ψ) / t ^ 2 +
        ((4 + 12 / Real.pi) * C_G) / t ^ 2 + ((4 + 12 / Real.pi) * C_G) / t ^ 2 +
        C_num / t ^ 2 := by linarith
    _ = C / t ^ 2 := by simp only [C]; ring

private lemma bDist_contour_decomp
    (ψ ψ' : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ)
    (hinv : ∀ z : ℂ, 0 < z.im → gaussPairing ψ z = -(1 / z ^ 2) * gaussPairing ψ' (-1 / z)) :
    bDist ψ =
      (Complex.I - 1) * (∫ t in (0 : ℝ)..1,
        E2InvExt 1 (1 + (t : ℂ) * (Complex.I - 1)) *
          gaussPairing ψ (1 + (t : ℂ) * (Complex.I - 1))) +
      (Complex.I + 1) * (∫ t in (0 : ℝ)..1,
        E2InvExt (-1) (-1 + (t : ℂ) * (Complex.I + 1)) *
          gaussPairing ψ (-1 + (t : ℂ) * (Complex.I + 1))) -
      2 * Complex.I * (∫ t in Set.Ioo (0 : ℝ) 1,
        E2C (-1 / (Complex.I * t)) * gaussPairing ψ (Complex.I * t)) +
      2 * Complex.I * (∫ t in Set.Ioo (0 : ℝ) 1,
        E2C (-1 / (Complex.I * t)) * gaussPairing ψ' (Complex.I * t)) := by
  obtain ⟨hIoi0_int, hb_eq⟩ := bDist_eq_integral_gaussPairing ψ
  let g : ℝ → ℂ := fun t ↦ E2C (-1 / (Complex.I * t)) *
    (gaussPairing ψ (Complex.I * t + 1) + gaussPairing ψ (Complex.I * t - 1) -
      2 * gaussPairing ψ (Complex.I * t))
  have hsplit_01 : (∫ t in Set.Ioi (0 : ℝ), g t) =
      (∫ t in Set.Ioo (0 : ℝ) 1, g t) + (∫ t in Set.Ioi (1 : ℝ), g t) := by
    have hunion : Set.Ioi (0 : ℝ) =ᵐ[volume] Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
      have hset : Set.Ioi (0 : ℝ) \ {1} = Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
        ext t; simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_singleton_iff, Set.mem_union,
          Set.mem_Ioo]
        constructor
        · rintro ⟨ht0, ht1⟩; rcases lt_or_gt_of_ne ht1 with h | h
          · exact Or.inl ⟨ht0, h⟩
          · exact Or.inr h
        · rintro (⟨ht0, ht1⟩ | ht1)
          · exact ⟨ht0, ht1.ne⟩
          · exact ⟨lt_trans zero_lt_one ht1, ht1.ne'⟩
      rw [← hset]
      exact (MeasureTheory.sdiff_ae_eq_self.mpr (by simp)).symm
    rw [setIntegral_congr_set hunion]
    exact setIntegral_union (Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt.mpr ht1.2.le ht2)
      measurableSet_Ioi (hIoi0_int.mono_set Set.Ioo_subset_Ioi_self)
      (hIoi0_int.mono_set (Set.Ioi_subset_Ioi zero_le_one))
  -- Unbounded rectangle on `[0, 1] × [1, ∞)` for `F`
  let F : ℂ → ℂ := fun z ↦
    E2C (-1 / (z - 1)) * gaussPairing ψ z - E2C (-1 / z) * gaussPairing ψ (z - 1)
  have hF_cont : ContinuousOn F (Set.uIcc (0 : ℝ) 1 ×ℂ Set.Ici (1 : ℝ)) := by
    have h1 : ContinuousOn (fun z : ℂ ↦ E2C (-1 / (z - 1)))
        (Set.uIcc (0 : ℝ) 1 ×ℂ Set.Ici (1 : ℝ)) := by
      intro z hz
      have him : 1 ≤ z.im := (Complex.mem_reProdIm.mp hz).2
      have hne : z ≠ 1 := fun h0 ↦ by simp [h0] at him; linarith
      have hinv : 0 < (-1 / (z - 1)).im := by
        rw [show -1 / (z - 1) = (-(z - 1)⁻¹ : ℂ) by ring, Complex.neg_im, Complex.inv_im,
          neg_div, neg_neg, Complex.sub_im, Complex.one_im, sub_zero]
        exact div_pos (by linarith) (Complex.normSq_pos.mpr (sub_ne_zero.mpr hne))
      exact (differentiableAt_E2C_neg_one_div_sub hne hinv).continuousAt.continuousWithinAt
    have h2 : ContinuousOn (fun z : ℂ ↦ E2C (-1 / z))
        (Set.uIcc (0 : ℝ) 1 ×ℂ Set.Ici (1 : ℝ)) := by
      intro z hz
      have him : 1 ≤ z.im := (Complex.mem_reProdIm.mp hz).2
      have hne : z ≠ 0 := fun h0 ↦ by simp [h0] at him; linarith
      have hinv : 0 < (-1 / (z - 0)).im := by
        rw [sub_zero, show -1 / z = (-z⁻¹ : ℂ) by ring, Complex.neg_im, Complex.inv_im,
          neg_div, neg_neg]
        exact div_pos (by linarith) (Complex.normSq_pos.mpr hne)
      have hc : ContinuousAt (fun w : ℂ ↦ E2C (-1 / w)) z := by
        simpa only [sub_zero] using (differentiableAt_E2C_neg_one_div_sub hne hinv).continuousAt
      exact hc.continuousWithinAt
    have h3 : ContinuousOn (gaussPairing ψ) (Set.uIcc (0 : ℝ) 1 ×ℂ Set.Ici (1 : ℝ)) :=
      (continuousOn_gaussPairing ψ).mono fun z hz ↦ by
        have him : 1 ≤ z.im := (Complex.mem_reProdIm.mp hz).2
        change 0 ≤ z.im; linarith
    have h4 : ContinuousOn (fun z : ℂ ↦ gaussPairing ψ (z - 1))
        (Set.uIcc (0 : ℝ) 1 ×ℂ Set.Ici (1 : ℝ)) :=
      (continuousOn_gaussPairing ψ).comp (continuous_id.sub continuous_const).continuousOn
        fun z hz ↦ by
          have him : 1 ≤ z.im := (Complex.mem_reProdIm.mp hz).2
          change 0 ≤ (z - 1).im; simp; linarith
    exact (h1.mul h3).sub (h2.mul h4)
  have hF_diff : ∀ z ∈ Set.Ioo (0 : ℝ) 1 ×ℂ Set.Ioi (1 : ℝ), DifferentiableAt ℂ F z := by
    intro z hz
    have him : 1 < z.im := (Complex.mem_reProdIm.mp hz).2
    have hne1 : z ≠ 1 := fun h0 ↦ by simp [h0] at him; linarith
    have hne0 : z ≠ 0 := fun h0 ↦ by simp [h0] at him; linarith
    have hinv1 : 0 < (-1 / (z - 1)).im := by
      rw [show -1 / (z - 1) = (-(z - 1)⁻¹ : ℂ) by ring, Complex.neg_im, Complex.inv_im,
        neg_div, neg_neg, Complex.sub_im, Complex.one_im, sub_zero]
      exact div_pos (by linarith) (Complex.normSq_pos.mpr (sub_ne_zero.mpr hne1))
    have hinv0 : 0 < (-1 / (z - 0)).im := by
      rw [sub_zero, show -1 / z = (-z⁻¹ : ℂ) by ring, Complex.neg_im, Complex.inv_im,
        neg_div, neg_neg]
      exact div_pos (by linarith) (Complex.normSq_pos.mpr hne0)
    have hd1 := differentiableAt_E2C_neg_one_div_sub hne1 hinv1
    have hd2 : DifferentiableAt ℂ (fun w : ℂ ↦ E2C (-1 / w)) z := by
      simpa only [sub_zero] using differentiableAt_E2C_neg_one_div_sub hne0 hinv0
    have hd3 := differentiableAt_gaussPairing ψ (by linarith : 0 < z.im)
    have hd4 : DifferentiableAt ℂ (fun w : ℂ ↦ gaussPairing ψ (w - 1)) z :=
      (differentiableAt_gaussPairing ψ (by simp; linarith)).comp z
        (differentiableAt_id.sub (differentiableAt_const 1))
    exact (hd1.mul hd3).sub (hd2.mul hd4)
  obtain ⟨c₀, C_F, hF_bound⟩ := quasiModular_pair_sub_bound ψ ψ' hinv
  obtain ⟨hF_diff_int, hrect⟩ := unbounded_rect_of_sub_const_div F (4 * c₀) hF_cont hF_diff
    ⟨C_F, fun z hz ↦ by simpa [F, mul_div_assoc] using hF_bound z hz⟩
  -- Pointwise identity relating `F (1 + t * I) - F (t * I)` and `g t`
  have hF_alg : ∀ t : ℝ, 1 < t →
      g t = (F (1 + (t : ℂ) * Complex.I) - F ((t : ℂ) * Complex.I)) +
        2 * (E2C (Complex.I * t) * gaussPairing ψ (Complex.I * t)) := by
    intro t ht
    have hfunc := E2_quasiModular_functional_eq (z := Complex.I * t) (by simpa using by linarith)
    have h1 : (1 + (t : ℂ) * Complex.I) - 1 = Complex.I * t := by ring
    have h2 : 1 + (t : ℂ) * Complex.I = Complex.I * t + 1 := by ring
    have h3 : (t : ℂ) * Complex.I - 1 = Complex.I * t - 1 := by ring
    have h4 : (t : ℂ) * Complex.I = Complex.I * t := by ring
    simp only [F, g]
    rw [h1, h2, h3, h4]
    linear_combination gaussPairing ψ (Complex.I * t) * hfunc
  -- Integrability and `t = 1/u` inversion of `2 * E2C (I * t) * gaussPairing ψ (I * t)` on `Ioi 1`
  have hE2_tail_int : IntegrableOn
      (fun t : ℝ ↦ E2C (Complex.I * t) * gaussPairing ψ (Complex.I * t)) (Set.Ioi 1) := by
    obtain ⟨C_E, hC_E, hE2⟩ := norm_E2C_sub_one_le zero_lt_one
    let M_ψ' : ℝ := ∫ y : EuclideanSpace ℝ (Fin 4), ‖ψ' y‖
    have hM_ψ' : 0 ≤ M_ψ' := integral_nonneg fun _ ↦ norm_nonneg _
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ E2C (Complex.I * t) * gaussPairing ψ (Complex.I * t))
        (volume.restrict (Set.Ioi 1)) := by
      have hcont_E : ContinuousOn (fun t : ℝ ↦ E2C (Complex.I * t)) (Set.Ioi 1) := by
        intro t (ht : 1 < t)
        have him : 0 < (Complex.I * (t : ℂ)).im := by simpa using lt_trans zero_lt_one ht
        have hU_open : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
        have hdiffAt := (UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable).differentiableAt
          (hU_open.mem_nhds him)
        have hc : ContinuousAt (fun s : ℝ ↦
            (EisensteinSeries.E2 ∘ UpperHalfPlane.ofComplex) (Complex.I * (s : ℂ))) t :=
          ContinuousAt.comp (g := EisensteinSeries.E2 ∘ UpperHalfPlane.ofComplex)
            hdiffAt.continuousAt
            (by fun_prop : Continuous fun s : ℝ ↦ Complex.I * (s : ℂ)).continuousAt
        refine (hc.congr ?_).continuousWithinAt
        filter_upwards [isOpen_Ioi.mem_nhds (lt_trans zero_lt_one ht)] with s (hs : 0 < s)
        have hsim : 0 < (Complex.I * (s : ℂ)).im := by simpa using hs
        simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hsim,
          E2C_of_im_pos hsim]
      have hcont_G : ContinuousOn (fun t : ℝ ↦ gaussPairing ψ (Complex.I * t)) (Set.Ioi 1) :=
        (continuousOn_gaussPairing ψ).comp
          (by fun_prop : Continuous fun t : ℝ ↦ Complex.I * (t : ℂ)).continuousOn
          fun t (ht : 1 < t) ↦ by simp; linarith
      exact (hcont_E.mul hcont_G).aestronglyMeasurable measurableSet_Ioi
    have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one
    refine (hrpow.const_mul ((1 + C_E) * M_ψ')).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht_pos : 0 < t := lt_trans zero_lt_one ht
    have him : 0 < (Complex.I * (t : ℂ)).im := by simpa using ht_pos
    have hE_le : ‖E2C (Complex.I * t)‖ ≤ 1 + C_E := by
      have hsub := hE2 (Complex.I * t) (by simpa using ht.le)
      have hexp : Real.exp (-2 * Real.pi * (Complex.I * (t : ℂ)).im) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, him])
      have htri := norm_le_insert' (E2C (Complex.I * (t : ℂ))) 1
      rw [norm_one] at htri
      linarith [hsub.trans (mul_le_of_le_one_right hC_E hexp)]
    have hG_le : ‖gaussPairing ψ (Complex.I * t)‖ ≤ M_ψ' * t ^ (-2 : ℝ) := by
      rw [hinv (Complex.I * t) him, norm_mul, norm_neg, norm_div, norm_one, norm_pow, norm_mul,
        Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      have hinv_im : 0 ≤ (-1 / (Complex.I * (t : ℂ))).im := by
        rw [show -1 / (Complex.I * (t : ℂ)) = ((t⁻¹ : ℝ) : ℂ) * Complex.I by
          have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
          push_cast; field_simp; rw [Complex.I_sq]]
        simpa using (inv_pos.mpr ht_pos).le
      calc (1 / t ^ 2) * ‖gaussPairing ψ' (-1 / (Complex.I * t))‖
          ≤ (1 / t ^ 2) * M_ψ' := by gcongr; exact norm_gaussPairing_le ψ' hinv_im
        _ = M_ψ' * t ^ (-2 : ℝ) := by rw [Real.rpow_neg ht_pos.le, one_div]; norm_num; ring
    rw [norm_mul]
    calc ‖E2C (Complex.I * t)‖ * ‖gaussPairing ψ (Complex.I * t)‖
        ≤ (1 + C_E) * (M_ψ' * t ^ (-2 : ℝ)) :=
          mul_le_mul hE_le hG_le (norm_nonneg _) (by positivity)
      _ = (1 + C_E) * M_ψ' * t ^ (-2 : ℝ) := by ring
  have hIoi1_eq : Complex.I * (∫ t in Set.Ioi (1 : ℝ), g t) =
      -(∫ x in (0 : ℝ)..1, F ((x : ℂ) + Complex.I)) +
      2 * Complex.I * (∫ u in Set.Ioo (0 : ℝ) 1,
        E2C (-1 / (Complex.I * u)) * gaussPairing ψ' (Complex.I * u)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hF_alg,
      integral_add hF_diff_int (hE2_tail_int.const_mul 2), mul_add, hrect, integral_const_mul]
    congr 1
    rw [show Complex.I * (2 * ∫ t in Set.Ioi (1 : ℝ),
        E2C (Complex.I * t) * gaussPairing ψ (Complex.I * t)) =
      2 * Complex.I * (∫ t in Set.Ioi (1 : ℝ),
        E2C (Complex.I * t) * gaussPairing ψ (Complex.I * t)) by ring]
    congr 1
    rw [integral_Ioo_zero_one_eq_integral_Ioi_one_inv]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
    have ht_pos : 0 < t := lt_trans zero_lt_one ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have him : 0 < (Complex.I * (t : ℂ)).im := by simpa using ht_pos
    have hinv_eq : -1 / (Complex.I * (t : ℂ)) = Complex.I * ((t⁻¹ : ℝ) : ℂ) := by
      push_cast; field_simp; rw [Complex.I_sq]
    have hE2_eq : E2C (Complex.I * (t : ℂ)) = E2C (-1 / (Complex.I * ((t⁻¹ : ℝ) : ℂ))) := by
      congr 1; push_cast; field_simp; rw [Complex.I_sq]
    rw [hinv (Complex.I * t) him, hinv_eq, hE2_eq]
    have hrpow_eq : ((t ^ (-2 : ℝ) : ℝ) : ℂ) = -(1 / (Complex.I * (t : ℂ)) ^ 2) := by
      rw [Real.rpow_neg ht_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      push_cast; rw [mul_pow, Complex.I_sq]; field_simp
    rw [hrpow_eq]; ring
  -- Split `∫ t in Ioo 0 1, g t` into its three bounded continuous terms
  have hIoo_piece : ∀ w₀ : ℂ, w₀.im = 0 →
      IntegrableOn (fun t : ℝ ↦ E2C (-1 / (Complex.I * t)) * gaussPairing ψ (Complex.I * t + w₀))
        (Set.Ioo 0 1) := by
    intro w₀ hw₀
    have hcont : ContinuousOn
        (fun t : ℝ ↦ E2InvExt 0 (Complex.I * t) * gaussPairing ψ (Complex.I * t + w₀))
        (Set.Icc 0 1) := by
      have hE : ContinuousOn (fun t : ℝ ↦ E2InvExt 0 (Complex.I * t)) (Set.Icc 0 1) := by
        refine (continuousOn_E2Inv 0 Complex.zero_im
          ((fun t : ℝ ↦ Complex.I * (t : ℂ)) '' Set.Icc 0 1) ?_).comp
          (by fun_prop : Continuous fun t : ℝ ↦ Complex.I * (t : ℂ)).continuousOn
          (Set.mapsTo_image _ _)
        rintro _ ⟨t, ht, rfl⟩ _
        simp only [sub_zero, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg ht.1, Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero,
          Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
        linarith [ht.1]
      have hG : ContinuousOn (fun t : ℝ ↦ gaussPairing ψ (Complex.I * t + w₀)) (Set.Icc 0 1) :=
        (continuousOn_gaussPairing ψ).comp
          (by fun_prop : Continuous fun t : ℝ ↦ Complex.I * (t : ℂ) + w₀).continuousOn
          fun t ht ↦ by simp [hw₀, ht.1]
      exact hE.mul hG
    have hint_Icc : IntegrableOn (fun t : ℝ ↦
        E2InvExt 0 (Complex.I * t) * gaussPairing ψ (Complex.I * t + w₀)) (Set.Ioo 0 1) volume :=
      (hcont.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    refine hint_Icc.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    have hne : Complex.I * (t : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht.1.ne')
    simp [E2InvExt_def, hne]
  have hp1 := hIoo_piece 1 Complex.one_im
  have hm1 := hIoo_piece (-1) (by simp)
  have h0 := hIoo_piece 0 Complex.zero_im
  have hIoo_split : Complex.I * (∫ t in Set.Ioo (0 : ℝ) 1, g t) =
      Complex.I * (∫ t in Set.Ioo (0 : ℝ) 1,
        E2C (-1 / (Complex.I * t)) * gaussPairing ψ (Complex.I * t + 1)) +
      Complex.I * (∫ t in Set.Ioo (0 : ℝ) 1,
        E2C (-1 / (Complex.I * t)) * gaussPairing ψ (Complex.I * t - 1)) -
      2 * Complex.I * (∫ t in Set.Ioo (0 : ℝ) 1,
        E2C (-1 / (Complex.I * t)) * gaussPairing ψ (Complex.I * t)) := by
    have hg_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, g t =
        (E2C (-1 / (Complex.I * t)) * gaussPairing ψ (Complex.I * t + 1) +
          E2C (-1 / (Complex.I * t)) * gaussPairing ψ (Complex.I * t + (-1))) -
          2 * (E2C (-1 / (Complex.I * t)) * gaussPairing ψ (Complex.I * t + 0)) := fun t _ ↦ by
      simp only [g, add_zero, ← sub_eq_add_neg]; ring
    have hp1m1 : IntegrableOn (fun t : ℝ ↦
        E2C (-1 / (Complex.I * t)) * gaussPairing ψ (Complex.I * t + 1) +
        E2C (-1 / (Complex.I * t)) * gaussPairing ψ (Complex.I * t + (-1))) (Set.Ioo 0 1) :=
      hp1.add hm1
    have h02 : IntegrableOn (fun t : ℝ ↦
        2 * (E2C (-1 / (Complex.I * t)) * gaussPairing ψ (Complex.I * t + 0))) (Set.Ioo 0 1) :=
      h0.const_mul 2
    rw [setIntegral_congr_fun measurableSet_Ioo hg_eq,
      integral_sub hp1m1 h02, integral_add hp1 hm1, integral_const_mul]
    simp only [add_zero, ← sub_eq_add_neg]; ring
  -- Split `-(∫ x in 0..1, F (x + I))` into the two horizontal integrals
  have hF_bot_split : -(∫ x in (0 : ℝ)..1, F ((x : ℂ) + Complex.I)) =
      -(∫ x in (0 : ℝ)..1, E2C (-1 / ((x : ℂ) + Complex.I - 1)) *
        gaussPairing ψ ((x : ℂ) + Complex.I)) +
      (∫ x in (0 : ℝ)..1, E2C (-1 / ((x : ℂ) + Complex.I)) *
        gaussPairing ψ ((x : ℂ) + Complex.I - 1)) := by
    have hcont1 : ContinuousOn (fun x : ℝ ↦ E2C (-1 / ((x : ℂ) + Complex.I - 1)) *
        gaussPairing ψ ((x : ℂ) + Complex.I)) (Set.uIcc 0 1) := by
      have hE : ContinuousOn (fun x : ℝ ↦ E2C (-1 / ((x : ℂ) + Complex.I - 1))) (Set.uIcc 0 1) := by
        intro x _
        have hne : (x : ℂ) + Complex.I ≠ 1 := fun h ↦ by
          have him := congrArg Complex.im h; simp at him
        have hinv : 0 < (-1 / ((x : ℂ) + Complex.I - 1)).im := by
          rw [show -1 / ((x : ℂ) + Complex.I - 1) = (-((x : ℂ) + Complex.I - 1)⁻¹ : ℂ) by ring,
            Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
          refine div_pos (by simp) (Complex.normSq_pos.mpr (sub_ne_zero.mpr hne))
        have hc1 : ContinuousAt (fun w : ℂ ↦ E2C (-1 / (w - 1))) ((x : ℂ) + Complex.I) :=
          (differentiableAt_E2C_neg_one_div_sub hne hinv).continuousAt
        have hc2 : ContinuousAt (fun y : ℝ ↦ (y : ℂ) + Complex.I) x :=
          (by fun_prop : Continuous fun y : ℝ ↦ (y : ℂ) + Complex.I).continuousAt
        exact (hc1.comp (f := fun y : ℝ ↦ (y : ℂ) + Complex.I) hc2).continuousWithinAt
      have hG : ContinuousOn (fun x : ℝ ↦ gaussPairing ψ ((x : ℂ) + Complex.I)) (Set.uIcc 0 1) :=
        (continuousOn_gaussPairing ψ).comp
          (by fun_prop : Continuous fun y : ℝ ↦ (y : ℂ) + Complex.I).continuousOn
          fun x _ ↦ by simp
      exact hE.mul hG
    have hcont2 : ContinuousOn (fun x : ℝ ↦ E2C (-1 / ((x : ℂ) + Complex.I)) *
        gaussPairing ψ ((x : ℂ) + Complex.I - 1)) (Set.uIcc 0 1) := by
      have hE : ContinuousOn (fun x : ℝ ↦ E2C (-1 / ((x : ℂ) + Complex.I))) (Set.uIcc 0 1) := by
        intro x _
        have hne : (x : ℂ) + Complex.I ≠ 0 := fun h ↦ by
          have him := congrArg Complex.im h; simp at him
        have hinv : 0 < (-1 / ((x : ℂ) + Complex.I - 0)).im := by
          rw [sub_zero, show -1 / ((x : ℂ) + Complex.I) = (-((x : ℂ) + Complex.I)⁻¹ : ℂ) by ring,
            Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
          refine div_pos (by simp) (Complex.normSq_pos.mpr hne)
        have hc1 : ContinuousAt (fun w : ℂ ↦ E2C (-1 / (w - 0))) ((x : ℂ) + Complex.I) :=
          (differentiableAt_E2C_neg_one_div_sub hne hinv).continuousAt
        have hc2 : ContinuousAt (fun y : ℝ ↦ (y : ℂ) + Complex.I) x :=
          (by fun_prop : Continuous fun y : ℝ ↦ (y : ℂ) + Complex.I).continuousAt
        have hc : ContinuousAt (fun y : ℝ ↦ E2C (-1 / ((y : ℂ) + Complex.I))) x := by
          simpa only [sub_zero, Function.comp_def] using
            hc1.comp (f := fun y : ℝ ↦ (y : ℂ) + Complex.I) hc2
        exact hc.continuousWithinAt
      have hG : ContinuousOn (fun x : ℝ ↦ gaussPairing ψ ((x : ℂ) + Complex.I - 1))
          (Set.uIcc 0 1) :=
        (continuousOn_gaussPairing ψ).comp
          (by fun_prop : Continuous fun y : ℝ ↦ (y : ℂ) + Complex.I - 1).continuousOn
          fun x _ ↦ by simp
      exact hE.mul hG
    rw [show (fun x : ℝ ↦ F ((x : ℂ) + Complex.I)) = fun x : ℝ ↦
        E2C (-1 / ((x : ℂ) + Complex.I - 1)) * gaussPairing ψ ((x : ℂ) + Complex.I) -
        E2C (-1 / ((x : ℂ) + Complex.I)) * gaussPairing ψ ((x : ℂ) + Complex.I - 1) from rfl,
      intervalIntegral.integral_sub hcont1.intervalIntegrable hcont2.intervalIntegrable]; ring
  -- Triangle 1: `(1, 1 + I, I)` for `H₁ z = E2InvExt 1 z * gaussPairing ψ z`
  let H₁ : ℂ → ℂ := fun z ↦ E2InvExt 1 z * gaussPairing ψ z
  have htri1 :
      Complex.I * (∫ t in Set.Ioo (0 : ℝ) 1,
        E2C (-1 / (Complex.I * t)) * gaussPairing ψ (Complex.I * t + 1)) -
      (∫ x in (0 : ℝ)..1, E2C (-1 / ((x : ℂ) + Complex.I - 1)) *
        gaussPairing ψ ((x : ℂ) + Complex.I)) =
      (Complex.I - 1) * (∫ t in (0 : ℝ)..1, H₁ (1 + (t : ℂ) * (Complex.I - 1))) := by
    let K₁ : Set ℂ := (fun p : ℝ × ℝ ↦
        (1 : ℂ) + (p.2 : ℂ) * ((1 - (p.1 : ℂ)) * ((1 + Complex.I) - 1) +
          (p.1 : ℂ) * (Complex.I - 1))) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1)
    have hcont : ContinuousOn H₁ K₁ := by
      have hE := continuousOn_E2Inv 1 Complex.one_im K₁ fun z hz _ ↦ by
        rcases hz with ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
        have hz_sub : ((1 : ℂ) + (t : ℂ) * ((1 - (s : ℂ)) * ((1 + Complex.I) - 1) +
            (s : ℂ) * (Complex.I - 1))) - 1 = (-(s * t : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
          push_cast; ring
        have hz_im : ((1 : ℂ) + (t : ℂ) * ((1 - (s : ℂ)) * ((1 + Complex.I) - 1) +
            (s : ℂ) * (Complex.I - 1))).im = t := by
          simp
        rw [hz_sub, hz_im]
        have htri := Complex.norm_le_abs_re_add_abs_im ((-(s * t : ℝ) : ℂ) + (t : ℂ) * Complex.I)
        simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
          Complex.add_im, Complex.neg_im, neg_zero, Complex.mul_im, zero_add, abs_neg,
          abs_of_nonneg (mul_nonneg hs.1 ht.1), abs_of_nonneg ht.1] at htri
        nlinarith [hs.2, ht.1]
      have hG := (continuousOn_gaussPairing ψ).mono fun z (hz : z ∈ K₁) ↦ by
        rcases hz with ⟨⟨s, t⟩, ⟨_, ht⟩, rfl⟩
        change 0 ≤ ((1 : ℂ) + (t : ℂ) * ((1 - (s : ℂ)) * ((1 + Complex.I) - 1) +
          (s : ℂ) * (Complex.I - 1))).im
        have hz_im : ((1 : ℂ) + (t : ℂ) * ((1 - (s : ℂ)) * ((1 + Complex.I) - 1) +
            (s : ℂ) * (Complex.I - 1))).im = t := by
          rw [show (1 : ℂ) + (t : ℂ) * ((1 - (s : ℂ)) * ((1 + Complex.I) - 1) +
            (s : ℂ) * (Complex.I - 1)) = ((1 - s * t : ℝ) : ℂ) + (t : ℂ) * Complex.I by
            push_cast; ring]
          simp
        rw [hz_im]; exact ht.1
      exact hE.mul hG
    have hdiff : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        DifferentiableAt ℂ H₁
          ((1 : ℂ) + (t : ℂ) * ((1 - (s : ℂ)) * ((1 + Complex.I) - 1) +
            (s : ℂ) * (Complex.I - 1))) := by
      intro s _ t ht
      set z := (1 : ℂ) + (t : ℂ) * ((1 - (s : ℂ)) * ((1 + Complex.I) - 1) +
        (s : ℂ) * (Complex.I - 1))
      have hz_im : z.im = t := by
        rw [show z = ((1 - s * t : ℝ) : ℂ) + (t : ℂ) * Complex.I by simp only [z]; push_cast; ring]
        simp
      have hne : z ≠ 1 := fun h0 ↦ by
        have := congrArg Complex.im h0; simp [hz_im] at this; linarith [ht.1]
      have hinv : 0 < (-1 / (z - 1)).im := by
        rw [show -1 / (z - 1) = (-(z - 1)⁻¹ : ℂ) by ring, Complex.neg_im, Complex.inv_im,
          Complex.sub_im, Complex.one_im, sub_zero, hz_im, neg_div, neg_neg]
        exact div_pos ht.1 (Complex.normSq_pos.mpr (sub_ne_zero.mpr hne))
      exact (differentiableAt_E2InvExt hne hinv).mul
        (differentiableAt_gaussPairing ψ (by rw [hz_im]; exact ht.1))
    have ht1 := triangle_contour_eq 1 (1 + Complex.I) Complex.I H₁ hcont hdiff
    have hA : (∫ t in (0 : ℝ)..1, H₁ (1 + (t : ℂ) * ((1 + Complex.I) - 1))) =
        ∫ t in Set.Ioo (0 : ℝ) 1,
          E2C (-1 / (Complex.I * t)) * gaussPairing ψ (Complex.I * t + 1) := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hne : 1 + (t : ℂ) * ((1 + Complex.I) - 1) ≠ 1 := fun h ↦ by
        have him := congrArg Complex.im h; simp at him; linarith [ht.1]
      simp only [H₁, E2InvExt_def, hne, ↓reduceIte]
      congr 2 <;> ring
    have hB : (Complex.I - (1 + Complex.I)) *
        (∫ s in (0 : ℝ)..1, H₁ (1 + Complex.I + (s : ℂ) * (Complex.I - (1 + Complex.I)))) =
        -(∫ x in (0 : ℝ)..1, E2C (-1 / ((x : ℂ) + Complex.I - 1)) *
          gaussPairing ψ ((x : ℂ) + Complex.I)) := by
      rw [show Complex.I - (1 + Complex.I) = (-1 : ℂ) by ring, neg_one_mul]
      congr 1
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun x : ℝ ↦ H₁ ((x : ℂ) + Complex.I)) (a := (0 : ℝ)) (b := 1) 1
      simp only [sub_zero, sub_self] at hsub
      rw [show (fun s : ℝ ↦ H₁ (1 + Complex.I + (s : ℂ) * (-1))) =
        fun s : ℝ ↦ H₁ (((1 - s : ℝ) : ℂ) + Complex.I) by ext s; push_cast; congr 1; ring, hsub]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have hne : (x : ℂ) + Complex.I ≠ 1 := fun h ↦ by
        have him := congrArg Complex.im h; simp at him
      simp [H₁, E2InvExt_def, hne]
    rw [hA, hB, show (1 + Complex.I) - 1 = Complex.I by ring] at ht1
    linear_combination -ht1
  -- Triangle 2: `(-1, -1 + I, I)` for `H₂ z = E2InvExt (-1) z * gaussPairing ψ z`
  let H₂ : ℂ → ℂ := fun z ↦ E2InvExt (-1) z * gaussPairing ψ z
  have htri2 :
      Complex.I * (∫ t in Set.Ioo (0 : ℝ) 1,
        E2C (-1 / (Complex.I * t)) * gaussPairing ψ (Complex.I * t - 1)) +
      (∫ x in (0 : ℝ)..1, E2C (-1 / ((x : ℂ) + Complex.I)) *
        gaussPairing ψ ((x : ℂ) + Complex.I - 1)) =
      (Complex.I + 1) * (∫ t in (0 : ℝ)..1, H₂ (-1 + (t : ℂ) * (Complex.I + 1))) := by
    let K₂ : Set ℂ := (fun p : ℝ × ℝ ↦
        (-1 : ℂ) + (p.2 : ℂ) * ((1 - (p.1 : ℂ)) * ((-1 + Complex.I) - (-1)) +
          (p.1 : ℂ) * (Complex.I - (-1)))) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1)
    have hcont : ContinuousOn H₂ K₂ := by
      have hE := continuousOn_E2Inv (-1) (by simp) K₂ fun z hz _ ↦ by
        rcases hz with ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
        have hz_sub : ((-1 : ℂ) + (t : ℂ) * ((1 - (s : ℂ)) * ((-1 + Complex.I) - (-1)) +
            (s : ℂ) * (Complex.I - (-1)))) - (-1) = ((s * t : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
          push_cast; ring
        have hz_im : ((-1 : ℂ) + (t : ℂ) * ((1 - (s : ℂ)) * ((-1 + Complex.I) - (-1)) +
            (s : ℂ) * (Complex.I - (-1)))).im = t := by
          simp
        rw [hz_sub, hz_im]
        have htri := Complex.norm_le_abs_re_add_abs_im (((s * t : ℝ) : ℂ) + (t : ℂ) * Complex.I)
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
          Complex.mul_im, zero_add, abs_of_nonneg (mul_nonneg hs.1 ht.1),
          abs_of_nonneg ht.1] at htri
        nlinarith [hs.2, ht.1]
      have hG := (continuousOn_gaussPairing ψ).mono fun z (hz : z ∈ K₂) ↦ by
        rcases hz with ⟨⟨s, t⟩, ⟨_, ht⟩, rfl⟩
        change 0 ≤ ((-1 : ℂ) + (t : ℂ) * ((1 - (s : ℂ)) * ((-1 + Complex.I) - (-1)) +
          (s : ℂ) * (Complex.I - (-1)))).im
        have hz_im : ((-1 : ℂ) + (t : ℂ) * ((1 - (s : ℂ)) * ((-1 + Complex.I) - (-1)) +
            (s : ℂ) * (Complex.I - (-1)))).im = t := by
          rw [show (-1 : ℂ) + (t : ℂ) * ((1 - (s : ℂ)) * ((-1 + Complex.I) - (-1)) +
            (s : ℂ) * (Complex.I - (-1))) = ((s * t - 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I by
            push_cast; ring]
          simp
        rw [hz_im]; exact ht.1
      exact hE.mul hG
    have hdiff : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        DifferentiableAt ℂ H₂
          ((-1 : ℂ) + (t : ℂ) * ((1 - (s : ℂ)) * ((-1 + Complex.I) - (-1)) +
            (s : ℂ) * (Complex.I - (-1)))) := by
      intro s _ t ht
      set z := (-1 : ℂ) + (t : ℂ) * ((1 - (s : ℂ)) * ((-1 + Complex.I) - (-1)) +
        (s : ℂ) * (Complex.I - (-1)))
      have hz_im : z.im = t := by
        rw [show z = ((s * t - 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I by simp only [z]; push_cast; ring]
        simp
      have hne : z ≠ -1 := fun h0 ↦ by
        have := congrArg Complex.im h0; simp [hz_im] at this; linarith [ht.1]
      have hinv : 0 < (-1 / (z - (-1))).im := by
        rw [show -1 / (z - (-1)) = (-(z + 1)⁻¹ : ℂ) by ring, Complex.neg_im, Complex.inv_im,
          Complex.add_im, Complex.one_im, add_zero, hz_im, neg_div, neg_neg]
        refine div_pos ht.1 (Complex.normSq_pos.mpr ?_)
        intro h0; exact hne (by linear_combination h0)
      exact (differentiableAt_E2InvExt hne hinv).mul
        (differentiableAt_gaussPairing ψ (by rw [hz_im]; exact ht.1))
    have ht2 := triangle_contour_eq (-1) (-1 + Complex.I) Complex.I H₂ hcont hdiff
    have hA : (∫ t in (0 : ℝ)..1, H₂ (-1 + (t : ℂ) * ((-1 + Complex.I) - (-1)))) =
        ∫ t in Set.Ioo (0 : ℝ) 1,
          E2C (-1 / (Complex.I * t)) * gaussPairing ψ (Complex.I * t - 1) := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hne : -1 + (t : ℂ) * ((-1 + Complex.I) - (-1)) ≠ -1 := fun h ↦ by
        have him := congrArg Complex.im h; simp at him; linarith [ht.1]
      simp only [H₂, E2InvExt_def, hne, ↓reduceIte]
      congr 2 <;> ring
    have hB : (Complex.I - (-1 + Complex.I)) *
        (∫ s in (0 : ℝ)..1, H₂ (-1 + Complex.I + (s : ℂ) * (Complex.I - (-1 + Complex.I)))) =
        ∫ x in (0 : ℝ)..1, E2C (-1 / ((x : ℂ) + Complex.I)) *
          gaussPairing ψ ((x : ℂ) + Complex.I - 1) := by
      rw [show Complex.I - (-1 + Complex.I) = (1 : ℂ) by ring, one_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have hne : -1 + Complex.I + (x : ℂ) * 1 ≠ -1 := fun h ↦ by
        have him := congrArg Complex.im h; simp at him
      simp only [H₂, E2InvExt_def, hne, ↓reduceIte]
      congr 2 <;> ring
    rw [hA, hB, show (-1 + Complex.I) - (-1 : ℂ) = Complex.I by ring,
      show Complex.I - (-1 : ℂ) = Complex.I + 1 by ring] at ht2
    linear_combination -ht2
  rw [hb_eq, show (∫ t in Set.Ioi (0 : ℝ), E2C (-1 / (Complex.I * t)) *
    (gaussPairing ψ (Complex.I * t + 1) + gaussPairing ψ (Complex.I * t - 1) -
      2 * gaussPairing ψ (Complex.I * t))) = ∫ t in Set.Ioi (0 : ℝ), g t from rfl,
    hsplit_01, mul_add, hIoo_split, hIoi1_eq, hF_bot_split]
  linear_combination htri1 + htri2

private lemma contour_right_eq_neg_left
    (ψ ψ' : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ)
    (hinv : ∀ z : ℂ, 0 < z.im → gaussPairing ψ z = -(1 / z ^ 2) * gaussPairing ψ' (-1 / z)) :
    (Complex.I - 1) * (∫ t in (0 : ℝ)..1,
      E2InvExt 1 (1 + (t : ℂ) * (Complex.I - 1)) *
        gaussPairing ψ (1 + (t : ℂ) * (Complex.I - 1))) =
    -((Complex.I + 1) * (∫ t in (0 : ℝ)..1,
      E2InvExt (-1) (-1 + (t : ℂ) * (Complex.I + 1)) *
        gaussPairing ψ' (-1 + (t : ℂ) * (Complex.I + 1)))) := by
  let u : ℝ → ℂ := fun t ↦ 1 + (t : ℂ) * (Complex.I - 1)
  have hu_ne : ∀ t : ℝ, u t ≠ 0 := fun t h0 ↦ by
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp [u] at hre him
    linarith
  have hu_normSq : ∀ t : ℝ, 0 < Complex.normSq (u t) := fun t ↦
    Complex.normSq_pos.mpr (hu_ne t)
  let γ₀ : ℝ → ℂ := fun t ↦ -1 + (t : ℂ) * (Complex.I + 1)
  let γ₀' : ℝ → ℂ := fun _ ↦ Complex.I + 1
  let γ₁ : ℝ → ℂ := fun t ↦ -1 / u t
  let γ₁' : ℝ → ℂ := fun t ↦ (Complex.I - 1) / (u t) ^ 2
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (Complex.I - 1) t := fun t ↦ by
    simpa [u] using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (Complex.I - 1)).const_add 1
  have hγ₀ : ∀ t : ℝ, HasDerivAt γ₀ (γ₀' t) t := fun t ↦ by
    simpa [γ₀, γ₀'] using
      ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (Complex.I + 1)).const_add (-1)
  have hγ₁ : ∀ t : ℝ, HasDerivAt γ₁ (γ₁' t) t := fun t ↦ by
    have hd := (hasDerivAt_const t (-1 : ℂ)).div (hu_deriv t) (hu_ne t)
    convert hd using 1
    simp only [γ₁', zero_mul, neg_mul, one_mul, zero_sub, neg_neg]
  have hγ₀'_diff : Differentiable ℝ γ₀' := differentiable_const _
  have hγ₁'_diff : Differentiable ℝ γ₁' := fun t ↦
    (differentiableAt_const (Complex.I - 1)).div
      (((hu_deriv t).differentiableAt).pow 2) (pow_ne_zero 2 (hu_ne t))
  have hend₀ : γ₀ 0 = γ₁ 0 := by simp [γ₀, γ₁, u]
  have hend₁ : γ₀ 1 = γ₁ 1 := by
    simp only [γ₀, γ₁, u, Complex.ofReal_one, one_mul]
    rw [show (1 : ℂ) + (Complex.I - 1) = Complex.I by ring,
      show -1 / Complex.I = Complex.I by field_simp; rw [Complex.I_sq]]
    ring
  -- Sector and upper-half-plane bounds on the linear homotopy `Φ(s, t)`
  have hγ₁_im : ∀ t : ℝ, (γ₁ t).im = t / ((1 - t) ^ 2 + t ^ 2) := fun t ↦ by
    have hre : (u t).re = 1 - t := by simp [u]; ring
    have him : (u t).im = t := by simp [u]
    rw [show γ₁ t = (-(u t)⁻¹ : ℂ) by simp [γ₁]; ring, Complex.neg_im, Complex.inv_im,
      Complex.normSq_apply, hre, him]; ring
  have hγ₁_add1_re : ∀ t : ℝ, (γ₁ t + 1).re = t * (2 * t - 1) / ((1 - t) ^ 2 + t ^ 2) := fun t ↦ by
    have hre : (u t).re = 1 - t := by simp [u]; ring
    have him : (u t).im = t := by simp [u]
    have hden : (1 - t) ^ 2 + t ^ 2 ≠ 0 := by
      have := hu_normSq t; rw [Complex.normSq_apply, hre, him] at this; linarith
    rw [Complex.add_re, Complex.one_re, show γ₁ t = (-(u t)⁻¹ : ℂ) by simp [γ₁]; ring,
      Complex.neg_re, Complex.inv_re, Complex.normSq_apply, hre, him]
    field_simp; ring
  have hΦ_im : ∀ s t : ℝ,
      ((1 - (s : ℂ)) * γ₀ t + (s : ℂ) * γ₁ t).im =
        (1 - s) * t + s * (t / ((1 - t) ^ 2 + t ^ 2)) := fun s t ↦ by
    have hγ₀_im : (γ₀ t).im = t := by simp [γ₀]
    rw [Complex.add_im, Complex.mul_im, Complex.mul_im, hγ₀_im, hγ₁_im]
    simp
  have hΦ_add1_re : ∀ s t : ℝ,
      ((1 - (s : ℂ)) * γ₀ t + (s : ℂ) * γ₁ t + 1).re =
        (1 - s) * t + s * (t * (2 * t - 1) / ((1 - t) ^ 2 + t ^ 2)) := fun s t ↦ by
    rw [show (1 - (s : ℂ)) * γ₀ t + (s : ℂ) * γ₁ t + 1 =
      (1 - (s : ℂ)) * (γ₀ t + 1) + (s : ℂ) * (γ₁ t + 1) by ring,
      Complex.add_re, Complex.mul_re, Complex.mul_re, hγ₁_add1_re]
    have hγ₀_re : (γ₀ t + 1).re = t := by simp [γ₀]
    rw [hγ₀_re]; simp
  let H : ℂ → ℂ := fun w ↦ E2InvExt (-1) w * gaussPairing ψ' w
  let K : Set ℂ := (fun p : ℝ × ℝ ↦
      (1 - (p.1 : ℂ)) * γ₀ p.2 + (p.1 : ℂ) * γ₁ p.2) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1)
  have hcont : ContinuousOn H K := by
    have hE := continuousOn_E2Inv (-1) (by simp) K fun z hz _ ↦ by
      rcases hz with ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
      have hden_pos : 0 < (1 - t) ^ 2 + t ^ 2 := by
        have h1 : (1 - t) ^ 2 + t ^ 2 = 2 * (t - 1 / 2) ^ 2 + 1 / 2 := by ring
        nlinarith [sq_nonneg (t - 1 / 2)]
      have him_nonneg : 0 ≤ ((1 - (s : ℂ)) * γ₀ t + (s : ℂ) * γ₁ t).im := by
        rw [hΦ_im]; exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) ht.1)
          (mul_nonneg hs.1 (div_nonneg ht.1 hden_pos.le))
      have hre_le : |((1 - (s : ℂ)) * γ₀ t + (s : ℂ) * γ₁ t + 1).re| ≤
          ((1 - (s : ℂ)) * γ₀ t + (s : ℂ) * γ₁ t).im := by
        rw [hΦ_add1_re, hΦ_im]
        have habs_2t : |2 * t - 1| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hs0 : 0 ≤ s := hs.1
        have ht0 : 0 ≤ t := ht.1
        calc |(1 - s) * t + s * (t * (2 * t - 1) / ((1 - t) ^ 2 + t ^ 2))|
            ≤ |(1 - s) * t| + |s * (t * (2 * t - 1) / ((1 - t) ^ 2 + t ^ 2))| := abs_add_le _ _
          _ = (1 - s) * t + s * (t * |2 * t - 1| / ((1 - t) ^ 2 + t ^ 2)) := by
              rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) ht.1), abs_mul,
                abs_of_nonneg hs.1, abs_div, abs_mul, abs_of_nonneg ht.1,
                abs_of_pos hden_pos]
          _ ≤ (1 - s) * t + s * (t * 1 / ((1 - t) ^ 2 + t ^ 2)) := by gcongr
          _ = (1 - s) * t + s * (t / ((1 - t) ^ 2 + t ^ 2)) := by ring
      rw [sub_neg_eq_add]
      have htri := Complex.norm_le_abs_re_add_abs_im ((1 - (s : ℂ)) * γ₀ t + (s : ℂ) * γ₁ t + 1)
      have him_add : ((1 - (s : ℂ)) * γ₀ t + (s : ℂ) * γ₁ t + 1).im =
          ((1 - (s : ℂ)) * γ₀ t + (s : ℂ) * γ₁ t).im := by simp
      rw [him_add, abs_of_nonneg him_nonneg] at htri
      linarith
    have hG := (continuousOn_gaussPairing ψ').mono fun z (hz : z ∈ K) ↦ by
      rcases hz with ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
      change 0 ≤ ((1 - (s : ℂ)) * γ₀ t + (s : ℂ) * γ₁ t).im
      have hden_pos : 0 < (1 - t) ^ 2 + t ^ 2 := by
        have h1 : (1 - t) ^ 2 + t ^ 2 = 2 * (t - 1 / 2) ^ 2 + 1 / 2 := by ring
        nlinarith [sq_nonneg (t - 1 / 2)]
      rw [hΦ_im]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) ht.1)
        (mul_nonneg hs.1 (div_nonneg ht.1 hden_pos.le))
    exact hE.mul hG
  have hdiff : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℂ H ((1 - (s : ℂ)) * γ₀ t + (s : ℂ) * γ₁ t) := by
    intro s hs t ht
    have hden_pos : 0 < (1 - t) ^ 2 + t ^ 2 := by
      have h1 : (1 - t) ^ 2 + t ^ 2 = 2 * (t - 1 / 2) ^ 2 + 1 / 2 := by ring
      nlinarith [sq_nonneg (t - 1 / 2)]
    set w := (1 - (s : ℂ)) * γ₀ t + (s : ℂ) * γ₁ t
    have hw_im : 0 < w.im := by
      rw [hΦ_im]
      exact add_pos (mul_pos (sub_pos.mpr hs.2) ht.1) (mul_pos hs.1 (div_pos ht.1 hden_pos))
    have hne : w ≠ -1 := fun h0 ↦ by have := congrArg Complex.im h0; simp at this; linarith
    have hinv_im : 0 < (-1 / (w - (-1))).im := by
      rw [show -1 / (w - (-1)) = (-(w + 1)⁻¹ : ℂ) by ring, Complex.neg_im, Complex.inv_im,
        Complex.add_im, Complex.one_im, add_zero, neg_div, neg_neg]
      refine div_pos hw_im (Complex.normSq_pos.mpr ?_)
      intro h0; exact hne (by linear_combination h0)
    exact (differentiableAt_E2InvExt hne hinv_im).mul (differentiableAt_gaussPairing ψ' hw_im)
  have hhom := homotopy_contour_eq γ₀ γ₁ γ₀' γ₁' H hγ₀ hγ₁ hγ₀'_diff hγ₁'_diff hend₀ hend₁
    hcont hdiff
  have hRHS : (∫ t in (0 : ℝ)..1, H (γ₀ t) * γ₀' t) =
      (Complex.I + 1) * (∫ t in (0 : ℝ)..1,
        E2InvExt (-1) (-1 + (t : ℂ) * (Complex.I + 1)) *
          gaussPairing ψ' (-1 + (t : ℂ) * (Complex.I + 1))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [H, γ₀, γ₀']; ring
  have hLHS : (∫ t in (0 : ℝ)..1, H (γ₁ t) * γ₁' t) =
      -((Complex.I - 1) * (∫ t in (0 : ℝ)..1,
        E2InvExt 1 (1 + (t : ℂ) * (Complex.I - 1)) *
          gaussPairing ψ (1 + (t : ℂ) * (Complex.I - 1)))) := by
    rw [← neg_mul, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hz_im : 0 < (u t).im := by simp [u, ht.1]
    have hz_ne1 : u t ≠ 1 := fun h0 ↦ by
      have him := congrArg Complex.im h0; simp at him; linarith
    have hγ₁_ne : γ₁ t ≠ -1 := fun h0 ↦ by
      have him := congrArg Complex.im h0
      rw [hγ₁_im, Complex.neg_im, Complex.one_im, neg_zero] at him
      have hden_pos : 0 < (1 - t) ^ 2 + t ^ 2 := by
        have h1 : (1 - t) ^ 2 + t ^ 2 = 2 * (t - 1 / 2) ^ 2 + 1 / 2 := by ring
        nlinarith [sq_nonneg (t - 1 / 2)]
      linarith [div_pos ht.1 hden_pos]
    have hE2_per : E2C (-1 / (γ₁ t - (-1))) = E2C (-1 / (u t - 1)) := by
      have hfrac : -1 / (γ₁ t - (-1)) = -1 / (u t - 1) - 1 := by
        have h1 : u t ≠ 0 := hu_ne t
        have h2 : u t - 1 ≠ 0 := sub_ne_zero.mpr hz_ne1
        have h3 : γ₁ t - (-1) = (u t - 1) / u t := by simp only [γ₁]; field_simp [h1]; ring
        rw [h3]; field_simp [h1, h2]; ring
      rw [hfrac, E2C_sub_one]
    have hG_inv := hinv (u t) hz_im
    have hne1' : 1 + (t : ℂ) * (Complex.I - 1) ≠ 1 := hz_ne1
    have hu_eq : (1 : ℂ) + (t : ℂ) * (Complex.I - 1) = u t := rfl
    simp only [H, E2InvExt_def, hγ₁_ne, hne1', ↓reduceIte, γ₁']
    rw [hu_eq, hE2_per, hG_inv]
    simp only [γ₁, u]
    ring
  rw [hLHS, hRHS] at hhom
  exact neg_eq_iff_eq_neg.mp hhom

/-! ### Part 5: Tempered-distribution $-1$ Fourier eigenfunction theorems -/

/-- The Schwartz pairing `bDist` is a `-1` eigenfunction of the Fourier transform on `ℝ⁴`. -/
theorem bDist_fourier_eq_neg (ψ : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ) :
    bDist (FourierTransform.fourier ψ) = -bDist ψ := by
  have h1 := bDist_contour_decomp ψ (FourierTransform.fourier ψ)
    (fun _ hz ↦ gaussPairing_inv_fourier_eq ψ hz)
  have h2 := bDist_contour_decomp (FourierTransform.fourier ψ) ψ
    (fun _ hz ↦ gaussPairing_fourier_eq ψ hz)
  have h3 := contour_right_eq_neg_left ψ (FourierTransform.fourier ψ)
    (fun _ hz ↦ gaussPairing_inv_fourier_eq ψ hz)
  have h4 := contour_right_eq_neg_left (FourierTransform.fourier ψ) ψ
    (fun _ hz ↦ gaussPairing_fourier_eq ψ hz)
  linear_combination h2 + h1 + h3 + h4

/-- The tempered distribution `bTemperedDist` satisfies `𝓕 bTemperedDist = -bTemperedDist`. -/
theorem fourier_bTemperedDist :
    FourierTransform.fourier bTemperedDist = -bTemperedDist := by
  ext ψ
  rw [TemperedDistribution.fourier_apply, neg_apply,
    bTemperedDist_apply, bTemperedDist_apply, ← bDist_def, ← bDist_def]
  exact bDist_fourier_eq_neg ψ

/-- The real radial tempered distribution `fMinusTemperedDist` satisfies
`𝓕 fMinusTemperedDist = -fMinusTemperedDist`. -/
theorem fourier_fMinusTemperedDist :
    FourierTransform.fourier fMinusTemperedDist = -fMinusTemperedDist := by
  rw [fMinusTemperedDist_def, FourierTransform.fourier_smul, fourier_bTemperedDist, smul_neg]

end Papers.arxiv_2208_14534
