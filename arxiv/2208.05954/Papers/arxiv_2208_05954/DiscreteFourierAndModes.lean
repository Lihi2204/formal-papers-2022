module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Wilkening, Xinyu Zhao, "Spatially
   quasi-periodic bifurcations from periodic traveling water waves and a method for detecting
   bifurcations using signed singular values", arXiv:2208.05954 (v2),
   https://arxiv.org/abs/2208.05954v2, DOI: https://doi.org/10.1016/j.jcp.2023.111954. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Int.Interval
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2208_05954.TorusFourier

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Ring

/-!
# 2D Discrete Fourier Transform, Mode Enumeration, Dispersion Relation, and Section 4 Remarks

This module formalizes the two-dimensional discrete Fourier transform and Poisson summation
aliasing identity, independent Fourier mode counts, periodic and quasi-periodic wave-height
identities, deep-water capillary-gravity dispersion relation and critical surface tensions,
Chebyshev evaluation at zero for bivariate interpolants, and resonant-line and torus-recurrence
remarks from Sections 1, 2.2, and 4 of `arXiv:2208.05954v2` (`eq:fft:2d`, `eq:N:tot`,
`eq:nu:mu`, `eq:p:trav:2d`, `eq:disp:rel`, `eq:tau:crit`, `eq:tau:c:expand`, `eq:cheb:expand`,
`eq:symmetry:alpha2`, `rmk:hQP`, `eq:h:QP:def`, `eq:frac:part`, `rmk:eQ`, `eq:alpha:bar`),
proven under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2208_05954.dft2D` and `idft2D`: 2D discrete Fourier transform and inverse on
  an `M₁ × M₂` uniform grid, exact discrete inversion (`idft2D_dft2D`, `dft2D_idft2D`),
  conjugate symmetry for real-valued grids (`dft2D_conj_symm`), and exact Poisson summation
  aliasing (`dft2D_eq_tsum_fourierCoeff`).
* `Papers.arxiv_2208_05954.activeFourierModes` and `travWaveModes2D`: independent mode sets
  under even symmetry with exact cardinalities `N₁ * (2 * N₂ + 1) + N₂` and
  `activeFourierModes_symm_partition`.
* `Papers.arxiv_2208_05954.periodicWaveHeight`: crest-to-trough periodic wave height with
  finite-cutoff (`periodicWaveHeight_finite_fourier`) and infinite-series
  (`periodicWaveHeight_tsum_fourier`) odd cosine mode expansions.
* `Papers.arxiv_2208_05954.satisfiesDispersionRel`: capillary-gravity dispersion relation,
  coexistence formulas (`dispersion_coexistence_eq`, `dispersion_waveSpeedSq_eq`), pure-gravity
  wavenumber uniqueness (`dispersion_pure_gravity_unique`), and exact `iff` classification of
  the four critical surface tension values (`criticalSurfaceTension_iff`).
* `Papers.arxiv_2208_05954.chebyshevT_eval_zero_even`, `chebyshevT_eval_zero_odd`, and
  `tsum_chebyshev_eval_zero`: Chebyshev polynomial evaluation at zero and specialization of
  bivariate Chebyshev expansions at zero amplitude parameters.
* `Papers.arxiv_2208_05954.resonantLine_eq_zero_of_irrational`, `qpWaveHeight`,
  `qpWaveHeightShifted`, `qpWaveHeightShifted_eq_neg_param`, `torusApproxErr`,
  `torusApproxErr_eq_abs_round`, `extract1D_shift_two_pi_mul`,
  `torusApproxErr_inv_sqrt_two_record_minima_iff`,
  `torusApproxErr_div_inv_sqrt_two_record_minima_iff`, and `wrappedPlotAlpha`: resonant-line
  uniqueness, quasi-periodic wave-height branch symmetry, best rational approximation torus
  recurrence, exact record-minima classification for `e₁(Q)` and `e₂(Q)` on `1 ≤ Q ≤ 50`, and
  wrapped plotting coordinates modulo `17 * π / 9`.

## Source correspondence

* `bifurcation.tex` `eq:fft:2d`, `eq:N:tot`, `eq:p:trav:2d`: `dft2D`, `idft2D`, `idft2D_dft2D`,
  `dft2D_idft2D`, `dft2D_conj_symm`, `dft2D_eq_tsum_fourierCoeff`, `activeFourierModes`,
  `travWaveModes2D`, `activeFourierModes_card`, `travWaveModes2D_card`.
* `bifurcation.tex` `eq:nu:mu`, `rmk:eta10`, `rmk:drop:mu`: `periodicWaveHeight`,
  `periodicWaveHeight_finite_fourier`, `periodicWaveHeight_tsum_fourier`.
* `bifurcation.tex` `eq:disp:rel`, `eq:tau:crit`: `satisfiesDispersionRel`,
  `dispersion_coexistence_eq`, `dispersion_waveSpeedSq_eq`, `dispersion_pure_gravity_unique`,
  `criticalSurfaceTension_iff`.
* `bifurcation.tex` `eq:tau:c:expand`, `eq:cheb:expand`: `chebyshevT_eval_zero_even`,
  `chebyshevT_eval_zero_odd`, `tsum_chebyshev_eval_zero`.
* `bifurcation.tex` `eq:symmetry:alpha2`, `rmk:hQP`, `eq:h:QP:def`, `eq:frac:part`, `rmk:eQ`,
  `eq:alpha:bar`: `resonantLine_eq_zero_of_irrational`, `qpWaveHeight`, `qpWaveHeightShifted`,
  `qpWaveHeightShifted_eq_neg_param`, `torusApproxErr`, `extract1D_shift_two_pi_mul`,
  `torusApproxErr_inv_sqrt_two_seventeen`, `torusApproxErr_inv_sqrt_two_record_minima_iff`,
  `torusApproxErr_div_inv_sqrt_two_record_minima_iff`,
  `torusApproxErr_div_inv_sqrt_two_weak_minima_iff`, `wrappedPlotAlpha`,
  `wrappedPlotAlpha_mem_Ico`, `wrappedPlotAlpha_add_period`, `wrappedPlotAlpha_add_34_pi`.

## Formalization notes

* For `e₂(Q) = e₁(Q) / Q` (`bifurcation.tex` lines 2941–2943), best rational approximations of the
  first kind require strict improvement `e₂(Q) < e₂(q)` over `1 ≤ q < Q`, yielding
  `{1, 2, 3, 7, 10, 17, 41}` (`torusApproxErr_div_inv_sqrt_two_record_minima_iff`), whereas
  non-strict `e₂(Q) ≤ e₂(q)` over `1 ≤ q ≤ Q` additionally includes the unreduced multiples
  `Q = 6` (`4/6 = 2/3`) and `Q = 34` (`24/34 = 12/17`)
  (`torusApproxErr_div_inv_sqrt_two_weak_minima_iff`).
-/

public section

noncomputable section

open Complex MeasureTheory
open scoped ComplexConjugate Real

namespace Papers.arxiv_2208_05954

/-- Positivity of the period `2 * π` for `Circle2Pi`. -/
local instance instFactPosTwoPiDiscrete : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Section 1: 2D Discrete Fourier Transform and Exact Poisson Summation Aliasing -/

/-- 2D Discrete Fourier Transform `f̌_{j₁, j₂}` on an `M₁ × M₂` grid. -/
def dft2D (M₁ M₂ : ℕ) (f : Fin M₁ → Fin M₂ → ℂ) (j₁ : Fin M₁) (j₂ : Fin M₂) : ℂ :=
  (1 / ((M₁ : ℂ) * (M₂ : ℂ))) *
    ∑ m₂ : Fin M₂, ∑ m₁ : Fin M₁, f m₁ m₂ *
      Complex.exp (-2 * π * Complex.I *
        ((j₁ : ℂ) * (m₁ : ℂ) / (M₁ : ℂ) + (j₂ : ℂ) * (m₂ : ℂ) / (M₂ : ℂ)))

theorem dft2D_def (M₁ M₂ : ℕ) (f : Fin M₁ → Fin M₂ → ℂ) :
    dft2D M₁ M₂ f = fun (j₁ : Fin M₁) (j₂ : Fin M₂) ↦
      (1 / ((M₁ : ℂ) * (M₂ : ℂ))) *
        ∑ m₂ : Fin M₂, ∑ m₁ : Fin M₁, f m₁ m₂ *
          Complex.exp (-2 * π * Complex.I *
            ((j₁ : ℂ) * (m₁ : ℂ) / (M₁ : ℂ) + (j₂ : ℂ) * (m₂ : ℂ) / (M₂ : ℂ))) := by
  rfl

@[simp]
theorem dft2D_apply (M₁ M₂ : ℕ) (f : Fin M₁ → Fin M₂ → ℂ) (j₁ : Fin M₁) (j₂ : Fin M₂) :
    dft2D M₁ M₂ f j₁ j₂ =
      (1 / ((M₁ : ℂ) * (M₂ : ℂ))) *
        ∑ m₂ : Fin M₂, ∑ m₁ : Fin M₁, f m₁ m₂ *
          Complex.exp (-2 * π * Complex.I *
            ((j₁ : ℂ) * (m₁ : ℂ) / (M₁ : ℂ) + (j₂ : ℂ) * (m₂ : ℂ) / (M₂ : ℂ))) := by
  rfl

/-- 2D Inverse Discrete Fourier Transform `f_{m₁, m₂}` on an `M₁ × M₂` grid. -/
def idft2D (M₁ M₂ : ℕ) (fhat : Fin M₁ → Fin M₂ → ℂ) (m₁ : Fin M₁) (m₂ : Fin M₂) : ℂ :=
  ∑ j₂ : Fin M₂, ∑ j₁ : Fin M₁, fhat j₁ j₂ *
    Complex.exp (2 * π * Complex.I *
      ((j₁ : ℂ) * (m₁ : ℂ) / (M₁ : ℂ) + (j₂ : ℂ) * (m₂ : ℂ) / (M₂ : ℂ)))

theorem idft2D_def (M₁ M₂ : ℕ) (fhat : Fin M₁ → Fin M₂ → ℂ) :
    idft2D M₁ M₂ fhat = fun (m₁ : Fin M₁) (m₂ : Fin M₂) ↦
      ∑ j₂ : Fin M₂, ∑ j₁ : Fin M₁, fhat j₁ j₂ *
        Complex.exp (2 * π * Complex.I *
          ((j₁ : ℂ) * (m₁ : ℂ) / (M₁ : ℂ) + (j₂ : ℂ) * (m₂ : ℂ) / (M₂ : ℂ))) := by
  rfl

@[simp]
theorem idft2D_apply (M₁ M₂ : ℕ) (fhat : Fin M₁ → Fin M₂ → ℂ) (m₁ : Fin M₁) (m₂ : Fin M₂) :
    idft2D M₁ M₂ fhat m₁ m₂ =
      ∑ j₂ : Fin M₂, ∑ j₁ : Fin M₁, fhat j₁ j₂ *
        Complex.exp (2 * π * Complex.I *
          ((j₁ : ℂ) * (m₁ : ℂ) / (M₁ : ℂ) + (j₂ : ℂ) * (m₂ : ℂ) / (M₂ : ℂ))) := by
  rfl

private lemma sum_exp_two_pi_I_div (M : ℕ) (hM : 0 < M) (k : ℤ) :
    (∑ m : Fin M, Complex.exp (2 * π * Complex.I * (k : ℂ) * (m : ℂ) / (M : ℂ))) =
      if (M : ℤ) ∣ k then (M : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (2 * π * Complex.I * (k : ℂ) / (M : ℂ))
  have hpow : ∀ m : Fin M,
      Complex.exp (2 * π * Complex.I * (k : ℂ) * (m : ℂ) / (M : ℂ)) = ζ ^ (m : ℕ) := by
    intro m
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hpow, Fin.sum_univ_eq_sum_range]
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  by_cases hdiv : (M : ℤ) ∣ k
  · simp only [hdiv, ↓reduceIte]
    rcases hdiv with ⟨q, rfl⟩
    have hζ : ζ = 1 := by
      have hexp : 2 * (π : ℂ) * Complex.I * ((M * q : ℤ) : ℂ) / (M : ℂ) =
          (q : ℤ) * (2 * (π : ℂ) * Complex.I) := by
        push_cast
        field_simp
      simp only [ζ, hexp, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    rw [hζ]
    simp
  · simp only [hdiv, ↓reduceIte]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨q, hq⟩
      have h2piI : (2 * (π : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hkq : (k : ℂ) = ((M * q : ℤ) : ℂ) := by
        push_cast
        calc
          (k : ℂ) = (2 * (π : ℂ) * Complex.I * (k : ℂ) / (M : ℂ)) * (M : ℂ) /
              (2 * (π : ℂ) * Complex.I) := by field_simp
          _ = (q * (2 * (π : ℂ) * Complex.I)) * (M : ℂ) / (2 * (π : ℂ) * Complex.I) := by
              rw [hq]
          _ = (M : ℂ) * (q : ℂ) := by field_simp
      exact hdiv ⟨q, Int.cast_injective (α := ℂ) hkq⟩
    rw [geom_sum_eq hζ_ne]
    have hζM : ζ ^ M = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have hexp : (M : ℂ) * (2 * (π : ℂ) * Complex.I * (k : ℂ) / (M : ℂ)) =
          (k : ℤ) * (2 * (π : ℂ) * Complex.I) := by
        field_simp
      rw [hexp, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    rw [hζM, sub_self, zero_div]

private lemma fin_sub_dvd_iff {M : ℕ} (a b : Fin M) :
    (M : ℤ) ∣ ((a : ℤ) - (b : ℤ)) ↔ a = b := by
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun h ↦ h ▸ ⟨0, by simp⟩⟩
  have ha : (a : ℤ) < M := Int.ofNat_lt.mpr a.isLt
  have hb : (b : ℤ) < M := Int.ofNat_lt.mpr b.isLt
  have hq0 : q = 0 := by nlinarith
  subst hq0
  ext
  omega

private lemma dft2D_ortho_sum {M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (g : Fin M₁ → Fin M₂ → ℂ) (a₁ : Fin M₁) (a₂ : Fin M₂) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (∑ u₂ : Fin M₂, ∑ u₁ : Fin M₁,
      (∑ v₂ : Fin M₂, ∑ v₁ : Fin M₁, g v₁ v₂ *
        Complex.exp ((s : ℂ) * 2 * π * Complex.I *
          ((v₁ : ℂ) * (u₁ : ℂ) / (M₁ : ℂ) + (v₂ : ℂ) * (u₂ : ℂ) / (M₂ : ℂ)))) *
      Complex.exp (-(s : ℂ) * 2 * π * Complex.I *
        ((a₁ : ℂ) * (u₁ : ℂ) / (M₁ : ℂ) + (a₂ : ℂ) * (u₂ : ℂ) / (M₂ : ℂ)))) =
      (M₁ : ℂ) * (M₂ : ℂ) * g a₁ a₂ := by
  have hdvd_s : ∀ {M : ℕ} (x y : Fin M), (M : ℤ) ∣ (s * ((x : ℤ) - (y : ℤ))) ↔ x = y := by
    intro M x y
    rcases hs with rfl | rfl
    · simpa using fin_sub_dvd_iff x y
    · rw [neg_one_mul, dvd_neg, fin_sub_dvd_iff]
  have hinner : ∀ u₂ : Fin M₂,
      (∑ u₁ : Fin M₁,
        (∑ v₂ : Fin M₂, ∑ v₁ : Fin M₁, g v₁ v₂ *
          Complex.exp ((s : ℂ) * 2 * π * Complex.I *
            ((v₁ : ℂ) * (u₁ : ℂ) / (M₁ : ℂ) + (v₂ : ℂ) * (u₂ : ℂ) / (M₂ : ℂ)))) *
        Complex.exp (-(s : ℂ) * 2 * π * Complex.I *
          ((a₁ : ℂ) * (u₁ : ℂ) / (M₁ : ℂ) + (a₂ : ℂ) * (u₂ : ℂ) / (M₂ : ℂ)))) =
      (M₁ : ℂ) * ∑ v₂ : Fin M₂, g a₁ v₂ *
        Complex.exp (2 * π * Complex.I *
          (((s * ((v₂ : ℤ) - (a₂ : ℤ)) : ℤ) : ℂ)) * (u₂ : ℂ) / (M₂ : ℂ)) := by
    intro u₂
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v₂ _ ↦ ?_
    rw [Finset.sum_comm]
    have h1 : ∀ v₁ : Fin M₁,
        (∑ u₁ : Fin M₁, g v₁ v₂ *
          Complex.exp ((s : ℂ) * 2 * π * Complex.I *
            ((v₁ : ℂ) * (u₁ : ℂ) / (M₁ : ℂ) + (v₂ : ℂ) * (u₂ : ℂ) / (M₂ : ℂ))) *
          Complex.exp (-(s : ℂ) * 2 * π * Complex.I *
            ((a₁ : ℂ) * (u₁ : ℂ) / (M₁ : ℂ) + (a₂ : ℂ) * (u₂ : ℂ) / (M₂ : ℂ)))) =
        if v₁ = a₁ then (M₁ : ℂ) * (g a₁ v₂ *
          Complex.exp (2 * π * Complex.I *
            (((s * ((v₂ : ℤ) - (a₂ : ℤ)) : ℤ) : ℂ)) * (u₂ : ℂ) / (M₂ : ℂ))) else 0 := by
      intro v₁
      have hterm : ∀ u₁ : Fin M₁,
          g v₁ v₂ *
            Complex.exp ((s : ℂ) * 2 * π * Complex.I *
              ((v₁ : ℂ) * (u₁ : ℂ) / (M₁ : ℂ) + (v₂ : ℂ) * (u₂ : ℂ) / (M₂ : ℂ))) *
            Complex.exp (-(s : ℂ) * 2 * π * Complex.I *
              ((a₁ : ℂ) * (u₁ : ℂ) / (M₁ : ℂ) + (a₂ : ℂ) * (u₂ : ℂ) / (M₂ : ℂ))) =
          (g v₁ v₂ * Complex.exp (2 * π * Complex.I *
            (((s * ((v₂ : ℤ) - (a₂ : ℤ)) : ℤ) : ℂ)) * (u₂ : ℂ) / (M₂ : ℂ))) *
            Complex.exp (2 * π * Complex.I *
              (((s * ((v₁ : ℤ) - (a₁ : ℤ)) : ℤ) : ℂ)) * (u₁ : ℂ) / (M₁ : ℂ)) := by
        intro u₁
        rw [mul_assoc (g v₁ v₂), ← Complex.exp_add, mul_assoc (g v₁ v₂), ← Complex.exp_add]
        congr 2
        push_cast
        ring
      simp_rw [hterm, ← Finset.mul_sum, sum_exp_two_pi_I_div M₁ hM₁, hdvd_s v₁ a₁]
      by_cases hv : v₁ = a₁
      · subst hv
        simp only [↓reduceIte]
        ring
      · simp [hv]
    simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hinner, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ v₂ : Fin M₂,
      (∑ u₂ : Fin M₂, g a₁ v₂ *
        Complex.exp (2 * π * Complex.I *
          (((s * ((v₂ : ℤ) - (a₂ : ℤ)) : ℤ) : ℂ)) * (u₂ : ℂ) / (M₂ : ℂ))) =
      if v₂ = a₂ then (M₂ : ℂ) * g a₁ a₂ else 0 := by
    intro v₂
    simp_rw [← Finset.mul_sum, sum_exp_two_pi_I_div M₂ hM₂, hdvd_s v₂ a₂]
    by_cases hv : v₂ = a₂
    · subst hv
      simp only [↓reduceIte]
      ring
    · simp [hv]
  simp only [h2, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- Exact discrete inversion `idft2D (dft2D f) = f` on `M₁ × M₂` grids. -/
theorem idft2D_dft2D {M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (f : Fin M₁ → Fin M₂ → ℂ) (m₁ : Fin M₁) (m₂ : Fin M₂) :
    idft2D M₁ M₂ (dft2D M₁ M₂ f) m₁ m₂ = f m₁ m₂ := by
  have hM1_ne : (M₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM₁.ne'
  have hM2_ne : (M₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM₂.ne'
  simp only [idft2D_apply, dft2D_apply]
  have h := dft2D_ortho_sum hM₁ hM₂ f m₁ m₂ (-1) (Or.inr rfl)
  have hpull : (∑ j₂ : Fin M₂, ∑ j₁ : Fin M₁,
      ((1 / ((M₁ : ℂ) * (M₂ : ℂ))) *
        ∑ m₂' : Fin M₂, ∑ m₁' : Fin M₁, f m₁' m₂' *
          Complex.exp (-2 * π * Complex.I *
            ((j₁ : ℂ) * (m₁' : ℂ) / (M₁ : ℂ) + (j₂ : ℂ) * (m₂' : ℂ) / (M₂ : ℂ)))) *
      Complex.exp (2 * π * Complex.I *
        ((j₁ : ℂ) * (m₁ : ℂ) / (M₁ : ℂ) + (j₂ : ℂ) * (m₂ : ℂ) / (M₂ : ℂ)))) =
      (1 / ((M₁ : ℂ) * (M₂ : ℂ))) * ((M₁ : ℂ) * (M₂ : ℂ) * f m₁ m₂) := by
    rw [← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [mul_assoc]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun m₂' _ ↦ Finset.sum_congr rfl fun m₁' _ ↦ ?_
      congr 2
      push_cast
      ring
    · congr 1
      push_cast
      ring
  rw [hpull, ← mul_assoc, one_div_mul_cancel (mul_ne_zero hM1_ne hM2_ne), one_mul]

/-- Exact discrete inversion `dft2D (idft2D fhat) = fhat` on `M₁ × M₂` grids. -/
theorem dft2D_idft2D {M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (fhat : Fin M₁ → Fin M₂ → ℂ) (j₁ : Fin M₁) (j₂ : Fin M₂) :
    dft2D M₁ M₂ (idft2D M₁ M₂ fhat) j₁ j₂ = fhat j₁ j₂ := by
  have hM1_ne : (M₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM₁.ne'
  have hM2_ne : (M₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM₂.ne'
  simp only [dft2D_apply, idft2D_apply]
  have h := dft2D_ortho_sum hM₁ hM₂ fhat j₁ j₂ 1 (Or.inl rfl)
  have hpull : (∑ m₂ : Fin M₂, ∑ m₁ : Fin M₁,
      (∑ j₂' : Fin M₂, ∑ j₁' : Fin M₁, fhat j₁' j₂' *
        Complex.exp (2 * π * Complex.I *
          ((j₁' : ℂ) * (m₁ : ℂ) / (M₁ : ℂ) + (j₂' : ℂ) * (m₂ : ℂ) / (M₂ : ℂ)))) *
      Complex.exp (-2 * π * Complex.I *
        ((j₁ : ℂ) * (m₁ : ℂ) / (M₁ : ℂ) + (j₂ : ℂ) * (m₂ : ℂ) / (M₂ : ℂ)))) =
      (M₁ : ℂ) * (M₂ : ℂ) * fhat j₁ j₂ := by
    rw [← h]
    refine Finset.sum_congr rfl fun m₂ _ ↦ Finset.sum_congr rfl fun m₁ _ ↦ ?_
    congr 1
    · refine Finset.sum_congr rfl fun j₂' _ ↦ Finset.sum_congr rfl fun j₁' _ ↦ ?_
      congr 2
      push_cast
      ring
    · congr 1
      push_cast
      ring
  rw [hpull, ← mul_assoc, one_div_mul_cancel (mul_ne_zero hM1_ne hM2_ne), one_mul]

private lemma exp_neg_two_pi_I_neg_fin {M : ℕ} (j m : Fin M) :
    Complex.exp (-2 * π * Complex.I * (((-j : Fin M) : ℂ) * (m : ℂ) / (M : ℂ))) =
      starRingEnd ℂ (Complex.exp (-2 * π * Complex.I * ((j : ℂ) * (m : ℂ) / (M : ℂ)))) := by
  have hM_pos : 0 < M := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hne : NeZero M := ⟨hM_pos.ne'⟩
  rw [← Complex.exp_conj]
  simp only [map_div₀, map_mul, map_neg, Complex.conj_ofNat, Complex.conj_ofReal,
    Complex.conj_I, Complex.conj_natCast]
  by_cases hj0 : j = 0
  · subst hj0
    simp
  · have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    have hval : ((-j : Fin M) : ℕ) = M - (j : ℕ) := by
      simp [Fin.val_neg, hj0]
    rw [hval, Nat.cast_sub j.isLt.le]
    have hdiff : -2 * (π : ℂ) * Complex.I * (((M : ℂ) - (j : ℂ)) * (m : ℂ) / (M : ℂ)) =
        ((-m : ℤ) : ℂ) * (2 * (π : ℂ) * Complex.I) +
        -(2 * (π : ℂ)) * (-Complex.I) * ((j : ℂ) * (m : ℂ) / (M : ℂ)) := by
      push_cast
      field_simp
      ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, one_mul]
    congr 1
    ring

/-- Conjugate symmetry `f̌_{-j₁, -j₂} = overline{f̌_{j₁, j₂}}` for real-valued 2D arrays. -/
theorem dft2D_conj_symm (M₁ M₂ : ℕ) (f : Fin M₁ → Fin M₂ → ℝ) (j₁ : Fin M₁) (j₂ : Fin M₂) :
    dft2D M₁ M₂ (fun m₁ m₂ ↦ (f m₁ m₂ : ℂ)) (-j₁) (-j₂) =
      starRingEnd ℂ (dft2D M₁ M₂ (fun m₁ m₂ ↦ (f m₁ m₂ : ℂ)) j₁ j₂) := by
  simp only [dft2D_apply, map_mul, map_div₀, map_one, map_natCast, map_sum, Complex.conj_ofReal]
  congr 1
  refine Finset.sum_congr rfl fun m₂ _ ↦ Finset.sum_congr rfl fun m₁ _ ↦ ?_
  congr 1
  have hadd1 : Complex.exp (-2 * π * Complex.I *
      (((-j₁ : Fin M₁) : ℂ) * (m₁ : ℂ) / (M₁ : ℂ) +
       ((-j₂ : Fin M₂) : ℂ) * (m₂ : ℂ) / (M₂ : ℂ))) =
      Complex.exp (-2 * π * Complex.I * (((-j₁ : Fin M₁) : ℂ) * (m₁ : ℂ) / (M₁ : ℂ))) *
      Complex.exp (-2 * π * Complex.I * (((-j₂ : Fin M₂) : ℂ) * (m₂ : ℂ) / (M₂ : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hadd2 : Complex.exp (-2 * π * Complex.I *
      ((j₁ : ℂ) * (m₁ : ℂ) / (M₁ : ℂ) + (j₂ : ℂ) * (m₂ : ℂ) / (M₂ : ℂ))) =
      Complex.exp (-2 * π * Complex.I * ((j₁ : ℂ) * (m₁ : ℂ) / (M₁ : ℂ))) *
      Complex.exp (-2 * π * Complex.I * ((j₂ : ℂ) * (m₂ : ℂ) / (M₂ : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hadd1, hadd2, map_mul, exp_neg_two_pi_I_neg_fin j₁ m₁, exp_neg_two_pi_I_neg_fin j₂ m₂]

/-- Exact Poisson summation aliasing formula
`f̌_{j₁, j₂} = ∑_{(n₁, n₂) ∈ ℤ × ℤ} f̂_{j₁ + n₁ M₁, j₂ + n₂ M₂}`. -/
theorem dft2D_eq_tsum_fourierCoeff {M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    {f : Torus2 → ℂ} (hf : IsSmoothTorus2C f) (j₁ : Fin M₁) (j₂ : Fin M₂) :
    dft2D M₁ M₂ (fun m₁ m₂ ↦
      f (((2 * π * (m₁ : ℝ) / M₁ : ℝ) : Circle2Pi),
         ((2 * π * (m₂ : ℝ) / M₂ : ℝ) : Circle2Pi)))
      j₁ j₂ =
      ∑' n : ℤ × ℤ, torusFourierCoeff f ((j₁ : ℤ) + n.1 * M₁, (j₂ : ℤ) + n.2 * M₂) := by
  have hc := hf.summable_fourierCoeff
  have hM1_ne : (M₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM₁.ne'
  have hM2_ne : (M₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM₂.ne'
  simp only [dft2D_apply]
  have hpt : ∀ m₁ : Fin M₁, ∀ m₂ : Fin M₂,
      f (((2 * π * (m₁ : ℝ) / M₁ : ℝ) : Circle2Pi),
         ((2 * π * (m₂ : ℝ) / M₂ : ℝ) : Circle2Pi)) =
      ∑' l : ℤ × ℤ, torusFourierCoeff f l *
        Complex.exp (2 * π * Complex.I *
          ((l.1 : ℂ) * (m₁ : ℂ) / (M₁ : ℂ) + (l.2 : ℂ) * (m₂ : ℂ) / (M₂ : ℂ))) := by
    intro m₁ m₂
    rw [← (hf.hasSum_fourier _).tsum_eq]
    refine tsum_congr fun l ↦ ?_
    rw [torusFourier_coe_apply]
    congr 1
    push_cast
    field_simp
  simp_rw [hpt]
  have hsum_term : ∀ m₁ : Fin M₁, ∀ m₂ : Fin M₂,
      Summable fun l : ℤ × ℤ ↦ torusFourierCoeff f l *
        Complex.exp (2 * π * Complex.I *
          ((l.1 : ℂ) * (m₁ : ℂ) / (M₁ : ℂ) + (l.2 : ℂ) * (m₂ : ℂ) / (M₂ : ℂ))) *
        Complex.exp (-2 * π * Complex.I *
          ((j₁ : ℂ) * (m₁ : ℂ) / (M₁ : ℂ) + (j₂ : ℂ) * (m₂ : ℂ) / (M₂ : ℂ))) := by
    intro m₁ m₂
    refine hc.norm.of_norm_bounded fun l ↦ ?_
    have hn1 : ‖Complex.exp (2 * π * Complex.I *
        ((l.1 : ℂ) * (m₁ : ℂ) / (M₁ : ℂ) + (l.2 : ℂ) * (m₂ : ℂ) / (M₂ : ℂ)))‖ = 1 := by
      rw [show (2 : ℂ) * π * Complex.I *
          ((l.1 : ℂ) * (m₁ : ℂ) / (M₁ : ℂ) + (l.2 : ℂ) * (m₂ : ℂ) / (M₂ : ℂ)) =
          (((2 * π * ((l.1 : ℝ) * (m₁ : ℝ) / M₁ + (l.2 : ℝ) * (m₂ : ℝ) / M₂) : ℝ) : ℂ) *
            Complex.I) by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have hn2 : ‖Complex.exp (-2 * π * Complex.I *
        ((j₁ : ℂ) * (m₁ : ℂ) / (M₁ : ℂ) + (j₂ : ℂ) * (m₂ : ℂ) / (M₂ : ℂ)))‖ = 1 := by
      rw [show (-2 : ℂ) * π * Complex.I *
          ((j₁ : ℂ) * (m₁ : ℂ) / (M₁ : ℂ) + (j₂ : ℂ) * (m₂ : ℂ) / (M₂ : ℂ)) =
          (((-2 * π * ((j₁ : ℝ) * (m₁ : ℝ) / M₁ + (j₂ : ℝ) * (m₂ : ℝ) / M₂) : ℝ) : ℂ) *
            Complex.I) by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, hn1, hn2, mul_one, mul_one]
  have hswap1 : (∑ m₂ : Fin M₂, ∑ m₁ : Fin M₁,
      (∑' l : ℤ × ℤ, torusFourierCoeff f l *
        Complex.exp (2 * π * Complex.I *
          ((l.1 : ℂ) * (m₁ : ℂ) / (M₁ : ℂ) + (l.2 : ℂ) * (m₂ : ℂ) / (M₂ : ℂ)))) *
      Complex.exp (-2 * π * Complex.I *
        ((j₁ : ℂ) * (m₁ : ℂ) / (M₁ : ℂ) + (j₂ : ℂ) * (m₂ : ℂ) / (M₂ : ℂ)))) =
      ∑' l : ℤ × ℤ, torusFourierCoeff f l *
        ((∑ m₁ : Fin M₁, Complex.exp (2 * π * Complex.I *
          (((l.1 : ℤ) - (j₁ : ℤ) : ℤ) : ℂ) * (m₁ : ℂ) / (M₁ : ℂ))) *
        (∑ m₂ : Fin M₂, Complex.exp (2 * π * Complex.I *
          (((l.2 : ℤ) - (j₂ : ℤ) : ℤ) : ℂ) * (m₂ : ℂ) / (M₂ : ℂ)))) := by
    simp_rw [← tsum_mul_right]
    have hinner : ∀ m₂ : Fin M₂,
        (∑ m₁ : Fin M₁, ∑' l : ℤ × ℤ, torusFourierCoeff f l *
          Complex.exp (2 * π * Complex.I *
            ((l.1 : ℂ) * (m₁ : ℂ) / (M₁ : ℂ) + (l.2 : ℂ) * (m₂ : ℂ) / (M₂ : ℂ))) *
          Complex.exp (-2 * π * Complex.I *
            ((j₁ : ℂ) * (m₁ : ℂ) / (M₁ : ℂ) + (j₂ : ℂ) * (m₂ : ℂ) / (M₂ : ℂ)))) =
        ∑' l : ℤ × ℤ, ∑ m₁ : Fin M₁, torusFourierCoeff f l *
          Complex.exp (2 * π * Complex.I *
            ((l.1 : ℂ) * (m₁ : ℂ) / (M₁ : ℂ) + (l.2 : ℂ) * (m₂ : ℂ) / (M₂ : ℂ))) *
          Complex.exp (-2 * π * Complex.I *
            ((j₁ : ℂ) * (m₁ : ℂ) / (M₁ : ℂ) + (j₂ : ℂ) * (m₂ : ℂ) / (M₂ : ℂ))) :=
      fun m₂ ↦ (Summable.tsum_finsetSum fun m₁ _ ↦ hsum_term m₁ m₂).symm
    simp_rw [hinner]
    have houter : ∀ m₂ : Fin M₂, Summable fun l : ℤ × ℤ ↦
        ∑ m₁ : Fin M₁, torusFourierCoeff f l *
          Complex.exp (2 * π * Complex.I *
            ((l.1 : ℂ) * (m₁ : ℂ) / (M₁ : ℂ) + (l.2 : ℂ) * (m₂ : ℂ) / (M₂ : ℂ))) *
          Complex.exp (-2 * π * Complex.I *
            ((j₁ : ℂ) * (m₁ : ℂ) / (M₁ : ℂ) + (j₂ : ℂ) * (m₂ : ℂ) / (M₂ : ℂ))) :=
      fun m₂ ↦ summable_sum fun m₁ _ ↦ hsum_term m₁ m₂
    rw [← Summable.tsum_finsetSum fun m₂ _ ↦ houter m₂]
    refine tsum_congr fun l ↦ ?_
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [mul_assoc (torusFourierCoeff f l), ← Complex.exp_add,
      mul_assoc (torusFourierCoeff f l), ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hswap1, ← tsum_mul_left]
  simp_rw [sum_exp_two_pi_I_div M₁ hM₁, sum_exp_two_pi_I_div M₂ hM₂]
  let f_emb : (ℤ × ℤ) → (ℤ × ℤ) := fun n ↦ ((j₁ : ℤ) + n.1 * M₁, (j₂ : ℤ) + n.2 * M₂)
  have hf_inj : Function.Injective f_emb := by
    intro a b hab
    simp only [f_emb, Prod.mk.injEq] at hab
    ext
    · exact mul_right_cancel₀ (Int.ofNat_ne_zero.mpr hM₁.ne') (add_left_cancel hab.1)
    · exact mul_right_cancel₀ (Int.ofNat_ne_zero.mpr hM₂.ne') (add_left_cancel hab.2)
  have hsupp : ∀ l : ℤ × ℤ, l ∉ Set.range f_emb →
      (1 / ((M₁ : ℂ) * (M₂ : ℂ))) * (torusFourierCoeff f l *
        ((if (M₁ : ℤ) ∣ (l.1 - (j₁ : ℤ)) then (M₁ : ℂ) else 0) *
         (if (M₂ : ℤ) ∣ (l.2 - (j₂ : ℤ)) then (M₂ : ℂ) else 0))) = 0 := by
    intro l hl
    by_cases h1 : (M₁ : ℤ) ∣ (l.1 - (j₁ : ℤ))
    · by_cases h2 : (M₂ : ℤ) ∣ (l.2 - (j₂ : ℤ))
      · exfalso
        rcases h1 with ⟨n₁, hn₁⟩
        rcases h2 with ⟨n₂, hn₂⟩
        refine hl ⟨(n₁, n₂), Prod.ext ?_ ?_⟩
        · dsimp only [f_emb]; linarith
        · dsimp only [f_emb]; linarith
      · simp [h2]
    · simp [h1]
  refine tsum_eq_tsum_of_ne_zero_bij (fun n ↦ f_emb n.1)
    (fun a b h ↦ Subtype.ext (hf_inj h))
    (fun l hl ↦ ?_)
    (fun n ↦ ?_)
  · by_cases hmem : l ∈ Set.range f_emb
    · rcases hmem with ⟨n, rfl⟩
      have hn : torusFourierCoeff f (f_emb n) ≠ 0 := by
        intro h0
        apply hl
        simp [h0]
      exact ⟨⟨n, hn⟩, rfl⟩
    · exact False.elim (hl (hsupp l hmem))
  · have h1 : (M₁ : ℤ) ∣ ((f_emb n.1).1 - (j₁ : ℤ)) := ⟨n.1.1, by dsimp only [f_emb]; ring⟩
    have h2 : (M₂ : ℤ) ∣ ((f_emb n.1).2 - (j₂ : ℤ)) := ⟨n.1.2, by dsimp only [f_emb]; ring⟩
    simp only [h1, h2, ↓reduceIte]
    dsimp only [f_emb]
    field_simp

/-! ### Section 2: Active 2D Fourier Modes and Periodic Wave Height -/

/-- Independent non-zero Fourier modes in `[-N₁, N₁] × [-N₂, N₂]` under even symmetry
`η̂_{-j₁, -j₂} = η̂_{j₁, j₂}`. -/
def activeFourierModes (N₁ N₂ : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (1 : ℤ) N₁ ×ˢ Finset.Icc (-(N₂ : ℤ)) N₂) ∪
    ({(0 : ℤ)} ×ˢ Finset.Icc (1 : ℤ) N₂)

theorem activeFourierModes_def (N₁ N₂ : ℕ) :
    activeFourierModes N₁ N₂ =
      (Finset.Icc (1 : ℤ) N₁ ×ˢ Finset.Icc (-(N₂ : ℤ)) N₂) ∪
        ({(0 : ℤ)} ×ˢ Finset.Icc (1 : ℤ) N₂) := by
  rfl

@[simp]
theorem mem_activeFourierModes {N₁ N₂ : ℕ} {j : ℤ × ℤ} :
    j ∈ activeFourierModes N₁ N₂ ↔
      ((1 ≤ j.1 ∧ j.1 ≤ N₁) ∧ (-(N₂ : ℤ) ≤ j.2 ∧ j.2 ≤ N₂)) ∨
        (j.1 = 0 ∧ (1 ≤ j.2 ∧ j.2 ≤ N₂)) := by
  rcases j with ⟨j₁, j₂⟩
  simp only [activeFourierModes_def, Finset.mem_union, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_singleton]

/-- Active 2D Fourier modes in the traveling-wave unknown vector where `η̂_{0, 1}` is fixed
externally (`N₂ ≥ 1`). -/
def travWaveModes2D (N₁ N₂ : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (1 : ℤ) N₁ ×ˢ Finset.Icc (-(N₂ : ℤ)) N₂) ∪
    ({(0 : ℤ)} ×ˢ Finset.Icc (2 : ℤ) N₂)

theorem travWaveModes2D_def (N₁ N₂ : ℕ) :
    travWaveModes2D N₁ N₂ =
      (Finset.Icc (1 : ℤ) N₁ ×ˢ Finset.Icc (-(N₂ : ℤ)) N₂) ∪
        ({(0 : ℤ)} ×ˢ Finset.Icc (2 : ℤ) N₂) := by
  rfl

@[simp]
theorem mem_travWaveModes2D {N₁ N₂ : ℕ} {j : ℤ × ℤ} :
    j ∈ travWaveModes2D N₁ N₂ ↔
      ((1 ≤ j.1 ∧ j.1 ≤ N₁) ∧ (-(N₂ : ℤ) ≤ j.2 ∧ j.2 ≤ N₂)) ∨
        (j.1 = 0 ∧ (2 ≤ j.2 ∧ j.2 ≤ N₂)) := by
  rcases j with ⟨j₁, j₂⟩
  simp only [travWaveModes2D_def, Finset.mem_union, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_singleton]

/-- Exact independent mode count `N_tot = N₁ (2 N₂ + 1) + N₂`. -/
theorem activeFourierModes_card (N₁ N₂ : ℕ) :
    (activeFourierModes N₁ N₂).card = N₁ * (2 * N₂ + 1) + N₂ := by
  have hdisj : Disjoint (Finset.Icc (1 : ℤ) N₁ ×ˢ Finset.Icc (-(N₂ : ℤ)) N₂)
      ({(0 : ℤ)} ×ˢ Finset.Icc (1 : ℤ) N₂) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_product, Finset.mem_Icc] at hp1
    rw [Finset.mem_product, Finset.mem_singleton] at hp2
    omega
  rw [activeFourierModes_def, Finset.card_union_of_disjoint hdisj, Finset.card_product,
    Finset.card_product, Finset.card_singleton, one_mul]
  have hc1 : (Finset.Icc (1 : ℤ) N₁).card = N₁ := by
    rw [Int.card_Icc]
    omega
  have hc2 : (Finset.Icc (-(N₂ : ℤ)) N₂).card = 2 * N₂ + 1 := by
    rw [Int.card_Icc]
    omega
  have hc3 : (Finset.Icc (1 : ℤ) N₂).card = N₂ := by
    rw [Int.card_Icc]
    omega
  rw [hc1, hc2, hc3]

/-- Exact unknown count `(travWaveModes2D N₁ N₂).card + 1 = N₁ (2 N₂ + 1) + N₂` for `N₂ ≥ 1`. -/
theorem travWaveModes2D_card (N₁ N₂ : ℕ) (hN₂ : 1 ≤ N₂) :
    (travWaveModes2D N₁ N₂).card + 1 = N₁ * (2 * N₂ + 1) + N₂ := by
  have hdisj : Disjoint (Finset.Icc (1 : ℤ) N₁ ×ˢ Finset.Icc (-(N₂ : ℤ)) N₂)
      ({(0 : ℤ)} ×ˢ Finset.Icc (2 : ℤ) N₂) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_product, Finset.mem_Icc] at hp1
    rw [Finset.mem_product, Finset.mem_singleton] at hp2
    omega
  rw [travWaveModes2D_def, Finset.card_union_of_disjoint hdisj, Finset.card_product,
    Finset.card_product, Finset.card_singleton, one_mul]
  have hc1 : (Finset.Icc (1 : ℤ) N₁).card = N₁ := by
    rw [Int.card_Icc]
    omega
  have hc2 : (Finset.Icc (-(N₂ : ℤ)) N₂).card = 2 * N₂ + 1 := by
    rw [Int.card_Icc]
    omega
  have hc3 : (Finset.Icc (2 : ℤ) N₂).card = N₂ - 1 := by
    rw [Int.card_Icc]
    omega
  rw [hc1, hc2, hc3]
  omega

/-- Partition of `[-N₁, N₁] × [-N₂, N₂]` into `{(0, 0)}`, `activeFourierModes N₁ N₂`,
and `-activeFourierModes N₁ N₂`. -/
theorem activeFourierModes_symm_partition (N₁ N₂ : ℕ) (j : ℤ × ℤ)
    (hj : j ∈ Finset.Icc (-(N₁ : ℤ)) N₁ ×ˢ Finset.Icc (-(N₂ : ℤ)) N₂) :
    (j = (0, 0) ∧ j ∉ activeFourierModes N₁ N₂ ∧ -j ∉ activeFourierModes N₁ N₂) ∨
    (j ≠ (0, 0) ∧ j ∈ activeFourierModes N₁ N₂ ∧ -j ∉ activeFourierModes N₁ N₂) ∨
    (j ≠ (0, 0) ∧ j ∉ activeFourierModes N₁ N₂ ∧ -j ∈ activeFourierModes N₁ N₂) := by
  rcases j with ⟨j₁, j₂⟩
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hj
  simp only [mem_activeFourierModes, ne_eq, Prod.neg_mk, Prod.mk.injEq]
  omega

/-- Crest-to-trough wave height `h = η̃(0) - η̃(π)` of a `2π`-periodic profile. -/
def periodicWaveHeight (g : Circle2Pi → ℝ) : ℝ :=
  g 0 - g (π : Circle2Pi)

theorem periodicWaveHeight_def :
    periodicWaveHeight = fun g : Circle2Pi → ℝ ↦ g 0 - g (π : Circle2Pi) := by
  rfl

@[simp]
theorem periodicWaveHeight_apply (g : Circle2Pi → ℝ) :
    periodicWaveHeight g = g 0 - g (π : Circle2Pi) := by
  rfl

private lemma one_sub_neg_one_zpow_of_even {j : ℤ} (hj : Even j) :
    (1 : ℝ) - (-1 : ℝ) ^ j = 0 := by
  rcases hj with ⟨m, rfl⟩
  have hpow : (-1 : ℝ) ^ (m + m) = 1 := by
    rw [← two_mul, zpow_mul]
    norm_num
  rw [hpow, sub_self]

private lemma one_sub_neg_one_zpow_of_odd {j : ℤ} (hj : Odd j) :
    (1 : ℝ) - (-1 : ℝ) ^ j = 2 := by
  rcases hj with ⟨m, rfl⟩
  have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
    rw [zpow_add₀ (by norm_num), zpow_mul]
    norm_num
  rw [hpow]
  ring

/-- Finite-cutoff 1D wave-height identity `h = 4 ∑_{1 ≤ j ≤ N₁, odd} η̂_j`. -/
theorem periodicWaveHeight_finite_fourier (N₁ : ℕ) (ηhat : ℤ → ℝ)
    (heven : ∀ j, ηhat (-j) = ηhat j) :
    periodicWaveHeight (fun x ↦ ∑ j ∈ Finset.Icc (-(N₁ : ℤ)) N₁, ηhat j * (fourier j x).re) =
      4 * ∑ j ∈ (Finset.Icc (1 : ℤ) N₁).filter Odd, ηhat j := by
  simp only [periodicWaveHeight_apply, ← Finset.sum_sub_distrib, ← mul_sub, fourier_re_zero,
    fourier_re_pi]
  have hsplit : Finset.Icc (-(N₁ : ℤ)) N₁ =
      insert (0 : ℤ) (Finset.Icc (1 : ℤ) N₁ ∪ (Finset.Icc (1 : ℤ) N₁).image Neg.neg) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    constructor
    · intro ⟨hlo, hhi⟩
      rcases lt_trichotomy j 0 with hneg | rfl | hpos
      · right; right
        exact ⟨-j, ⟨by omega, by omega⟩, by omega⟩
      · left; rfl
      · right; left
        exact ⟨by omega, hhi⟩
    · rintro (rfl | ⟨h1, h2⟩ | ⟨a, ⟨h1, h2⟩, rfl⟩) <;> omega
  have hdisj0 : (0 : ℤ) ∉ Finset.Icc (1 : ℤ) N₁ ∪ (Finset.Icc (1 : ℤ) N₁).image Neg.neg := by
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_image]
    rintro (⟨h1, _⟩ | ⟨a, ⟨h1, _⟩, ha⟩) <;> omega
  have hdisj12 : Disjoint (Finset.Icc (1 : ℤ) N₁) ((Finset.Icc (1 : ℤ) N₁).image Neg.neg) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_Icc, Finset.mem_image] at hj1 hj2
    rcases hj2 with ⟨a, ⟨h1, _⟩, rfl⟩
    omega
  rw [hsplit, Finset.sum_insert hdisj0, Finset.sum_union hdisj12,
    Finset.sum_image (fun a _ b _ h ↦ neg_injective h)]
  simp only [zpow_zero, sub_self, mul_zero, zero_add]
  have hneg_sum : (∑ j ∈ Finset.Icc (1 : ℤ) N₁, ηhat (-j) * (1 - (-1 : ℝ) ^ (-j))) =
      ∑ j ∈ Finset.Icc (1 : ℤ) N₁, ηhat j * (1 - (-1 : ℝ) ^ j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [heven j, zpow_neg, ← inv_zpow, inv_neg, inv_one]
  rw [hneg_sum, ← two_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases Int.even_or_odd j with hev | hodd
  · have hnot : ¬ Odd j := Int.not_odd_iff_even.2 hev
    simp only [hnot, ↓reduceIte, one_sub_neg_one_zpow_of_even hev, mul_zero]
  · simp only [hodd, ↓reduceIte, one_sub_neg_one_zpow_of_odd hodd]
    ring

/-- Infinite-series 1D wave-height identity `h = 4 ∑_{n=0}^∞ η̂_{2n+1}` for summable even
modes. -/
theorem periodicWaveHeight_tsum_fourier (ηhat : ℤ → ℝ) (hsum : Summable ηhat)
    (heven : ∀ j, ηhat (-j) = ηhat j) :
    periodicWaveHeight (fun x ↦ ∑' j : ℤ, ηhat j * (fourier j x).re) =
      4 * ∑' n : ℕ, ηhat (2 * (n : ℤ) + 1) := by
  have hs0 : Summable fun j : ℤ ↦ ηhat j * (fourier j (0 : Circle2Pi)).re := by
    simpa [fourier_re_zero] using hsum
  have hspi : Summable fun j : ℤ ↦ ηhat j * (fourier j ((π : ℝ) : Circle2Pi)).re := by
    refine hsum.norm.of_norm_bounded fun j ↦ ?_
    simp only [Real.norm_eq_abs]
    rw [fourier_re_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, mul_one]
  rw [periodicWaveHeight_apply, ← hs0.tsum_sub hspi]
  have hs_diff : Summable fun j : ℤ ↦ ηhat j * (1 - (-1 : ℝ) ^ j) := by
    refine (hs0.sub hspi).congr fun j ↦ ?_
    rw [fourier_re_zero, fourier_re_pi]
    ring
  have hterm_eq : (fun j : ℤ ↦ ηhat j * (fourier j (0 : Circle2Pi)).re -
      ηhat j * (fourier j ((π : ℝ) : Circle2Pi)).re) =
      fun j : ℤ ↦ ηhat j * (1 - (-1 : ℝ) ^ j) := by
    ext j
    rw [fourier_re_zero, fourier_re_pi]
    ring
  rw [hterm_eq]
  let oddEmb : ℕ ⊕ ℕ → ℤ := fun s ↦ match s with
    | Sum.inl n => 2 * (n : ℤ) + 1
    | Sum.inr n => -(2 * (n : ℤ) + 1)
  have hoddEmb_inj : Function.Injective oddEmb := by
    intro a b hab
    rcases a with n | n <;> rcases b with m | m <;> dsimp [oddEmb] at hab
    · exact congrArg Sum.inl (by omega)
    · omega
    · omega
    · exact congrArg Sum.inr (by omega)
  have htsum_eq : (∑' j : ℤ, ηhat j * (1 - (-1 : ℝ) ^ j)) =
      ∑' s : ℕ ⊕ ℕ, ηhat (oddEmb s) * (1 - (-1 : ℝ) ^ (oddEmb s)) := by
    refine tsum_eq_tsum_of_ne_zero_bij (fun s ↦ oddEmb s.1)
      (fun a b h ↦ Subtype.ext (hoddEmb_inj h))
      (fun j hj ↦ ?_)
      (fun _ ↦ rfl)
    rcases Int.even_or_odd j with hev | ⟨k, rfl⟩
    · exact False.elim (hj (by dsimp only; rw [one_sub_neg_one_zpow_of_even hev, mul_zero]))
    · by_cases hk : 0 ≤ k
      · refine ⟨⟨Sum.inl k.toNat, ?_⟩, ?_⟩
        · have heq : oddEmb (Sum.inl k.toNat) = 2 * k + 1 := by
            dsimp [oddEmb]
            rw [Int.toNat_of_nonneg hk]
          rw [Function.mem_support, heq]
          exact hj
        · dsimp [oddEmb]
          rw [Int.toNat_of_nonneg hk]
      · have hnn : 0 ≤ -k - 1 := by omega
        refine ⟨⟨Sum.inr (-k - 1).toNat, ?_⟩, ?_⟩
        · have heq : oddEmb (Sum.inr (-k - 1).toNat) = 2 * k + 1 := by
            dsimp [oddEmb]
            rw [Int.toNat_of_nonneg hnn]
            ring
          rw [Function.mem_support, heq]
          exact hj
        · dsimp [oddEmb]
          rw [Int.toNat_of_nonneg hnn]
          ring
  have hs_inl : Summable fun n : ℕ ↦
      ηhat (2 * (n : ℤ) + 1) * (1 - (-1 : ℝ) ^ (2 * (n : ℤ) + 1)) :=
    hs_diff.comp_injective fun a b h ↦ by omega
  have hs_inr : Summable fun n : ℕ ↦
      ηhat (-(2 * (n : ℤ) + 1)) * (1 - (-1 : ℝ) ^ (-(2 * (n : ℤ) + 1))) :=
    hs_diff.comp_injective fun a b h ↦ by omega
  rw [htsum_eq, Summable.tsum_sum hs_inl hs_inr]
  dsimp only [oddEmb]
  have hpos_val : ∀ n : ℕ,
      ηhat (2 * (n : ℤ) + 1) * (1 - (-1 : ℝ) ^ (2 * (n : ℤ) + 1)) =
        2 * ηhat (2 * (n : ℤ) + 1) := by
    intro n
    rw [one_sub_neg_one_zpow_of_odd ⟨(n : ℤ), rfl⟩]
    ring
  have hneg_val : ∀ n : ℕ,
      ηhat (-(2 * (n : ℤ) + 1)) * (1 - (-1 : ℝ) ^ (-(2 * (n : ℤ) + 1))) =
        2 * ηhat (2 * (n : ℤ) + 1) := by
    intro n
    rw [heven (2 * (n : ℤ) + 1), zpow_neg, ← inv_zpow, inv_neg, inv_one,
      one_sub_neg_one_zpow_of_odd ⟨(n : ℤ), rfl⟩]
    ring
  simp_rw [hpos_val, hneg_val, tsum_mul_left]
  ring

/-! ### Section 3: Dispersion Relation, Pure-Gravity Uniqueness, and Critical Surface Tensions -/

/-- Deep-water capillary-gravity dispersion relation `c² = g / k + τ k`. -/
def satisfiesDispersionRel (g τ k c : ℝ) : Prop :=
  c ^ 2 = g / k + τ * k

theorem satisfiesDispersionRel_def (g τ k c : ℝ) :
    satisfiesDispersionRel g τ k c = (c ^ 2 = g / k + τ * k) := by
  rfl

@[simp]
theorem satisfiesDispersionRel_iff (g τ k c : ℝ) :
    satisfiesDispersionRel g τ k c ↔ c ^ 2 = g / k + τ * k :=
  Iff.rfl

/-- Coexistence condition `τ = g / (k₁ k₂)` for two distinct positive wavenumbers sharing speed
`c`. -/
theorem dispersion_coexistence_eq {g τ k₁ k₂ c : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hne : k₁ ≠ k₂) (h1 : satisfiesDispersionRel g τ k₁ c)
    (h2 : satisfiesDispersionRel g τ k₂ c) :
    τ = g / (k₁ * k₂) := by
  rw [satisfiesDispersionRel_iff] at h1 h2
  have h1' : c ^ 2 * k₁ = g + τ * k₁ ^ 2 := by
    field_simp [hk₁.ne'] at h1 ⊢
    linarith
  have h2' : c ^ 2 * k₂ = g + τ * k₂ ^ 2 := by
    field_simp [hk₂.ne'] at h2 ⊢
    linarith
  have hdiff : c ^ 2 * (k₁ - k₂) = τ * (k₁ ^ 2 - k₂ ^ 2) := by linarith
  have hk_sub : k₁ - k₂ ≠ 0 := sub_ne_zero.mpr hne
  have hc2 : c ^ 2 = τ * (k₁ + k₂) := by
    have hfac : τ * (k₁ ^ 2 - k₂ ^ 2) = τ * (k₁ + k₂) * (k₁ - k₂) := by ring
    rw [hfac] at hdiff
    exact mul_right_cancel₀ hk_sub hdiff
  rw [hc2] at h1'
  have hg : g = τ * (k₁ * k₂) := by linarith
  field_simp [hk₁.ne', hk₂.ne']
  linarith

/-- Squared wave speed `c² = (k₁ + k₂) τ` at a capillary-gravity wavenumber coexistence. -/
theorem dispersion_waveSpeedSq_eq {g τ k₁ k₂ c : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hne : k₁ ≠ k₂) (h1 : satisfiesDispersionRel g τ k₁ c)
    (h2 : satisfiesDispersionRel g τ k₂ c) :
    c ^ 2 = (k₁ + k₂) * τ := by
  have hτ := dispersion_coexistence_eq hk₁ hk₂ hne h1 h2
  rw [satisfiesDispersionRel_iff] at h1
  rw [hτ] at h1 ⊢
  field_simp [hk₁.ne', hk₂.ne'] at h1 ⊢
  linarith

/-- Pure-gravity dispersion injectivity: for `τ = 0` and `g > 0`, a wave speed `c` determines a
unique positive wavenumber `k`, ruling out small-amplitude quasi-periodic bifurcations from the
zero solution. -/
theorem dispersion_pure_gravity_unique {g k₁ k₂ c : ℝ} (hg : 0 < g) (hk₁ : 0 < k₁)
    (hk₂ : 0 < k₂) (h1 : satisfiesDispersionRel g 0 k₁ c)
    (h2 : satisfiesDispersionRel g 0 k₂ c) :
    k₁ = k₂ := by
  rw [satisfiesDispersionRel_iff, zero_mul, add_zero] at h1 h2
  have hdiv : g / k₁ = g / k₂ := h1.symm.trans h2
  have hmul : g * k₂ = g * k₁ := (div_eq_div_iff hk₁.ne' hk₂.ne').mp hdiv
  exact (mul_left_cancel₀ hg.ne' hmul).symm

/-- Irrationality of `1 / √2`. -/
theorem irrational_inv_sqrt_two : Irrational (1 / Real.sqrt 2) := by
  rw [one_div]
  exact irrational_sqrt_two.inv

/-- Complete `iff` classification of the four critical surface tension values `τ > 1 / 2` where
wavenumber `1` coexists with `l₁ + (1 / √2) l₂ > 0` (`l₂ ∈ {1, -1}`, `g = 1`). -/
theorem criticalSurfaceTension_iff (τ : ℝ) :
    (1 / 2 < τ ∧ ∃ (l₁ l₂ : ℤ) (c : ℝ),
      (l₂ = 1 ∨ l₂ = -1) ∧
      0 < (l₁ : ℝ) + (1 / Real.sqrt 2) * (l₂ : ℝ) ∧
      satisfiesDispersionRel 1 τ 1 c ∧
      satisfiesDispersionRel 1 τ ((l₁ : ℝ) + (1 / Real.sqrt 2) * (l₂ : ℝ)) c) ↔
    (τ = (1 - 1 / Real.sqrt 2)⁻¹ ∨
     τ = (1 / Real.sqrt 2)⁻¹ ∨
     τ = (2 - 1 / Real.sqrt 2)⁻¹ ∨
     τ = (1 + 1 / Real.sqrt 2)⁻¹) := by
  set r : ℝ := 1 / Real.sqrt 2
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsqrt_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_gt1 : 1 < Real.sqrt 2 := by nlinarith
  have hsqrt_lt2 : Real.sqrt 2 < 2 := by nlinarith
  have hr_pos : 0 < r := by positivity
  have hr_gt_half : 1 / 2 < r := by
    rw [show r = 1 / Real.sqrt 2 from rfl, lt_div_iff₀ hsqrt_pos]
    linarith
  have hr_lt_one : r < 1 := by
    rw [show r = 1 / Real.sqrt 2 from rfl, div_lt_one hsqrt_pos]
    exact hsqrt_gt1
  have hr_irr : Irrational r := irrational_inv_sqrt_two
  constructor
  · rintro ⟨hτ_half, l₁, l₂, c, hl₂, hk₂_pos, h1, h2⟩
    set k₂ : ℝ := (l₁ : ℝ) + r * (l₂ : ℝ)
    have hk₂_ne1 : k₂ ≠ 1 := by
      intro hk1
      rcases hl₂ with rfl | rfl
      · have hr_int : r = ((1 - l₁ : ℤ) : ℝ) := by
          have h1' : (l₁ : ℝ) + r * ((1 : ℤ) : ℝ) = 1 := hk1
          simp only [Int.cast_one, mul_one] at h1'
          push_cast
          linarith
        exact hr_irr.ne_int (1 - l₁) hr_int
      · have hr_int : r = ((l₁ - 1 : ℤ) : ℝ) := by
          have h1' : (l₁ : ℝ) + r * ((-1 : ℤ) : ℝ) = 1 := hk1
          simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one] at h1'
          push_cast
          linarith
        exact hr_irr.ne_int (l₁ - 1) hr_int
    have hτ_eq : τ = k₂⁻¹ := by
      have hco := dispersion_coexistence_eq zero_lt_one hk₂_pos hk₂_ne1.symm h1 h2
      simpa [one_div, one_mul] using hco
    have hk₂_lt2 : k₂ < 2 := by
      have hmul : τ * k₂ = 1 := by rw [hτ_eq, inv_mul_cancel₀ hk₂_pos.ne']
      nlinarith
    rcases hl₂ with rfl | rfl
    · have hl1_gt : (-1 : ℝ) < (l₁ : ℝ) := by
        simp only [k₂, Int.cast_one, mul_one] at hk₂_pos
        linarith
      have hl1_lt : (l₁ : ℝ) < 2 := by
        simp only [k₂, Int.cast_one, mul_one] at hk₂_lt2
        linarith
      have hl1_ge : 0 ≤ l₁ := by
        have hlt : (-1 : ℤ) < l₁ := Int.cast_lt.1 (by exact_mod_cast hl1_gt)
        omega
      have hl1_le : l₁ ≤ 1 := by
        have hlt : l₁ < (2 : ℤ) := Int.cast_lt.1 (by exact_mod_cast hl1_lt)
        omega
      rcases (by omega : l₁ = 0 ∨ l₁ = 1) with rfl | rfl
      · right; left
        simpa [k₂] using hτ_eq
      · right; right; right
        simpa [k₂] using hτ_eq
    · have hl1_gt : (0 : ℝ) < (l₁ : ℝ) := by
        simp only [k₂, Int.cast_neg, Int.cast_one, mul_neg, mul_one] at hk₂_pos
        linarith
      have hl1_lt : (l₁ : ℝ) < 3 := by
        simp only [k₂, Int.cast_neg, Int.cast_one, mul_neg, mul_one] at hk₂_lt2
        linarith
      have hl1_ge : 1 ≤ l₁ := by
        have hlt : (0 : ℤ) < l₁ := Int.cast_lt.1 (by exact_mod_cast hl1_gt)
        omega
      have hl1_le : l₁ ≤ 2 := by
        have hlt : l₁ < (3 : ℤ) := Int.cast_lt.1 (by exact_mod_cast hl1_lt)
        omega
      rcases (by omega : l₁ = 1 ∨ l₁ = 2) with rfl | rfl
      · left
        simpa [k₂, sub_eq_add_neg] using hτ_eq
      · right; right; left
        simpa [k₂, sub_eq_add_neg] using hτ_eq
  · intro hτ_cases
    have hwit : ∀ (l₁ l₂ : ℤ) (hk_pos : 0 < (l₁ : ℝ) + r * (l₂ : ℝ))
        (hk_lt2 : (l₁ : ℝ) + r * (l₂ : ℝ) < 2)
        (hτk : τ = ((l₁ : ℝ) + r * (l₂ : ℝ))⁻¹),
        1 / 2 < τ ∧ ∃ c : ℝ, satisfiesDispersionRel 1 τ 1 c ∧
          satisfiesDispersionRel 1 τ ((l₁ : ℝ) + r * (l₂ : ℝ)) c := by
      intro l₁ l₂ hk_pos hk_lt2 hτk
      set k₂ : ℝ := (l₁ : ℝ) + r * (l₂ : ℝ)
      have hτ_half : 1 / 2 < τ := by
        rw [hτk, ← one_div, lt_div_iff₀ hk_pos]
        linarith
      refine ⟨hτ_half, Real.sqrt (1 + τ), ?_, ?_⟩
      · rw [satisfiesDispersionRel_iff, Real.sq_sqrt (by linarith)]
        ring
      · rw [satisfiesDispersionRel_iff, Real.sq_sqrt (by linarith), hτk,
          inv_mul_cancel₀ hk_pos.ne']
        ring
    rcases hτ_cases with h | h | h | h
    · obtain ⟨hτ_half, c, hc1, hc2⟩ := hwit 1 (-1) (by simp; linarith) (by simp; linarith)
        (by simpa [sub_eq_add_neg] using h)
      exact ⟨hτ_half, 1, -1, c, Or.inr rfl, by simp; linarith, hc1, hc2⟩
    · obtain ⟨hτ_half, c, hc1, hc2⟩ := hwit 0 1 (by simp; linarith) (by simp; linarith)
        (by simpa using h)
      exact ⟨hτ_half, 0, 1, c, Or.inl rfl, by simp; linarith, hc1, hc2⟩
    · obtain ⟨hτ_half, c, hc1, hc2⟩ := hwit 2 (-1) (by simp; linarith) (by simp; linarith)
        (by simpa [sub_eq_add_neg] using h)
      exact ⟨hτ_half, 2, -1, c, Or.inr rfl, by simp; linarith, hc1, hc2⟩
    · obtain ⟨hτ_half, c, hc1, hc2⟩ := hwit 1 1 (by simp; linarith) (by simp; linarith)
        (by simpa using h)
      exact ⟨hτ_half, 1, 1, c, Or.inl rfl, by simp; linarith, hc1, hc2⟩

/-! ### Section 4: Resonant Line, Quasi-Periodic Wave Height Symmetry, and Torus Recurrence -/

/-- For an irrational wavenumber `k`, the only integer lattice point lying on the resonant line
`j₁ + k j₂ = 0` is `(0, 0)`. -/
theorem resonantLine_eq_zero_of_irrational {k : ℝ} (hk : Irrational k) {j : ℤ × ℤ}
    (hj : (j.1 : ℝ) + k * (j.2 : ℝ) = 0) :
    j = (0, 0) := by
  rcases j with ⟨j₁, j₂⟩
  by_cases hj₂ : j₂ = 0
  · subst hj₂
    simp only [Int.cast_zero, mul_zero, add_zero] at hj
    exact Prod.ext (Int.cast_eq_zero.mp hj) rfl
  · exfalso
    have hj₂R : (j₂ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hj₂
    have hk_rat : (((-j₁ : ℚ) / (j₂ : ℚ) : ℚ) : ℝ) = k := by
      push_cast
      field_simp
      linarith
    exact hk ⟨(-j₁ : ℚ) / (j₂ : ℚ), hk_rat⟩

/-- Quasi-periodic branch wave height `h = η(0, 0) - η(π, 0)`. -/
def qpWaveHeight (η : Torus2 → ℝ) : ℝ :=
  η (0, 0) - η ((π : Circle2Pi), 0)

theorem qpWaveHeight_def :
    qpWaveHeight = fun η : Torus2 → ℝ ↦ η (0, 0) - η ((π : Circle2Pi), 0) := by
  rfl

@[simp]
theorem qpWaveHeight_apply (η : Torus2 → ℝ) :
    qpWaveHeight η = η (0, 0) - η ((π : Circle2Pi), 0) := by
  rfl

/-- Half-period shifted quasi-periodic wave height `h₁ = η(0, π) - η(π, π)`. -/
def qpWaveHeightShifted (η : Torus2 → ℝ) : ℝ :=
  η (0, (π : Circle2Pi)) - η ((π : Circle2Pi), (π : Circle2Pi))

theorem qpWaveHeightShifted_def :
    qpWaveHeightShifted =
      fun η : Torus2 → ℝ ↦ η (0, (π : Circle2Pi)) - η ((π : Circle2Pi), (π : Circle2Pi)) := by
  rfl

@[simp]
theorem qpWaveHeightShifted_apply (η : Torus2 → ℝ) :
    qpWaveHeightShifted η = η (0, (π : Circle2Pi)) - η ((π : Circle2Pi), (π : Circle2Pi)) := by
  rfl

/-- On a periodic torus profile, `qpWaveHeight` and `qpWaveHeightShifted` coincide with the 1D
periodic wave height. -/
theorem qpWaveHeight_eq_periodicWaveHeight {η : Torus2 → ℝ} (hper : IsPeriodicTorus η) :
    qpWaveHeight η = periodicWaveHeight (fun α₁ ↦ η (α₁, 0)) ∧
      qpWaveHeightShifted η = qpWaveHeight η := by
  rw [isPeriodicTorus_iff] at hper
  simp only [qpWaveHeight_apply, qpWaveHeightShifted_apply, periodicWaveHeight_apply,
    hper 0 (π : Circle2Pi), hper (π : Circle2Pi) (π : Circle2Pi), and_self]

/-- Branch symmetry identity `h₁(θ) = h(-θ)` under the half-period shift symmetry
`η(-θ)(α₁, α₂) = η(θ)(α₁, α₂ + π)`. -/
theorem qpWaveHeightShifted_eq_neg_param {η : ℝ → Torus2 → ℝ}
    (hsym : ∀ θ : ℝ, ∀ x : Torus2, η (-θ) x = η θ (x.1, x.2 + (π : Circle2Pi)))
    (θ : ℝ) :
    qpWaveHeightShifted (η θ) = qpWaveHeight (η (-θ)) := by
  simp only [qpWaveHeightShifted_apply, qpWaveHeight_apply, hsym, zero_add]

/-- Extrema transfer under the branch shift symmetry: if `(0, 0)` and `(π, 0)` maximize and
minimize `η(-θ)`, then `(0, π)` and `(π, π)` maximize and minimize `η(θ)`. -/
theorem qpWaveHeightShifted_extrema_of_neg_param {η : ℝ → Torus2 → ℝ}
    (hsym : ∀ θ : ℝ, ∀ x : Torus2, η (-θ) x = η θ (x.1, x.2 + (π : Circle2Pi)))
    {θ : ℝ}
    (hmax : ∀ x : Torus2, η (-θ) x ≤ η (-θ) (0, 0))
    (hmin : ∀ x : Torus2, η (-θ) ((π : Circle2Pi), 0) ≤ η (-θ) x) :
    (∀ x : Torus2, η θ x ≤ η θ (0, (π : Circle2Pi))) ∧
      (∀ x : Torus2, η θ ((π : Circle2Pi), (π : Circle2Pi)) ≤ η θ x) := by
  have hpi2 : (π : Circle2Pi) + (π : Circle2Pi) = 0 := by
    rw [← AddCircle.coe_add, ← two_mul, AddCircle.coe_period]
  have hinv : ∀ x : Torus2, η θ x = η (-θ) (x.1, x.2 + (π : Circle2Pi)) := by
    intro x
    rw [hsym θ (x.1, x.2 + (π : Circle2Pi)), add_assoc, hpi2, add_zero]
  constructor
  · intro x
    rw [hinv x]
    simpa [hsym θ (0, 0)] using hmax (x.1, x.2 + (π : Circle2Pi))
  · intro x
    rw [hinv x]
    simpa [hsym θ ((π : Circle2Pi), 0)] using hmin (x.1, x.2 + (π : Circle2Pi))

/-- Distance `e₁(Q) = min({Q k}, 1 - {Q k})` from `Q k` to the nearest integer. -/
def torusApproxErr (k : ℝ) (Q : ℕ) : ℝ :=
  min (Int.fract ((Q : ℝ) * k)) (1 - Int.fract ((Q : ℝ) * k))

theorem torusApproxErr_def (k : ℝ) :
    torusApproxErr k =
      fun Q : ℕ ↦ min (Int.fract ((Q : ℝ) * k)) (1 - Int.fract ((Q : ℝ) * k)) := by
  rfl

@[simp]
theorem torusApproxErr_apply (k : ℝ) (Q : ℕ) :
    torusApproxErr k Q = min (Int.fract ((Q : ℝ) * k)) (1 - Int.fract ((Q : ℝ) * k)) := by
  rfl

/-- Exact nearest-integer distance identity `e₁(Q) = |round(Q k) - Q k|`. -/
theorem torusApproxErr_eq_abs_round (k : ℝ) (Q : ℕ) :
    torusApproxErr k Q = |(round ((Q : ℝ) * k) : ℝ) - (Q : ℝ) * k| := by
  rw [torusApproxErr_apply, ← abs_sub_round_eq_min ((Q : ℝ) * k), abs_sub_comm]

theorem torusApproxErr_nonneg (k : ℝ) (Q : ℕ) : 0 ≤ torusApproxErr k Q := by
  rw [torusApproxErr_eq_abs_round]
  exact abs_nonneg _

theorem torusApproxErr_le_half (k : ℝ) (Q : ℕ) : torusApproxErr k Q ≤ 1 / 2 := by
  rw [torusApproxErr_eq_abs_round, abs_sub_comm]
  exact abs_sub_round _

/-- Rational approximation error `e₂(Q) = |round(Q k) / Q - k| = e₁(Q) / Q` for `Q > 0`. -/
theorem abs_round_div_sub_eq_torusApproxErr_div (k : ℝ) {Q : ℕ} (hQ : 0 < Q) :
    |(round ((Q : ℝ) * k) : ℝ) / (Q : ℝ) - k| = torusApproxErr k Q / (Q : ℝ) := by
  have hQR : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  calc
    |(round ((Q : ℝ) * k) : ℝ) / (Q : ℝ) - k|
        = |((round ((Q : ℝ) * k) : ℝ) - (Q : ℝ) * k) / (Q : ℝ)| := by
          congr 1
          field_simp [hQR.ne']
    _ = |(round ((Q : ℝ) * k) : ℝ) - (Q : ℝ) * k| / |(Q : ℝ)| := abs_div _ _
    _ = torusApproxErr k Q / (Q : ℝ) := by
          rw [abs_of_pos hQR, ← torusApproxErr_eq_abs_round]

/-- Torus recurrence along the characteristic line: advancing `α` by `2 π Q` leaves the first
torus coordinate invariant and shifts the second coordinate by
`2 π (Q k - round(Q k))`. -/
theorem extract1D_shift_two_pi_mul {β : Type*} (k : ℝ) (f : Torus2 → β)
    (α : ℝ) (Q : ℕ) :
    extract1D k f (α + 2 * π * (Q : ℝ)) =
      f ((α : Circle2Pi),
        ((k * α + 2 * π * ((Q : ℝ) * k - (round ((Q : ℝ) * k) : ℝ)) : ℝ) : Circle2Pi)) := by
  rw [extract1D_apply]
  congr 1
  apply Prod.ext <;> dsimp only
  · have h1 : α + 2 * π * (Q : ℝ) = α + (Q : ℤ) • (2 * π) := by
      rw [zsmul_eq_mul]
      push_cast
      ring
    rw [h1, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  · set P : ℤ := round ((Q : ℝ) * k)
    have h2 : k * (α + 2 * π * (Q : ℝ)) =
        (k * α + 2 * π * ((Q : ℝ) * k - (P : ℝ))) + P • (2 * π) := by
      rw [zsmul_eq_mul]
      ring
    rw [h2, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]

/-- Magnitude of the vertical torus displacement after `Q` cycles equals `2 π e₁(Q)`. -/
theorem abs_two_pi_mul_sub_round (k : ℝ) (Q : ℕ) :
    |2 * π * ((Q : ℝ) * k - (round ((Q : ℝ) * k) : ℝ))| =
      2 * π * torusApproxErr k Q := by
  rw [abs_mul, abs_of_pos Real.two_pi_pos, torusApproxErr_eq_abs_round, abs_sub_comm]

/-- Nearest integer `round(17 / √2) = 12` for the quasi-periodic recurrence benchmark
`k = 1 / √2`, `Q = 17`. -/
theorem round_seventeen_div_sqrt_two :
    round (17 * (1 / Real.sqrt 2)) = 12 := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsqrt_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlo : (12 : ℝ) < (17 : ℝ) / Real.sqrt 2 := by
    rw [lt_div_iff₀ hsqrt_pos]
    nlinarith
  have hhi : (17 : ℝ) / Real.sqrt 2 < 12 + 21 / 1000 := by
    rw [div_lt_iff₀ hsqrt_pos]
    nlinarith
  rw [round_eq, Int.floor_eq_iff]
  push_cast
  rw [mul_one_div]
  constructor <;> linarith

/-- Exact value and upper bound `e₁(17) = 17 / √2 - 12 < 0.021` for `k = 1 / √2`. -/
theorem torusApproxErr_inv_sqrt_two_seventeen :
    torusApproxErr (1 / Real.sqrt 2) 17 = 17 / Real.sqrt 2 - 12 ∧
      torusApproxErr (1 / Real.sqrt 2) 17 < 21 / 1000 := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsqrt_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlo : (12 : ℝ) < (17 : ℝ) / Real.sqrt 2 := by
    rw [lt_div_iff₀ hsqrt_pos]
    nlinarith
  have hhi : (17 : ℝ) / Real.sqrt 2 < 12 + 21 / 1000 := by
    rw [div_lt_iff₀ hsqrt_pos]
    nlinarith
  have heq : torusApproxErr (1 / Real.sqrt 2) 17 = 17 / Real.sqrt 2 - 12 := by
    rw [torusApproxErr_eq_abs_round]
    simp only [Nat.cast_ofNat, round_seventeen_div_sqrt_two, Int.cast_ofNat]
    rw [mul_one_div, abs_of_neg (by linarith)]
    ring
  exact ⟨heq, by linarith⟩

/-! ### Chebyshev Polynomial Evaluation at Zero -/

/-- Evaluation of an even-order Chebyshev polynomial of the first kind at zero:
`T_{2m}(0) = (-1)^m`. -/
theorem chebyshevT_eval_zero_even (m : ℕ) :
    (Polynomial.Chebyshev.T ℝ (2 * m)).eval 0 = (-1 : ℝ) ^ m := by
  rw [Polynomial.Chebyshev.T_eval_zero]
  have hev : Even (2 * (m : ℤ)) := ⟨(m : ℤ), by ring⟩
  simp [hev, mul_div_cancel_left₀ _ (by norm_num : (2 : ℤ) ≠ 0), Int.negOnePow_def]

/-- Evaluation of an odd-order Chebyshev polynomial of the first kind at zero:
`T_{2m+1}(0) = 0`. -/
theorem chebyshevT_eval_zero_odd (m : ℕ) :
    (Polynomial.Chebyshev.T ℝ (2 * m + 1)).eval 0 = 0 := by
  rw [Polynomial.Chebyshev.T_eval_zero]
  have hodd : ¬ Even (2 * (m : ℤ) + 1) := by
    rintro ⟨k, hk⟩
    omega
  simp [hodd]

/-- Evaluating a bivariate Chebyshev series at `(0, 0)` retains only even-index terms with
alternating signs `(-1)^(m + n)`. -/
theorem tsum_chebyshev_eval_zero (c : ℕ × ℕ → ℝ) (hc : Summable c) :
    (∑' p : ℕ × ℕ,
      c p * (Polynomial.Chebyshev.T ℝ p.1).eval 0 * (Polynomial.Chebyshev.T ℝ p.2).eval 0) =
      ∑' p : ℕ × ℕ, (-1 : ℝ) ^ (p.1 + p.2) * c (2 * p.1, 2 * p.2) := by
  let f : ℕ × ℕ → ℝ := fun p ↦
    c p * (Polynomial.Chebyshev.T ℝ p.1).eval 0 * (Polynomial.Chebyshev.T ℝ p.2).eval 0
  let g : ℕ × ℕ → ℕ × ℕ := fun p ↦ (2 * p.1, 2 * p.2)
  have hg : Function.Injective g := fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h ↦ by
    simp only [g, Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
  have hsupp : ∀ p ∉ Set.range g, f p = 0 := by
    rintro ⟨p₁, p₂⟩ hnot
    have hne : ¬ (Even p₁ ∧ Even p₂) := fun ⟨⟨k₁, _⟩, ⟨k₂, _⟩⟩ ↦
      hnot ⟨(k₁, k₂), Prod.ext (by dsimp [g]; omega) (by dsimp [g]; omega)⟩
    rcases not_and_or.mp hne with hp₁ | hp₂
    · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hp₁
      simp [f, show ((2 * k + 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 1 by omega, chebyshevT_eval_zero_odd k]
    · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hp₂
      simp [f, show ((2 * k + 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 1 by omega, chebyshevT_eval_zero_odd k]
  have hsum_f : Summable f := by
    refine .of_norm_bounded hc.abs fun ⟨p₁, p₂⟩ ↦ ?_
    have hT : ∀ k : ℕ, |(Polynomial.Chebyshev.T ℝ k).eval 0| ≤ 1 := fun k ↦ by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [← two_mul, show ((2 * m : ℕ) : ℤ) = 2 * (m : ℤ) by omega,
          chebyshevT_eval_zero_even, abs_pow, abs_neg, abs_one, one_pow]
      · rw [show ((2 * m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 by omega,
          chebyshevT_eval_zero_odd, abs_zero]; norm_num
    rw [Real.norm_eq_abs]; dsimp [f]; rw [abs_mul, abs_mul]
    calc
      |c (p₁, p₂)| * |(Polynomial.Chebyshev.T ℝ p₁).eval 0| *
          |(Polynomial.Chebyshev.T ℝ p₂).eval 0| ≤ |c (p₁, p₂)| * 1 * 1 := by
        gcongr <;> [exact hT p₁; exact hT p₂]
      _ = |c (p₁, p₂)| := by ring
  rw [← ((hg.hasSum_iff hsupp).mpr hsum_f.hasSum).tsum_eq]
  refine tsum_congr fun p ↦ ?_
  simp only [Function.comp_apply, f, g, Nat.cast_mul, Nat.cast_ofNat]
  rw [chebyshevT_eval_zero_even p.1, chebyshevT_eval_zero_even p.2, pow_add]; ring

/-! ### Record Minima of `e₁(Q)` and `e₂(Q)` for `k = 1 / √2` on `1 ≤ Q ≤ 50` -/

private lemma inv_sqrt_two_bounds :
    (707106 : ℝ) / 1000000 < 1 / Real.sqrt 2 ∧ 1 / Real.sqrt 2 < 707107 / 1000000 := by
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlo : 1000000 < 707107 * Real.sqrt 2 := by
    have h1 : (1000000 : ℝ) ^ 2 < (707107 * Real.sqrt 2) ^ 2 := by rw [mul_pow, hsq]; norm_num
    nlinarith
  have hhi : 707106 * Real.sqrt 2 < 1000000 := by
    have h1 : (707106 * Real.sqrt 2) ^ 2 < (1000000 : ℝ) ^ 2 := by rw [mul_pow, hsq]; norm_num
    nlinarith
  exact ⟨by rw [lt_div_iff₀ hpos]; linarith, by rw [div_lt_iff₀ hpos]; linarith⟩

private def pApprox (Q : ℕ) : ℤ := ((Q : ℤ) * 707106 + 500000) / 1000000

private def eScaledLo (Q : ℕ) : ℤ :=
  if (Q : ℤ) * 707107 < pApprox Q * 1000000 then pApprox Q * 1000000 - (Q : ℤ) * 707107
  else (Q : ℤ) * 707106 - pApprox Q * 1000000

private def eScaledHi (Q : ℕ) : ℤ :=
  if (Q : ℤ) * 707107 < pApprox Q * 1000000 then pApprox Q * 1000000 - (Q : ℤ) * 707106
  else (Q : ℤ) * 707107 - pApprox Q * 1000000

private lemma pApprox_prop_decide :
    ∀ Q ∈ Finset.Icc 1 50,
      (2 * pApprox Q - 1) * 1000000 < 2 * (Q : ℤ) * 707106 ∧
        2 * (Q : ℤ) * 707107 < (2 * pApprox Q + 1) * 1000000 ∧
        ((Q : ℤ) * 707107 < pApprox Q * 1000000 ∨ pApprox Q * 1000000 < (Q : ℤ) * 707106) := by
  decide

private lemma round_inv_sqrt_two_of_le {Q : ℕ} (hQ1 : 1 ≤ Q) (hQ50 : Q ≤ 50) :
    round ((Q : ℝ) * (1 / Real.sqrt 2)) = pApprox Q := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hk_lo, hk_hi⟩ := inv_sqrt_two_bounds
  obtain ⟨hp1, hp2, _⟩ := pApprox_prop_decide Q (Finset.mem_Icc.mpr ⟨hQ1, hQ50⟩)
  have hp1R : ((2 * pApprox Q - 1 : ℤ) : ℝ) * 1000000 < 2 * (Q : ℝ) * 707106 := by
    exact_mod_cast hp1
  have hp2R : 2 * (Q : ℝ) * 707107 < ((2 * pApprox Q + 1 : ℤ) : ℝ) * 1000000 := by
    exact_mod_cast hp2
  push_cast at hp1R hp2R
  have hm_lo := mul_lt_mul_of_pos_left hk_lo hQpos
  have hm_hi := mul_lt_mul_of_pos_left hk_hi hQpos
  rw [round_eq, Int.floor_eq_iff]; constructor <;> linarith

private lemma torusApproxErr_bounds_of_le {Q : ℕ} (hQ1 : 1 ≤ Q) (hQ50 : Q ≤ 50) :
    (eScaledLo Q : ℝ) / 1000000 < torusApproxErr (1 / Real.sqrt 2) Q ∧
      torusApproxErr (1 / Real.sqrt 2) Q < (eScaledHi Q : ℝ) / 1000000 := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hk_lo, hk_hi⟩ := inv_sqrt_two_bounds
  obtain ⟨_, _, hsign⟩ := pApprox_prop_decide Q (Finset.mem_Icc.mpr ⟨hQ1, hQ50⟩)
  rw [torusApproxErr_eq_abs_round, round_inv_sqrt_two_of_le hQ1 hQ50]
  have hmul_lo := mul_lt_mul_of_pos_left hk_lo hQpos
  have hmul_hi := mul_lt_mul_of_pos_left hk_hi hQpos
  rcases hsign with hgt | hlt
  · have hgtR : (Q : ℝ) * 707107 < (pApprox Q : ℝ) * 1000000 := by exact_mod_cast hgt
    rw [abs_of_pos (by linarith)]
    simp only [eScaledLo, eScaledHi, hgt, ↓reduceIte, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat]; constructor <;> linarith
  · have hltR : (pApprox Q : ℝ) * 1000000 < (Q : ℝ) * 707106 := by exact_mod_cast hlt
    have hnot : ¬ (Q : ℤ) * 707107 < pApprox Q * 1000000 := by omega
    rw [abs_of_neg (by linarith)]
    simp only [eScaledLo, eScaledHi, hnot, ↓reduceIte, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat]; constructor <;> linarith

private lemma torusApproxErr_div_eq_of_cross_mul {Q q : ℕ} (hQ1 : 1 ≤ Q) (hQ50 : Q ≤ 50)
    (hq1 : 1 ≤ q) (hq50 : q ≤ 50) (hcross : pApprox Q * (q : ℤ) = pApprox q * (Q : ℤ)) :
    torusApproxErr (1 / Real.sqrt 2) Q / (Q : ℝ) =
      torusApproxErr (1 / Real.sqrt 2) q / (q : ℝ) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← abs_round_div_sub_eq_torusApproxErr_div _ (by omega),
    ← abs_round_div_sub_eq_torusApproxErr_div _ (by omega),
    round_inv_sqrt_two_of_le hQ1 hQ50, round_inv_sqrt_two_of_le hq1 hq50]
  have hcrossR : (pApprox Q : ℝ) * (q : ℝ) = (pApprox q : ℝ) * (Q : ℝ) := by exact_mod_cast hcross
  have hfrac : (pApprox Q : ℝ) / (Q : ℝ) = (pApprox q : ℝ) / (q : ℝ) := by
    field_simp [hQpos.ne', hqpos.ne']; linarith
  rw [hfrac]

private lemma torusApproxErr_div_lt_of_scaled {a b : ℕ} (ha1 : 1 ≤ a) (ha50 : a ≤ 50)
    (hb1 : 1 ≤ b) (hb50 : b ≤ 50) (h : eScaledHi a * (b : ℤ) ≤ eScaledLo b * (a : ℤ)) :
    torusApproxErr (1 / Real.sqrt 2) a / (a : ℝ) <
      torusApproxErr (1 / Real.sqrt 2) b / (b : ℝ) := by
  have hapos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨_, ha_hi⟩ := torusApproxErr_bounds_of_le ha1 ha50
  obtain ⟨hb_lo, _⟩ := torusApproxErr_bounds_of_le hb1 hb50
  have hR : (eScaledHi a : ℝ) * (b : ℝ) ≤ (eScaledLo b : ℝ) * (a : ℝ) := by exact_mod_cast h
  rw [div_lt_div_iff₀ hapos hbpos]
  have h1 := mul_lt_mul_of_pos_right ha_hi hbpos
  have h2 := mul_lt_mul_of_pos_right hb_lo hapos; linarith

private lemma eScaled_record_decide :
    ∀ Q ∈ Finset.Icc 1 50,
      (Q ∈ ({1, 3, 7, 17, 41} : Finset ℕ) →
        ∀ q ∈ Finset.Icc 1 Q, q ≠ Q → eScaledHi Q ≤ eScaledLo q) ∧
      (Q ∉ ({1, 3, 7, 17, 41} : Finset ℕ) → ∃ q ∈ Finset.Icc 1 Q, eScaledHi q < eScaledLo Q) := by
  decide

private lemma eScaled_div_strict_decide :
    ∀ Q ∈ Finset.Icc 1 50,
      (Q ∈ ({1, 2, 3, 7, 10, 17, 41} : Finset ℕ) →
        ∀ q ∈ Finset.Icc 1 (Q - 1), eScaledHi Q * (q : ℤ) < eScaledLo q * (Q : ℤ)) ∧
      (Q ∉ ({1, 2, 3, 7, 10, 17, 41} : Finset ℕ) →
        ∃ q ∈ Finset.Icc 1 (Q - 1),
          pApprox Q * (q : ℤ) = pApprox q * (Q : ℤ) ∨
            eScaledHi q * (Q : ℤ) < eScaledLo Q * (q : ℤ)) := by
  decide

private lemma eScaled_div_weak_decide :
    ∀ Q ∈ Finset.Icc 1 50,
      (Q ∈ ({1, 2, 3, 6, 7, 10, 17, 34, 41} : Finset ℕ) →
        ∀ q ∈ Finset.Icc 1 Q, q ≠ Q →
          pApprox Q * (q : ℤ) = pApprox q * (Q : ℤ) ∨
            eScaledHi Q * (q : ℤ) ≤ eScaledLo q * (Q : ℤ)) ∧
      (Q ∉ ({1, 2, 3, 6, 7, 10, 17, 34, 41} : Finset ℕ) →
        ∃ q ∈ Finset.Icc 1 Q, eScaledHi q * (Q : ℤ) < eScaledLo Q * (q : ℤ)) := by
  decide

/-- Exact classification of the record minima of `e₁(Q)` for `k = 1 / √2` on `1 ≤ Q ≤ 50`:
`Q ∈ {1, 3, 7, 17, 41}`, corresponding to `1/1, 2/3, 5/7, 12/17, 29/41`. -/
theorem torusApproxErr_inv_sqrt_two_record_minima_iff {Q : ℕ} (hQ1 : 1 ≤ Q) (hQ50 : Q ≤ 50) :
    (∀ q : ℕ, 1 ≤ q → q ≤ Q →
        torusApproxErr (1 / Real.sqrt 2) Q ≤ torusApproxErr (1 / Real.sqrt 2) q) ↔
      Q ∈ ({1, 3, 7, 17, 41} : Finset ℕ) := by
  obtain ⟨hmem, hnot⟩ := eScaled_record_decide Q (Finset.mem_Icc.mpr ⟨hQ1, hQ50⟩)
  refine ⟨fun hmin ↦ ?_, fun hQ q hq1 hqQ ↦ ?_⟩
  · by_contra hQ
    obtain ⟨q, hq_mem, hq_lt⟩ := hnot hQ; rw [Finset.mem_Icc] at hq_mem
    have hlt := hmin q hq_mem.1 hq_mem.2
    obtain ⟨hQ_lo, _⟩ := torusApproxErr_bounds_of_le hQ1 hQ50
    obtain ⟨_, hq_hi⟩ := torusApproxErr_bounds_of_le hq_mem.1 (by omega)
    have hR : (eScaledHi q : ℝ) < (eScaledLo Q : ℝ) := by exact_mod_cast hq_lt
    linarith
  · by_cases hqq : q = Q
    · subst hqq; exact le_rfl
    · have hle := hmem hQ q (Finset.mem_Icc.mpr ⟨hq1, hqQ⟩) hqq
      obtain ⟨_, hQ_hi⟩ := torusApproxErr_bounds_of_le hQ1 hQ50
      obtain ⟨hq_lo, _⟩ := torusApproxErr_bounds_of_le hq1 (by omega)
      have hR : (eScaledHi Q : ℝ) ≤ (eScaledLo q : ℝ) := by exact_mod_cast hle
      linarith

/-- Exact classification of the strict record minima of `e₂(Q) = e₁(Q) / Q` (best rational
approximations of the first kind) for `k = 1 / √2` on `1 ≤ Q ≤ 50`:
`Q ∈ {1, 2, 3, 7, 10, 17, 41}`, adding `1/2` and `7/10` to `{1/1, 2/3, 5/7, 12/17, 29/41}`. -/
theorem torusApproxErr_div_inv_sqrt_two_record_minima_iff {Q : ℕ} (hQ1 : 1 ≤ Q)
    (hQ50 : Q ≤ 50) :
    (∀ q : ℕ, 1 ≤ q → q < Q →
        torusApproxErr (1 / Real.sqrt 2) Q / (Q : ℝ) <
          torusApproxErr (1 / Real.sqrt 2) q / (q : ℝ)) ↔
      Q ∈ ({1, 2, 3, 7, 10, 17, 41} : Finset ℕ) := by
  obtain ⟨hmem, hnot⟩ := eScaled_div_strict_decide Q (Finset.mem_Icc.mpr ⟨hQ1, hQ50⟩)
  refine ⟨fun hmin ↦ ?_, fun hQ q hq1 hq_ltQ ↦ ?_⟩
  · by_contra hQ
    obtain ⟨q, hq_mem, hq_case⟩ := hnot hQ; rw [Finset.mem_Icc] at hq_mem
    have hlt := hmin q hq_mem.1 (by omega)
    rcases hq_case with hcross | hstrict
    · have heq := torusApproxErr_div_eq_of_cross_mul hQ1 hQ50 hq_mem.1 (by omega) hcross; linarith
    · have hdiv := torusApproxErr_div_lt_of_scaled hq_mem.1 (by omega) hQ1 hQ50 hstrict.le; linarith
  · exact torusApproxErr_div_lt_of_scaled hQ1 hQ50 hq1 (by omega)
      (hmem hQ q (Finset.mem_Icc.mpr ⟨hq1, by omega⟩)).le

/-- Classification of the non-strict record minima `e₂(Q) ≤ e₂(q)` (`1 ≤ q ≤ Q`) for
`k = 1 / √2` on `1 ≤ Q ≤ 50`: `Q ∈ {1, 2, 3, 6, 7, 10, 17, 34, 41}`, adding the unreduced
multiples `Q = 6` (`4/6 = 2/3`) and `Q = 34` (`24/34 = 12/17`). -/
theorem torusApproxErr_div_inv_sqrt_two_weak_minima_iff {Q : ℕ} (hQ1 : 1 ≤ Q) (hQ50 : Q ≤ 50) :
    (∀ q : ℕ, 1 ≤ q → q ≤ Q →
        torusApproxErr (1 / Real.sqrt 2) Q / (Q : ℝ) ≤
          torusApproxErr (1 / Real.sqrt 2) q / (q : ℝ)) ↔
      Q ∈ ({1, 2, 3, 6, 7, 10, 17, 34, 41} : Finset ℕ) := by
  obtain ⟨hmem, hnot⟩ := eScaled_div_weak_decide Q (Finset.mem_Icc.mpr ⟨hQ1, hQ50⟩)
  refine ⟨fun hmin ↦ ?_, fun hQ q hq1 hqQ ↦ ?_⟩
  · by_contra hQ
    obtain ⟨q, hq_mem, hstrict⟩ := hnot hQ; rw [Finset.mem_Icc] at hq_mem
    have hle := hmin q hq_mem.1 hq_mem.2
    have hdiv := torusApproxErr_div_lt_of_scaled hq_mem.1 (by omega) hQ1 hQ50 hstrict.le; linarith
  · by_cases hqq : q = Q
    · subst hqq; exact le_rfl
    · rcases hmem hQ q (Finset.mem_Icc.mpr ⟨hq1, hqQ⟩) hqq with hcross | hweak
      · exact (torusApproxErr_div_eq_of_cross_mul hQ1 hQ50 hq1 (by omega) hcross).le
      · exact (torusApproxErr_div_lt_of_scaled hQ1 hQ50 hq1 (by omega) hweak).le

/-! ### Wrapped Plotting Coordinates Modulo `17 * π / 9` -/

/-- Wrapped plotting coordinate `ᾱ = rem(α + 17π/18, 17π/9) - 17π/18` mapping `ℝ` onto
`[-17π/18, 17π/18)`. -/
def wrappedPlotAlpha (α : ℝ) : ℝ :=
  Int.fract ((α + 17 / 18 * π) / (17 / 9 * π)) * (17 / 9 * π) - 17 / 18 * π
theorem wrappedPlotAlpha_def :
    wrappedPlotAlpha = fun α : ℝ ↦
      Int.fract ((α + 17 / 18 * π) / (17 / 9 * π)) * (17 / 9 * π) - 17 / 18 * π := by rfl
@[simp] theorem wrappedPlotAlpha_apply (α : ℝ) :
    wrappedPlotAlpha α =
      Int.fract ((α + 17 / 18 * π) / (17 / 9 * π)) * (17 / 9 * π) - 17 / 18 * π := by rfl

/-- Range inclusion `ᾱ ∈ [-17π/18, 17π/18)`. -/
theorem wrappedPlotAlpha_mem_Ico (α : ℝ) :
    wrappedPlotAlpha α ∈ Set.Ico (-(17 / 18 * π)) (17 / 18 * π) := by
  have hper_pos : 0 < 17 / 9 * π := by positivity [Real.pi_pos]
  have hmul0 := mul_nonneg (Int.fract_nonneg ((α + 17 / 18 * π) / (17 / 9 * π))) hper_pos.le
  have hmul1 : Int.fract ((α + 17 / 18 * π) / (17 / 9 * π)) * (17 / 9 * π) < 17 / 9 * π := by
    simpa [one_mul] using mul_lt_mul_of_pos_right (Int.fract_lt_one _) hper_pos
  simp only [wrappedPlotAlpha_apply]; exact ⟨by linarith, by linarith⟩

/-- Periodicity of `wrappedPlotAlpha` under shifting by `17π/9`. -/
theorem wrappedPlotAlpha_add_period (α : ℝ) :
    wrappedPlotAlpha (α + 17 / 9 * π) = wrappedPlotAlpha α := by
  have harg : ((α + 17 / 9 * π) + 17 / 18 * π) / (17 / 9 * π) =
      (α + 17 / 18 * π) / (17 / 9 * π) + 1 := by field_simp [Real.pi_ne_zero]; ring
  simp only [wrappedPlotAlpha_apply, harg, Int.fract_add_one]

/-- Exact alignment after 17 Stokes-wave periods (`34π = 18 * (17π/9)`). -/
theorem wrappedPlotAlpha_add_34_pi (α : ℝ) :
    wrappedPlotAlpha (α + 34 * π) = wrappedPlotAlpha α := by
  have harg : ((α + 34 * π) + 17 / 18 * π) / (17 / 9 * π) =
      (α + 17 / 18 * π) / (17 / 9 * π) + (18 : ℤ) := by field_simp [Real.pi_ne_zero]; ring
  simp only [wrappedPlotAlpha_apply, harg, Int.fract_add_intCast]

end Papers.arxiv_2208_05954

end
