module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Belov, Aleksei Kulikov, Yurii
   Lyubarskii, "Gabor frame operator for the Cauchy kernel", arXiv:2212.08915 (v1),
   https://arxiv.org/abs/2212.08915v1, DOI: https://doi.org/10.1090/spmj/1825. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_08915.FrameOperatorFormula

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# General-Density Canonical Dual Windows and Typographical Discrepancy Counterexamples

Section 3b of Yurii Belov, Aleksei Kulikov, and Yurii Lyubarskii, *Gabor frame operator for the
Cauchy kernel* (`arXiv:2212.08915v1`, `main.tex`, lines 573–621):
canonical dual window $\gamma = S^{-1} g$ for $(n + 1)^{-1} \le \alpha\beta \le n^{-1}$ (even
$n = 2k \ge 2$ and odd $n = 2k + 1 \ge 1$), standard-Lean-axiom disproofs of literal
`\eqref{even n}` and `\eqref{odd n}`, and non-vacuity witnesses for $n = 3$ and $n = 4$.

## Main declarations

- Shared template & even case $n = 2k$ (`Papers.arxiv_2212_08915`): `cauchyDualWindowForm`,
  `evenPartJ`, `evenPartI`, `evenPartI_union_evenPartJ`, `volume_evenPartI_inter_evenPartJ`,
  `cauchyCombSpectrum_even_inner`, `cauchyCombSpectrum_even_outer`, `fourierInv_evenPartJ_sum`,
  `fourierInv_evenPartI_sum`, `cauchyDualEven`, `literalCauchyDualEven`,
  `coeFn_canonicalDualWindowLp_even`.
- Odd case $n = 2k + 1$ (`Papers.arxiv_2212_08915`): `oddPartJ`, `oddPartI`,
  `oddPartI_union_oddPartJ`, `volume_oddPartI_inter_oddPartJ`, `cauchyCombSpectrum_odd_inner`,
  `cauchyCombSpectrum_odd_outer`, `cauchyDualOdd`, `literalCauchyDualOdd`,
  `coeFn_canonicalDualWindowLp_odd`.
- Continuity, discrepancy disproofs & witnesses (`Papers.arxiv_2212_08915`):
  `continuous_cauchyDualWindowForm`, `continuous_cauchyDualEven`,
  `continuous_literalCauchyDualEven`, `continuous_cauchyDualOdd`,
  `continuous_literalCauchyDualOdd`, `literalCauchyDualEven_ne_canonicalDualWindowLp`,
  `literalCauchyDualOdd_ne_canonicalDualWindowLp`, `canonicalDualWindowLp_witness_odd_three`,
  `canonicalDualWindowLp_witness_even_four`.

## Source correspondence

From `main.tex` (`arXiv:2212.08915v1`):
- Section 3b, even density $n = 2k$ (lines 573–609, `\eqref{odd part}`, `\eqref{even part}`,
  `\eqref{even n}`): `evenPartI`, `evenPartJ`, `cauchyCombSpectrum_even_inner`,
  `cauchyCombSpectrum_even_outer`, `fourierInv_evenPartJ_sum`, `fourierInv_evenPartI_sum`,
  `cauchyDualEven`, `coeFn_canonicalDualWindowLp_even`.
- Section 3b, odd density $n = 2k + 1$ (lines 611–621, `\eqref{odd n}`): `oddPartI`, `oddPartJ`,
  `cauchyCombSpectrum_odd_inner`, `cauchyCombSpectrum_odd_outer`, `cauchyDualOdd`,
  `coeFn_canonicalDualWindowLp_odd`.

## Formalization Notes

- `main.tex:583`: spectral sum on $(\lambda, \beta - \lambda)$ prints $e^{-4\pi(k-1)\beta w}$
  instead of $e^{-4\pi k\beta w}$.
- `main.tex:598, 601–604` (`\eqref{even part}`): LHS prints $-k \le m \le k$ instead of
  $-k \le m \le k - 1$, and line 598 / RHS prints $e^{4\pi(k-1)\beta w}$ and
  $e^{-2\pi\beta(k-1)(w+it)}$ instead of $e^{4\pi k\beta w}$ and $e^{-2\pi\beta k(w+it)}$,
  propagating into `\eqref{even n}` (`main.tex:608`, disproved in
  `literalCauchyDualEven_ne_canonicalDualWindowLp`).
- `main.tex:616`: spectral sum on $(\delta, \beta - \delta)$ prints $e^{-4\pi k\beta w}$ instead
  of $e^{-4\pi(k+1)\beta w}$, propagating into `\eqref{odd n}` (`main.tex:620`, disproved in
  `literalCauchyDualOdd_ne_canonicalDualWindowLp`).
-/

public section
noncomputable section

namespace Papers.arxiv_2212_08915

open MeasureTheory Set Filter Topology Gabor
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate

/-! ### 1. Spectral bridge, geometric sums, and shifted interval Fourier integrals -/

private lemma coeFn_canonicalDualWindowLp_eq_fourierInv {α β w : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) (hw : 0 < w)
    {Ψ : ℝ → ℂ} (hΨ_int : Integrable Ψ volume) (hΨ_mem2 : MemLp Ψ 2 volume)
    (hΨ_ae : Ψ =ᵐ[volume] fun ξ : ℝ ↦ (cauchyCombSymbol α β w ξ)⁻¹ *
      Set.indicator (Set.Icc (-(2 * α)⁻¹) (2 * α)⁻¹)
        (fun y : ℝ ↦ (Real.pi : ℂ) * Complex.exp (2 * Real.pi * w * y)) ξ) :
    (⇑(canonicalDualWindowLp
        (isGaborFrameLp_cauchyKernelLp (w := (w : ℂ)) hα hβ hαβ
          (by simpa using hw.ne'))) : ℝ → ℂ) =ᵐ[volume] fun t : ℝ ↦
      ((α / Real.pi : ℝ) : ℂ) * sinShiftPos α w t * 𝓕⁻ Ψ t := by
  rw [canonicalDualWindowLp_def, gaborFrameEquiv_symm_cauchyKernelLp_apply hα hβ hαβ hw,
    cauchyInvFrameOperatorFormulaCLM_apply, sinShiftNegCLM_cauchyKernelLp hw]
  let v := Lp.fourierMultiplierCLM ℂ (cauchyCombInvSymbolLp α β w hα hβ hαβ)
    (sinDivKernelLp α w hw.ne')
  have hv_ae : (⇑v : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ Ψ := by
    have hv_eq : v = (Lp.fourierTransformₗᵢ ℝ ℂ).symm (hΨ_mem2.toLp Ψ) := by
      dsimp only [v]; rw [Lp.fourierMultiplierCLM_apply]; congr 1; apply Lp.ext
      filter_upwards [Lp.coeFn_lpSMul (r := 2) (cauchyCombInvSymbolLp α β w hα hβ hαβ)
          (Lp.fourierTransformₗᵢ ℝ ℂ (sinDivKernelLp α w hw.ne')),
        coeFn_cauchyCombInvSymbolLp α β w hα hβ hαβ, coeFn_fourier_sinDivKernelLp hα hw.ne',
        hΨ_mem2.coeFn_toLp, hΨ_ae] with ξ h1 h2 h3 h4 h5
      change (⇑(cauchyCombInvSymbolLp α β w hα hβ hαβ • Lp.fourierTransformₗᵢ ℝ ℂ
        (sinDivKernelLp α w hw.ne')) : ℝ → ℂ) ξ = (⇑(hΨ_mem2.toLp Ψ) : ℝ → ℂ) ξ
      rw [h1, Pi.smul_apply', smul_eq_mul, h2, h3, h4, h5]
    rw [hv_eq]; refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _
      hΨ_int.continuous_fourierInv.locallyIntegrable fun φ ↦ ?_
    change (Lp.toTemperedDistribution (𝓕⁻ (hΨ_mem2.toLp Ψ) : Lp ℂ 2 volume)) φ =
      ∫ x : ℝ, φ x • 𝓕⁻ Ψ x
    rw [← Lp.fourierInv_toTemperedDistribution_eq]
    exact Lp.fourierInv_toTemperedDistribution_apply _ hΨ_int hΨ_mem2.coeFn_toLp φ
  filter_upwards [Lp.coeFn_smul ((α / Real.pi : ℝ) : ℂ) (sinShiftPosCLM α w v),
    coeFn_sinShiftPosCLM α w v, hv_ae] with t h1 h2 h3
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, mul_assoc]

private lemma sum_Icc_zpow {K : Type*} [Field K] {z : K} (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    {a b : ℤ} (hab : a ≤ b + 1) :
    ∑ m ∈ Finset.Icc a b, z ^ m = z ^ a * ((z ^ (b + 1 - a).toNat - 1) / (z - 1)) := by
  have hsum : ∑ m ∈ Finset.Icc a b, z ^ m = ∑ j ∈ Finset.range (b + 1 - a).toNat, z ^ (a + j) :=
    Finset.sum_bij (fun m _ ↦ (m - a).toNat) (fun _ hm ↦ Finset.mem_range.mpr (by
      rw [Finset.mem_Icc] at hm; omega)) (fun _ hm₁ _ hm₂ _ ↦ by
      rw [Finset.mem_Icc] at hm₁ hm₂; omega) (fun j hj ↦ ⟨a + j, Finset.mem_Icc.mpr ⟨by
      rw [Finset.mem_range] at hj; omega, by rw [Finset.mem_range] at hj; omega⟩, by omega⟩)
      (fun _ hm ↦ by rw [Finset.mem_Icc] at hm; congr 1; omega)
  rw [hsum]; simp_rw [zpow_add₀ hz0, zpow_natCast]; rw [← Finset.mul_sum, geom_sum_eq hz1]

private lemma sum_Icc_zpow_neg {K : Type*} [Field K] {z : K} (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    {a b : ℤ} (hab : a ≤ b + 1) :
    ∑ m ∈ Finset.Icc a b, z ^ (-m) = z ^ (-b) * ((z ^ (b + 1 - a).toNat - 1) / (z - 1)) := by
  have hsum : ∑ m ∈ Finset.Icc a b, z ^ (-m) = ∑ m ∈ Finset.Icc (-b) (-a), z ^ m :=
    Finset.sum_bij (fun m _ ↦ -m) (fun _ hm ↦ by simp only [Finset.mem_Icc] at *; omega)
      (fun _ _ _ _ _ ↦ by omega) (fun m hm ↦ ⟨-m, by simp only [Finset.mem_Icc] at *; omega,
      by omega⟩) (fun _ _ ↦ rfl)
  rw [hsum, sum_Icc_zpow hz0 hz1 (by omega), show (-a + 1 - -b).toNat = (b + 1 - a).toNat by omega]

private lemma real_exp_int_mul (x : ℝ) (n : ℤ) : Real.exp (n * x) = Real.exp x ^ n :=
  Complex.ofReal_injective (by simp [Complex.exp_int_mul])

private lemma cauchyCombSpectrum_eq_geom_of_Ioo {α β w u v : ℝ} (hβ : 0 < β) (hw : 0 < w)
    {a b : ℤ} {N : ℕ} {ξ : ℝ} (hab : a ≤ b + 1) (hN : (b + 1 - a).toNat = N)
    (hξ : ξ ∈ Set.Ioo u v)
    (h1 : (a : ℝ) * β - β + (2 * α)⁻¹ ≤ u) (h2 : v ≤ (a : ℝ) * β + (2 * α)⁻¹)
    (h3 : (b : ℝ) * β - (2 * α)⁻¹ ≤ u) (h4 : v ≤ (b : ℝ) * β + β - (2 * α)⁻¹) :
    cauchyCombSpectrum α β w ξ = Real.pi * Real.exp (4 * Real.pi * w * ξ) *
      Real.exp (-4 * Real.pi * b * β * w) * ((Real.exp (4 * Real.pi * β * w * N) - 1) /
        (Real.exp (4 * Real.pi * β * w) - 1)) := by
  have htsum : (∑' m : ℤ, Set.indicator (Set.Icc (-(2 * α)⁻¹ + β * m) ((2 * α)⁻¹ + β * m))
        (fun x : ℝ ↦ Real.exp (4 * Real.pi * w * (x - β * m))) ξ) =
      ∑ m ∈ Finset.Icc a b, Real.exp (4 * Real.pi * w * (ξ - β * m)) := by
    rw [tsum_eq_sum (s := Finset.Icc a b)]
    · refine Finset.sum_congr rfl fun m hm ↦ Set.indicator_of_mem ?_ _; rw [Finset.mem_Icc] at hm
      exact ⟨by linarith [hξ.1, mul_le_mul_of_nonneg_right (Int.cast_le.mpr hm.2) hβ.le],
        by linarith [hξ.2, mul_le_mul_of_nonneg_right (Int.cast_le.mpr hm.1) hβ.le]⟩
    · intro m hm; refine Set.indicator_of_notMem (fun hmem ↦ hm ?_) _
      have ha' : a - 1 < m := (Int.cast_lt (R := ℝ)).mp (by
        push_cast
        exact lt_of_mul_lt_mul_right
          (show ((a : ℝ) - 1) * β < (m : ℝ) * β by linarith [hξ.1, hmem.2]) hβ.le)
      have hb' : m < b + 1 := (Int.cast_lt (R := ℝ)).mp (by
        push_cast
        exact lt_of_mul_lt_mul_right
          (show (m : ℝ) * β < ((b : ℝ) + 1) * β by linarith [hξ.2, hmem.1]) hβ.le)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [cauchyCombSpectrum_apply, htsum,
    show ∑ m ∈ Finset.Icc a b, Real.exp (4 * Real.pi * w * (ξ - β * m)) =
        Real.exp (4 * Real.pi * w * ξ) *
          ∑ m ∈ Finset.Icc a b, Real.exp (4 * Real.pi * β * w) ^ (-m) by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [← real_exp_int_mul, ← Real.exp_add]; congr 1; push_cast; ring,
    sum_Icc_zpow_neg (Real.exp_pos _).ne' (Real.one_lt_exp_iff.mpr (by positivity)).ne' hab,
    hN, ← real_exp_int_mul, ← Real.exp_nat_mul,
    show ((-b : ℤ) : ℝ) * (4 * Real.pi * β * w) = -4 * Real.pi * b * β * w by push_cast; ring,
    show (N : ℝ) * (4 * Real.pi * β * w) = 4 * Real.pi * β * w * N by ring]; ring

private lemma intervalIntegral_exp_two_pi_I_sub {t w a b : ℝ} (hw : 0 < w) :
    ∫ ξ in a..b, Complex.exp (2 * Real.pi * Complex.I * t * ξ - 2 * Real.pi * w * ξ) =
      Complex.exp ((Real.pi * Complex.I * t - Real.pi * w) * (a + b)) *
        (Complex.sin (Real.pi * (b - a) * ((t : ℂ) + Complex.I * w)) /
          ((Real.pi : ℂ) * ((t : ℂ) + Complex.I * w))) := by
  let z : ℂ := (t : ℂ) + Complex.I * w; let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * z
  have hz : z ≠ 0 := fun h0 ↦ by have := congrArg Complex.im h0; simp [z] at this; linarith
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hz
  rw [show (fun ξ : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * ξ -
        2 * Real.pi * w * ξ)) = fun ξ : ℝ ↦ Complex.exp (c * ξ) by
      ext ξ; dsimp only [c, z]
      congr 1; linear_combination -(2 * (Real.pi : ℂ) * w * ξ) * Complex.I_sq,
    integral_exp_mul_complex hc]
  let mid : ℂ := (Real.pi * Complex.I * t - Real.pi * w) * ((a : ℂ) + b)
  let half : ℂ := Real.pi * ((b : ℂ) - a) * z * Complex.I
  have hb : c * b = mid + half := by
    dsimp only [c, z, mid, half]; linear_combination (Real.pi : ℂ) * w * (a + b) * Complex.I_sq
  have ha : c * a = mid - half := by
    dsimp only [c, z, mid, half]; linear_combination (Real.pi : ℂ) * w * (a + b) * Complex.I_sq
  have hH0 : Complex.exp half ≠ 0 := Complex.exp_ne_zero _
  have hquot : (Complex.exp half - (Complex.exp half)⁻¹) / (2 * Complex.I) =
      ((Complex.exp half)⁻¹ - Complex.exp half) * Complex.I / 2 := by
    field_simp [Complex.I_ne_zero, hH0]
    linear_combination (Complex.exp half ^ 2 - 1) * Complex.I_sq
  have hfac : (Complex.exp mid * Complex.exp half - Complex.exp mid / Complex.exp half) / c =
      Complex.exp mid * ((Complex.exp half - (Complex.exp half)⁻¹) / (2 * Complex.I)) /
        ((Real.pi : ℂ) * z) := by dsimp only [c]; field_simp [hpi, Complex.I_ne_zero, hz, hH0]
  rw [hb, ha, Complex.exp_add, Complex.exp_sub, Complex.sin, show -(Real.pi * ((b : ℂ) - a) * z) *
      Complex.I = -half by dsimp only [half]; ring, Complex.exp_neg, show Complex.exp (Real.pi *
      ((b : ℂ) - a) * z * Complex.I) = Complex.exp half from rfl, show Complex.exp ((Real.pi *
      Complex.I * t - Real.pi * w) * ((a : ℂ) + b)) = Complex.exp mid from rfl, hfac, hquot]
  dsimp only [z]; ring

private lemma exp_sub_one_ne_zero_of_pos {β w : ℝ} (hβ : 0 < β) (hw : 0 < w) (t : ℝ) :
    Complex.exp (2 * Real.pi * β * ((w : ℂ) + Complex.I * t)) - 1 ≠ 0 := fun h0 ↦ by
  have hnorm : ‖Complex.exp (2 * Real.pi * β * ((w : ℂ) + Complex.I * t))‖ = 1 := by
    rw [sub_eq_zero.mp h0, norm_one]
  rw [Complex.norm_exp, show (2 * (Real.pi : ℂ) * β * (w + Complex.I * t)).re =
    2 * Real.pi * β * w by simp [mul_add, mul_assoc]] at hnorm
  linarith [Real.one_lt_exp_iff.mpr (by positivity : 0 < 2 * Real.pi * β * w)]

private lemma sum_intervalIntegral_shiftedExp {β w u v : ℝ} (hw : 0 < w) (hβ : 0 < β)
    (a₀ b₀ : ℤ) (hab : a₀ ≤ b₀ + 1) (t : ℝ) :
    ∑ m ∈ Finset.Icc a₀ b₀, ∫ ξ in (u + β * m)..(v + β * m),
        Complex.exp (2 * Real.pi * Complex.I * t * ξ) *
          Complex.exp (-2 * Real.pi * w * ξ) * Complex.exp (4 * Real.pi * w * m * β) =
      Complex.exp (2 * Real.pi * β * ((w : ℂ) + Complex.I * t) * a₀) *
        ((Complex.exp (2 * Real.pi * β * ((w : ℂ) + Complex.I * t) * (b₀ + 1 - a₀).toNat) - 1) /
          (Complex.exp (2 * Real.pi * β * ((w : ℂ) + Complex.I * t)) - 1)) *
        (Complex.exp ((Real.pi * Complex.I * t - Real.pi * w) * (u + v)) *
          (Complex.sin (Real.pi * (v - u) * ((t : ℂ) + Complex.I * w)) /
            ((Real.pi : ℂ) * ((t : ℂ) + Complex.I * w)))) := by
  have hterm (m : ℤ) : (∫ ξ in (u + β * m)..(v + β * m), Complex.exp (2 * Real.pi * Complex.I * t *
        ξ) * Complex.exp (-2 * Real.pi * w * ξ) * Complex.exp (4 * Real.pi * w * m * β)) =
      (Complex.exp (2 * Real.pi * β * ((w : ℂ) + Complex.I * t))) ^ m *
        ∫ η in u..v, Complex.exp (2 * Real.pi * Complex.I * t * η - 2 * Real.pi * w * η) := by
    rw [← Complex.exp_int_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_comp_add_right _ (β * m)]
    refine intervalIntegral.integral_congr fun η _ ↦ ?_
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hterm, ← Finset.sum_mul, intervalIntegral_exp_two_pi_I_sub hw]
  rw [sum_Icc_zpow (Complex.exp_ne_zero _) (sub_ne_zero.mp (exp_sub_one_ne_zero_of_pos hβ hw t))
      hab, ← Complex.exp_int_mul, ← Complex.exp_nat_mul, show (a₀ : ℂ) * (2 * Real.pi * β *
      ((w : ℂ) + Complex.I * t)) = 2 * Real.pi * β * ((w : ℂ) + Complex.I * t) * a₀ by ring,
    show ((b₀ + 1 - a₀).toNat : ℂ) * (2 * Real.pi * β * ((w : ℂ) + Complex.I * t)) =
      2 * Real.pi * β * ((w : ℂ) + Complex.I * t) * (b₀ + 1 - a₀).toNat by ring]

private def shiftedIooSum (β w u v : ℝ) (a b : ℤ) (ξ : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc a b, Set.indicator (Set.Ioo (u + β * m) (v + β * m))
    (fun y : ℝ ↦ Complex.exp (-2 * Real.pi * w * y + 4 * Real.pi * w * m * β)) ξ

private lemma integrable_shiftedIooSum (β w u v : ℝ) (a b : ℤ) :
    Integrable (shiftedIooSum β w u v a b) volume :=
  integrable_finsetSum _ fun _ _ ↦ (integrable_indicator_iff measurableSet_Ioo).mpr
    (((by fun_prop : Continuous _).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self)

private lemma memLp_two_shiftedIooSum (β w u v : ℝ) (a b : ℤ) :
    MemLp (shiftedIooSum β w u v a b) 2 volume := by
  refine memLp_finsetSum _ fun m _ ↦ ?_
  let f : ℝ → ℂ := fun y ↦ Complex.exp (-2 * Real.pi * w * y + 4 * Real.pi * w * m * β)
  have hc : Continuous f := by fun_prop
  rw [memLp_two_iff_integrable_sq_norm (hc.aestronglyMeasurable.indicator measurableSet_Ioo),
    show (fun ξ : ℝ ↦ ‖Set.indicator (Set.Ioo (u + β * m) (v + β * m)) f ξ‖ ^ 2) =
        Set.indicator (Set.Ioo (u + β * m) (v + β * m)) (fun ξ ↦ ‖f ξ‖ ^ 2) by
      ext ξ; by_cases h : ξ ∈ Set.Ioo (u + β * m) (v + β * m) <;> simp [h],
    integrable_indicator_iff measurableSet_Ioo]
  exact ((hc.norm.pow 2).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self

private lemma fourierInv_shiftedIooSum {β w u v : ℝ} (hw : 0 < w) (hβ : 0 < β) (huv : u ≤ v)
    (a₀ b₀ : ℤ) (hab : a₀ ≤ b₀ + 1) (mN : ℕ) (hmN : (b₀ + 1 - a₀).toNat = mN) (t : ℝ) :
    𝓕⁻ (shiftedIooSum β w u v a₀ b₀) t =
      Complex.exp (((2 * Real.pi * β * a₀ : ℝ) : ℂ) * ((w : ℂ) + Complex.I * t)) *
        ((Complex.exp (((2 * Real.pi * β * mN : ℝ) : ℂ) * ((w : ℂ) + Complex.I * t)) - 1) /
          (Complex.exp (2 * Real.pi * β * ((w : ℂ) + Complex.I * t)) - 1)) *
        (Complex.exp ((Real.pi * Complex.I * t - Real.pi * w) * (u + v)) *
          (Complex.sin (Real.pi * (v - u) * ((t : ℂ) + Complex.I * w)) /
            ((Real.pi : ℂ) * ((t : ℂ) + Complex.I * w)))) := by
  rw [Real.fourierInv_eq', show (fun ξ : ℝ ↦ Complex.exp (↑(2 * Real.pi * ⟪ξ, t⟫_ℝ) *
      Complex.I) • shiftedIooSum β w u v a₀ b₀ ξ) = fun ξ ↦ ∑ m ∈ Finset.Icc a₀ b₀,
      Set.indicator (Set.Ioo (u + β * m) (v + β * m)) (fun y : ℝ ↦ Complex.exp (2 * Real.pi *
        Complex.I * t * y) * Complex.exp (-2 * Real.pi * w * y) *
        Complex.exp (4 * Real.pi * w * m * β)) ξ by
    ext ξ; dsimp only [shiftedIooSum]; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hξ : ξ ∈ Set.Ioo (u + β * m) (v + β * m)
    · simp only [Set.indicator_of_mem hξ, RCLike.inner_apply, conj_trivial, smul_eq_mul]
      simp_rw [← Complex.exp_add]; congr 1; push_cast; ring
    · simp [hξ], integral_finsetSum _ fun _ _ ↦ (integrable_indicator_iff measurableSet_Ioo).mpr
      (((by fun_prop : Continuous _).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self),
    show ∑ m ∈ Finset.Icc a₀ b₀, ∫ ξ : ℝ, Set.indicator (Set.Ioo (u + β * m) (v + β * m)) _ ξ =
      ∑ m ∈ Finset.Icc a₀ b₀, ∫ ξ in (u + β * m)..(v + β * m), Complex.exp (2 * Real.pi *
        Complex.I * t * ξ) * Complex.exp (-2 * Real.pi * w * ξ) *
        Complex.exp (4 * Real.pi * w * m * β) from Finset.sum_congr rfl fun m _ ↦ by
      rw [integral_indicator measurableSet_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by linarith)],
    sum_intervalIntegral_shiftedExp hw hβ a₀ b₀ hab t, hmN,
    show 2 * (Real.pi : ℂ) * β * ((w : ℂ) + Complex.I * t) * a₀ =
      ((2 * Real.pi * β * a₀ : ℝ) : ℂ) * ((w : ℂ) + Complex.I * t) by push_cast; ring,
    show 2 * (Real.pi : ℂ) * β * ((w : ℂ) + Complex.I * t) * (mN : ℕ) =
      ((2 * Real.pi * β * mN : ℝ) : ℂ) * ((w : ℂ) + Complex.I * t) by push_cast; ring]

private lemma inv_density_mul_bounds {α β : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hlo : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ α * β) (hhi : α * β ≤ (m : ℝ)⁻¹) :
    α * β * m ≤ 1 ∧ 1 ≤ α * β * (m + 1) := by
  have h1 := mul_le_mul_of_nonneg_right hhi (by positivity : (0 : ℝ) ≤ m)
  rw [inv_mul_cancel₀ (by positivity)] at h1
  have h2 := mul_le_mul_of_nonneg_right hlo (by positivity : (0 : ℝ) ≤ (m + 1 : ℕ))
  rw [inv_mul_cancel₀ (by positivity)] at h2; push_cast at h2; exact ⟨h1, h2⟩

private lemma even_lam_bounds {α β : ℝ} {k : ℕ} (hα : 0 < α)
    (hlo : ((2 * k + 1 : ℕ) : ℝ)⁻¹ ≤ α * β) (hhi : α * β ≤ ((2 * k : ℕ) : ℝ)⁻¹) (hk : 1 ≤ k) :
    0 ≤ (2 * α)⁻¹ - k * β ∧ (2 * α)⁻¹ - k * β ≤ β / 2 := by
  obtain ⟨h1, h2⟩ := inv_density_mul_bounds (m := 2 * k) (by omega) hlo hhi; push_cast at h1 h2
  have h1' : (k : ℝ) * β ≤ (2 * α)⁻¹ := by
    rw [← one_div]; refine (le_div_iff₀ (by positivity : 0 < 2 * α)).mpr ?_; linarith
  have h2' : (2 * α)⁻¹ ≤ (k : ℝ) * β + β / 2 := by
    rw [← one_div, div_le_iff₀ (by positivity : 0 < 2 * α)]; linarith
  exact ⟨by linarith, by linarith⟩

private lemma two_piece_union_Icc {β r lo hi : ℝ} {aI bI aJ bJ : ℤ} (hβ : 0 < β)
    (hloI : -r + β * aI ≤ lo) (hloI' : lo ≤ r + β * aI) (hloJ : lo ≤ -r + β * aJ)
    (hhiI : β - r + β * bI ≤ hi) (hhiI' : hi ≤ r + β * (bI + 1))
    (hhiJ : r + β * bJ ≤ hi) (hhiJ' : hi ≤ -r + β * (bJ + 1))
    (hcor : aI ≤ bI ∧ aJ ≤ aI + 1 ∧ r + β * aI ≤ lo ∨ lo = -r + β * aJ) (hhi_mem : hi ∈
      (⋃ m ∈ Finset.Icc aI bI, Set.Icc (r + β * m) (β - r + β * m)) ∪
        (⋃ m ∈ Finset.Icc aJ bJ, Set.Icc (-r + β * m) (r + β * m))) :
    (⋃ m ∈ Finset.Icc aI bI, Set.Icc (r + β * m) (β - r + β * m)) ∪
      (⋃ m ∈ Finset.Icc aJ bJ, Set.Icc (-r + β * m) (r + β * m)) = Set.Icc lo hi := by
  ext ξ; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_Icc, Finset.mem_Icc]
  refine ⟨?_, fun ⟨hξ1, hξ2⟩ ↦ ?_⟩
  · rintro (⟨m, ⟨hm1, hm2⟩, h1, h2⟩ | ⟨m, ⟨hm1, hm2⟩, h1, h2⟩) <;> exact
      ⟨by linarith [mul_le_mul_of_nonneg_left (Int.cast_le.mpr hm1 : (_ : ℝ) ≤ m) hβ.le],
        by linarith [mul_le_mul_of_nonneg_left (Int.cast_le.mpr hm2 : (m : ℝ) ≤ _) hβ.le]⟩
  · rcases eq_or_lt_of_le hξ2 with rfl | hξ2_lt
    · simpa only [Set.mem_union, Set.mem_iUnion, Set.mem_Icc, Finset.mem_Icc] using hhi_mem
    · let m : ℤ := ⌊(ξ + r) / β⌋
      have hm_lo : -r + β * m ≤ ξ := by
        have := mul_le_mul_of_nonneg_left (Int.floor_le ((ξ + r) / β)) hβ.le
        rw [mul_div_cancel₀ _ hβ.ne'] at this; linarith
      have hm_hi : ξ < β - r + β * m := by
        have := mul_lt_mul_of_pos_left (Int.lt_floor_add_one ((ξ + r) / β)) hβ
        rw [mul_div_cancel₀ _ hβ.ne'] at this; linarith
      by_cases hmid : ξ ≤ r + β * m
      · have hm_le : m < bJ + 1 := (Int.cast_lt (R := ℝ)).mp (lt_of_mul_lt_mul_left
          (by push_cast; linarith) hβ.le)
        by_cases ha : aJ ≤ m
        · exact Or.inr ⟨m, ⟨ha, by omega⟩, hm_lo, hmid⟩
        · rcases hcor with ⟨habI, haIJ, hlo_r⟩ | hlo_J
          · have hmaI : aI ≤ m := Int.lt_add_one_iff.mp ((Int.cast_lt (R := ℝ)).mp
              (lt_of_mul_lt_mul_left (by push_cast; linarith [hloI, hξ1, hm_hi]) hβ.le))
            have hma : (m : ℝ) = aI := by exact_mod_cast (by omega : m = aI)
            exact Or.inl ⟨aI, ⟨le_rfl, habI⟩, hlo_r.trans hξ1, by rw [← hma]; exact hm_hi.le⟩
          · exfalso; linarith [mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : m + 1 ≤
              aJ) : (m : ℝ) + 1 ≤ aJ) hβ.le]
      · have hm_ge : aI < m + 1 := (Int.cast_lt (R := ℝ)).mp (lt_of_mul_lt_mul_left
          (by push_cast; linarith) hβ.le)
        have hm_le : m < bI + 1 := (Int.cast_lt (R := ℝ)).mp (lt_of_mul_lt_mul_left
          (by push_cast; linarith) hβ.le)
        exact Or.inl ⟨m, ⟨by omega, by omega⟩, le_of_not_ge hmid, le_of_lt hm_hi⟩

private lemma two_piece_inter_null {β r : ℝ} (hβ : 0 < β) (aI bI aJ bJ : ℤ) :
    volume ((⋃ m ∈ Finset.Icc aI bI, Set.Icc (r + β * m) (β - r + β * m)) ∩
      (⋃ m ∈ Finset.Icc aJ bJ, Set.Icc (-r + β * m) (r + β * m))) = 0 := by
  let E : Set ℝ := ⋃ m ∈ Finset.Icc aI bI, ({r + β * m} ∪ {β - r + β * m})
  have hE : volume E = 0 := ((Finset.Icc aI bI).countable_toSet.biUnion fun _ _ ↦
    (Set.countable_singleton _).union (Set.countable_singleton _)).measure_zero volume
  refine measure_mono_null (fun ξ ⟨hI, hJ⟩ ↦ ?_) hE
  simp only [Set.mem_iUnion, Set.mem_Icc, Finset.mem_Icc] at hI hJ
  rcases hI with ⟨m₁, hm₁, hI1, hI2⟩; rcases hJ with ⟨m₂, _, hJ1, hJ2⟩
  refine Set.mem_iUnion₂.mpr ⟨m₁, Finset.mem_Icc.mpr hm₁, ?_⟩
  simp only [Set.mem_union, Set.mem_singleton_iff]
  by_cases hcmp : m₂ ≤ m₁
  · left; linarith [mul_le_mul_of_nonneg_left (Int.cast_le.mpr hcmp : (m₂ : ℝ) ≤ m₁) hβ.le]
  · right; linarith [mul_le_mul_of_nonneg_left
      (by exact_mod_cast (by omega : m₁ + 1 ≤ m₂) : (m₁ : ℝ) + 1 ≤ m₂) hβ.le]

/-! ### 2. Shared dual-window template and even density case $n = 2k$ ($1 \le k$) -/

/-- Two-piece explicit dual-window algebraic template shared by the even and odd Section 3b
canonical dual window formulas (`\eqref{even n}`, `\eqref{odd n}`). -/
def cauchyDualWindowForm (α β w r c1 a1 b1 c2 a2 b2 : ℝ) (t : ℝ) : ℂ :=
  let z : ℂ := (t : ℂ) + Complex.I * w; let u : ℂ := (w : ℂ) + Complex.I * t
  let q : ℂ := Complex.exp (2 * Real.pi * β * u)
  ((c1 : ℂ) * Complex.exp (a1 * u) * ((Complex.exp (b1 * u) - 1) / (q - 1)) *
    Complex.exp ((Real.pi * Complex.I * t - Real.pi * w) * β) * (Complex.sin (Real.pi *
      (β - 2 * r) * z) / (Real.pi * z)) + (c2 : ℂ) * Complex.exp (a2 * u) * ((Complex.exp
      (b2 * u) - 1) / (q - 1)) * (Complex.sin (2 * Real.pi * r * z) / (Real.pi * z))) *
    (((α / Real.pi : ℝ) : ℂ) * Complex.sin (((Real.pi / α : ℝ) : ℂ) * z))
theorem cauchyDualWindowForm_def (α β w r c1 a1 b1 c2 a2 b2 : ℝ) :
    cauchyDualWindowForm α β w r c1 a1 b1 c2 a2 b2 = fun t : ℝ ↦
      let z : ℂ := (t : ℂ) + Complex.I * w; let u : ℂ := (w : ℂ) + Complex.I * t
      let q : ℂ := Complex.exp (2 * Real.pi * β * u)
      ((c1 : ℂ) * Complex.exp (a1 * u) * ((Complex.exp (b1 * u) - 1) / (q - 1)) *
        Complex.exp ((Real.pi * Complex.I * t - Real.pi * w) * β) * (Complex.sin (Real.pi *
          (β - 2 * r) * z) / (Real.pi * z)) + (c2 : ℂ) * Complex.exp (a2 * u) * ((Complex.exp
          (b2 * u) - 1) / (q - 1)) * (Complex.sin (2 * Real.pi * r * z) / (Real.pi * z))) *
        (((α / Real.pi : ℝ) : ℂ) * Complex.sin (((Real.pi / α : ℝ) : ℂ) * z)) := by rfl
theorem cauchyDualWindowForm_apply (α β w r c1 a1 b1 c2 a2 b2 t : ℝ) :
    cauchyDualWindowForm α β w r c1 a1 b1 c2 a2 b2 t =
      let z : ℂ := (t : ℂ) + Complex.I * w; let u : ℂ := (w : ℂ) + Complex.I * t
      let q : ℂ := Complex.exp (2 * Real.pi * β * u)
      ((c1 : ℂ) * Complex.exp (a1 * u) * ((Complex.exp (b1 * u) - 1) / (q - 1)) *
        Complex.exp ((Real.pi * Complex.I * t - Real.pi * w) * β) * (Complex.sin (Real.pi *
          (β - 2 * r) * z) / (Real.pi * z)) + (c2 : ℂ) * Complex.exp (a2 * u) * ((Complex.exp
          (b2 * u) - 1) / (q - 1)) * (Complex.sin (2 * Real.pi * r * z) / (Real.pi * z))) *
        (((α / Real.pi : ℝ) : ℂ) * Complex.sin (((Real.pi / α : ℝ) : ℂ) * z)) := by rfl

private lemma cauchyDualWindowForm_congr
    {α β w r r' c1 c1' a1 a1' b1 b1' c2 c2' a2 a2' b2 b2' t : ℝ} (hr : r = r') (hc1 : c1 = c1')
    (ha1 : a1 = a1') (hb1 : b1 = b1') (hc2 : c2 = c2') (ha2 : a2 = a2') (hb2 : b2 = b2') :
    cauchyDualWindowForm α β w r c1 a1 b1 c2 a2 b2 t =
      cauchyDualWindowForm α β w r' c1' a1' b1' c2' a2' b2' t := by subst_vars; rfl

private lemma exp_comb_congr {a a' b b' c : ℝ} (ha : a = a') (hb : b = b') :
    Real.exp a * ((Real.exp c - 1) / (Real.exp b - 1)) =
      Real.exp a' * ((Real.exp c - 1) / (Real.exp b' - 1)) := by subst ha hb; rfl

/-- The family of intervals $J = \bigcup_{m = -k}^{k} [-\lambda + m\beta, \lambda + m\beta]$
for $n = 2k$ ($k \ge 1$) with $\lambda = (2\alpha)^{-1} - k\beta$. -/
def evenPartJ (α β : ℝ) (k : ℕ) : Set ℝ := ⋃ m ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
  Set.Icc (-((2 * α)⁻¹ - k * β) + β * m) (((2 * α)⁻¹ - k * β) + β * m)
theorem evenPartJ_def (α β : ℝ) (k : ℕ) : evenPartJ α β k = ⋃ m ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
    Set.Icc (-((2 * α)⁻¹ - k * β) + β * m) (((2 * α)⁻¹ - k * β) + β * m) := by rfl

/-- The family of intervals $I = \bigcup_{m = -k}^{k-1} [\lambda + m\beta, \beta - \lambda +
m\beta]$ for $n = 2k$ ($k \ge 1$) with $\lambda = (2\alpha)^{-1} - k\beta$. -/
def evenPartI (α β : ℝ) (k : ℕ) : Set ℝ := ⋃ m ∈ Finset.Icc (-(k : ℤ)) ((k : ℤ) - 1),
  Set.Icc (((2 * α)⁻¹ - k * β) + β * m) (β - ((2 * α)⁻¹ - k * β) + β * m)
theorem evenPartI_def (α β : ℝ) (k : ℕ) :
    evenPartI α β k = ⋃ m ∈ Finset.Icc (-(k : ℤ)) ((k : ℤ) - 1),
      Set.Icc (((2 * α)⁻¹ - k * β) + β * m) (β - ((2 * α)⁻¹ - k * β) + β * m) := by rfl

/-- Partition identity $I \cup J = [-(2\alpha)^{-1}, (2\alpha)^{-1}]$ in the even case. -/
theorem evenPartI_union_evenPartJ {α β : ℝ} {k : ℕ} (hα : 0 < α) (hβ : 0 < β) (hk : 1 ≤ k)
    (hlo : ((2 * k + 1 : ℕ) : ℝ)⁻¹ ≤ α * β) (hhi : α * β ≤ ((2 * k : ℕ) : ℝ)⁻¹) :
    evenPartI α β k ∪ evenPartJ α β k = Set.Icc (-(2 * α)⁻¹) (2 * α)⁻¹ := by
  obtain ⟨hlam0, hlamβ⟩ := even_lam_bounds hα hlo hhi hk; rw [evenPartI_def, evenPartJ_def]
  refine two_piece_union_Icc hβ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Or.inr (by push_cast; ring)) (Or.inr
    (Set.mem_iUnion₂.mpr ⟨(k : ℤ), Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
      ⟨by push_cast; linarith, by push_cast; linarith⟩⟩)) <;> push_cast <;> linarith

/-- Disjointness up to Lebesgue-null endpoints: $\mathrm{vol}(I \cap J) = 0$ in the even case. -/
theorem volume_evenPartI_inter_evenPartJ (α : ℝ) {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    volume (evenPartI α β k ∩ evenPartJ α β k) = 0 := by
  rw [evenPartI_def, evenPartJ_def]; exact two_piece_inter_null hβ _ _ _ _

/-- Exact geometric-sum formula for `cauchyCombSpectrum α β w ξ` on $(-\lambda, \lambda)$ in the
even case $n = 2k$ ($2k + 1$ terms, `main.tex:579`). -/
theorem cauchyCombSpectrum_even_inner {α β w : ℝ} {k : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hw : 0 < w) (hk : 1 ≤ k)
    (hlo : ((2 * k + 1 : ℕ) : ℝ)⁻¹ ≤ α * β) (hhi : α * β ≤ ((2 * k : ℕ) : ℝ)⁻¹)
    {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (-((2 * α)⁻¹ - k * β)) ((2 * α)⁻¹ - k * β)) :
    cauchyCombSpectrum α β w ξ = Real.pi * Real.exp (4 * Real.pi * w * ξ) *
      Real.exp (-4 * Real.pi * k * β * w) * ((Real.exp (4 * Real.pi * β * w *
        (2 * k + 1 : ℕ)) - 1) / (Real.exp (4 * Real.pi * β * w) - 1)) := by
  obtain ⟨_, hlamβ⟩ := even_lam_bounds hα hlo hhi hk
  simpa using cauchyCombSpectrum_eq_geom_of_Ioo hβ hw (a := -(k : ℤ)) (b := (k : ℤ))
    (N := 2 * k + 1) (by omega) (by omega) hξ (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith)

/-- Repaired exact geometric-sum formula for `cauchyCombSpectrum α β w ξ` on
$(\lambda, \beta - \lambda)$ in the even case $n = 2k$ ($2k$ terms, correcting the
`main.tex:583` exponent $e^{-4\pi(k-1)\beta w}$ to $e^{-4\pi k\beta w}$). -/
theorem cauchyCombSpectrum_even_outer {α β w : ℝ} {k : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hw : 0 < w) (hk : 1 ≤ k)
    (hlo : ((2 * k + 1 : ℕ) : ℝ)⁻¹ ≤ α * β) (hhi : α * β ≤ ((2 * k : ℕ) : ℝ)⁻¹)
    {ξ : ℝ} (hξ : ξ ∈ Set.Ioo ((2 * α)⁻¹ - k * β) (β - ((2 * α)⁻¹ - k * β))) :
    cauchyCombSpectrum α β w ξ = Real.pi * Real.exp (4 * Real.pi * w * ξ) *
      Real.exp (-4 * Real.pi * k * β * w) * ((Real.exp (4 * Real.pi * β * w *
        (2 * k : ℕ)) - 1) / (Real.exp (4 * Real.pi * β * w) - 1)) := by
  obtain ⟨hlam0, _⟩ := even_lam_bounds hα hlo hhi hk
  simpa using cauchyCombSpectrum_eq_geom_of_Ioo hβ hw (a := -(k : ℤ) + 1) (b := (k : ℤ))
    (N := 2 * k) (by omega) (by omega) hξ (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith)

/-- Exact inverse-Fourier integral `\eqref{odd part}` (`main.tex:591–594`) over $J$. -/
theorem fourierInv_evenPartJ_sum (α : ℝ) {β w : ℝ} (hβ : 0 < β) (hw : 0 < w) (k : ℕ) (t : ℝ) :
    let lam : ℝ := (2 * α)⁻¹ - k * β
    let u : ℂ := (w : ℂ) + Complex.I * t; let z : ℂ := (t : ℂ) + Complex.I * w
    ∑ m ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), ∫ ξ in (-lam + β * m)..(lam + β * m),
        Complex.exp (2 * Real.pi * Complex.I * t * ξ) *
          Complex.exp (-2 * Real.pi * w * ξ) * Complex.exp (4 * Real.pi * w * m * β) =
      Complex.exp (-2 * Real.pi * β * k * u) * ((Complex.exp (2 * Real.pi * β *
        (2 * k + 1 : ℕ) * u) - 1) / (Complex.exp (2 * Real.pi * β * u) - 1)) *
        (Complex.sin (2 * Real.pi * lam * z) / (Real.pi * z)) := by
  dsimp only; rw [sum_intervalIntegral_shiftedExp hw hβ (-(k : ℤ)) k (by omega) t,
    show ((k : ℤ) + 1 - -(k : ℤ)).toNat = 2 * k + 1 by omega, show ((-((2 * α)⁻¹ - (k : ℝ) * β) :
      ℝ) : ℂ) + (((2 * α)⁻¹ - (k : ℝ) * β : ℝ) : ℂ) = 0 by push_cast; ring, mul_zero,
    Complex.exp_zero, one_mul, show 2 * (Real.pi : ℂ) * β * ((w : ℂ) + Complex.I * t) *
      (-(k : ℤ) : ℤ) = -2 * Real.pi * β * k * ((w : ℂ) + Complex.I * t) by push_cast; ring,
    show 2 * (Real.pi : ℂ) * β * ((w : ℂ) + Complex.I * t) * (2 * k + 1 : ℕ) =
      2 * Real.pi * β * (2 * k + 1 : ℕ) * ((w : ℂ) + Complex.I * t) by ring,
    show (Real.pi : ℂ) * ((((2 * α)⁻¹ - (k : ℝ) * β : ℝ) : ℂ) - ((-((2 * α)⁻¹ - (k : ℝ) * β) :
      ℝ) : ℂ)) * ((t : ℂ) + Complex.I * w) = 2 * Real.pi * (((2 * α)⁻¹ - (k : ℝ) * β : ℝ) : ℂ) *
      ((t : ℂ) + Complex.I * w) by push_cast; ring]

/-- Repaired inverse-Fourier integral `\eqref{even part}` (`main.tex:601–604` with index range
$-k \le m \le k - 1$ and prefactor $e^{-2\pi \beta k (w + it)}$). -/
theorem fourierInv_evenPartI_sum (α : ℝ) {β w : ℝ} (hβ : 0 < β) (hw : 0 < w) (k : ℕ) (t : ℝ) :
    let lam : ℝ := (2 * α)⁻¹ - k * β
    let u : ℂ := (w : ℂ) + Complex.I * t; let z : ℂ := (t : ℂ) + Complex.I * w
    ∑ m ∈ Finset.Icc (-(k : ℤ)) ((k : ℤ) - 1), ∫ ξ in (lam + β * m)..(β - lam + β * m),
        Complex.exp (2 * Real.pi * Complex.I * t * ξ) *
          Complex.exp (-2 * Real.pi * w * ξ) * Complex.exp (4 * Real.pi * w * m * β) =
      Complex.exp (-2 * Real.pi * β * k * u) * ((Complex.exp (2 * Real.pi * β *
        (2 * k : ℕ) * u) - 1) / (Complex.exp (2 * Real.pi * β * u) - 1)) *
        Complex.exp ((Real.pi * Complex.I * t - Real.pi * w) * β) *
        (Complex.sin (Real.pi * (β - 2 * lam) * z) / (Real.pi * z)) := by
  dsimp only; rw [sum_intervalIntegral_shiftedExp hw hβ (-(k : ℤ)) ((k : ℤ) - 1) (by omega) t,
    show ((k : ℤ) - 1 + 1 - -(k : ℤ)).toNat = 2 * k by omega, show (((2 * α)⁻¹ - (k : ℝ) * β :
      ℝ) : ℂ) + ((β - ((2 * α)⁻¹ - (k : ℝ) * β) : ℝ) : ℂ) = β by push_cast; ring,
    show ((β - ((2 * α)⁻¹ - (k : ℝ) * β) : ℝ) : ℂ) - (((2 * α)⁻¹ - (k : ℝ) * β : ℝ) : ℂ) =
      (β : ℂ) - 2 * (((2 * α)⁻¹ - (k : ℝ) * β : ℝ) : ℂ) by push_cast; ring,
    show 2 * (Real.pi : ℂ) * β * ((w : ℂ) + Complex.I * t) * (-(k : ℤ) : ℤ) =
      -2 * Real.pi * β * k * ((w : ℂ) + Complex.I * t) by push_cast; ring,
    show 2 * (Real.pi : ℂ) * β * ((w : ℂ) + Complex.I * t) * (2 * k : ℕ) =
      2 * Real.pi * β * (2 * k : ℕ) * ((w : ℂ) + Complex.I * t) by ring]; ring

/-- Repaired Section 3b general even-density canonical dual window (`\eqref{even n}`,
`main.tex:608`, with $e^{2\pi n \beta w}$ and $e^{-\pi\beta n (w + it)}$ in the first term). -/
def cauchyDualEven (α β w : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  cauchyDualWindowForm α β w ((2 * α)⁻¹ - (n : ℝ) / 2 * β)
    (Real.exp (2 * Real.pi * n * β * w) * ((Real.exp (4 * Real.pi * β * w) - 1) /
      (Real.exp (4 * Real.pi * β * w * n) - 1))) (-Real.pi * β * n) (2 * Real.pi * β * n)
    (Real.exp (2 * Real.pi * n * β * w) * ((Real.exp (4 * Real.pi * β * w) - 1) /
      (Real.exp (4 * Real.pi * β * w * (n + 1)) - 1))) (-Real.pi * β * n)
    (2 * Real.pi * β * (n + 1)) t
theorem cauchyDualEven_def (α β w : ℝ) (n : ℕ) : cauchyDualEven α β w n =
    cauchyDualWindowForm α β w ((2 * α)⁻¹ - (n : ℝ) / 2 * β) (Real.exp (2 * Real.pi * n * β * w) *
      ((Real.exp (4 * Real.pi * β * w) - 1) / (Real.exp (4 * Real.pi * β * w * n) - 1)))
      (-Real.pi * β * n) (2 * Real.pi * β * n) (Real.exp (2 * Real.pi * n * β * w) *
      ((Real.exp (4 * Real.pi * β * w) - 1) / (Real.exp (4 * Real.pi * β * w * (n + 1)) - 1)))
      (-Real.pi * β * n) (2 * Real.pi * β * (n + 1)) := by rfl
@[simp] theorem cauchyDualEven_apply (α β w : ℝ) (n : ℕ) (t : ℝ) : cauchyDualEven α β w n t =
    cauchyDualWindowForm α β w ((2 * α)⁻¹ - (n : ℝ) / 2 * β) (Real.exp (2 * Real.pi * n * β * w) *
      ((Real.exp (4 * Real.pi * β * w) - 1) / (Real.exp (4 * Real.pi * β * w * n) - 1)))
      (-Real.pi * β * n) (2 * Real.pi * β * n) (Real.exp (2 * Real.pi * n * β * w) *
      ((Real.exp (4 * Real.pi * β * w) - 1) / (Real.exp (4 * Real.pi * β * w * (n + 1)) - 1)))
      (-Real.pi * β * n) (2 * Real.pi * β * (n + 1)) t := by rfl

/-- Exact literal printed formula `\eqref{even n}` (`main.tex:608`) with $e^{2\pi(n-2)\beta w}$
and $e^{-\pi\beta(n-2)(w+it)}$ in the first term. -/
def literalCauchyDualEven (α β w : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  cauchyDualWindowForm α β w ((2 * α)⁻¹ - (n : ℝ) / 2 * β)
    (Real.exp (2 * Real.pi * ((n : ℝ) - 2) * β * w) * ((Real.exp (4 * Real.pi * β * w) - 1) /
      (Real.exp (4 * Real.pi * β * w * n) - 1))) (-Real.pi * β * ((n : ℝ) - 2))
    (2 * Real.pi * β * n) (Real.exp (2 * Real.pi * n * β * w) * ((Real.exp (4 * Real.pi * β * w) -
      1) / (Real.exp (4 * Real.pi * β * w * (n + 1)) - 1))) (-Real.pi * β * n)
    (2 * Real.pi * β * (n + 1)) t
theorem literalCauchyDualEven_def (α β w : ℝ) (n : ℕ) : literalCauchyDualEven α β w n =
    cauchyDualWindowForm α β w ((2 * α)⁻¹ - (n : ℝ) / 2 * β)
      (Real.exp (2 * Real.pi * ((n : ℝ) - 2) * β * w) * ((Real.exp (4 * Real.pi * β * w) - 1) /
        (Real.exp (4 * Real.pi * β * w * n) - 1))) (-Real.pi * β * ((n : ℝ) - 2))
      (2 * Real.pi * β * n) (Real.exp (2 * Real.pi * n * β * w) * ((Real.exp (4 * Real.pi * β *
        w) - 1) / (Real.exp (4 * Real.pi * β * w * (n + 1)) - 1))) (-Real.pi * β * n)
      (2 * Real.pi * β * (n + 1)) := by rfl
@[simp] theorem literalCauchyDualEven_apply (α β w : ℝ) (n : ℕ) (t : ℝ) :
    literalCauchyDualEven α β w n t = cauchyDualWindowForm α β w ((2 * α)⁻¹ - (n : ℝ) / 2 * β)
      (Real.exp (2 * Real.pi * ((n : ℝ) - 2) * β * w) * ((Real.exp (4 * Real.pi * β * w) - 1) /
        (Real.exp (4 * Real.pi * β * w * n) - 1))) (-Real.pi * β * ((n : ℝ) - 2))
      (2 * Real.pi * β * n) (Real.exp (2 * Real.pi * n * β * w) * ((Real.exp (4 * Real.pi * β *
        w) - 1) / (Real.exp (4 * Real.pi * β * w * (n + 1)) - 1))) (-Real.pi * β * n)
      (2 * Real.pi * β * (n + 1)) t := by rfl

private lemma sum_indicator_Ioo_shift_eq_single {β u v : ℝ} (hβ : 0 < β) (huv : v - u ≤ β)
    {s : Finset ℤ} {m₀ : ℤ} (hm₀ : m₀ ∈ s) {f : ℤ → ℝ → ℂ} {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioo (u + β * m₀) (v + β * m₀)) :
    ∑ m ∈ s, Set.indicator (Set.Ioo (u + β * m) (v + β * m)) (f m) ξ = f m₀ ξ := by
  rw [Finset.sum_eq_single m₀ _ fun h ↦ absurd hm₀ h, Set.indicator_of_mem hξ]
  intro m _ hmne; refine Set.indicator_of_notMem (fun hm ↦ hmne ?_) _
  rcases lt_or_gt_of_ne hmne with hlt | hlt
  · linarith [hξ.1, hm.2, mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : m + 1 ≤ m₀) :
      (m : ℝ) + 1 ≤ m₀) hβ.le]
  · linarith [hξ.2, hm.1, mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : m₀ + 1 ≤ m) :
      (m₀ : ℝ) + 1 ≤ m) hβ.le]

private lemma sum_indicator_Ioo_shift_eq_zero {β u₁ v₁ u₂ v₂ : ℝ} (hβ : 0 < β)
    (hdisj : v₁ ≤ u₂ ∨ v₂ ≤ u₁) (hA : v₂ ≤ u₁ + β) (hB : v₁ ≤ u₂ + β) {s : Finset ℤ} {m₀ : ℤ}
    {f : ℤ → ℝ → ℂ} {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (u₁ + β * m₀) (v₁ + β * m₀)) :
    ∑ m ∈ s, Set.indicator (Set.Ioo (u₂ + β * m) (v₂ + β * m)) (f m) ξ = 0 :=
  Finset.sum_eq_zero fun m _ ↦ Set.indicator_of_notMem (fun hm ↦ by
    rcases lt_trichotomy m m₀ with hlt | rfl | hgt
    · linarith [hξ.1, hm.2, mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : m + 1 ≤ m₀) :
        (m : ℝ) + 1 ≤ m₀) hβ.le]
    · rcases hdisj with h | h <;> linarith [hξ.1, hξ.2, hm.1, hm.2]
    · linarith [hξ.2, hm.1, mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : m₀ + 1 ≤ m) :
        (m₀ : ℝ) + 1 ≤ m) hβ.le]) _

private lemma exp_comb_inv_mul_pi_exp (β w d ξ : ℝ) (m₀ : ℤ) (N : ℕ) :
    ((Real.exp (4 * Real.pi * d * β * w) * ((Real.exp (4 * Real.pi * β * w) - 1) /
      (Real.exp (4 * Real.pi * β * w * N) - 1)) : ℝ) : ℂ) *
      Complex.exp (-2 * Real.pi * w * ξ + 4 * Real.pi * w * m₀ * β) =
    (((Real.pi * Real.exp (4 * Real.pi * w * (ξ - β * m₀)) * Real.exp (-4 * Real.pi * d * β * w) *
        ((Real.exp (4 * Real.pi * β * w * N) - 1) /
          (Real.exp (4 * Real.pi * β * w) - 1)) : ℝ) : ℂ))⁻¹ *
      ((Real.pi : ℂ) * Complex.exp (2 * Real.pi * w * ξ)) := by
  push_cast; simp only [mul_inv_rev, inv_div, ← Complex.exp_neg]
  have hP : (Real.pi : ℂ)⁻¹ * Real.pi = 1 :=
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hE : Complex.exp (-(4 * (Real.pi : ℂ) * w * (ξ - β * m₀))) *
      Complex.exp (2 * Real.pi * w * ξ) =
      Complex.exp (-2 * Real.pi * w * ξ + 4 * Real.pi * w * m₀ * β) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [show -(-4 * (Real.pi : ℂ) * d * β * w) = 4 * Real.pi * d * β * w by ring, ← hE]
  linear_combination -(((Complex.exp (4 * (Real.pi : ℂ) * β * w) - 1) /
      (Complex.exp (4 * Real.pi * β * w * N) - 1)) * Complex.exp (4 * Real.pi * d * β * w) *
    Complex.exp (-(4 * Real.pi * w * (ξ - β * m₀))) * Complex.exp (2 * Real.pi * w * ξ)) * hP

private lemma fourierInv_add_const_mul {c₁ c₂ : ℂ} {f₁ f₂ : ℝ → ℂ}
    (hf₁ : Integrable f₁ volume) (hf₂ : Integrable f₂ volume) (t : ℝ) :
    𝓕⁻ (fun ξ ↦ c₁ * f₁ ξ + c₂ * f₂ ξ) t = c₁ * 𝓕⁻ f₁ t + c₂ * 𝓕⁻ f₂ t := by
  have hmod (f : ℝ → ℂ) (hf : Integrable f volume) : Integrable (fun ξ : ℝ ↦
      Complex.exp (↑(2 * Real.pi * ⟪ξ, t⟫_ℝ) * Complex.I) • f ξ) volume :=
    hf.bdd_mul (c := 1) (by fun_prop) (.of_forall fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  rw [Real.fourierInv_eq', Real.fourierInv_eq', Real.fourierInv_eq',
    show (fun ξ : ℝ ↦ Complex.exp (↑(2 * Real.pi * ⟪ξ, t⟫_ℝ) * Complex.I) •
        (c₁ * f₁ ξ + c₂ * f₂ ξ)) = fun ξ ↦ c₁ * (Complex.exp (↑(2 * Real.pi * ⟪ξ, t⟫_ℝ) *
        Complex.I) • f₁ ξ) + c₂ * (Complex.exp (↑(2 * Real.pi * ⟪ξ, t⟫_ℝ) * Complex.I) •
        f₂ ξ) by ext ξ; simp only [smul_eq_mul]; ring,
    integral_add ((hmod f₁ hf₁).const_mul _) ((hmod f₂ hf₂).const_mul _),
    integral_const_mul, integral_const_mul]

private lemma two_piece_branch_eq {α β w u₁ v₁ u₂ v₂ d : ℝ} {a₁ b₁ a₂ b₂ : ℤ} {N : ℕ}
    {c₁ c₂ : ℝ} (hc₁ : c₁ = Real.exp (4 * Real.pi * d * β * w) *
      ((Real.exp (4 * Real.pi * β * w) - 1) / (Real.exp (4 * Real.pi * β * w * N) - 1)))
    (hβ : 0 < β) (hv₁ : v₁ - u₁ ≤ β) (hdisj : v₁ ≤ u₂ ∨ v₂ ≤ u₁)
    (hA : v₂ ≤ u₁ + β) (hB : v₁ ≤ u₂ + β) {ξ : ℝ} {m₀ : ℤ} (hm₀ : m₀ ∈ Finset.Icc a₁ b₁)
    (hξ : ξ ∈ Set.Ioo (u₁ + β * m₀) (v₁ + β * m₀))
    (hspec : cauchyCombSpectrum α β w (ξ - β * m₀) = Real.pi * Real.exp (4 * Real.pi * w *
      (ξ - β * m₀)) * Real.exp (-4 * Real.pi * d * β * w) *
      ((Real.exp (4 * Real.pi * β * w * N) - 1) / (Real.exp (4 * Real.pi * β * w) - 1))) :
    (c₁ : ℂ) * shiftedIooSum β w u₁ v₁ a₁ b₁ ξ + (c₂ : ℂ) * shiftedIooSum β w u₂ v₂ a₂ b₂ ξ =
      (cauchyCombSymbol α β w ξ)⁻¹ * ((Real.pi : ℂ) * Complex.exp (2 * Real.pi * w * ξ)) := by
  have hper : cauchyCombSpectrum α β w ξ = cauchyCombSpectrum α β w (ξ - β * m₀) := by
    rw [← cauchyCombSpectrum_add_mul_int α β w m₀ (ξ - β * m₀), sub_add_cancel]
  dsimp only [shiftedIooSum]
  rw [sum_indicator_Ioo_shift_eq_single hβ hv₁ hm₀ hξ,
    sum_indicator_Ioo_shift_eq_zero hβ hdisj hA hB hξ, mul_zero, add_zero,
    cauchyCombSymbol_apply, hper, hspec, hc₁]
  exact exp_comb_inv_mul_pi_exp β w d ξ m₀ N

private lemma coeFn_canonicalDualWindowLp_two_piece {α β w r : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) (hw : 0 < w) (hr0 : 0 ≤ r) (hrβ : r ≤ β / 2)
    (aI bI aJ bJ : ℤ) (hI_le : aI ≤ bI + 1) (hJ_le : aJ ≤ bJ + 1)
    (dI dJ : ℝ) (mI mJ : ℕ) (hmI : (bI + 1 - aI).toNat = mI) (hmJ : (bJ + 1 - aJ).toNat = mJ)
    (hpart : (⋃ m ∈ Finset.Icc aI bI, Set.Icc (r + β * m) (β - r + β * m)) ∪
        (⋃ m ∈ Finset.Icc aJ bJ, Set.Icc (-r + β * m) (r + β * m)) =
      Set.Icc (-(2 * α)⁻¹) (2 * α)⁻¹)
    (hspecI : ∀ η ∈ Set.Ioo r (β - r), cauchyCombSpectrum α β w η =
      Real.pi * Real.exp (4 * Real.pi * w * η) * Real.exp (-4 * Real.pi * dI * β * w) *
        ((Real.exp (4 * Real.pi * β * w * mI) - 1) / (Real.exp (4 * Real.pi * β * w) - 1)))
    (hspecJ : ∀ η ∈ Set.Ioo (-r) r, cauchyCombSpectrum α β w η =
      Real.pi * Real.exp (4 * Real.pi * w * η) * Real.exp (-4 * Real.pi * dJ * β * w) *
        ((Real.exp (4 * Real.pi * β * w * mJ) - 1) / (Real.exp (4 * Real.pi * β * w) - 1))) :
    (⇑(canonicalDualWindowLp
        (isGaborFrameLp_cauchyKernelLp (w := (w : ℂ)) hα hβ hαβ
          (by simpa using hw.ne'))) : ℝ → ℂ) =ᵐ[volume] cauchyDualWindowForm α β w r
      (Real.exp (4 * Real.pi * dI * β * w) * ((Real.exp (4 * Real.pi * β * w) - 1) /
        (Real.exp (4 * Real.pi * β * w * mI) - 1))) (2 * Real.pi * β * aI) (2 * Real.pi * β * mI)
      (Real.exp (4 * Real.pi * dJ * β * w) * ((Real.exp (4 * Real.pi * β * w) - 1) /
        (Real.exp (4 * Real.pi * β * w * mJ) - 1))) (2 * Real.pi * β * aJ)
      (2 * Real.pi * β * mJ) := by
  let cIr : ℝ := Real.exp (4 * Real.pi * dI * β * w) *
    ((Real.exp (4 * Real.pi * β * w) - 1) / (Real.exp (4 * Real.pi * β * w * mI) - 1))
  let cJr : ℝ := Real.exp (4 * Real.pi * dJ * β * w) *
    ((Real.exp (4 * Real.pi * β * w) - 1) / (Real.exp (4 * Real.pi * β * w * mJ) - 1))
  let ΨI := shiftedIooSum β w r (β - r) aI bI; let ΨJ := shiftedIooSum β w (-r) r aJ bJ
  let Ψ : ℝ → ℂ := fun ξ ↦ (cIr : ℂ) * ΨI ξ + (cJr : ℂ) * ΨJ ξ
  have hΨI_int := integrable_shiftedIooSum β w r (β - r) aI bI
  have hΨJ_int := integrable_shiftedIooSum β w (-r) r aJ bJ
  let E : Set ℝ := ⋃ m ∈ Finset.Icc (min aI aJ) (max bI bJ),
    ({-r + β * m} ∪ {r + β * m} ∪ {β - r + β * m})
  have hE_ae : ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ∉ E := by
    rw [ae_iff, show {ξ : ℝ | ¬ξ ∉ E} = E by ext; simp]
    exact ((Finset.Icc (min aI aJ) (max bI bJ)).countable_toSet.biUnion fun _ _ ↦
      ((Set.countable_singleton _).union (Set.countable_singleton _)).union
        (Set.countable_singleton _)).measure_zero volume
  have hΨ_ae : Ψ =ᵐ[volume] fun ξ : ℝ ↦ (cauchyCombSymbol α β w ξ)⁻¹ * Set.indicator
      (Set.Icc (-(2 * α)⁻¹) (2 * α)⁻¹) (fun y : ℝ ↦ (Real.pi : ℂ) *
        Complex.exp (2 * Real.pi * w * y)) ξ := by
    filter_upwards [hE_ae] with ξ hξE
    by_cases hmem : ξ ∈ Set.Icc (-(2 * α)⁻¹) (2 * α)⁻¹
    · rw [Set.indicator_of_mem hmem]
      have hnotE (m : ℤ) (h1 : min aI aJ ≤ m) (h2 : m ≤ max bI bJ) :
          ξ ≠ -r + β * m ∧ ξ ≠ r + β * m ∧ ξ ≠ β - r + β * m := by
        simp only [E, Set.mem_iUnion, Set.mem_union, Set.mem_singleton_iff, Finset.mem_Icc,
          not_exists, not_or] at hξE
        exact ⟨(hξE m ⟨h1, h2⟩).1.1, (hξE m ⟨h1, h2⟩).1.2, (hξE m ⟨h1, h2⟩).2⟩
      have hcov := hpart ▸ hmem; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_Icc,
        Finset.mem_Icc] at hcov
      rcases hcov with ⟨m₀, hm₀, hI1, hI2⟩ | ⟨m₀, hm₀, hJ1, hJ2⟩
      · have hne := hnotE m₀ (min_le_of_left_le hm₀.1) (le_max_of_le_left hm₀.2)
        have hI_open : ξ ∈ Set.Ioo (r + β * m₀) (β - r + β * m₀) :=
          ⟨lt_of_le_of_ne hI1 (Ne.symm hne.2.1), lt_of_le_of_ne hI2 hne.2.2⟩
        exact two_piece_branch_eq rfl hβ (by linarith) (Or.inr (by linarith)) (by linarith)
          (by linarith) (Finset.mem_Icc.mpr hm₀) hI_open (hspecI _ ⟨by linarith [hI_open.1],
          by linarith [hI_open.2]⟩)
      · have hne := hnotE m₀ (min_le_of_right_le hm₀.1) (le_max_of_le_right hm₀.2)
        have hJ_open : ξ ∈ Set.Ioo (-r + β * m₀) (r + β * m₀) :=
          ⟨lt_of_le_of_ne hJ1 (Ne.symm hne.1), lt_of_le_of_ne hJ2 hne.2.1⟩
        rw [show Ψ ξ = (cJr : ℂ) * ΨJ ξ + (cIr : ℂ) * ΨI ξ from add_comm _ _]
        exact two_piece_branch_eq rfl hβ (by linarith) (Or.inl (by linarith)) (by linarith)
          (by linarith) (Finset.mem_Icc.mpr hm₀) hJ_open (hspecJ _ ⟨by linarith [hJ_open.1],
          by linarith [hJ_open.2]⟩)
    · rw [Set.indicator_of_notMem hmem, mul_zero]; dsimp only [Ψ, ΨI, ΨJ, shiftedIooSum]
      rw [Finset.sum_eq_zero fun m hm ↦ Set.indicator_of_notMem (fun hx ↦ hmem (hpart ▸ Or.inl
          (Set.mem_biUnion hm (Ioo_subset_Icc_self hx)))) _, Finset.sum_eq_zero fun m hm ↦
          Set.indicator_of_notMem (fun hx ↦ hmem (hpart ▸ Or.inr (Set.mem_biUnion hm
          (Ioo_subset_Icc_self hx)))) _, mul_zero, mul_zero, add_zero]
  have hΨ_int : Integrable Ψ volume :=
    (hΨI_int.const_mul (cIr : ℂ)).add (hΨJ_int.const_mul (cJr : ℂ))
  have hΨ_mem2 : MemLp Ψ 2 volume :=
    ((memLp_two_shiftedIooSum β w r (β - r) aI bI).const_mul (cIr : ℂ)).add
      ((memLp_two_shiftedIooSum β w (-r) r aJ bJ).const_mul (cJr : ℂ))
  have hFour_Ψ : ∀ t : ℝ, 𝓕⁻ Ψ t = (cIr : ℂ) * 𝓕⁻ ΨI t + (cJr : ℂ) * 𝓕⁻ ΨJ t :=
    fun t ↦ fourierInv_add_const_mul hΨI_int hΨJ_int t
  refine (coeFn_canonicalDualWindowLp_eq_fourierInv hα hβ hαβ hw hΨ_int hΨ_mem2
    hΨ_ae).trans (.of_forall fun t ↦ ?_)
  dsimp only
  rw [hFour_Ψ t,
    fourierInv_shiftedIooSum hw hβ (by linarith : r ≤ β - r) aI bI hI_le mI hmI t,
    fourierInv_shiftedIooSum hw hβ (by linarith : -r ≤ r) aJ bJ hJ_le mJ hmJ t,
    cauchyDualWindowForm_apply, sinShiftPos_apply]; dsimp only [cIr, cJr]
  rw [show (r : ℂ) + ((β - r : ℝ) : ℂ) = β by rw [Complex.ofReal_sub, add_sub_cancel],
    show ((β - r : ℝ) : ℂ) - r = (β : ℂ) - 2 * r by rw [Complex.ofReal_sub]; ring,
    show ((-r : ℝ) : ℂ) + r = 0 by rw [Complex.ofReal_neg, neg_add_cancel],
    show (Real.pi : ℂ) * ((r : ℂ) - ((-r : ℝ) : ℂ)) * ((t : ℂ) + Complex.I * w) =
      2 * Real.pi * r * ((t : ℂ) + Complex.I * w) by push_cast; ring,
    mul_zero, Complex.exp_zero, one_mul]; ring

/-- Canonical dual window formula in the general even-density case $n = 2k$ ($k \ge 1$,
$(n + 1)^{-1} \le \alpha\beta \le n^{-1}$). -/
theorem coeFn_canonicalDualWindowLp_even {α β w : ℝ} {k n : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hw : 0 < w) (hk : 1 ≤ k) (hn : n = 2 * k)
    (hlo : (n + 1 : ℝ)⁻¹ ≤ α * β) (hhi : α * β ≤ (n : ℝ)⁻¹) :
    (⇑(canonicalDualWindowLp
        (isGaborFrameLp_cauchyKernelLp (w := (w : ℂ)) hα hβ
          (hhi.trans ((inv_le_one₀ (by exact_mod_cast (by omega : 0 < n))).mpr
            (by exact_mod_cast (by omega : 1 ≤ n))))
          (by simpa using hw.ne'))) : ℝ → ℂ) =ᵐ[volume] cauchyDualEven α β w n := by
  subst hn
  have hlo' : ((2 * k + 1 : ℕ) : ℝ)⁻¹ ≤ α * β := by simpa [Nat.cast_add, Nat.cast_mul] using hlo
  have hαβ : α * β ≤ 1 := hhi.trans (by
    rw [inv_le_one₀ (by positivity)]; exact_mod_cast (by omega : 1 ≤ 2 * k))
  obtain ⟨hlam0, hlamβ⟩ := even_lam_bounds hα hlo' hhi hk
  have hpart := evenPartI_union_evenPartJ hα hβ hk hlo' hhi
  rw [evenPartI_def, evenPartJ_def] at hpart
  have htp := coeFn_canonicalDualWindowLp_two_piece hα hβ hαβ hw hlam0 hlamβ (-(k : ℤ))
    ((k : ℤ) - 1) (-(k : ℤ)) (k : ℤ) (by omega) (by omega) (k : ℝ) (k : ℝ) (2 * k) (2 * k + 1)
    (by omega) (by omega) hpart (fun η hη ↦ cauchyCombSpectrum_even_outer hα hβ hw hk hlo' hhi hη)
    (fun η hη ↦ cauchyCombSpectrum_even_inner hα hβ hw hk hlo' hhi hη)
  refine htp.trans (.of_forall fun t ↦ ?_); rw [cauchyDualEven_apply]
  exact cauchyDualWindowForm_congr (by push_cast; ring) (exp_comb_congr (by push_cast; ring)
    (by push_cast; ring)) (by push_cast; ring) (by push_cast; ring) (exp_comb_congr
    (by push_cast; ring) (by push_cast; ring)) (by push_cast; ring) (by push_cast; ring)

/-! ### 3. Odd density case $n = 2k + 1$ ($(n+1)^{-1} \le \alpha\beta \le n^{-1}$) -/

private lemma odd_delta_bounds {α β : ℝ} {k : ℕ} (hα : 0 < α)
    (hlo : ((2 * k + 2 : ℕ) : ℝ)⁻¹ ≤ α * β) (hhi : α * β ≤ ((2 * k + 1 : ℕ) : ℝ)⁻¹) :
    0 ≤ (k + 1 : ℕ) * β - (2 * α)⁻¹ ∧ (k + 1 : ℕ) * β - (2 * α)⁻¹ ≤ β / 2 := by
  obtain ⟨h1, h2⟩ := inv_density_mul_bounds (m := 2 * k + 1) (by omega) hlo hhi
  push_cast at h1 h2 ⊢
  have hlo' : (2 * α)⁻¹ ≤ ((k : ℝ) + 1) * β := by
    rw [← one_div, div_le_iff₀ (by positivity : 0 < 2 * α)]; linarith
  have hhi' : ((k : ℝ) + 1) * β - β / 2 ≤ (2 * α)⁻¹ := by
    rw [← one_div]; refine (le_div_iff₀ (by positivity : 0 < 2 * α)).mpr ?_; linarith
  exact ⟨by linarith, by linarith⟩

/-- The family of intervals $J = \bigcup_{m = -k}^{k} [-\delta + m\beta, \delta + m\beta]$
for $n = 2k + 1$ with $\delta = (k + 1)\beta - (2\alpha)^{-1}$. -/
def oddPartJ (α β : ℝ) (k : ℕ) : Set ℝ := ⋃ m ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
  Set.Icc (-((k + 1 : ℕ) * β - (2 * α)⁻¹) + β * m) (((k + 1 : ℕ) * β - (2 * α)⁻¹) + β * m)
theorem oddPartJ_def (α β : ℝ) (k : ℕ) : oddPartJ α β k = ⋃ m ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
    Set.Icc (-((k + 1 : ℕ) * β - (2 * α)⁻¹) + β * m)
      (((k + 1 : ℕ) * β - (2 * α)⁻¹) + β * m) := by rfl

/-- The family of intervals $I = \bigcup_{m = -k-1}^{k} [\delta + m\beta, \beta - \delta +
m\beta]$ for $n = 2k + 1$ with $\delta = (k + 1)\beta - (2\alpha)^{-1}$. -/
def oddPartI (α β : ℝ) (k : ℕ) : Set ℝ := ⋃ m ∈ Finset.Icc (-(k : ℤ) - 1) (k : ℤ),
  Set.Icc (((k + 1 : ℕ) * β - (2 * α)⁻¹) + β * m) (β - ((k + 1 : ℕ) * β - (2 * α)⁻¹) + β * m)
theorem oddPartI_def (α β : ℝ) (k : ℕ) : oddPartI α β k = ⋃ m ∈ Finset.Icc (-(k : ℤ) - 1) (k : ℤ),
    Set.Icc (((k + 1 : ℕ) * β - (2 * α)⁻¹) + β * m)
      (β - ((k + 1 : ℕ) * β - (2 * α)⁻¹) + β * m) := by rfl

/-- Partition identity $I \cup J = [-(2\alpha)^{-1}, (2\alpha)^{-1}]$ in the odd case. -/
theorem oddPartI_union_oddPartJ {α β : ℝ} {k : ℕ} (hα : 0 < α) (hβ : 0 < β)
    (hlo : ((2 * k + 2 : ℕ) : ℝ)⁻¹ ≤ α * β) (hhi : α * β ≤ ((2 * k + 1 : ℕ) : ℝ)⁻¹) :
    oddPartI α β k ∪ oddPartJ α β k = Set.Icc (-(2 * α)⁻¹) (2 * α)⁻¹ := by
  obtain ⟨hδ0, hδβ⟩ := odd_delta_bounds hα hlo hhi; simp only [Nat.cast_succ] at hδ0 hδβ
  rw [oddPartI_def, oddPartJ_def]; simp only [Nat.cast_succ]
  refine two_piece_union_Icc hβ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Or.inl ⟨by omega, by omega, by
    push_cast; linarith⟩) (Or.inl (Set.mem_iUnion₂.mpr ⟨(k : ℤ), Finset.mem_Icc.mpr ⟨by omega,
    le_rfl⟩, ⟨by push_cast; linarith, by push_cast; linarith⟩⟩)) <;> push_cast <;> linarith

/-- Disjointness up to Lebesgue-null endpoints: $\mathrm{vol}(I \cap J) = 0$ in the odd case. -/
theorem volume_oddPartI_inter_oddPartJ (α : ℝ) {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    volume (oddPartI α β k ∩ oddPartJ α β k) = 0 := by
  rw [oddPartI_def, oddPartJ_def]; exact two_piece_inter_null hβ _ _ _ _

/-- Exact geometric-sum formula for `cauchyCombSpectrum α β w ξ` on $(-\delta, \delta)$ in the
odd case $n = 2k + 1$ ($2k + 1$ terms, `main.tex:613`). -/
theorem cauchyCombSpectrum_odd_inner {α β w : ℝ} {k : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hw : 0 < w)
    (hlo : ((2 * k + 2 : ℕ) : ℝ)⁻¹ ≤ α * β) (hhi : α * β ≤ ((2 * k + 1 : ℕ) : ℝ)⁻¹)
    {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (-((k + 1 : ℕ) * β - (2 * α)⁻¹)) ((k + 1 : ℕ) * β - (2 * α)⁻¹)) :
    cauchyCombSpectrum α β w ξ = Real.pi * Real.exp (4 * Real.pi * w * ξ) *
      Real.exp (-4 * Real.pi * k * β * w) * ((Real.exp (4 * Real.pi * β * w *
        (2 * k + 1 : ℕ)) - 1) / (Real.exp (4 * Real.pi * β * w) - 1)) := by
  obtain ⟨_, hδβ⟩ := odd_delta_bounds hα hlo hhi; simp only [Nat.cast_succ] at hδβ
  simpa using cauchyCombSpectrum_eq_geom_of_Ioo hβ hw (a := -(k : ℤ)) (b := (k : ℤ))
    (N := 2 * k + 1) (by omega) (by omega) hξ (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith)

/-- Repaired exact geometric-sum formula for `cauchyCombSpectrum α β w ξ` on
$(\delta, \beta - \delta)$ in the odd case $n = 2k + 1$ ($2k + 2$ terms, correcting the
`main.tex:616` exponent $e^{-4\pi k\beta w}$ to $e^{-4\pi(k+1)\beta w}$). -/
theorem cauchyCombSpectrum_odd_outer {α β w : ℝ} {k : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hw : 0 < w)
    (hlo : ((2 * k + 2 : ℕ) : ℝ)⁻¹ ≤ α * β) (hhi : α * β ≤ ((2 * k + 1 : ℕ) : ℝ)⁻¹)
    {ξ : ℝ} (hξ : ξ ∈ Set.Ioo ((k + 1 : ℕ) * β - (2 * α)⁻¹)
      (β - ((k + 1 : ℕ) * β - (2 * α)⁻¹))) :
    cauchyCombSpectrum α β w ξ = Real.pi * Real.exp (4 * Real.pi * w * ξ) *
      Real.exp (-4 * Real.pi * (k + 1 : ℕ) * β * w) * ((Real.exp (4 * Real.pi * β * w *
        (2 * k + 2 : ℕ)) - 1) / (Real.exp (4 * Real.pi * β * w) - 1)) := by
  obtain ⟨hδ0, _⟩ := odd_delta_bounds hα hlo hhi; simp only [Nat.cast_succ] at hδ0
  simpa [Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_succ] using
    cauchyCombSpectrum_eq_geom_of_Ioo hβ hw (a := -(k : ℤ)) (b := (k : ℤ) + 1) (N := 2 * k + 2)
      (by omega) (by omega) hξ (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith)

/-- Repaired Section 3b general odd-density canonical dual window (`\eqref{odd n}`,
`main.tex:620`, with $e^{2\pi(n+1)\beta w}$ in the first term). -/
def cauchyDualOdd (α β w : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  cauchyDualWindowForm α β w (((n : ℝ) + 1) / 2 * β - (2 * α)⁻¹)
    (Real.exp (2 * Real.pi * (n + 1) * β * w) * ((Real.exp (4 * Real.pi * β * w) - 1) /
      (Real.exp (4 * Real.pi * β * w * (n + 1)) - 1))) (-Real.pi * β * (n + 1))
    (2 * Real.pi * β * (n + 1)) (Real.exp (2 * Real.pi * ((n : ℝ) - 1) * β * w) *
      ((Real.exp (4 * Real.pi * β * w) - 1) / (Real.exp (4 * Real.pi * β * w * n) - 1)))
    (-Real.pi * β * ((n : ℝ) - 1)) (2 * Real.pi * β * n) t
theorem cauchyDualOdd_def (α β w : ℝ) (n : ℕ) : cauchyDualOdd α β w n =
    cauchyDualWindowForm α β w (((n : ℝ) + 1) / 2 * β - (2 * α)⁻¹)
      (Real.exp (2 * Real.pi * (n + 1) * β * w) * ((Real.exp (4 * Real.pi * β * w) - 1) /
        (Real.exp (4 * Real.pi * β * w * (n + 1)) - 1))) (-Real.pi * β * (n + 1))
      (2 * Real.pi * β * (n + 1)) (Real.exp (2 * Real.pi * ((n : ℝ) - 1) * β * w) *
        ((Real.exp (4 * Real.pi * β * w) - 1) / (Real.exp (4 * Real.pi * β * w * n) - 1)))
      (-Real.pi * β * ((n : ℝ) - 1)) (2 * Real.pi * β * n) := by rfl
@[simp] theorem cauchyDualOdd_apply (α β w : ℝ) (n : ℕ) (t : ℝ) : cauchyDualOdd α β w n t =
    cauchyDualWindowForm α β w (((n : ℝ) + 1) / 2 * β - (2 * α)⁻¹)
      (Real.exp (2 * Real.pi * (n + 1) * β * w) * ((Real.exp (4 * Real.pi * β * w) - 1) /
        (Real.exp (4 * Real.pi * β * w * (n + 1)) - 1))) (-Real.pi * β * (n + 1))
      (2 * Real.pi * β * (n + 1)) (Real.exp (2 * Real.pi * ((n : ℝ) - 1) * β * w) *
        ((Real.exp (4 * Real.pi * β * w) - 1) / (Real.exp (4 * Real.pi * β * w * n) - 1)))
      (-Real.pi * β * ((n : ℝ) - 1)) (2 * Real.pi * β * n) t := by rfl

/-- Exact literal printed formula `\eqref{odd n}` (`main.tex:620`) with $e^{2\pi(n-1)\beta w}$
in the first term. -/
def literalCauchyDualOdd (α β w : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  cauchyDualWindowForm α β w (((n : ℝ) + 1) / 2 * β - (2 * α)⁻¹)
    (Real.exp (2 * Real.pi * ((n : ℝ) - 1) * β * w) * ((Real.exp (4 * Real.pi * β * w) - 1) /
      (Real.exp (4 * Real.pi * β * w * (n + 1)) - 1))) (-Real.pi * β * (n + 1))
    (2 * Real.pi * β * (n + 1)) (Real.exp (2 * Real.pi * ((n : ℝ) - 1) * β * w) *
      ((Real.exp (4 * Real.pi * β * w) - 1) / (Real.exp (4 * Real.pi * β * w * n) - 1)))
    (-Real.pi * β * ((n : ℝ) - 1)) (2 * Real.pi * β * n) t
theorem literalCauchyDualOdd_def (α β w : ℝ) (n : ℕ) : literalCauchyDualOdd α β w n =
    cauchyDualWindowForm α β w (((n : ℝ) + 1) / 2 * β - (2 * α)⁻¹)
      (Real.exp (2 * Real.pi * ((n : ℝ) - 1) * β * w) * ((Real.exp (4 * Real.pi * β * w) - 1) /
        (Real.exp (4 * Real.pi * β * w * (n + 1)) - 1))) (-Real.pi * β * (n + 1))
      (2 * Real.pi * β * (n + 1)) (Real.exp (2 * Real.pi * ((n : ℝ) - 1) * β * w) *
        ((Real.exp (4 * Real.pi * β * w) - 1) / (Real.exp (4 * Real.pi * β * w * n) - 1)))
      (-Real.pi * β * ((n : ℝ) - 1)) (2 * Real.pi * β * n) := by rfl
@[simp] theorem literalCauchyDualOdd_apply (α β w : ℝ) (n : ℕ) (t : ℝ) :
    literalCauchyDualOdd α β w n t =
      cauchyDualWindowForm α β w (((n : ℝ) + 1) / 2 * β - (2 * α)⁻¹)
        (Real.exp (2 * Real.pi * ((n : ℝ) - 1) * β * w) * ((Real.exp (4 * Real.pi * β * w) - 1) /
          (Real.exp (4 * Real.pi * β * w * (n + 1)) - 1))) (-Real.pi * β * (n + 1))
        (2 * Real.pi * β * (n + 1)) (Real.exp (2 * Real.pi * ((n : ℝ) - 1) * β * w) *
          ((Real.exp (4 * Real.pi * β * w) - 1) / (Real.exp (4 * Real.pi * β * w * n) - 1)))
        (-Real.pi * β * ((n : ℝ) - 1)) (2 * Real.pi * β * n) t := by rfl

/-- Canonical dual window formula in the general odd-density case $n = 2k + 1$
($(n + 1)^{-1} \le \alpha\beta \le n^{-1}$). -/
theorem coeFn_canonicalDualWindowLp_odd {α β w : ℝ} {k n : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hw : 0 < w) (hn : n = 2 * k + 1)
    (hlo : (n + 1 : ℝ)⁻¹ ≤ α * β) (hhi : α * β ≤ (n : ℝ)⁻¹) :
    (⇑(canonicalDualWindowLp
        (isGaborFrameLp_cauchyKernelLp (w := (w : ℂ)) hα hβ
          (hhi.trans ((inv_le_one₀ (by exact_mod_cast (by omega : 0 < n))).mpr
            (by exact_mod_cast (by omega : 1 ≤ n))))
          (by simpa using hw.ne'))) : ℝ → ℂ) =ᵐ[volume] cauchyDualOdd α β w n := by
  subst hn
  have hlo' : ((2 * k + 2 : ℕ) : ℝ)⁻¹ ≤ α * β := by
    simpa [show 2 * k + 2 = (2 * k + 1) + 1 from rfl, Nat.cast_succ] using hlo
  have hαβ : α * β ≤ 1 := hhi.trans (by
    rw [inv_le_one₀ (by positivity)]; exact_mod_cast (by omega : 1 ≤ 2 * k + 1))
  obtain ⟨hδ0, hδβ⟩ := odd_delta_bounds hα hlo' hhi
  have hpart := oddPartI_union_oddPartJ hα hβ hlo' hhi; rw [oddPartI_def, oddPartJ_def] at hpart
  have htp := coeFn_canonicalDualWindowLp_two_piece hα hβ hαβ hw hδ0 hδβ (-(k : ℤ) - 1) (k : ℤ)
    (-(k : ℤ)) (k : ℤ) (by omega) (by omega) ((k + 1 : ℕ) : ℝ) (k : ℝ) (2 * k + 2) (2 * k + 1)
    (by omega) (by omega) hpart (fun η hη ↦ cauchyCombSpectrum_odd_outer hα hβ hw hlo' hhi hη)
    (fun η hη ↦ cauchyCombSpectrum_odd_inner hα hβ hw hlo' hhi hη)
  refine htp.trans (.of_forall fun t ↦ ?_); rw [cauchyDualOdd_apply]
  exact cauchyDualWindowForm_congr (by push_cast; ring) (exp_comb_congr (by push_cast; ring)
    (by push_cast; ring)) (by push_cast; ring) (by push_cast; ring) (exp_comb_congr
    (by push_cast; ring) (by push_cast; ring)) (by push_cast; ring) (by push_cast; ring)

/-! ### 4. Continuity on $\mathbb{R}$, discrepancy disproofs, and $n \ge 3$ witnesses -/

/-- Continuity of `cauchyDualWindowForm α β w r c1 a1 b1 c2 a2 b2` on `ℝ` for `0 < β`, `0 < w`. -/
theorem continuous_cauchyDualWindowForm (α : ℝ) {β w : ℝ} (hβ : 0 < β) (hw : 0 < w)
    (r c1 a1 b1 c2 a2 b2 : ℝ) : Continuous (cauchyDualWindowForm α β w r c1 a1 b1 c2 a2 b2) := by
  rw [cauchyDualWindowForm_def]
  have hpi : ∀ t : ℝ, (Real.pi : ℂ) * ((t : ℂ) + Complex.I * w) ≠ 0 := fun t ↦ mul_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) fun h0 ↦ by
      have him := congrArg Complex.im h0; simp at him; linarith
  exact ((((continuous_const.mul (by fun_prop)).mul (Continuous.div (by fun_prop) (by fun_prop)
    (exp_sub_one_ne_zero_of_pos hβ hw))).mul (by fun_prop) |>.mul (Continuous.div (by fun_prop)
    (by fun_prop) hpi)).add ((continuous_const.mul (by fun_prop)).mul (Continuous.div (by fun_prop)
    (by fun_prop) (exp_sub_one_ne_zero_of_pos hβ hw)) |>.mul (Continuous.div (by fun_prop)
    (by fun_prop) hpi))).mul (by fun_prop)

/-- Continuity of `cauchyDualEven α β w n` on `ℝ` for `0 < β` and `0 < w`. -/
theorem continuous_cauchyDualEven (α : ℝ) {β w : ℝ} (hβ : 0 < β) (hw : 0 < w) (n : ℕ) :
    Continuous (cauchyDualEven α β w n) :=
  cauchyDualEven_def α β w n ▸ continuous_cauchyDualWindowForm α hβ hw _ _ _ _ _ _ _

/-- Continuity of `literalCauchyDualEven α β w n` on `ℝ` for `0 < β` and `0 < w`. -/
theorem continuous_literalCauchyDualEven (α : ℝ) {β w : ℝ} (hβ : 0 < β) (hw : 0 < w) (n : ℕ) :
    Continuous (literalCauchyDualEven α β w n) :=
  literalCauchyDualEven_def α β w n ▸ continuous_cauchyDualWindowForm α hβ hw _ _ _ _ _ _ _

/-- Continuity of `cauchyDualOdd α β w n` on `ℝ` for `0 < β` and `0 < w`. -/
theorem continuous_cauchyDualOdd (α : ℝ) {β w : ℝ} (hβ : 0 < β) (hw : 0 < w) (n : ℕ) :
    Continuous (cauchyDualOdd α β w n) :=
  cauchyDualOdd_def α β w n ▸ continuous_cauchyDualWindowForm α hβ hw _ _ _ _ _ _ _

/-- Continuity of `literalCauchyDualOdd α β w n` on `ℝ` for `0 < β` and `0 < w`. -/
theorem continuous_literalCauchyDualOdd (α : ℝ) {β w : ℝ} (hβ : 0 < β) (hw : 0 < w) (n : ℕ) :
    Continuous (literalCauchyDualOdd α β w n) :=
  literalCauchyDualOdd_def α β w n ▸ continuous_cauchyDualWindowForm α hβ hw _ _ _ _ _ _ _

private lemma not_ae_eq_of_continuous_of_ne {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    {t₀ : ℝ} (hne : f t₀ ≠ g t₀) : ¬ (f =ᵐ[volume] g) := fun hae ↦ by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (((hf.sub hg).continuousAt).eventually_ne (sub_ne_zero.mpr hne))
  have h0 : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ Metric.ball t₀ r :=
    hae.mono fun t ht hmem ↦ hball hmem (sub_eq_zero.mpr ht)
  rw [ae_iff, show {t : ℝ | ¬t ∉ Metric.ball t₀ r} = Metric.ball t₀ r by ext; simp,
    Real.volume_ball] at h0
  exact (ENNReal.ofReal_pos.mpr (by linarith)).ne' h0

private lemma complex_sin_ofReal_mul_I_ne_zero {c : ℝ} (hc : 0 < c) :
    Complex.sin (((c : ℝ) : ℂ) * Complex.I) ≠ 0 := by
  have hpos : 0 < Real.sinh c := by
    rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by linarith : -c < c)]
  rw [Complex.sin_mul_I, ← Complex.ofReal_sinh]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne') Complex.I_ne_zero

private lemma div_exp_sub_one_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < (Real.exp a - 1) / (Real.exp b - 1) :=
  div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hb))

private lemma cauchyDualWindowForm_ne_at_zero {α r c1 a1 c1' a1' b1 c2 a2 b2 : ℝ}
    (hα : 0 < α) (hr : r < 1 / 2) (hb1 : 0 < b1) (hdiff : c1 * Real.exp a1 ≠ c1' * Real.exp a1') :
    cauchyDualWindowForm α 1 1 r c1 a1 b1 c2 a2 b2 0 ≠
      cauchyDualWindowForm α 1 1 r c1' a1' b1 c2 a2 b2 0 := fun heq ↦ by
  have hsub := sub_eq_zero.mpr heq; rw [cauchyDualWindowForm_apply, cauchyDualWindowForm_apply]
    at hsub; dsimp only at hsub
  have hfac : (((c1 * Real.exp a1 - c1' * Real.exp a1') * ((Real.exp b1 - 1) /
        (Real.exp (2 * Real.pi) - 1)) : ℝ) : ℂ) * Complex.exp (-Real.pi) *
      (Complex.sin (((Real.pi * (1 - 2 * r) : ℝ) : ℂ) * Complex.I) / (Real.pi * Complex.I)) *
      (((α / Real.pi : ℝ) : ℂ) * Complex.sin (((Real.pi / α : ℝ) : ℂ) * Complex.I)) = 0 := by
    rw [← hsub, show ((Real.pi * (1 - 2 * r) : ℝ) : ℂ) = Real.pi * (1 - 2 * r) by push_cast; rfl,
      show ((Real.pi / α : ℝ) : ℂ) = Real.pi / α by push_cast; rfl]
    push_cast; simp only [zero_add, add_zero, mul_zero, zero_sub, mul_one]; ring
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr <| mul_ne_zero
    (sub_ne_zero.mpr hdiff) (div_exp_sub_one_pos hb1 (mul_pos two_pos Real.pi_pos)).ne')
    (Complex.exp_ne_zero (-Real.pi))) (div_ne_zero (complex_sin_ofReal_mul_I_ne_zero (mul_pos
    Real.pi_pos (by linarith : 0 < 1 - 2 * r))) (mul_ne_zero (Complex.ofReal_ne_zero.mpr
    Real.pi_ne_zero) Complex.I_ne_zero))) (mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (div_pos hα Real.pi_pos).ne') (complex_sin_ofReal_mul_I_ne_zero (div_pos Real.pi_pos hα))) hfac

/-- Disproof of the literal `\eqref{even n}` formula (`main.tex:608`) under standard Lean axioms:
at $\alpha = 1/2, \beta = 1, w = 1, n = 2$, `literalCauchyDualEven` is not a.e. equal to the
canonical dual window `canonicalDualWindowLp`. -/
theorem literalCauchyDualEven_ne_canonicalDualWindowLp :
    ¬ ((⇑(canonicalDualWindowLp (isGaborFrameLp_cauchyKernelLp (w := ((1 : ℝ) : ℂ)) (α := 1 / 2)
      (β := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) : ℝ → ℂ) =ᵐ[volume]
      literalCauchyDualEven (1 / 2) 1 1 2) := fun hlit ↦ by
  refine not_ae_eq_of_continuous_of_ne (continuous_cauchyDualEven (1 / 2) (by norm_num)
      (by norm_num) 2) (continuous_literalCauchyDualEven (1 / 2) (by norm_num) (by norm_num) 2)
      (t₀ := 0) ?_ ((coeFn_canonicalDualWindowLp_even (k := 1) (n := 2) (by norm_num)
        (by norm_num) (by norm_num) (le_refl 1) rfl (by norm_num) (by norm_num)).symm.trans
        hlit)
  rw [cauchyDualEven_apply, literalCauchyDualEven_apply]; norm_num only
  refine cauchyDualWindowForm_ne_at_zero (by norm_num) (by norm_num) (by positivity) ?_
  have h1 : 1 < Real.exp (2 * Real.pi * 2 * 1 * 1) * Real.exp (-Real.pi * 1 * 2) := by
    rw [← Real.exp_add, Real.one_lt_exp_iff]; linarith [Real.pi_pos]
  have hne := (mul_lt_mul_of_pos_right h1 (div_exp_sub_one_pos (by positivity) (by positivity) :
    0 < (Real.exp (4 * Real.pi * 1 * 1) - 1) / (Real.exp (4 * Real.pi * 1 * 1 * 2) - 1))).ne'
  simp only [mul_zero, zero_mul, Real.exp_zero, one_mul]
  exact fun heq ↦ hne (by linear_combination heq)

/-- Disproof of the literal `\eqref{odd n}` formula (`main.tex:620`) under standard Lean axioms:
at $\alpha = 2/3, \beta = 1, w = 1, n = 1$, `literalCauchyDualOdd` is not a.e. equal to the
canonical dual window `canonicalDualWindowLp`. -/
theorem literalCauchyDualOdd_ne_canonicalDualWindowLp :
    ¬ ((⇑(canonicalDualWindowLp (isGaborFrameLp_cauchyKernelLp (w := ((1 : ℝ) : ℂ)) (α := 2 / 3)
      (β := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) : ℝ → ℂ) =ᵐ[volume]
      literalCauchyDualOdd (2 / 3) 1 1 1) := fun hlit ↦ by
  refine not_ae_eq_of_continuous_of_ne (continuous_cauchyDualOdd (2 / 3) (by norm_num)
      (by norm_num) 1) (continuous_literalCauchyDualOdd (2 / 3) (by norm_num) (by norm_num) 1)
      (t₀ := 0) ?_ ((coeFn_canonicalDualWindowLp_odd (k := 0) (n := 1) (by norm_num) (by norm_num)
        (by norm_num) rfl (by norm_num) (by norm_num)).symm.trans hlit)
  rw [cauchyDualOdd_apply, literalCauchyDualOdd_apply]; norm_num only
  refine cauchyDualWindowForm_ne_at_zero (by norm_num) (by norm_num) (by positivity) ?_
  have hne := (mul_lt_mul_of_pos_right (Real.one_lt_exp_iff.mpr (by positivity : 0 < 2 * Real.pi *
    2 * 1 * 1)) (mul_pos (div_exp_sub_one_pos (by positivity) (by positivity) : 0 < (Real.exp (4 *
    Real.pi * 1 * 1) - 1) / (Real.exp (4 * Real.pi * 1 * 1 * 2) - 1))
    (Real.exp_pos (-Real.pi * 1 * 2)))).ne'
  simp only [mul_zero, zero_mul, Real.exp_zero, one_mul]
  exact fun heq ↦ hne (by linear_combination heq)

/-- Non-vacuity witness for $n = 3$ (odd case): $\alpha = 1/3, \beta = 1, w = 1$. -/
theorem canonicalDualWindowLp_witness_odd_three :
    (⇑(canonicalDualWindowLp (isGaborFrameLp_cauchyKernelLp (w := ((1 : ℝ) : ℂ)) (α := 1 / 3)
      (β := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) : ℝ → ℂ) =ᵐ[volume]
      cauchyDualOdd (1 / 3) 1 1 3 :=
  coeFn_canonicalDualWindowLp_odd (k := 1) (n := 3) (by norm_num) (by norm_num) (by norm_num)
    rfl (by norm_num) (by norm_num)

/-- Non-vacuity witness for $n = 4$ (even case): $\alpha = 1/4, \beta = 1, w = 1$. -/
theorem canonicalDualWindowLp_witness_even_four :
    (⇑(canonicalDualWindowLp (isGaborFrameLp_cauchyKernelLp (w := ((1 : ℝ) : ℂ)) (α := 1 / 4)
      (β := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) : ℝ → ℂ) =ᵐ[volume]
      cauchyDualEven (1 / 4) 1 1 4 :=
  coeFn_canonicalDualWindowLp_even (k := 2) (n := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) rfl (by norm_num) (by norm_num)

end Papers.arxiv_2212_08915
