module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitish Deshpande, Miguel R. Castellanos,
   Saeed R. Khosravirad, Jinfeng Du, Harish Viswanathan, Robert W. Heath, "A wideband
   generalization of the near-field region for extremely large phased-arrays", arXiv:2206.14323
   (v1), https://arxiv.org/abs/2206.14323. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_14323.NearFieldDistance

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Narrowband Specializations of BAND and 5G NR n260 Non-Vacuity Witness

This module formalizes the narrowband ($\bar{f} = 0$) reductions of $\mathsf{BAND}$ to the
Fraunhofer array distance $d_{\mathrm{FA}}$ and the effective Rayleigh distance
$d_{\mathrm{ERD}}(\theta)$ (Section III `L727` and Section IV-B `L806-811`), together with
rigorous Taylor brackets certifying $\gamma_{\mathrm{ERD}} \in (0.825, 0.826)$, the $0.367$
coefficient in $d_{\mathrm{ERD}}(\theta) = 0.367 \cos^2(\theta) d_{\mathrm{FA}}$,
$\mathcal{G}^{\mathrm{nb}}(1 / 2) \in (0.993, 0.994)$, and the concrete 5G NR n260
($f_{\mathrm{c}} = 39\text{ GHz}, N = 64$) joint non-vacuity witness from Section V of
Deshpande et al., *A wideband generalization of the near-field region for extremely large
phased-arrays* (`arXiv:2206.14323v2`).

## Main declarations

* `bandDist_narrowband_fresnelGainNb`: closed-form narrowband inversion
  $\mathsf{BAND}(0, f_{\mathrm{c}}, c, \mathcal{G}^{\mathrm{nb}}(\gamma_0), L, \theta) =
  \frac{\bar{L}^2 \cos^2\theta}{2 \gamma_0^2} \lambda_{\mathrm{c}}$ for every
  $\gamma_0 \in (0, \sqrt{2})$.
* `fraunhoferDist`, `normDistOfGamma2_half_broadside`, `fraunhoferDist_mem_bandSet_iff`,
  `bandDist_fraunhofer`: Fraunhofer array distance $d_{\mathrm{FA}} = 2 \bar{L}^2
  \lambda_{\mathrm{c}}$ and exact identity
  $\mathsf{BAND}(0, f_{\mathrm{c}}, c, \mathcal{G}^{\mathrm{nb}}(1 / 2), L, 0) = d_{\mathrm{FA}}$.
* `fresnelGainNb_sqrt_two_lt`, `existsUnique_fresnelGainNb_eq`, `gamma2Erd`,
  `effectiveRayleighDist`, `effectiveRayleighDist_eq_fraunhoferDist_mul`,
  `bandDist_effectiveRayleigh`: existence and uniqueness of the $0.95$-threshold root
  $\gamma_{\mathrm{ERD}} \in (0, \sqrt{2})$, definition of $d_{\mathrm{ERD}}(\theta)$, and exact
  identity $\mathsf{BAND}(0, f_{\mathrm{c}}, c, 0.95, L, \theta) = d_{\mathrm{ERD}}(\theta)$.
* `fresnelGainNb_sq_ge_taylor`, `fresnelGainNb_sq_le_taylor`, `gamma2Erd_gt`, `gamma2Erd_lt`,
  `effectiveRayleighDist_coeff_bounds`, `fresnelGainNb_half_bounds`: alternating Taylor bounds on
  $\mathcal{G}^{\mathrm{nb}}(\gamma)^2$, certifying $\gamma_{\mathrm{ERD}} \in (0.825, 0.826)$,
  $\frac{1}{4 \gamma_{\mathrm{ERD}}^2} \in (0.366, 0.368)$, and
  $\mathcal{G}^{\mathrm{nb}}(1 / 2) \in (0.993, 0.994)$.
* `n260Params_valid`: concrete 5G NR n260 ($39\text{ GHz}, N = 64$) joint satisfiability witness.

## Source correspondence

* `main_Nitish_ieee_wcl_v10_sc.tex` (`arXiv:2206.14323v2`):
  - Section III effective Rayleigh distance (`L727`): `fresnelGainNb_sqrt_two_lt`,
    `existsUnique_fresnelGainNb_eq`, `gamma2Erd`, `effectiveRayleighDist`,
    `effectiveRayleighDist_eq_fraunhoferDist_mul`, `fresnelGainNb_sq_ge_taylor`,
    `fresnelGainNb_sq_le_taylor`, `gamma2Erd_gt`, `gamma2Erd_lt`,
    `effectiveRayleighDist_coeff_bounds`.
  - Section IV-B itemized narrowband specializations (`L806-811`):
    `bandDist_narrowband_fresnelGainNb`, `fraunhoferDist`, `normDistOfGamma2_half_broadside`,
    `fraunhoferDist_mem_bandSet_iff`, `bandDist_fraunhofer`, `fresnelGainNb_half_bounds`,
    `bandDist_effectiveRayleigh`.
  - Section V 5G NR n260 system configuration (`L836-846`): `n260Params_valid`.

## Formalization Notes

None for these narrowband reductions.
-/

public section

namespace Papers.arxiv_2206_14323

open Filter MeasureTheory Real Set
open scoped Topology

private lemma fresnelGainNb_neg (x : ℝ) : fresnelGainNb (-x) = fresnelGainNb x := by
  rw [← fresnelGain_zero_left (-x), fresnelGain_neg_right, fresnelGain_zero_left]

/-- Exact narrowband evaluation of $\mathsf{BAND}$ at threshold $\tau = \mathcal{G}^{\mathrm{nb}}(
\gamma_0)$ for any $\gamma_0 \in (0, \sqrt{2})$:
$\mathsf{BAND}(0, f_{\mathrm{c}}, c, \mathcal{G}^{\mathrm{nb}}(\gamma_0), L, \theta) =
\frac{\bar{L}^2 \cos^2\theta}{2 \gamma_0^2} \lambda_{\mathrm{c}}$. -/
theorem bandDist_narrowband_fresnelGainNb {fc c L γ₀ : ℝ}
    (hfc : 0 < fc) (hc : 0 < c) (hL : 0 < L)
    (hγ₀_pos : 0 < γ₀) (hγ₀_lt : γ₀ < Real.sqrt 2) (θ : ℝ) :
    bandDist 0 fc c (fresnelGainNb γ₀) L θ =
      normDistOfGamma2 0 γ₀ (L / wavelength c fc) θ * wavelength c fc := by
  have hlam : 0 < wavelength c fc := by rw [wavelength_apply]; positivity
  set Lbar : ℝ := L / wavelength c fc
  have hLbar : 0 < Lbar := div_pos hL hlam
  have hbroad :
      bandDist 0 fc c (fresnelGainNb γ₀) L 0 =
        Lbar ^ 2 / (2 * γ₀ ^ 2) * wavelength c fc := by
    set r₀ : ℝ := Lbar ^ 2 / (2 * γ₀ ^ 2) * wavelength c fc
    have hr₀_mem : r₀ ∈ bandSet 0 fc c (fresnelGainNb γ₀) L 0 := by
      rw [mem_bandSet_iff]
      refine ⟨by dsimp only [r₀]; positivity, fun γ₂ _ hle ↦ ?_⟩
      dsimp only [r₀] at hle
      rw [mul_div_cancel_right₀ _ hlam.ne', normDistOfGamma2_apply, normFreq_apply, zero_div,
        add_zero, mul_one, Real.cos_zero, one_pow, mul_one] at hle
      have hsq_le : |γ₂| ^ 2 ≤ γ₀ ^ 2 := by
        rw [sq_abs]
        have h1 := (div_le_div_iff₀ (by positivity) (by positivity)).mp hle
        nlinarith [sq_pos_of_pos hLbar]
      have habs_le : |γ₂| ≤ γ₀ := by
        by_contra hgt
        push Not at hgt
        have hsq_gt : γ₀ ^ 2 < |γ₂| ^ 2 := sq_lt_sq' (by linarith [abs_nonneg γ₂]) hgt
        linarith
      have hgain_abs : fresnelGainNb γ₀ ≤ fresnelGainNb |γ₂| :=
        strictAntiOn_fresnelGainNb.antitoneOn ⟨abs_nonneg γ₂, habs_le.trans hγ₀_lt.le⟩
          ⟨hγ₀_pos.le, hγ₀_lt.le⟩ habs_le
      simp only [normFreq_apply, zero_div, neg_zero, zero_mul, fresnelGain_zero_left]
      rcases le_or_gt 0 γ₂ with hnonneg | hneg
      · rwa [abs_of_nonneg hnonneg] at hgain_abs
      · rwa [abs_of_neg hneg, fresnelGainNb_neg] at hgain_abs
    rw [bandDist_def]
    refine le_antisymm (csInf_le (bddBelow_bandSet 0 fc c (fresnelGainNb γ₀) L 0) hr₀_mem) ?_
    refine le_csInf ⟨r₀, hr₀_mem⟩ fun r hr ↦ ?_
    rw [mem_bandSet_iff] at hr
    by_contra hlt
    push Not at hlt
    have hr_div_lt : r / wavelength c fc < Lbar ^ 2 / (2 * γ₀ ^ 2) := by
      have h1 := (div_lt_div_iff_of_pos_right hlam).mpr hlt
      dsimp only [r₀] at h1
      rwa [mul_div_cancel_right₀ _ hlam.ne'] at h1
    have hcont_at : ContinuousAt (fun γ : ℝ ↦ Lbar ^ 2 / (2 * γ ^ 2)) γ₀ := by
      fun_prop (disch := positivity)
    have hev1 : ∀ᶠ γ in 𝓝[>] γ₀, r / wavelength c fc < Lbar ^ 2 / (2 * γ ^ 2) :=
      eventually_nhdsWithin_of_eventually_nhds ((tendsto_order.mp hcont_at.tendsto).1 _ hr_div_lt)
    have hev2 : ∀ᶠ γ in 𝓝[>] γ₀, γ < Real.sqrt 2 :=
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hγ₀_lt)
    have hev3 : ∀ᶠ γ in 𝓝[>] γ₀, γ₀ < γ := self_mem_nhdsWithin
    obtain ⟨γ₁, ⟨hr_lt_γ₁, hγ₁_lt⟩, hγ₀_lt_γ₁⟩ := ((hev1.and hev2).and hev3).exists
    have hγ₁_pos : 0 < γ₁ := hγ₀_pos.trans hγ₀_lt_γ₁
    have hle_norm : r / wavelength c fc ≤ normDistOfGamma2 (normFreq 0 fc) γ₁ Lbar 0 := by
      rw [normDistOfGamma2_apply, normFreq_apply, zero_div, add_zero, mul_one, Real.cos_zero,
        one_pow, mul_one]
      exact hr_lt_γ₁.le
    have hge := hr.2 γ₁ hγ₁_pos.ne' hle_norm
    simp only [normFreq_apply, zero_div, neg_zero, zero_mul, fresnelGain_zero_left] at hge
    have hstrict : fresnelGainNb γ₁ < fresnelGainNb γ₀ :=
      strictAntiOn_fresnelGainNb ⟨hγ₀_pos.le, hγ₀_lt.le⟩ ⟨hγ₁_pos.le, hγ₁_lt.le⟩ hγ₀_lt_γ₁
    exact not_le_of_gt hstrict hge
  rw [bandDist_narrowband_angle_scaling hfc hc θ, hbroad, normDistOfGamma2_apply]
  dsimp only [Lbar]
  ring

/-- Fraunhofer array distance $d_{\mathrm{FA}} = 2 \bar{L}^2 \lambda_{\mathrm{c}} =
\frac{2 L^2}{\lambda_{\mathrm{c}}}$. -/
noncomputable def fraunhoferDist (L c fc : ℝ) : ℝ :=
  2 * (L / wavelength c fc) ^ 2 * wavelength c fc

theorem fraunhoferDist_def (L c fc : ℝ) :
    fraunhoferDist L c fc = 2 * (L / wavelength c fc) ^ 2 * wavelength c fc := by rfl

/-- Evaluating `normDistOfGamma2` at narrowband broadside ($\bar{f} = 0, \theta = 0$) and
$\gamma_2 = 1 / 2$ yields $2 \bar{L}^2$. -/
theorem normDistOfGamma2_half_broadside (Lbar : ℝ) :
    normDistOfGamma2 0 (1 / 2) Lbar 0 = 2 * Lbar ^ 2 := by
  rw [normDistOfGamma2_apply, Real.cos_zero]
  ring

/-- Characterization of Fraunhofer array distance membership in `bandSet 0 fc c τ L 0`:
$d_{\mathrm{FA}} \in \mathrm{bandSet}(0, f_{\mathrm{c}}, c, \tau, L, 0)$ if and only if
$\tau \le \mathcal{G}^{\mathrm{nb}}(1 / 2)$. -/
theorem fraunhoferDist_mem_bandSet_iff {fc c τ L : ℝ}
    (hfc : 0 < fc) (hc : 0 < c) (hL : 0 < L) :
    fraunhoferDist L c fc ∈ bandSet 0 fc c τ L 0 ↔
      τ ≤ fresnelGainNb (1 / 2) := by
  have hlam : 0 < wavelength c fc := by rw [wavelength_apply]; positivity
  set Lbar : ℝ := L / wavelength c fc
  have hLbar : 0 < Lbar := div_pos hL hlam
  have hhalf_lt : (1 / 2 : ℝ) < Real.sqrt 2 := by
    have hsq : (1 / 2 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  rw [mem_bandSet_iff]
  constructor
  · intro hmem
    have hle : fraunhoferDist L c fc / wavelength c fc ≤
        normDistOfGamma2 (normFreq 0 fc) (1 / 2) Lbar 0 := by
      rw [fraunhoferDist_def, mul_div_cancel_right₀ _ hlam.ne', normFreq_apply, zero_div,
        normDistOfGamma2_half_broadside]
    have hg := hmem.2 (1 / 2) (by norm_num) hle
    simpa [normFreq_apply] using hg
  · intro hτ
    refine ⟨by rw [fraunhoferDist_def]; positivity, fun γ₂ _ hle ↦ ?_⟩
    rw [fraunhoferDist_def, mul_div_cancel_right₀ _ hlam.ne', normDistOfGamma2_apply,
      normFreq_apply, zero_div, add_zero, mul_one, Real.cos_zero, one_pow, mul_one] at hle
    have hsq : 4 * γ₂ ^ 2 ≤ 1 := by
      have h1 := (le_div_iff₀ (by positivity : 0 < 2 * γ₂ ^ 2)).mp hle
      nlinarith [sq_pos_of_pos hLbar]
    have habs_le : |γ₂| ≤ 1 / 2 := by
      have hsq' : |γ₂| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg γ₂]
    have hmono : fresnelGainNb (1 / 2) ≤ fresnelGainNb |γ₂| :=
      strictAntiOn_fresnelGainNb.antitoneOn ⟨abs_nonneg γ₂, habs_le.trans hhalf_lt.le⟩
        ⟨by norm_num, hhalf_lt.le⟩ habs_le
    have hg : τ ≤ fresnelGainNb |γ₂| := hτ.trans hmono
    simp only [normFreq_apply, zero_div, neg_zero, zero_mul, fresnelGain_zero_left]
    rcases le_or_gt 0 γ₂ with hnonneg | hneg
    · rwa [abs_of_nonneg hnonneg] at hg
    · rwa [abs_of_neg hneg, fresnelGainNb_neg] at hg

/-- Narrowband broadside specialization of $\mathsf{BAND}$ to the Fraunhofer array distance: at
threshold $\tau = \mathcal{G}^{\mathrm{nb}}(1 / 2)$ ($\approx 0.993$, i.e. $-0.03\text{ dB}$),
$\mathsf{BAND}(0, f_{\mathrm{c}}, c, \mathcal{G}^{\mathrm{nb}}(1 / 2), L, 0) = d_{\mathrm{FA}}$. -/
theorem bandDist_fraunhofer {fc c L : ℝ} (hfc : 0 < fc) (hc : 0 < c) (hL : 0 < L) :
    bandDist 0 fc c (fresnelGainNb (1 / 2)) L 0 = fraunhoferDist L c fc := by
  have hhalf_lt : (1 / 2 : ℝ) < Real.sqrt 2 := by
    have hsq : (1 / 2 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  rw [bandDist_narrowband_fresnelGainNb hfc hc hL (by norm_num) hhalf_lt 0,
    normDistOfGamma2_half_broadside, fraunhoferDist_def]

/-! ### Alternating Taylor Bounds for $\mathcal{G}^{\mathrm{nb}}$ -/

private lemma nonneg_of_hasDerivAt_nonneg (g h : ℝ → ℝ) (hg0 : g 0 = 0)
    (hderiv : ∀ t, HasDerivAt g (h t) t) (hcont : Continuous h)
    (hnonneg : ∀ t, 0 ≤ t → 0 ≤ h t) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ g x := by
  have h1 : ∫ t in (0 : ℝ)..x, h t = g x - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      (hcont.intervalIntegrable 0 x)
  have h2 : 0 ≤ ∫ t in (0 : ℝ)..x, h t :=
    intervalIntegral.integral_nonneg hx (fun t ht ↦ hnonneg t ht.1)
  linarith

private lemma cos_le_taylor4 (x : ℝ) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → Real.cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 := by
    intro y hy
    have h3 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.sin t - t + t ^ 3 / 6 := fun t ht ↦
      nonneg_of_hasDerivAt_nonneg (fun u ↦ Real.sin u - u + u ^ 3 / 6)
        (fun u ↦ Real.cos u - 1 + u ^ 2 / 2) (by norm_num)
        (fun u ↦ by
          have hd := ((Real.hasDerivAt_sin u).sub (hasDerivAt_id u)).add
            ((hasDerivAt_pow 3 u).div_const 6)
          exact hd.congr_deriv (by ring))
        (by fun_prop) (fun u _ ↦ by linarith [Real.one_sub_sq_div_two_le_cos (x := u)]) ht
    have h4 : 0 ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y :=
      nonneg_of_hasDerivAt_nonneg (fun u ↦ 1 - u ^ 2 / 2 + u ^ 4 / 24 - Real.cos u)
        (fun u ↦ Real.sin u - u + u ^ 3 / 6) (by norm_num)
        (fun u ↦ by
          have hd := (((hasDerivAt_const u (1 : ℝ)).sub
            ((hasDerivAt_pow 2 u).div_const 2)).add
            ((hasDerivAt_pow 4 u).div_const 24)).sub (Real.hasDerivAt_cos u)
          exact hd.congr_deriv (by ring))
        (by fun_prop) h3 hy
    linarith
  rcases le_total 0 x with hx | hx
  · exact hnonneg x hx
  · have h := hnonneg (-x) (neg_nonneg.mpr hx)
    rw [Real.cos_neg] at h
    have h2 : (-x) ^ 2 = x ^ 2 := by ring
    have h4 : (-x) ^ 4 = x ^ 4 := by ring
    rw [h2, h4] at h
    exact h

private lemma taylor6_le_cos (x : ℝ) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 ≤ Real.cos y := by
    intro y hy
    have h5 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t := fun t ht ↦
      nonneg_of_hasDerivAt_nonneg (fun u ↦ u - u ^ 3 / 6 + u ^ 5 / 120 - Real.sin u)
        (fun u ↦ 1 - u ^ 2 / 2 + u ^ 4 / 24 - Real.cos u) (by norm_num)
        (fun u ↦ by
          have hd := (((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
            ((hasDerivAt_pow 5 u).div_const 120)).sub (Real.hasDerivAt_sin u)
          exact hd.congr_deriv (by ring))
        (by fun_prop) (fun u _ ↦ by linarith [cos_le_taylor4 u]) ht
    have h6 : 0 ≤ Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720) :=
      nonneg_of_hasDerivAt_nonneg (fun u ↦ Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720))
        (fun u ↦ u - u ^ 3 / 6 + u ^ 5 / 120 - Real.sin u) (by norm_num)
        (fun u ↦ by
          have hd := (Real.hasDerivAt_cos u).sub
            ((((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
              ((hasDerivAt_pow 4 u).div_const 24)).sub ((hasDerivAt_pow 6 u).div_const 720))
          exact hd.congr_deriv (by ring))
        (by fun_prop) h5 hy
    linarith
  rcases le_total 0 x with hx | hx
  · exact hnonneg x hx
  · have h := hnonneg (-x) (neg_nonneg.mpr hx)
    rw [Real.cos_neg] at h
    have h2 : (-x) ^ 2 = x ^ 2 := by ring
    have h4 : (-x) ^ 4 = x ^ 4 := by ring
    have h6 : (-x) ^ 6 = x ^ 6 := by ring
    rw [h2, h4, h6] at h
    exact h

private lemma double_integral_sq_sub_sq_pow_two :
    ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, (t ^ 2 - s ^ 2) ^ 2 = 8 / 45 := by
  have hinner (t : ℝ) :
      ∫ s in (0 : ℝ)..1, (t ^ 2 - s ^ 2) ^ 2 = t ^ 4 - 2 / 3 * t ^ 2 + 1 / 5 := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ t ^ 4 * x - 2 / 3 * t ^ 2 * x ^ 3 + 1 / 5 * x ^ 5)
          ((t ^ 2 - s ^ 2) ^ 2) s := fun s _ ↦
      ((((hasDerivAt_id s).const_mul (t ^ 4)).sub
        ((hasDerivAt_pow 3 s).const_mul (2 / 3 * t ^ 2))).add
        ((hasDerivAt_pow 5 s).const_mul (1 / 5))).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun s : ℝ ↦ (t ^ 2 - s ^ 2) ^ 2).intervalIntegrable 0 1)]
    ring
  simp_rw [hinner]
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ 1 / 5 * x ^ 5 - 2 / 9 * x ^ 3 + 1 / 5 * x)
        (t ^ 4 - 2 / 3 * t ^ 2 + 1 / 5) t := fun t _ ↦
    ((((hasDerivAt_pow 5 t).const_mul (1 / 5)).sub
      ((hasDerivAt_pow 3 t).const_mul (2 / 9))).add
      ((hasDerivAt_id t).const_mul (1 / 5))).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ ↦ t ^ 4 - 2 / 3 * t ^ 2 + 1 / 5).intervalIntegrable 0 1)]
  norm_num

private lemma double_integral_sq_sub_sq_pow_four :
    ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, (t ^ 2 - s ^ 2) ^ 4 = 128 / 1575 := by
  have hinner (t : ℝ) :
      ∫ s in (0 : ℝ)..1, (t ^ 2 - s ^ 2) ^ 4 =
        t ^ 8 - 4 / 3 * t ^ 6 + 6 / 5 * t ^ 4 - 4 / 7 * t ^ 2 + 1 / 9 := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt
          (fun x : ℝ ↦
            t ^ 8 * x - 4 / 3 * t ^ 6 * x ^ 3 + 6 / 5 * t ^ 4 * x ^ 5 -
              4 / 7 * t ^ 2 * x ^ 7 + 1 / 9 * x ^ 9)
          ((t ^ 2 - s ^ 2) ^ 4) s := fun s _ ↦
      ((((((hasDerivAt_id s).const_mul (t ^ 8)).sub
        ((hasDerivAt_pow 3 s).const_mul (4 / 3 * t ^ 6))).add
        ((hasDerivAt_pow 5 s).const_mul (6 / 5 * t ^ 4))).sub
        ((hasDerivAt_pow 7 s).const_mul (4 / 7 * t ^ 2))).add
        ((hasDerivAt_pow 9 s).const_mul (1 / 9))).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun s : ℝ ↦ (t ^ 2 - s ^ 2) ^ 4).intervalIntegrable 0 1)]
    ring
  simp_rw [hinner]
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt
        (fun x : ℝ ↦
          1 / 9 * x ^ 9 - 4 / 21 * x ^ 7 + 6 / 25 * x ^ 5 - 4 / 21 * x ^ 3 + 1 / 9 * x)
        (t ^ 8 - 4 / 3 * t ^ 6 + 6 / 5 * t ^ 4 - 4 / 7 * t ^ 2 + 1 / 9) t := fun t _ ↦
    ((((((hasDerivAt_pow 9 t).const_mul (1 / 9)).sub
      ((hasDerivAt_pow 7 t).const_mul (4 / 21))).add
      ((hasDerivAt_pow 5 t).const_mul (6 / 25))).sub
      ((hasDerivAt_pow 3 t).const_mul (4 / 21))).add
      ((hasDerivAt_id t).const_mul (1 / 9))).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ ↦
      t ^ 8 - 4 / 3 * t ^ 6 + 6 / 5 * t ^ 4 - 4 / 7 * t ^ 2 + 1 / 9).intervalIntegrable 0 1)]
  norm_num

private lemma double_integral_sq_sub_sq_pow_six :
    ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, (t ^ 2 - s ^ 2) ^ 6 = 1024 / 21021 := by
  have hinner (t : ℝ) :
      ∫ s in (0 : ℝ)..1, (t ^ 2 - s ^ 2) ^ 6 =
        t ^ 12 - 2 * t ^ 10 + 3 * t ^ 8 - 20 / 7 * t ^ 6 + 5 / 3 * t ^ 4 -
          6 / 11 * t ^ 2 + 1 / 13 := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt
          (fun x : ℝ ↦
            t ^ 12 * x - 2 * t ^ 10 * x ^ 3 + 3 * t ^ 8 * x ^ 5 -
              20 / 7 * t ^ 6 * x ^ 7 + 5 / 3 * t ^ 4 * x ^ 9 -
              6 / 11 * t ^ 2 * x ^ 11 + 1 / 13 * x ^ 13)
          ((t ^ 2 - s ^ 2) ^ 6) s := fun s _ ↦
      ((((((((hasDerivAt_id s).const_mul (t ^ 12)).sub
        ((hasDerivAt_pow 3 s).const_mul (2 * t ^ 10))).add
        ((hasDerivAt_pow 5 s).const_mul (3 * t ^ 8))).sub
        ((hasDerivAt_pow 7 s).const_mul (20 / 7 * t ^ 6))).add
        ((hasDerivAt_pow 9 s).const_mul (5 / 3 * t ^ 4))).sub
        ((hasDerivAt_pow 11 s).const_mul (6 / 11 * t ^ 2))).add
        ((hasDerivAt_pow 13 s).const_mul (1 / 13))).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun s : ℝ ↦ (t ^ 2 - s ^ 2) ^ 6).intervalIntegrable 0 1)]
    ring
  simp_rw [hinner]
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt
        (fun x : ℝ ↦
          1 / 13 * x ^ 13 - 2 / 11 * x ^ 11 + 1 / 3 * x ^ 9 -
            20 / 49 * x ^ 7 + 1 / 3 * x ^ 5 - 2 / 11 * x ^ 3 + 1 / 13 * x)
        (t ^ 12 - 2 * t ^ 10 + 3 * t ^ 8 - 20 / 7 * t ^ 6 + 5 / 3 * t ^ 4 -
          6 / 11 * t ^ 2 + 1 / 13) t := fun t _ ↦
    ((((((((hasDerivAt_pow 13 t).const_mul (1 / 13)).sub
      ((hasDerivAt_pow 11 t).const_mul (2 / 11))).add
      ((hasDerivAt_pow 9 t).const_mul (1 / 3))).sub
      ((hasDerivAt_pow 7 t).const_mul (20 / 49))).add
      ((hasDerivAt_pow 5 t).const_mul (1 / 3))).sub
      ((hasDerivAt_pow 3 t).const_mul (2 / 11))).add
      ((hasDerivAt_id t).const_mul (1 / 13))).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ ↦
      t ^ 12 - 2 * t ^ 10 + 3 * t ^ 8 - 20 / 7 * t ^ 6 + 5 / 3 * t ^ 4 -
        6 / 11 * t ^ 2 + 1 / 13).intervalIntegrable 0 1)]
  norm_num

private lemma double_integral_taylor_poly (a b c : ℝ) :
    ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
        (1 - a * (t ^ 2 - s ^ 2) ^ 2 + b * (t ^ 2 - s ^ 2) ^ 4 - c * (t ^ 2 - s ^ 2) ^ 6) =
      1 - 8 / 45 * a + 128 / 1575 * b - 1024 / 21021 * c := by
  have hinner (t : ℝ) :
      (∫ s in (0 : ℝ)..1,
          (1 - a * (t ^ 2 - s ^ 2) ^ 2 + b * (t ^ 2 - s ^ 2) ^ 4 - c * (t ^ 2 - s ^ 2) ^ 6)) =
        1 - a * (∫ s in (0 : ℝ)..1, (t ^ 2 - s ^ 2) ^ 2) +
          b * (∫ s in (0 : ℝ)..1, (t ^ 2 - s ^ 2) ^ 4) -
          c * (∫ s in (0 : ℝ)..1, (t ^ 2 - s ^ 2) ^ 6) := by
    rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun s : ℝ ↦
          1 - a * (t ^ 2 - s ^ 2) ^ 2 + b * (t ^ 2 - s ^ 2) ^ 4).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun s : ℝ ↦ c * (t ^ 2 - s ^ 2) ^ 6).intervalIntegrable 0 1),
      intervalIntegral.integral_add
        ((by fun_prop : Continuous fun s : ℝ ↦ 1 - a * (t ^ 2 - s ^ 2) ^ 2).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun s : ℝ ↦ b * (t ^ 2 - s ^ 2) ^ 4).intervalIntegrable 0 1),
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun s : ℝ ↦ a * (t ^ 2 - s ^ 2) ^ 2).intervalIntegrable 0 1),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp
  simp_rw [hinner]
  have hc2 : Continuous fun t : ℝ ↦ ∫ s in (0 : ℝ)..1, (t ^ 2 - s ^ 2) ^ 2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1
  have hc4 : Continuous fun t : ℝ ↦ ∫ s in (0 : ℝ)..1, (t ^ 2 - s ^ 2) ^ 4 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1
  have hc6 : Continuous fun t : ℝ ↦ ∫ s in (0 : ℝ)..1, (t ^ 2 - s ^ 2) ^ 6 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1
  rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun t : ℝ ↦
        1 - a * (∫ s in (0 : ℝ)..1, (t ^ 2 - s ^ 2) ^ 2) +
          b * (∫ s in (0 : ℝ)..1, (t ^ 2 - s ^ 2) ^ 4)).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun t : ℝ ↦
        c * (∫ s in (0 : ℝ)..1, (t ^ 2 - s ^ 2) ^ 6)).intervalIntegrable 0 1),
    intervalIntegral.integral_add
      ((by fun_prop : Continuous fun t : ℝ ↦
        1 - a * (∫ s in (0 : ℝ)..1, (t ^ 2 - s ^ 2) ^ 2)).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun t : ℝ ↦
        b * (∫ s in (0 : ℝ)..1, (t ^ 2 - s ^ 2) ^ 4)).intervalIntegrable 0 1),
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun t : ℝ ↦
        a * (∫ s in (0 : ℝ)..1, (t ^ 2 - s ^ 2) ^ 2)).intervalIntegrable 0 1),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    double_integral_sq_sub_sq_pow_two, double_integral_sq_sub_sq_pow_four,
    double_integral_sq_sub_sq_pow_six]
  simp only [sub_zero, one_smul]
  ring

/-- Sixth-order alternating Taylor lower bound on the squared narrowband Fresnel gain:
$\mathcal{G}^{\mathrm{nb}}(\gamma)^2 \ge 1 - \frac{4}{45} k^2 + \frac{16}{4725} k^4 -
\frac{64}{945945} k^6$, where $k = \frac{\pi}{2} \gamma^2$. -/
theorem fresnelGainNb_sq_ge_taylor (γ : ℝ) :
    1 - 4 / 45 * (Real.pi / 2 * γ ^ 2) ^ 2 + 16 / 4725 * (Real.pi / 2 * γ ^ 2) ^ 4 -
        64 / 945945 * (Real.pi / 2 * γ ^ 2) ^ 6 ≤
      fresnelGainNb γ ^ 2 := by
  rw [fresnelGainNb_sq_eq_double_integral]
  set k : ℝ := Real.pi / 2 * γ ^ 2
  set P : ℝ → ℝ → ℝ := fun t s ↦
    1 - k ^ 2 / 2 * (t ^ 2 - s ^ 2) ^ 2 + k ^ 4 / 24 * (t ^ 2 - s ^ 2) ^ 4 -
      k ^ 6 / 720 * (t ^ 2 - s ^ 2) ^ 6
  have hcont_P : Continuous fun t : ℝ ↦ ∫ s in (0 : ℝ)..1, P t s :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by dsimp only [P]; fun_prop) 0 1
  have hcont_C : Continuous fun t : ℝ ↦ ∫ s in (0 : ℝ)..1, Real.cos (k * (t ^ 2 - s ^ 2)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.cos (k * (p.1 ^ 2 - p.2 ^ 2))) 0 1
  have hmono :
      (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, P t s) ≤
        ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, Real.cos (k * (t ^ 2 - s ^ 2)) :=
    intervalIntegral.integral_mono_on zero_le_one (hcont_P.intervalIntegrable 0 1)
      (hcont_C.intervalIntegrable 0 1) fun t _ ↦
      intervalIntegral.integral_mono_on zero_le_one
        ((by dsimp only [P]; fun_prop : Continuous fun s : ℝ ↦ P t s).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun s : ℝ ↦
          Real.cos (k * (t ^ 2 - s ^ 2))).intervalIntegrable 0 1)
        fun s _ ↦ by
          have h := taylor6_le_cos (k * (t ^ 2 - s ^ 2))
          dsimp only [P]
          linarith [show (k * (t ^ 2 - s ^ 2)) ^ 2 / 2 = k ^ 2 / 2 * (t ^ 2 - s ^ 2) ^ 2 by ring,
            show (k * (t ^ 2 - s ^ 2)) ^ 4 / 24 = k ^ 4 / 24 * (t ^ 2 - s ^ 2) ^ 4 by ring,
            show (k * (t ^ 2 - s ^ 2)) ^ 6 / 720 = k ^ 6 / 720 * (t ^ 2 - s ^ 2) ^ 6 by ring]
  have heval := double_integral_taylor_poly (k ^ 2 / 2) (k ^ 4 / 24) (k ^ 6 / 720)
  dsimp only [P] at hmono
  linarith

/-- Fourth-order alternating Taylor upper bound on the squared narrowband Fresnel gain:
$\mathcal{G}^{\mathrm{nb}}(\gamma)^2 \le 1 - \frac{4}{45} k^2 + \frac{16}{4725} k^4$,
where $k = \frac{\pi}{2} \gamma^2$. -/
theorem fresnelGainNb_sq_le_taylor (γ : ℝ) :
    fresnelGainNb γ ^ 2 ≤
      1 - 4 / 45 * (Real.pi / 2 * γ ^ 2) ^ 2 + 16 / 4725 * (Real.pi / 2 * γ ^ 2) ^ 4 := by
  rw [fresnelGainNb_sq_eq_double_integral]
  set k : ℝ := Real.pi / 2 * γ ^ 2
  set Q : ℝ → ℝ → ℝ := fun t s ↦
    1 - k ^ 2 / 2 * (t ^ 2 - s ^ 2) ^ 2 + k ^ 4 / 24 * (t ^ 2 - s ^ 2) ^ 4 -
      0 * (t ^ 2 - s ^ 2) ^ 6
  have hcont_Q : Continuous fun t : ℝ ↦ ∫ s in (0 : ℝ)..1, Q t s :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by dsimp only [Q]; fun_prop) 0 1
  have hcont_C : Continuous fun t : ℝ ↦ ∫ s in (0 : ℝ)..1, Real.cos (k * (t ^ 2 - s ^ 2)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.cos (k * (p.1 ^ 2 - p.2 ^ 2))) 0 1
  have hmono :
      (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, Real.cos (k * (t ^ 2 - s ^ 2))) ≤
        ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, Q t s :=
    intervalIntegral.integral_mono_on zero_le_one (hcont_C.intervalIntegrable 0 1)
      (hcont_Q.intervalIntegrable 0 1) fun t _ ↦
      intervalIntegral.integral_mono_on zero_le_one
        ((by fun_prop : Continuous fun s : ℝ ↦
          Real.cos (k * (t ^ 2 - s ^ 2))).intervalIntegrable 0 1)
        ((by dsimp only [Q]; fun_prop : Continuous fun s : ℝ ↦ Q t s).intervalIntegrable 0 1)
        fun s _ ↦ by
          have h := cos_le_taylor4 (k * (t ^ 2 - s ^ 2))
          dsimp only [Q]
          linarith [show (k * (t ^ 2 - s ^ 2)) ^ 2 / 2 = k ^ 2 / 2 * (t ^ 2 - s ^ 2) ^ 2 by ring,
            show (k * (t ^ 2 - s ^ 2)) ^ 4 / 24 = k ^ 4 / 24 * (t ^ 2 - s ^ 2) ^ 4 by ring]
  have heval := double_integral_taylor_poly (k ^ 2 / 2) (k ^ 4 / 24) 0
  dsimp only [Q] at hmono
  linarith

/-- Numerical upper bound $\mathcal{G}^{\mathrm{nb}}(\sqrt{2}) < 0.95$, guaranteeing that the
$0.95$ ($-0.2\text{ dB}$) effective-Rayleigh threshold lies strictly inside
$(\mathcal{G}^{\mathrm{nb}}(\sqrt{2}), 1)$. -/
theorem fresnelGainNb_sqrt_two_lt : fresnelGainNb (Real.sqrt 2) < 95 / 100 := by
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have hsq_lt : fresnelGainNb (Real.sqrt 2) ^ 2 < (95 / 100 : ℝ) ^ 2 := by
    have ht := fresnelGainNb_sq_le_taylor (Real.sqrt 2)
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), show Real.pi / 2 * 2 = Real.pi by ring] at ht
    have h2 : (31415 / 10000 : ℝ) ^ 2 ≤ Real.pi ^ 2 := pow_le_pow_left₀ (by norm_num) hpi_lo.le 2
    have h4 : Real.pi ^ 4 ≤ (31416 / 10000 : ℝ) ^ 4 :=
      pow_le_pow_left₀ Real.pi_pos.le hpi_hi.le 4
    linarith
  nlinarith [show 0 ≤ fresnelGainNb (Real.sqrt 2) by
    rw [← fresnelGain_zero_left]; exact fresnelGain_nonneg 0 _]

/-- Existence and uniqueness of a narrowband threshold root $\gamma \in [0, \sqrt{2}]$ solving
$\mathcal{G}^{\mathrm{nb}}(\gamma) = \tau$ for every
$\tau \in [\mathcal{G}^{\mathrm{nb}}(\sqrt{2}), 1]$. -/
theorem existsUnique_fresnelGainNb_eq {τ : ℝ}
    (hτ_low : fresnelGainNb (Real.sqrt 2) ≤ τ) (hτ_high : τ ≤ 1) :
    ∃! γ, γ ∈ Set.Icc 0 (Real.sqrt 2) ∧ fresnelGainNb γ = τ := by
  have hmem : τ ∈ Set.Icc (fresnelGainNb (Real.sqrt 2)) (fresnelGainNb 0) := by
    rw [fresnelGainNb_zero]; exact ⟨hτ_low, hτ_high⟩
  obtain ⟨γ, hγ_mem, hγ_eq⟩ := intermediate_value_Icc' (Real.sqrt_nonneg 2)
    continuous_fresnelGainNb.continuousOn hmem
  refine ⟨γ, ⟨hγ_mem, hγ_eq⟩, ?_⟩
  rintro γ' ⟨hγ'_mem, hγ'_eq⟩
  exact strictAntiOn_fresnelGainNb.injOn hγ'_mem hγ_mem (hγ'_eq.trans hγ_eq.symm)

/-- Unique narrowband parameter $\gamma_{\mathrm{ERD}} \in (0, \sqrt{2})$ at which
$\mathcal{G}^{\mathrm{nb}}(\gamma_{\mathrm{ERD}}) = 0.95$ ($-0.2\text{ dB}$). -/
noncomputable def gamma2Erd : ℝ :=
  Classical.choose (existsUnique_fresnelGainNb_eq fresnelGainNb_sqrt_two_lt.le (by norm_num)).exists

theorem gamma2Erd_mem_Icc : gamma2Erd ∈ Set.Icc 0 (Real.sqrt 2) :=
  (Classical.choose_spec
    (existsUnique_fresnelGainNb_eq fresnelGainNb_sqrt_two_lt.le (by norm_num)).exists).1

@[simp]
theorem fresnelGainNb_gamma2Erd : fresnelGainNb gamma2Erd = 95 / 100 :=
  (Classical.choose_spec
    (existsUnique_fresnelGainNb_eq fresnelGainNb_sqrt_two_lt.le (by norm_num)).exists).2

theorem gamma2Erd_pos : 0 < gamma2Erd := by
  rcases gamma2Erd_mem_Icc.1.eq_or_lt with h0 | hpos
  · exfalso
    have hval := fresnelGainNb_gamma2Erd
    rw [← h0, fresnelGainNb_zero] at hval
    norm_num at hval
  · exact hpos

theorem gamma2Erd_lt_sqrt_two : gamma2Erd < Real.sqrt 2 := by
  rcases gamma2Erd_mem_Icc.2.eq_or_lt with htop | hlt
  · exfalso
    have hval := fresnelGainNb_gamma2Erd
    rw [htop] at hval
    linarith [fresnelGainNb_sqrt_two_lt]
  · exact hlt

theorem gamma2Erd_unique {γ : ℝ} (hγ : γ ∈ Set.Icc 0 (Real.sqrt 2))
    (heq : fresnelGainNb γ = 95 / 100) : γ = gamma2Erd :=
  (existsUnique_fresnelGainNb_eq fresnelGainNb_sqrt_two_lt.le (by norm_num)).unique
    ⟨hγ, heq⟩ ⟨gamma2Erd_mem_Icc, fresnelGainNb_gamma2Erd⟩

/-- Effective Rayleigh distance $d_{\mathrm{ERD}}(\theta) =
\bar{r}(0, \gamma_{\mathrm{ERD}}, \bar{L}, \theta) \, \lambda_{\mathrm{c}}$, defined as the
narrowband distance corresponding to $\mathcal{G}^{\mathrm{nb}}(\gamma_{\mathrm{ERD}}) = 0.95$. -/
noncomputable def effectiveRayleighDist (L c fc θ : ℝ) : ℝ :=
  normDistOfGamma2 0 gamma2Erd (L / wavelength c fc) θ * wavelength c fc

theorem effectiveRayleighDist_def (L c fc θ : ℝ) :
    effectiveRayleighDist L c fc θ =
      normDistOfGamma2 0 gamma2Erd (L / wavelength c fc) θ * wavelength c fc := by rfl

/-- Representation of the effective Rayleigh distance as a multiple of the Fraunhofer distance:
$d_{\mathrm{ERD}}(\theta) = \frac{1}{4 \gamma_{\mathrm{ERD}}^2} \cos^2(\theta) \,
d_{\mathrm{FA}}$. -/
theorem effectiveRayleighDist_eq_fraunhoferDist_mul (L c fc θ : ℝ) :
    effectiveRayleighDist L c fc θ =
      1 / (4 * gamma2Erd ^ 2) * Real.cos θ ^ 2 * fraunhoferDist L c fc := by
  rw [effectiveRayleighDist_def, normDistOfGamma2_apply, fraunhoferDist_def]
  ring

/-- Narrowband specialization of $\mathsf{BAND}$ to the effective Rayleigh distance at threshold
$\tau = 0.95$ ($\approx -0.2\text{ dB}$):
$\mathsf{BAND}(0, f_{\mathrm{c}}, c, 0.95, L, \theta) = d_{\mathrm{ERD}}(\theta)$. -/
theorem bandDist_effectiveRayleigh {fc c L : ℝ} (hfc : 0 < fc) (hc : 0 < c) (hL : 0 < L)
    (θ : ℝ) :
    bandDist 0 fc c (95 / 100) L θ = effectiveRayleighDist L c fc θ := by
  rw [← fresnelGainNb_gamma2Erd,
    bandDist_narrowband_fresnelGainNb hfc hc hL gamma2Erd_pos gamma2Erd_lt_sqrt_two θ,
    effectiveRayleighDist_def]

/-! ### Numerical Certification of $\gamma_{\mathrm{ERD}}$, $0.367$, and
$\mathcal{G}^{\mathrm{nb}}(1/2)$ -/

/-- Rigorous lower bound $0.825 < \gamma_{\mathrm{ERD}}$ certified from the sixth-order Taylor
lower bound on $\mathcal{G}^{\mathrm{nb}}(0.825)^2$ and strict antitonicity on $[0, \sqrt{2}]$. -/
theorem gamma2Erd_gt : (825 / 1000 : ℝ) < gamma2Erd := by
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  set k : ℝ := Real.pi / 2 * (825 / 1000 : ℝ) ^ 2
  have hk_lo : (31415 / 10000 : ℝ) / 2 * (825 / 1000 : ℝ) ^ 2 ≤ k := by dsimp only [k]; linarith
  have hk_hi : k ≤ (31416 / 10000 : ℝ) / 2 * (825 / 1000 : ℝ) ^ 2 := by dsimp only [k]; linarith
  have hk_nonneg : 0 ≤ k := by dsimp only [k]; positivity
  have hk2_le : k ^ 2 ≤ ((31416 / 10000 : ℝ) / 2 * (825 / 1000 : ℝ) ^ 2) ^ 2 :=
    pow_le_pow_left₀ hk_nonneg hk_hi 2
  have hk4_ge : ((31415 / 10000 : ℝ) / 2 * (825 / 1000 : ℝ) ^ 2) ^ 4 ≤ k ^ 4 :=
    pow_le_pow_left₀ (by norm_num) hk_lo 4
  have hk6_le : k ^ 6 ≤ ((31416 / 10000 : ℝ) / 2 * (825 / 1000 : ℝ) ^ 2) ^ 6 :=
    pow_le_pow_left₀ hk_nonneg hk_hi 6
  have hsq_gt : (95 / 100 : ℝ) ^ 2 < fresnelGainNb (825 / 1000) ^ 2 := by
    have ht := fresnelGainNb_sq_ge_taylor (825 / 1000)
    change 1 - 4 / 45 * k ^ 2 + 16 / 4725 * k ^ 4 - 64 / 945945 * k ^ 6 ≤ _ at ht
    linarith
  have hg_gt : fresnelGainNb gamma2Erd < fresnelGainNb (825 / 1000) := by
    rw [fresnelGainNb_gamma2Erd]
    have hnonneg : 0 ≤ fresnelGainNb (825 / 1000) := by
      rw [← fresnelGain_zero_left]; exact fresnelGain_nonneg 0 _
    nlinarith
  have h825_le : (825 / 1000 : ℝ) ≤ Real.sqrt 2 := by
    have hsq : (825 / 1000 : ℝ) ^ 2 ≤ Real.sqrt 2 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  by_contra hle
  push Not at hle
  have hanti : fresnelGainNb (825 / 1000) ≤ fresnelGainNb gamma2Erd :=
    strictAntiOn_fresnelGainNb.antitoneOn gamma2Erd_mem_Icc ⟨by norm_num, h825_le⟩ hle
  linarith

/-- Rigorous upper bound $\gamma_{\mathrm{ERD}} < 0.826$ certified from the fourth-order Taylor
upper bound on $\mathcal{G}^{\mathrm{nb}}(0.826)^2$ and strict antitonicity on $[0, \sqrt{2}]$. -/
theorem gamma2Erd_lt : gamma2Erd < (826 / 1000 : ℝ) := by
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  set k : ℝ := Real.pi / 2 * (826 / 1000 : ℝ) ^ 2
  have hk_lo : (31415 / 10000 : ℝ) / 2 * (826 / 1000 : ℝ) ^ 2 ≤ k := by dsimp only [k]; linarith
  have hk_hi : k ≤ (31416 / 10000 : ℝ) / 2 * (826 / 1000 : ℝ) ^ 2 := by dsimp only [k]; linarith
  have hk_nonneg : 0 ≤ k := by dsimp only [k]; positivity
  have hk2_ge : ((31415 / 10000 : ℝ) / 2 * (826 / 1000 : ℝ) ^ 2) ^ 2 ≤ k ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hk_lo 2
  have hk4_le : k ^ 4 ≤ ((31416 / 10000 : ℝ) / 2 * (826 / 1000 : ℝ) ^ 2) ^ 4 :=
    pow_le_pow_left₀ hk_nonneg hk_hi 4
  have hsq_lt : fresnelGainNb (826 / 1000) ^ 2 < (95 / 100 : ℝ) ^ 2 := by
    have ht := fresnelGainNb_sq_le_taylor (826 / 1000)
    change _ ≤ 1 - 4 / 45 * k ^ 2 + 16 / 4725 * k ^ 4 at ht
    linarith
  have hg_lt : fresnelGainNb (826 / 1000) < fresnelGainNb gamma2Erd := by
    rw [fresnelGainNb_gamma2Erd]
    have hnonneg : 0 ≤ fresnelGainNb (826 / 1000) := by
      rw [← fresnelGain_zero_left]; exact fresnelGain_nonneg 0 _
    nlinarith
  have h826_le : (826 / 1000 : ℝ) ≤ Real.sqrt 2 := by
    have hsq : (826 / 1000 : ℝ) ^ 2 ≤ Real.sqrt 2 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  by_contra hge
  push Not at hge
  have hanti : fresnelGainNb gamma2Erd ≤ fresnelGainNb (826 / 1000) :=
    strictAntiOn_fresnelGainNb.antitoneOn ⟨by norm_num, h826_le⟩ gamma2Erd_mem_Icc hge
  linarith

/-- Rigorous numerical certification of the $0.367$ prefactor in
$d_{\mathrm{ERD}}(\theta) = \frac{1}{4 \gamma_{\mathrm{ERD}}^2} \cos^2(\theta) \, d_{\mathrm{FA}}$:
$0.366 < \frac{1}{4 \gamma_{\mathrm{ERD}}^2} < 0.368$. -/
theorem effectiveRayleighDist_coeff_bounds :
    (366 / 1000 : ℝ) < 1 / (4 * gamma2Erd ^ 2) ∧ 1 / (4 * gamma2Erd ^ 2) < (368 / 1000 : ℝ) := by
  have hlo := gamma2Erd_gt
  have hhi := gamma2Erd_lt
  have hpos := gamma2Erd_pos
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

/-- Tight numerical bracket on the Fraunhofer-distance narrowband gain
$\mathcal{G}^{\mathrm{nb}}(1 / 2) \in (0.993, 0.994)$ ($\approx -0.03\text{ dB}$). -/
theorem fresnelGainNb_half_bounds :
    (993 / 1000 : ℝ) < fresnelGainNb (1 / 2) ∧ fresnelGainNb (1 / 2) < (994 / 1000 : ℝ) := by
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  set k : ℝ := Real.pi / 2 * (1 / 2 : ℝ) ^ 2
  have hk_lo : (31415 / 10000 : ℝ) / 2 * (1 / 2 : ℝ) ^ 2 ≤ k := by dsimp only [k]; linarith
  have hk_hi : k ≤ (31416 / 10000 : ℝ) / 2 * (1 / 2 : ℝ) ^ 2 := by dsimp only [k]; linarith
  have hk_nonneg : 0 ≤ k := by dsimp only [k]; positivity
  have hnonneg : 0 ≤ fresnelGainNb (1 / 2) := by
    rw [← fresnelGain_zero_left]; exact fresnelGain_nonneg 0 _
  constructor
  · have hk2_le : k ^ 2 ≤ ((31416 / 10000 : ℝ) / 2 * (1 / 2 : ℝ) ^ 2) ^ 2 :=
      pow_le_pow_left₀ hk_nonneg hk_hi 2
    have hk4_ge : ((31415 / 10000 : ℝ) / 2 * (1 / 2 : ℝ) ^ 2) ^ 4 ≤ k ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hk_lo 4
    have hk6_le : k ^ 6 ≤ ((31416 / 10000 : ℝ) / 2 * (1 / 2 : ℝ) ^ 2) ^ 6 :=
      pow_le_pow_left₀ hk_nonneg hk_hi 6
    have hsq_gt : (993 / 1000 : ℝ) ^ 2 < fresnelGainNb (1 / 2) ^ 2 := by
      have ht := fresnelGainNb_sq_ge_taylor (1 / 2)
      change 1 - 4 / 45 * k ^ 2 + 16 / 4725 * k ^ 4 - 64 / 945945 * k ^ 6 ≤ _ at ht
      linarith
    nlinarith
  · have hk2_ge : ((31415 / 10000 : ℝ) / 2 * (1 / 2 : ℝ) ^ 2) ^ 2 ≤ k ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hk_lo 2
    have hk4_le : k ^ 4 ≤ ((31416 / 10000 : ℝ) / 2 * (1 / 2 : ℝ) ^ 2) ^ 4 :=
      pow_le_pow_left₀ hk_nonneg hk_hi 4
    have hsq_lt : fresnelGainNb (1 / 2) ^ 2 < (994 / 1000 : ℝ) ^ 2 := by
      have ht := fresnelGainNb_sq_le_taylor (1 / 2)
      change _ ≤ 1 - 4 / 45 * k ^ 2 + 16 / 4725 * k ^ 4 at ht
      linarith
    nlinarith

/-- Joint satisfiability witness on the 5G NR n260 mmWave configuration
($f_{\mathrm{c}} = 39\text{ GHz}$, $N = 64$, $c = 3 \times 10^8\text{ m/s}$, half-wavelength
spacing $d = \lambda_{\mathrm{c}} / 2$, $r = 20\text{ m}$, $\theta = \pi / 3$,
$f = 10^8\text{ Hz}$, $\tau = 1 / 2$): all physical positivity, Fresnel-domain, off-broadside,
and usable-bandwidth hypotheses hold simultaneously. -/
theorem n260Params_valid :
    ∃ (N : ℕ) (d r θ f fc c G τ : ℝ),
      0 < N ∧ 0 < G ∧ 0 < d ∧ 0 < r ∧ 0 < fc ∧ 0 < c ∧
      (N : ℝ) * d ≤ r ∧ Real.cos θ ≠ 0 ∧ Real.sin θ ≠ 0 ∧
      0 < 1 + normFreq f fc ∧ 0 < τ ∧ τ < 1 ∧
      0 < maxBandwidth τ c ((N : ℝ) * d) θ ∧
      (bandSet f fc c τ ((N : ℝ) * d) θ).Nonempty := by
  refine ⟨64, (3e8 / 39e9) / 2, 20, Real.pi / 3, 1e8, 39e9, 3e8, 1, 1 / 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, ?_, ?_, by norm_num, by norm_num, ?_, ?_⟩
  · rw [Real.cos_pi_div_three]; norm_num
  · rw [Real.sin_pi_div_three]; positivity
  · rw [normFreq_apply]; norm_num
  · refine maxBandwidth_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    rw [Real.sin_pi_div_three]; positivity
  · refine bandSet_nonempty_of_lt_abs_sinc (by norm_num) (by norm_num)
      (by rw [normFreq_apply]; norm_num) ?_
    set x : ℝ := Real.pi *
      (normFreq 1e8 39e9 * (((64 : ℕ) : ℝ) * ((3e8 / 39e9) / 2) / wavelength 3e8 39e9) *
        Real.sin (Real.pi / 3))
    have hx_nonneg : 0 ≤ x := by
      dsimp only [x]
      rw [normFreq_apply, wavelength_apply, Real.sin_pi_div_three]
      positivity
    have hx_le : x ≤ Real.pi / 2 := by
      dsimp only [x]
      rw [normFreq_apply, wavelength_apply, Real.sin_pi_div_three]
      have hs3 : Real.sqrt 3 ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hfrac : (1e8 / 39e9 : ℝ) * (((64 : ℕ) : ℝ) * ((3e8 / 39e9) / 2) / (3e8 / 39e9)) *
          (Real.sqrt 3 / 2) ≤ 1 / 2 := by
        have hsimpl : ((1e8 / 39e9 : ℝ) * (((64 : ℕ) : ℝ) * ((3e8 / 39e9) / 2) / (3e8 / 39e9))) =
            32 / 390 := by norm_num
        rw [hsimpl]
        linarith
      nlinarith [Real.pi_pos]
    have hsinc_ge : Real.sinc (Real.pi / 2) ≤ Real.sinc x :=
      Real.antitoneOn_sinc_Icc ⟨hx_nonneg, hx_le.trans (by linarith [Real.pi_pos])⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hx_le
    have hsinc_gt : (1 / 2 : ℝ) < Real.sinc (Real.pi / 2) := by
      rw [Real.sinc_pi_div_two, lt_div_iff₀ Real.pi_pos]
      linarith [Real.pi_lt_four]
    exact lt_of_lt_of_le (hsinc_gt.trans_le hsinc_ge) (le_abs_self _)

end Papers.arxiv_2206_14323
