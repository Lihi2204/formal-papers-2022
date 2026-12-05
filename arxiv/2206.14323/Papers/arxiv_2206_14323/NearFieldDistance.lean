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

public import Papers.arxiv_2206_14323.ApertureBandwidth

import PaperLib.Analysis.SpecialFunctions.Sinc

/-!
# Inverse Mapping II: Bandwidth-Aware Near-Field Distance (BAND)

This module formalizes Section IV-B (`\label{subsec: BAND}`, Equations (14)–(15)) and the broadside
and usable-bandwidth boundary behavior of Section V of Deshpande et al., *A wideband generalization
of the near-field region for extremely large phased-arrays* (`arXiv:2206.14323v1`), covering:

* the inverse normalized distance function
  $\bar{r}(\bar{f}, \gamma_2, \bar{L}, \theta) =
  \frac{\bar{L}^2 \cos^2\theta (1 + \bar{f})}{2 \gamma_2^2}$ (Equation (14)) and its right-inverse
  consistency with `gamma2`;
* the bandwidth-aware near-field distance $\mathsf{BAND}(f, f_{\mathrm{c}}, c, \tau, L, \theta)$
  (Equation (15)), establishing both the super-threshold guarantee for all $r > \mathsf{BAND}$ and
  the converse minimality bound ("smallest distance beyond which gain remains $\ge \tau$");
* the usable-bandwidth finiteness vs. divergence dichotomy governed by whether the continuum
  far-field sinc gain $|\mathrm{sinc}(\pi \bar{f} \bar{L} \sin\theta)|$ lies above or below $\tau$;
* narrowband $\cos^2\theta$ angular scaling and broadside $(1 + f / f_{\mathrm{c}})$ frequency
  scaling of $\mathsf{BAND}$.

## Main declarations

* `normDistOfGamma2`, `gamma2_normDistOfGamma2`, `bandSet`, `bandDist`: inverse normalized distance
  and bandwidth-aware near-field distance.
* `fresnelGain_ge_of_gt_bandDist`, `bandDist_le_of_forall_gt_fresnelGain`: super-threshold
  guarantee above $\mathsf{BAND}$ and converse minimality characterization.
* `bandSet_nonempty_of_lt_abs_sinc`, `bandSet_eq_empty_of_abs_sinc_lt`: finiteness vs. divergence
  dichotomy.
* `bandDist_narrowband_angle_scaling`, `bandDist_broadside_eq`, `bandDist_zero_broadside_pos`:
  angular and broadside frequency scaling laws.

## Source correspondence

* `main_Nitish_ieee_wcl_v10_sc.tex` (`arXiv:2206.14323v1`):
  - Section IV-B Equations (14)–(15) (`\label{eqn: bar r}`, `L790-805`): `normDistOfGamma2`,
    `gamma2_normDistOfGamma2`, `bandSet`, `bandDist`, `fresnelGain_ge_of_gt_bandDist`,
    `bandDist_le_of_forall_gt_fresnelGain`, `bandSet_nonempty_of_lt_abs_sinc`,
    `bandSet_eq_empty_of_abs_sinc_lt`.
  - Section IV-B & Section V angular and frequency scaling (`L806-855`):
    `bandDist_narrowband_angle_scaling`, `bandDist_broadside_eq`, `bandDist_zero_broadside_pos`.

## Formalization Notes

* Section V (Fig. 5 caption, `L831`) and Section VI (`L860`) state without angular qualification
  that $\mathsf{BAND}$ attains a minimum at $f_{\mathrm{c}}$ ($f = 0$): `bandDist_broadside_eq`
  and `bandDist_zero_broadside_pos` show that at broadside $\theta = 0$,
  $\mathsf{BAND}(f, f_{\mathrm{c}}, c, \tau, L, 0) = (1 + f / f_{\mathrm{c}}) \,
  \mathsf{BAND}(0, f_{\mathrm{c}}, c, \tau, L, 0)$, which decreases strictly on
  $f \in (-f_{\mathrm{c}}, 0)$; see `Errata.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2206_14323

open Filter Real Set
open scoped Topology

/-! ### 1. Inverse Distance Map and $\mathsf{BAND}$ Characterization -/

/-- Inverse normalized distance
$\bar{r}(\bar{f}, \gamma_2, \bar{L}, \theta) =
\frac{\bar{L}^2 \cos^2(\theta) (1 + \bar{f})}{2 \gamma_2^2}$. -/
noncomputable def normDistOfGamma2 (fbar γ₂ Lbar θ : ℝ) : ℝ :=
  Lbar ^ 2 * Real.cos θ ^ 2 * (1 + fbar) / (2 * γ₂ ^ 2)

theorem normDistOfGamma2_def (fbar γ₂ Lbar θ : ℝ) :
    normDistOfGamma2 fbar γ₂ Lbar θ =
      Lbar ^ 2 * Real.cos θ ^ 2 * (1 + fbar) / (2 * γ₂ ^ 2) := by rfl

@[simp]
theorem normDistOfGamma2_apply (fbar γ₂ Lbar θ : ℝ) :
    normDistOfGamma2 fbar γ₂ Lbar θ =
      Lbar ^ 2 * Real.cos θ ^ 2 * (1 + fbar) / (2 * γ₂ ^ 2) := by rfl

/-- Right-inverse consistency of `normDistOfGamma2`: for $\bar{L} \cos \theta > 0$,
$1 + \bar{f} > 0$, and $\gamma_2 > 0$, evaluating `gamma2` at `normDistOfGamma2` recovers
$\gamma_2$. -/
theorem gamma2_normDistOfGamma2 {fbar γ₂ Lbar θ : ℝ}
    (hLcos : 0 < Lbar * Real.cos θ) (hfbar : 0 < 1 + fbar) (hγ₂ : 0 < γ₂) :
    gamma2 fbar (normDistOfGamma2 fbar γ₂ Lbar θ) Lbar θ = γ₂ := by
  rw [gamma2_apply, normDistOfGamma2_apply]
  have hden : 2 * (Lbar ^ 2 * Real.cos θ ^ 2 * (1 + fbar) / (2 * γ₂ ^ 2)) =
      (Lbar * Real.cos θ) ^ 2 * (1 + fbar) / γ₂ ^ 2 := by
    field_simp [hγ₂.ne']
  have hfrac :
      (1 + fbar) / ((Lbar * Real.cos θ) ^ 2 * (1 + fbar) / γ₂ ^ 2) =
        (γ₂ / (Lbar * Real.cos θ)) ^ 2 := by
    calc (1 + fbar) / ((Lbar * Real.cos θ) ^ 2 * (1 + fbar) / γ₂ ^ 2)
        = (1 + fbar) * γ₂ ^ 2 / ((Lbar * Real.cos θ) ^ 2 * (1 + fbar)) := by
          rw [div_div_eq_mul_div]
      _ = γ₂ ^ 2 / (Lbar * Real.cos θ) ^ 2 := by
          rw [mul_comm ((Lbar * Real.cos θ) ^ 2) (1 + fbar), mul_div_mul_left _ _ hfbar.ne']
      _ = (γ₂ / (Lbar * Real.cos θ)) ^ 2 := (div_pow _ _ 2).symm
  rw [hden, hfrac, Real.sqrt_sq (by positivity), mul_div_cancel₀ _ hLcos.ne']

/-- Set of physical candidate threshold distances $r \ge 0$ above which the continuum Fresnel
beamforming gain stays at or above $\tau$ for all $\gamma_2 \ne 0$ satisfying
$\bar{r}(\bar{f}, \gamma_2, \bar{L}, \theta) \ge r / \lambda_{\mathrm{c}}$. -/
def bandSet (f fc c τ L θ : ℝ) : Set ℝ :=
  {r : ℝ | 0 ≤ r ∧ ∀ γ₂ : ℝ, γ₂ ≠ 0 →
    r / wavelength c fc ≤ normDistOfGamma2 (normFreq f fc) γ₂ (L / wavelength c fc) θ →
      τ ≤ fresnelGain (-normFreq f fc * (L / wavelength c fc) * Real.sin θ / γ₂) γ₂}

theorem bandSet_def (f fc c τ L θ : ℝ) :
    bandSet f fc c τ L θ =
      {r : ℝ | 0 ≤ r ∧ ∀ γ₂ : ℝ, γ₂ ≠ 0 →
        r / wavelength c fc ≤ normDistOfGamma2 (normFreq f fc) γ₂ (L / wavelength c fc) θ →
          τ ≤ fresnelGain (-normFreq f fc * (L / wavelength c fc) * Real.sin θ / γ₂) γ₂} := by rfl

@[simp]
theorem mem_bandSet_iff {f fc c τ L θ r : ℝ} :
    r ∈ bandSet f fc c τ L θ ↔
      0 ≤ r ∧ ∀ γ₂ : ℝ, γ₂ ≠ 0 →
        r / wavelength c fc ≤ normDistOfGamma2 (normFreq f fc) γ₂ (L / wavelength c fc) θ →
          τ ≤ fresnelGain (-normFreq f fc * (L / wavelength c fc) * Real.sin θ / γ₂) γ₂ :=
  Iff.rfl

/-- Bandwidth-Aware Near-Field Distance $\mathsf{BAND}(f, f_{\mathrm{c}}, c, \tau, L, \theta)$,
defined as the infimum of `bandSet f fc c τ L θ`. -/
noncomputable def bandDist (f fc c τ L θ : ℝ) : ℝ :=
  sInf (bandSet f fc c τ L θ)

theorem bandDist_def (f fc c τ L θ : ℝ) : bandDist f fc c τ L θ = sInf (bandSet f fc c τ L θ) := by
  rfl

theorem bddBelow_bandSet (f fc c τ L θ : ℝ) : BddBelow (bandSet f fc c τ L θ) :=
  ⟨0, fun _ hr ↦ hr.1⟩

theorem bandDist_nonneg (f fc c τ L θ : ℝ) : 0 ≤ bandDist f fc c τ L θ := by
  rw [bandDist_def]
  by_cases hne : (bandSet f fc c τ L θ).Nonempty
  · exact le_csInf hne fun _ hr ↦ hr.1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- Upward closure of `bandSet`: if $r_1 \in \mathrm{bandSet}$ and $r_1 \le r_2$, then
$r_2 \in \mathrm{bandSet}$. -/
theorem bandSet_mem_of_le {f fc c τ L θ r₁ r₂ : ℝ}
    (hc : 0 < c) (hfc : 0 < fc) (hr₁ : r₁ ∈ bandSet f fc c τ L θ) (hle : r₁ ≤ r₂) :
    r₂ ∈ bandSet f fc c τ L θ := by
  refine ⟨hr₁.1.trans hle, fun γ₂ hγ₂ hr₂_le ↦ hr₁.2 γ₂ hγ₂ ?_⟩
  have hlam : 0 < wavelength c fc := by rw [wavelength_apply]; positivity
  exact (div_le_div_of_nonneg_right hle hlam.le).trans hr₂_le

/-- Super-threshold guarantee above $\mathsf{BAND}$: when `bandSet` is nonempty and a physical
distance $r$ strictly exceeds $\mathsf{BAND}(f, f_{\mathrm{c}}, c, \tau, L, \theta)$, the continuum
beamforming gain at distance $r$ is at least $\tau$. -/
theorem fresnelGain_ge_of_gt_bandDist {f fc c τ L θ r : ℝ}
    (hfc : 0 < fc) (hc : 0 < c) (hL : 0 < L) (hcos : Real.cos θ ≠ 0)
    (hfbar : 0 < 1 + normFreq f fc)
    (hne : (bandSet f fc c τ L θ).Nonempty)
    (hr_gt : bandDist f fc c τ L θ < r) :
    τ ≤ fresnelGain (gamma1 (normFreq f fc) (normDist r c fc) θ)
      (gamma2 (normFreq f fc) (normDist r c fc) (L / wavelength c fc) θ) := by
  rw [bandDist_def] at hr_gt
  obtain ⟨r', hr'_mem, hr'_lt⟩ := exists_lt_of_csInf_lt hne hr_gt
  have hr_pos : 0 < r := lt_of_le_of_lt hr'_mem.1 hr'_lt
  have hlam : 0 < wavelength c fc := by rw [wavelength_apply]; positivity
  have hrbar : 0 < normDist r c fc := by rw [normDist_apply]; positivity
  have hrmem : r ∈ bandSet f fc c τ L θ := bandSet_mem_of_le hc hfc hr'_mem hr'_lt.le
  set fbar : ℝ := normFreq f fc
  set Lbar : ℝ := L / wavelength c fc
  set rbar : ℝ := normDist r c fc
  set γ₂ : ℝ := gamma2 fbar rbar Lbar θ
  have hLbar_pos : 0 < Lbar := div_pos hL hlam
  have hγ₂_ne : γ₂ ≠ 0 := by
    dsimp only [γ₂]
    rw [gamma2_apply]
    have hsq : 0 < Real.sqrt ((1 + fbar) / (2 * rbar)) := Real.sqrt_pos.mpr (by positivity)
    exact mul_ne_zero (mul_ne_zero hLbar_pos.ne' hcos) hsq.ne'
  have hnorm_eq : normDistOfGamma2 fbar γ₂ Lbar θ = rbar := by
    dsimp only [γ₂]
    rw [normDistOfGamma2_apply, gamma2_apply, mul_pow, mul_pow,
      Real.sq_sqrt (div_nonneg hfbar.le (by positivity))]
    field_simp [hLbar_pos.ne', hcos, hfbar.ne', hrbar.ne']
  have hγ₁_eq : -fbar * Lbar * Real.sin θ / γ₂ = gamma1 fbar rbar θ := by
    have hprod := gamma1_mul_gamma2_eq hcos hrbar hfbar (Lbar := Lbar)
    dsimp only [γ₂] at *
    rw [← hprod, mul_div_cancel_right₀ _ hγ₂_ne]
  have hr_le : r / wavelength c fc ≤ normDistOfGamma2 fbar γ₂ Lbar θ := by
    rw [hnorm_eq]; dsimp only [rbar]; rw [normDist_apply]
  have hge := hrmem.2 γ₂ hγ₂_ne hr_le
  rwa [hγ₁_eq] at hge

/-- Minimality characterization of $\mathsf{BAND}$: if $r_0 \ge 0$ is any distance beyond which
the continuum beamforming gain remains at or above $\tau$ for all $r > r_0$, then
$\mathsf{BAND}(f, f_{\mathrm{c}}, c, \tau, L, \theta) \le r_0$. -/
theorem bandDist_le_of_forall_gt_fresnelGain {f fc c τ L θ r₀ : ℝ}
    (hfc : 0 < fc) (hc : 0 < c) (hL : 0 < L) (hcos : Real.cos θ ≠ 0)
    (hfbar : 0 < 1 + normFreq f fc) (hr₀ : 0 ≤ r₀)
    (habove : ∀ r : ℝ, r₀ < r →
      τ ≤ fresnelGain (gamma1 (normFreq f fc) (normDist r c fc) θ)
        (gamma2 (normFreq f fc) (normDist r c fc) (L / wavelength c fc) θ)) :
    bandDist f fc c τ L θ ≤ r₀ := by
  have hlam : 0 < wavelength c fc := by rw [wavelength_apply]; positivity
  set fbar : ℝ := normFreq f fc
  set Lbar : ℝ := L / wavelength c fc
  have hLbar : 0 < Lbar := div_pos hL hlam
  rw [bandDist_def]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  refine csInf_le (bddBelow_bandSet f fc c τ L θ) ⟨by linarith, fun γ₂ hγ₂ hr_le ↦ ?_⟩
  set rbar : ℝ := normDistOfGamma2 fbar γ₂ Lbar θ
  set r : ℝ := rbar * wavelength c fc
  have hr₀_lt_r : r₀ < r := by
    have h1 : (r₀ + ε) / wavelength c fc ≤ r / wavelength c fc := by
      dsimp only [r]; rwa [mul_div_cancel_right₀ _ hlam.ne']
    have h2 : r₀ + ε ≤ r := (div_le_div_iff_of_pos_right hlam).mp h1
    linarith
  have hr_pos : 0 < r := lt_of_le_of_lt hr₀ hr₀_lt_r
  have hrbar_eq : normDist r c fc = rbar := by
    dsimp only [r]; rw [normDist_apply, mul_div_cancel_right₀ _ hlam.ne']
  have hrbar_pos : 0 < rbar := by
    rw [← hrbar_eq, normDist_apply]; exact div_pos hr_pos hlam
  have hgain := habove r hr₀_lt_r
  rw [hrbar_eq] at hgain
  have hsq_eq : gamma2 fbar rbar Lbar θ ^ 2 = γ₂ ^ 2 := by
    rw [gamma2_apply, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hfbar.le (by positivity))]
    dsimp only [rbar]
    rw [normDistOfGamma2_apply]
    have hcos_sq : Real.cos θ ^ 2 ≠ 0 := pow_ne_zero 2 hcos
    field_simp [hLbar.ne', hcos_sq, hfbar.ne', hγ₂]
  have hprod := gamma1_mul_gamma2_eq hcos hrbar_pos hfbar (Lbar := Lbar)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with h_eq | h_neg
  · have hγ₁_eq : gamma1 fbar rbar θ = -fbar * Lbar * Real.sin θ / γ₂ := by
      rw [h_eq] at hprod
      rw [← hprod, mul_div_cancel_right₀ _ hγ₂]
    rwa [hγ₁_eq, h_eq] at hgain
  · have hγ₁_eq : gamma1 fbar rbar θ = -(-fbar * Lbar * Real.sin θ / γ₂) := by
      rw [h_neg] at hprod
      have h1 : gamma1 fbar rbar θ * γ₂ = fbar * Lbar * Real.sin θ := by linarith
      rw [show -(-fbar * Lbar * Real.sin θ / γ₂) = (fbar * Lbar * Real.sin θ) / γ₂ by ring,
        ← h1, mul_div_cancel_right₀ _ hγ₂]
    rw [hγ₁_eq, h_neg, fresnelGain_neg_left, fresnelGain_neg_right] at hgain
    exact hgain

/-- Usable-bandwidth finiteness criterion: if the continuum far-field sinc gain strictly exceeds
$\tau$, $|\mathrm{sinc}(\pi \bar{f} \bar{L} \sin \theta)| > \tau$, then `bandSet f fc c τ L θ` is
nonempty. -/
theorem bandSet_nonempty_of_lt_abs_sinc {f fc c τ L θ : ℝ}
    (hfc : 0 < fc) (hc : 0 < c) (hfbar : 0 ≤ 1 + normFreq f fc)
    (hsinc : τ < |Real.sinc (Real.pi * (normFreq f fc * (L / wavelength c fc) * Real.sin θ))|) :
    (bandSet f fc c τ L θ).Nonempty := by
  set β : ℝ := normFreq f fc * (L / wavelength c fc) * Real.sin θ
  have hlim := tendsto_fresnelGain_div_zero_punctured β
  have hev : ∀ᶠ γ₂ in 𝓝[≠] (0 : ℝ), τ < fresnelGain (-β / γ₂) γ₂ :=
    (tendsto_order.mp hlim).1 τ hsinc
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  set lam : ℝ := wavelength c fc
  have hlam : 0 < lam := by dsimp only [lam]; rw [wavelength_apply]; positivity
  set M : ℝ := (L / lam) ^ 2 * Real.cos θ ^ 2 * (1 + normFreq f fc)
  have hM_nonneg : 0 ≤ M := by dsimp only [M]; positivity
  refine ⟨lam * (M / (2 * (δ / 2) ^ 2) + 1), ?_, ?_⟩
  · positivity
  · intro γ₂ hγ₂ hr_le
    have hdiv :
        lam * (M / (2 * (δ / 2) ^ 2) + 1) / lam = M / (2 * (δ / 2) ^ 2) + 1 :=
      mul_div_cancel_left₀ _ hlam.ne'
    rw [hdiv, normDistOfGamma2_apply] at hr_le
    have hlt_δ : |γ₂| < δ := by
      by_contra hge_δ
      push Not at hge_δ
      have hδ2 : δ / 2 ≤ |γ₂| := by linarith
      have hsq_le : (δ / 2) ^ 2 ≤ γ₂ ^ 2 := by
        rw [← sq_abs γ₂]
        exact sq_le_sq' (by linarith) hδ2
      have hden_le : M / (2 * γ₂ ^ 2) ≤ M / (2 * (δ / 2) ^ 2) := by
        refine div_le_div_of_nonneg_left hM_nonneg (by positivity) ?_
        gcongr
      dsimp only [M, lam] at hden_le
      linarith
    have hdist : dist γ₂ 0 < δ := by rwa [Real.dist_eq, sub_zero]
    have hgain := hδ hdist hγ₂
    rw [show -normFreq f fc * (L / wavelength c fc) * Real.sin θ = -β by dsimp only [β]; ring]
    exact hgain.le

/-- Divergence beyond maximum usable bandwidth: when $\cos \theta \ne 0$, $L > 0$,
$1 + \bar{f} > 0$, and $|\mathrm{sinc}(\pi \bar{f} \bar{L} \sin \theta)| < \tau$, no finite
distance can maintain beamforming gain $\ge \tau$ for all larger distances, i.e.
`bandSet f fc c τ L θ = ∅`. -/
theorem bandSet_eq_empty_of_abs_sinc_lt {f fc c τ L θ : ℝ}
    (hfc : 0 < fc) (hc : 0 < c) (hL : 0 < L) (hcos : Real.cos θ ≠ 0)
    (hfbar : 0 < 1 + normFreq f fc)
    (hsinc : |Real.sinc (Real.pi * (normFreq f fc * (L / wavelength c fc) * Real.sin θ))| < τ) :
    bandSet f fc c τ L θ = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro r hr
  have hr_nonneg : 0 ≤ r := hr.1
  set β : ℝ := normFreq f fc * (L / wavelength c fc) * Real.sin θ
  have hlim := tendsto_fresnelGain_zero_right β
  have hev1 : ∀ᶠ γ₂ in 𝓝[>] (0 : ℝ), fresnelGain (-β / γ₂) γ₂ < τ :=
    (tendsto_order.mp hlim).2 τ hsinc
  have hlam : 0 < wavelength c fc := by rw [wavelength_apply]; positivity
  set K : ℝ := (L / wavelength c fc) ^ 2 * Real.cos θ ^ 2 * (1 + normFreq f fc) / 2
  have hK_pos : 0 < K := by
    dsimp only [K]
    have hcos_sq : 0 < Real.cos θ ^ 2 := sq_pos_of_ne_zero hcos
    positivity
  have hden_pos : 0 < r / wavelength c fc + 1 :=
    add_pos_of_nonneg_of_pos (div_nonneg hr_nonneg hlam.le) one_pos
  set δ₀ : ℝ := Real.sqrt (K / (r / wavelength c fc + 1))
  have hδ₀_pos : 0 < δ₀ := Real.sqrt_pos.mpr (div_pos hK_pos hden_pos)
  have hev2 : ∀ᶠ γ₂ in 𝓝[>] (0 : ℝ), γ₂ < δ₀ :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hδ₀_pos)
  have hev3 : ∀ᶠ γ₂ in 𝓝[>] (0 : ℝ), 0 < γ₂ := self_mem_nhdsWithin
  obtain ⟨γ₂, ⟨h_lt_τ, h_lt_δ⟩, hγ₂_pos⟩ := ((hev1.and hev2).and hev3).exists
  have hγ₂_sq_lt : γ₂ ^ 2 < K / (r / wavelength c fc + 1) := by
    calc γ₂ ^ 2 < δ₀ ^ 2 := sq_lt_sq' (by linarith) h_lt_δ
      _ = K / (r / wavelength c fc + 1) := Real.sq_sqrt (div_pos hK_pos hden_pos).le
  have hr_le :
      r / wavelength c fc ≤ normDistOfGamma2 (normFreq f fc) γ₂ (L / wavelength c fc) θ := by
    have h1 : γ₂ ^ 2 * (r / wavelength c fc + 1) < K :=
      (lt_div_iff₀ hden_pos).mp hγ₂_sq_lt
    have h2 : r / wavelength c fc ≤ K / γ₂ ^ 2 := by
      refine (le_div_iff₀ (sq_pos_of_pos hγ₂_pos)).mpr ?_
      nlinarith [sq_pos_of_pos hγ₂_pos]
    refine h2.trans_eq ?_
    dsimp only [K]
    rw [normDistOfGamma2_apply]
    ring
  have hge := hr.2 γ₂ hγ₂_pos.ne' hr_le
  rw [show -normFreq f fc * (L / wavelength c fc) * Real.sin θ = -β by dsimp only [β]; ring] at hge
  exact not_le_of_gt h_lt_τ hge

/-! ### 2. Narrowband Angular Scaling and Broadside Frequency Scaling -/

/-- Narrowband angular scaling of $\mathsf{BAND}$: at baseband offset $f = 0$,
$\mathsf{BAND}(0, f_{\mathrm{c}}, c, \tau, L, \theta) =
\cos^2 \theta \cdot \mathsf{BAND}(0, f_{\mathrm{c}}, c, \tau, L, 0)$. -/
theorem bandDist_narrowband_angle_scaling {fc c τ L : ℝ}
    (hfc : 0 < fc) (hc : 0 < c) (θ : ℝ) :
    bandDist 0 fc c τ L θ = Real.cos θ ^ 2 * bandDist 0 fc c τ L 0 := by
  have hlam : 0 < wavelength c fc := by rw [wavelength_apply]; positivity
  by_cases hcos : Real.cos θ = 0
  · rw [hcos, sq, zero_mul, zero_mul, bandDist_def]
    have hpos_mem : ∀ r : ℝ, 0 < r → r ∈ bandSet 0 fc c τ L θ := by
      intro r hr
      refine ⟨hr.le, fun γ₂ _ hle ↦ ?_⟩
      rw [normDistOfGamma2_apply, hcos] at hle
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
        zero_div] at hle
      exact absurd hle (not_le_of_gt (div_pos hr hlam))
    refine le_antisymm ?_ (bandDist_nonneg 0 fc c τ L θ)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    exact csInf_le (bddBelow_bandSet 0 fc c τ L θ) (hpos_mem ε hε)
  · have hcos_sq : 0 < Real.cos θ ^ 2 := sq_pos_of_ne_zero hcos
    have hset : bandSet 0 fc c τ L θ = (fun r ↦ Real.cos θ ^ 2 * r) '' bandSet 0 fc c τ L 0 := by
      ext r
      constructor
      · intro hr
        refine ⟨r / Real.cos θ ^ 2, ⟨div_nonneg hr.1 hcos_sq.le, fun γ₂ hγ₂ hle ↦ ?_⟩,
          mul_div_cancel₀ r hcos_sq.ne'⟩
        have hle' : r / wavelength c fc ≤
            normDistOfGamma2 (normFreq 0 fc) γ₂ (L / wavelength c fc) θ := by
          rw [normDistOfGamma2_apply, Real.cos_zero, one_pow, mul_one] at hle
          rw [normDistOfGamma2_apply]
          have h1 := mul_le_mul_of_nonneg_left hle hcos_sq.le
          calc r / wavelength c fc
              = Real.cos θ ^ 2 * (r / Real.cos θ ^ 2 / wavelength c fc) := by
                field_simp [hcos_sq.ne', hlam.ne']
            _ ≤ Real.cos θ ^ 2 *
                ((L / wavelength c fc) ^ 2 * (1 + normFreq 0 fc) / (2 * γ₂ ^ 2)) := h1
            _ = (L / wavelength c fc) ^ 2 * Real.cos θ ^ 2 * (1 + normFreq 0 fc) /
                (2 * γ₂ ^ 2) := by ring
        have hg := hr.2 γ₂ hγ₂ hle'
        simpa [normFreq_apply] using hg
      · rintro ⟨r₀, hr₀, rfl⟩
        refine ⟨mul_nonneg hcos_sq.le hr₀.1, fun γ₂ hγ₂ hle ↦ ?_⟩
        have hle₀ : r₀ / wavelength c fc ≤
            normDistOfGamma2 (normFreq 0 fc) γ₂ (L / wavelength c fc) 0 := by
          rw [normDistOfGamma2_apply] at hle
          rw [normDistOfGamma2_apply, Real.cos_zero, one_pow, mul_one]
          have h1 : Real.cos θ ^ 2 * (r₀ / wavelength c fc) ≤
              Real.cos θ ^ 2 *
                ((L / wavelength c fc) ^ 2 * (1 + normFreq 0 fc) / (2 * γ₂ ^ 2)) := by
            calc Real.cos θ ^ 2 * (r₀ / wavelength c fc)
                = Real.cos θ ^ 2 * r₀ / wavelength c fc := by ring
              _ ≤ (L / wavelength c fc) ^ 2 * Real.cos θ ^ 2 * (1 + normFreq 0 fc) /
                  (2 * γ₂ ^ 2) := hle
              _ = Real.cos θ ^ 2 *
                  ((L / wavelength c fc) ^ 2 * (1 + normFreq 0 fc) / (2 * γ₂ ^ 2)) := by ring
          exact le_of_mul_le_mul_left h1 hcos_sq
        have hg := hr₀.2 γ₂ hγ₂ hle₀
        simpa [normFreq_apply] using hg
    rw [bandDist_def, bandDist_def, hset]
    by_cases hne : (bandSet 0 fc c τ L 0).Nonempty
    · exact Real.sInf_smul_of_nonneg hcos_sq.le (bandSet 0 fc c τ L 0)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sInf_empty, mul_zero]

/-- Broadside frequency-scaling law for $\mathsf{BAND}$: at $\theta = 0$, $\sin 0 = 0$ eliminates
beam squint ($\gamma_1 = 0$) for every frequency $f$ with $1 + f / f_{\mathrm{c}} \ge 0$, so
$\mathsf{BAND}(f, f_{\mathrm{c}}, c, \tau, L, 0) =
(1 + f / f_{\mathrm{c}}) \cdot \mathsf{BAND}(0, f_{\mathrm{c}}, c, \tau, L, 0)$. -/
theorem bandDist_broadside_eq {f fc c τ L : ℝ}
    (hfc : 0 < fc) (hc : 0 < c) (hf : 0 ≤ 1 + f / fc) :
    bandDist f fc c τ L 0 = (1 + f / fc) * bandDist 0 fc c τ L 0 := by
  have hlam : 0 < wavelength c fc := by rw [wavelength_apply]; positivity
  rcases hf.eq_or_lt with hf0 | hf_pos
  · have hf_eq : 1 + normFreq f fc = 0 := by rw [normFreq_apply]; linarith
    rw [← hf0, zero_mul, bandDist_def]
    have hpos_mem : ∀ r : ℝ, 0 < r → r ∈ bandSet f fc c τ L 0 := by
      intro r hr
      refine ⟨hr.le, fun γ₂ _ hle ↦ ?_⟩
      rw [normDistOfGamma2_apply, hf_eq, mul_zero, zero_div] at hle
      exact absurd hle (not_le_of_gt (div_pos hr hlam))
    refine le_antisymm ?_ (bandDist_nonneg f fc c τ L 0)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    exact csInf_le (bddBelow_bandSet f fc c τ L 0) (hpos_mem ε hε)
  · set s : ℝ := 1 + f / fc
    have hs_pos : 0 < s := hf_pos
    have hset : bandSet f fc c τ L 0 = (fun r ↦ s * r) '' bandSet 0 fc c τ L 0 := by
      ext r
      constructor
      · intro hr
        refine ⟨r / s, ⟨div_nonneg hr.1 hs_pos.le, fun γ₂ hγ₂ hle ↦ ?_⟩,
          mul_div_cancel₀ r hs_pos.ne'⟩
        have hle' : r / wavelength c fc ≤
            normDistOfGamma2 (normFreq f fc) γ₂ (L / wavelength c fc) 0 := by
          rw [normDistOfGamma2_apply, normFreq_apply, zero_div, add_zero, mul_one] at hle
          rw [normDistOfGamma2_apply, normFreq_apply]
          have h1 := mul_le_mul_of_nonneg_left hle hs_pos.le
          calc r / wavelength c fc
              = s * (r / s / wavelength c fc) := by
                field_simp [hs_pos.ne', hlam.ne']
            _ ≤ s * ((L / wavelength c fc) ^ 2 * Real.cos 0 ^ 2 / (2 * γ₂ ^ 2)) := h1
            _ = (L / wavelength c fc) ^ 2 * Real.cos 0 ^ 2 * (1 + f / fc) / (2 * γ₂ ^ 2) := by
                dsimp only [s]; ring
        have hg := hr.2 γ₂ hγ₂ hle'
        simpa [Real.sin_zero] using hg
      · rintro ⟨r₀, hr₀, rfl⟩
        refine ⟨mul_nonneg hs_pos.le hr₀.1, fun γ₂ hγ₂ hle ↦ ?_⟩
        have hle₀ : r₀ / wavelength c fc ≤
            normDistOfGamma2 (normFreq 0 fc) γ₂ (L / wavelength c fc) 0 := by
          rw [normDistOfGamma2_apply, normFreq_apply] at hle
          rw [normDistOfGamma2_apply, normFreq_apply, zero_div, add_zero, mul_one]
          have h1 : s * (r₀ / wavelength c fc) ≤
              s * ((L / wavelength c fc) ^ 2 * Real.cos 0 ^ 2 / (2 * γ₂ ^ 2)) := by
            calc s * (r₀ / wavelength c fc)
                = s * r₀ / wavelength c fc := by ring
              _ ≤ (L / wavelength c fc) ^ 2 * Real.cos 0 ^ 2 * (1 + f / fc) / (2 * γ₂ ^ 2) := hle
              _ = s * ((L / wavelength c fc) ^ 2 * Real.cos 0 ^ 2 / (2 * γ₂ ^ 2)) := by
                  dsimp only [s]; ring
          exact le_of_mul_le_mul_left h1 hs_pos
        have hg := hr₀.2 γ₂ hγ₂ hle₀
        simpa [Real.sin_zero] using hg
    rw [bandDist_def, bandDist_def, hset]
    exact Real.sInf_smul_of_nonneg hs_pos.le (bandSet 0 fc c τ L 0)

/-- Strict positivity of the narrowband broadside near-field distance
$\mathsf{BAND}(0, f_{\mathrm{c}}, c, \tau, L, 0) > 0$ for every nontrivial threshold
$\tau \in (0, 1)$ and positive aperture $L > 0$. -/
theorem bandDist_zero_broadside_pos {fc c τ L : ℝ}
    (hfc : 0 < fc) (hc : 0 < c) (hL : 0 < L) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    0 < bandDist 0 fc c τ L 0 := by
  have hne : (bandSet 0 fc c τ L 0).Nonempty := by
    refine bandSet_nonempty_of_lt_abs_sinc hfc hc ?_ ?_
    · simp [normFreq_apply]
    · simp [normFreq_apply, hτ1]
  have hev1 : ∀ᶠ γ₂ in atTop, fresnelGainNb γ₂ < τ :=
    (tendsto_order.mp tendsto_fresnelGainNb_atTop).2 τ hτ0
  obtain ⟨γ₂, hγ₂_lt, hγ₂_pos⟩ := (hev1.and (eventually_gt_atTop (0 : ℝ))).exists
  have hlam : 0 < wavelength c fc := by rw [wavelength_apply]; positivity
  set r_low : ℝ := wavelength c fc * ((L / wavelength c fc) ^ 2 / (4 * γ₂ ^ 2))
  have hr_low_pos : 0 < r_low := by dsimp only [r_low]; positivity
  rw [bandDist_def]
  refine lt_of_lt_of_le hr_low_pos (le_csInf hne fun r hr ↦ ?_)
  by_contra hlt
  push Not at hlt
  have hle_norm : r / wavelength c fc ≤
      normDistOfGamma2 (normFreq 0 fc) γ₂ (L / wavelength c fc) 0 := by
    rw [normDistOfGamma2_apply, normFreq_apply, zero_div, add_zero, mul_one, Real.cos_zero,
      one_pow, mul_one]
    have hdiv : r / wavelength c fc < (L / wavelength c fc) ^ 2 / (4 * γ₂ ^ 2) := by
      have h1 := (div_lt_div_iff_of_pos_right hlam).mpr hlt
      dsimp only [r_low] at h1
      rwa [mul_div_cancel_left₀ _ hlam.ne'] at h1
    have hquarter : (L / wavelength c fc) ^ 2 / (4 * γ₂ ^ 2) ≤
        (L / wavelength c fc) ^ 2 / (2 * γ₂ ^ 2) := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      linarith [sq_pos_of_pos hγ₂_pos]
    exact hdiv.le.trans hquarter
  have hge := hr.2 γ₂ hγ₂_pos.ne' hle_norm
  simp only [normFreq_apply, zero_div, neg_zero, zero_mul, fresnelGain_zero_left] at hge
  exact not_le_of_gt hγ₂_lt hge

end Papers.arxiv_2206_14323
