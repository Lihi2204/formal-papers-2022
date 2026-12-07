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

public import Papers.arxiv_2206_14323.FresnelAsymptotics

/-!
# Inverse Mapping I: Aperture-Bandwidth Product and Maximum Usable Bandwidth

This module formalizes Section IV-A and the aperture-halving bandwidth
scaling of Section V of Deshpande et al., *A wideband generalization of
the near-field region for extremely large phased-arrays* (`arXiv:2206.14323v2`), covering:

* the inverse normalized frequency relation
  $\bar{f} = -\frac{\gamma_1 \gamma_2}{\bar{L} \sin\theta}$ (Equation (11)) and
  fractional-bandwidth identity $|f_{\mathrm{B}} \bar{L} \sin\theta| = |2 \gamma_1 \gamma_2|$
  (Equation (12));
* the worst-case normalized and unnormalized aperture-bandwidth bounds
  $f_{\mathrm{B}} \bar{L} \le \left|\frac{2 \gamma_1 \gamma_2}{\sin\theta_{\mathrm{worst}}}\right|$
  and $B L \le \left|\frac{2 c \gamma_1 \gamma_2}{\sin\theta_{\mathrm{worst}}}\right|$
  (Equation (13));
* the supremum $[\gamma_1 \gamma_2]_{\max}(\tau)$, its finiteness, strict positivity on
  $\tau \in (0, 1)$, and antitonicity in $\tau$;
* the maximum usable bandwidth $B_{\max}$, worst-case and sector-wide
  $[-\theta_{\mathrm{worst}}, \theta_{\mathrm{worst}}]$ gain bounds and threshold-drop converses,
  and aperture-halving doubling $B_{\max}(L / 2) = 2 B_{\max}(L)$;
* **Remark 1** expressing $f_{\mathrm{B}} \bar{L}$ as the ratio of maximum across-array propagation
  delay $N d / c$ to symbol duration $T_{\mathrm{s}}$.

## Main declarations

* `fracBandwidth`, `fracBandwidth_normFreq_eq`, `normFreq_eq_neg_gamma1_mul_gamma2_div`,
  `abs_fracBandwidth_mul_normAperture_mul_sin_eq`: fractional bandwidth and inverse $(\gamma_1,
  \gamma_2)$ identities.
* `abs_gamma1_mul_gamma2_le_worst`, `abs_fracBandwidth_mul_normAperture_le_of_angle`,
  `fracBandwidth_mul_normAperture_eq_worst`, `fracBandwidth_mul_normAperture_le`,
  `aperture_bandwidth_le`: sector worst-case angle monotonicity, aperture-bandwidth equality, and
  contour upper bounds.
* `gammaProdSet`, `maxGammaProd`, `bddAbove_gammaProdSet`, `nonempty_gammaProdSet`,
  `maxGammaProd_pos`, `abs_mul_le_maxGammaProd`, `abs_le_maxGammaProd_of_lt_abs_sinc`,
  `maxGammaProd_anti`: properties and far-field sinc lower bound of $[\gamma_1 \gamma_2]_{\max}$.
* `maxBandwidth`, `maxBandwidth_pos`, `maxBandwidth_anti`, `maxBandwidth_mul_aperture`,
  `exists_gamma_of_lt_maxBandwidth`, `bandwidth_le_maxBandwidth_of_gain_ge`,
  `fresnelGain_lt_of_maxBandwidth_lt`, `bandwidth_le_maxBandwidth_of_forall_sector_gain_ge`,
  `exists_sector_fresnelGain_lt_of_maxBandwidth_lt`, `maxBandwidth_aperture_div_two`:
  maximum usable bandwidth $B_{\max}$, threshold monotonicity, near-attainability sharpness,
  sector threshold guarantees, and aperture scaling.
* `fracBandwidth_mul_normAperture_eq_delay_ratio`: propagation-delay-to-symbol-duration identity
  for $f_{\mathrm{B}} \bar{L}$.

## Source correspondence

* `main_Nitish_ieee_wcl_v10_sc.tex` (`arXiv:2206.14323v2`):
  - Section IV-A Equations (11)–(13) (`\label{eqn: bar f}`, `L750-776`):
    `fracBandwidth`, `normFreq_eq_neg_gamma1_mul_gamma2_div`,
    `abs_fracBandwidth_mul_normAperture_mul_sin_eq`, `abs_gamma1_mul_gamma2_le_worst`,
    `abs_fracBandwidth_mul_normAperture_le_of_angle`, `fracBandwidth_mul_normAperture_eq_worst`,
    `fracBandwidth_mul_normAperture_le`, `aperture_bandwidth_le`, `gammaProdSet`, `maxGammaProd`,
    `maxGammaProd_pos`, `abs_le_maxGammaProd_of_lt_abs_sinc`, `maxGammaProd_anti`, `maxBandwidth`,
    `maxBandwidth_pos`, `maxBandwidth_anti`, `maxBandwidth_mul_aperture`,
    `exists_gamma_of_lt_maxBandwidth`, `bandwidth_le_maxBandwidth_of_gain_ge`,
    `fresnelGain_lt_of_maxBandwidth_lt`, `bandwidth_le_maxBandwidth_of_forall_sector_gain_ge`,
    `exists_sector_fresnelGain_lt_of_maxBandwidth_lt`.
  - Section IV-A Remark 1 (`L784-787`): `fracBandwidth_mul_normAperture_eq_delay_ratio`.
  - Section V aperture-halving bandwidth doubling (`L842`): `maxBandwidth_aperture_div_two`.
-/

public section

namespace Papers.arxiv_2206_14323

open Filter Real Set
open scoped Topology

/-- Fractional bandwidth $f_{\mathrm{B}} = |2 \bar{f}|$ corresponding to normalized baseband band
edge $\bar{f} = f / f_{\mathrm{c}}$. -/
noncomputable def fracBandwidth (fbar : ℝ) : ℝ := |2 * fbar|

theorem fracBandwidth_def (fbar : ℝ) : fracBandwidth fbar = |2 * fbar| := by rfl

@[simp]
theorem fracBandwidth_apply (fbar : ℝ) : fracBandwidth fbar = |2 * fbar| := by rfl

/-- For passband bandwidth $B = 2 |f|$ and positive carrier frequency $f_{\mathrm{c}} > 0$,
`fracBandwidth (normFreq f fc)` equals $B / f_{\mathrm{c}}$. -/
theorem fracBandwidth_normFreq_eq {B f fc : ℝ} (hB : B = 2 * |f|) (hfc : 0 < fc) :
    fracBandwidth (normFreq f fc) = B / fc := by
  rw [fracBandwidth_apply, normFreq_apply, ← mul_div_assoc, abs_div, abs_mul,
    show |(2 : ℝ)| = 2 by norm_num, abs_of_pos hfc, hB]

/-- Inverse normalized frequency relation: for $\bar{L} \ne 0$, $\sin \theta \ne 0$,
$\cos \theta \ne 0$, $\bar{r} > 0$, and $1 + \bar{f} > 0$,
$\bar{f} = -\frac{\gamma_1 \gamma_2}{\bar{L} \sin \theta}$. -/
theorem normFreq_eq_neg_gamma1_mul_gamma2_div {fbar rbar Lbar θ : ℝ}
    (hL : Lbar ≠ 0) (hsin : Real.sin θ ≠ 0) (hcos : Real.cos θ ≠ 0)
    (hrbar : 0 < rbar) (hfbar : 0 < 1 + fbar) :
    fbar = -(gamma1 fbar rbar θ * gamma2 fbar rbar Lbar θ) / (Lbar * Real.sin θ) := by
  rw [gamma1_mul_gamma2_eq hcos hrbar hfbar]
  field_simp [hL, hsin]

/-- Fractional-bandwidth product identity $|f_{\mathrm{B}} \bar{L} \sin \theta| =
|2 \gamma_1 \gamma_2|$ for $\cos \theta \ne 0$, $\bar{r} > 0$, and $1 + \bar{f} > 0$. -/
theorem abs_fracBandwidth_mul_normAperture_mul_sin_eq {fbar rbar Lbar θ : ℝ}
    (hcos : Real.cos θ ≠ 0) (hrbar : 0 < rbar) (hfbar : 0 < 1 + fbar) :
    |fracBandwidth fbar * Lbar * Real.sin θ| =
      |2 * gamma1 fbar rbar θ * gamma2 fbar rbar Lbar θ| := by
  rw [fracBandwidth_apply, mul_assoc 2, gamma1_mul_gamma2_eq hcos hrbar hfbar,
    show 2 * (-fbar * Lbar * Real.sin θ) = -(2 * fbar * Lbar * Real.sin θ) by ring,
    abs_neg, abs_mul, abs_mul, abs_abs, ← abs_mul, ← abs_mul]

/-- Sector worst-case monotonicity of $|\gamma_1 \gamma_2|$: for a sector
$[-\theta_{\mathrm{worst}}, \theta_{\mathrm{worst}}]$ with
$0 < \theta_{\mathrm{worst}} < \pi / 2$, every angle
$\theta \in [-\theta_{\mathrm{worst}}, \theta_{\mathrm{worst}}]$ satisfies
$|\gamma_1(\bar{f}, \bar{r}, \theta) \gamma_2(\bar{f}, \bar{r}, \bar{L}, \theta)| \le
|\gamma_1(\bar{f}, \bar{r}, \theta_{\mathrm{worst}})
\gamma_2(\bar{f}, \bar{r}, \bar{L}, \theta_{\mathrm{worst}})|$. -/
theorem abs_gamma1_mul_gamma2_le_worst {fbar rbar Lbar θ θ_worst : ℝ}
    (hθ_pos : 0 < θ_worst) (hθ_lt : θ_worst < Real.pi / 2)
    (hθ : θ ∈ Set.Icc (-θ_worst) θ_worst)
    (hrbar : 0 < rbar) (hfbar : 0 < 1 + fbar) :
    |gamma1 fbar rbar θ * gamma2 fbar rbar Lbar θ| ≤
      |gamma1 fbar rbar θ_worst * gamma2 fbar rbar Lbar θ_worst| := by
  have hcos_θ : Real.cos θ ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩).ne'
  have hcos_w : Real.cos θ_worst ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩).ne'
  have hsin_le : |Real.sin θ| ≤ |Real.sin θ_worst| := by
    have hsin_w_pos : 0 < Real.sin θ_worst :=
      Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith)
    rw [abs_of_pos hsin_w_pos, abs_le]
    refine ⟨?_, ?_⟩
    · rw [← Real.sin_neg]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [hθ.2]) hθ.1
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ.1]) hθ_lt.le hθ.2
  rw [gamma1_mul_gamma2_eq hcos_θ hrbar hfbar, gamma1_mul_gamma2_eq hcos_w hrbar hfbar,
    abs_mul _ (Real.sin θ), abs_mul _ (Real.sin θ_worst)]
  gcongr

/-- Worst-case angle upper bound on $|f_{\mathrm{B}} \bar{L} \sin \theta|$: whenever
$|\sin \theta| \le |\sin \theta_{\mathrm{worst}}|$ with $\cos \theta_{\mathrm{worst}} \ne 0$,
$\bar{r} > 0$, and $1 + \bar{f} > 0$,
$|f_{\mathrm{B}} \bar{L} \sin \theta| \le
|2 \gamma_1(\bar{f}, \bar{r}, \theta_{\mathrm{worst}})
\gamma_2(\bar{f}, \bar{r}, \bar{L}, \theta_{\mathrm{worst}})|$. -/
theorem abs_fracBandwidth_mul_normAperture_le_of_angle {fbar rbar Lbar θ θ_worst : ℝ}
    (hsin : |Real.sin θ| ≤ |Real.sin θ_worst|)
    (hcos : Real.cos θ_worst ≠ 0) (hrbar : 0 < rbar) (hfbar : 0 < 1 + fbar) :
    |fracBandwidth fbar * Lbar * Real.sin θ| ≤
      |2 * gamma1 fbar rbar θ_worst * gamma2 fbar rbar Lbar θ_worst| := by
  rw [← abs_fracBandwidth_mul_normAperture_mul_sin_eq hcos hrbar hfbar,
    abs_mul _ (Real.sin θ), abs_mul _ (Real.sin θ_worst)]
  gcongr

/-- Exact normalized aperture-bandwidth product at the worst-case incidence angle
$\theta_{\mathrm{worst}}$: when $\bar{L} \ge 0$, $\cos \theta_{\mathrm{worst}} \ne 0$,
$\sin \theta_{\mathrm{worst}} \ne 0$, $\bar{r} > 0$, and $1 + \bar{f} > 0$,
$f_{\mathrm{B}} \bar{L} =
\left|\frac{2 \gamma_1(\bar{f}, \bar{r}, \theta_{\mathrm{worst}})
\gamma_2(\bar{f}, \bar{r}, \bar{L}, \theta_{\mathrm{worst}})}{\sin\theta_{\mathrm{worst}}}\right|$.
-/
theorem fracBandwidth_mul_normAperture_eq_worst {fbar rbar Lbar θ_worst : ℝ}
    (hL : 0 ≤ Lbar) (hcos : Real.cos θ_worst ≠ 0) (hworst_ne : Real.sin θ_worst ≠ 0)
    (hrbar : 0 < rbar) (hfbar : 0 < 1 + fbar) :
    fracBandwidth fbar * Lbar =
      |2 * gamma1 fbar rbar θ_worst * gamma2 fbar rbar Lbar θ_worst / Real.sin θ_worst| := by
  have hsin_pos : 0 < |Real.sin θ_worst| := abs_pos.mpr hworst_ne
  have hfB_nonneg : 0 ≤ fracBandwidth fbar * Lbar := by
    rw [fracBandwidth_apply]; positivity
  rw [abs_div, eq_div_iff hsin_pos.ne',
    ← abs_fracBandwidth_mul_normAperture_mul_sin_eq hcos hrbar hfbar,
    abs_mul, abs_of_nonneg hfB_nonneg]

/-- Worst-case normalized aperture-bandwidth bound: for any contour pair $(\gamma_1, \gamma_2)$
whose product upper-bounds $|\gamma_1(\bar{f}, \bar{r}, \theta_{\mathrm{worst}})
\gamma_2(\bar{f}, \bar{r}, \bar{L}, \theta_{\mathrm{worst}})| \le |\gamma_1 \gamma_2|$,
$f_{\mathrm{B}} \bar{L} \le
\left|\frac{2 \gamma_1 \gamma_2}{\sin\theta_{\mathrm{worst}}}\right|$. -/
theorem fracBandwidth_mul_normAperture_le {fbar rbar Lbar θ_worst γ₁ γ₂ : ℝ}
    (hL : 0 ≤ Lbar) (hcos : Real.cos θ_worst ≠ 0) (hworst_ne : Real.sin θ_worst ≠ 0)
    (hrbar : 0 < rbar) (hfbar : 0 < 1 + fbar)
    (hcontour : |gamma1 fbar rbar θ_worst * gamma2 fbar rbar Lbar θ_worst| ≤ |γ₁ * γ₂|) :
    fracBandwidth fbar * Lbar ≤ |2 * γ₁ * γ₂ / Real.sin θ_worst| := by
  rw [fracBandwidth_mul_normAperture_eq_worst hL hcos hworst_ne hrbar hfbar, abs_div, abs_div]
  have hsin_pos : 0 < |Real.sin θ_worst| := abs_pos.mpr hworst_ne
  have hnum : |2 * gamma1 fbar rbar θ_worst * gamma2 fbar rbar Lbar θ_worst| ≤ |2 * γ₁ * γ₂| := by
    rw [mul_assoc 2, mul_assoc 2, abs_mul (2 : ℝ), abs_mul (2 : ℝ),
      show |(2 : ℝ)| = 2 by norm_num]
    linarith
  exact div_le_div_of_nonneg_right hnum hsin_pos.le

/-- Unnormalized physical aperture-bandwidth constraint: for passband bandwidth $B = 2 |f|$,
aperture $L \ge 0$, carrier $f_{\mathrm{c}} > 0$, propagation speed $c > 0$, and any contour pair
$(\gamma_1, \gamma_2)$ bounding the worst-case product
$|\gamma_1(\bar{f}, \bar{r}, \theta_{\mathrm{worst}})
\gamma_2(\bar{f}, \bar{r}, \bar{L}, \theta_{\mathrm{worst}})| \le |\gamma_1 \gamma_2|$,
$B L \le \left|\frac{2 c \gamma_1 \gamma_2}{\sin \theta_{\mathrm{worst}}}\right|$. -/
theorem aperture_bandwidth_le {B L f fc c rbar θ_worst γ₁ γ₂ : ℝ}
    (hB : B = 2 * |f|) (hL : 0 ≤ L) (hfc : 0 < fc) (hc : 0 < c)
    (hcos : Real.cos θ_worst ≠ 0) (hworst_ne : Real.sin θ_worst ≠ 0)
    (hrbar : 0 < rbar) (hfbar : 0 < 1 + normFreq f fc)
    (hcontour :
      |gamma1 (normFreq f fc) rbar θ_worst *
          gamma2 (normFreq f fc) rbar (L / wavelength c fc) θ_worst| ≤
        |γ₁ * γ₂|) :
    B * L ≤ |2 * c * γ₁ * γ₂ / Real.sin θ_worst| := by
  have hlam : 0 < wavelength c fc := by rw [wavelength_apply]; positivity
  have hLbar : 0 ≤ L / wavelength c fc := div_nonneg hL hlam.le
  have hnorm := fracBandwidth_mul_normAperture_le hLbar hcos hworst_ne hrbar hfbar hcontour
  have hBL : B * L = c * (fracBandwidth (normFreq f fc) * (L / wavelength c fc)) := by
    rw [fracBandwidth_normFreq_eq hB hfc, wavelength_apply]
    field_simp [hfc.ne', hc.ne']
  rw [hBL]
  calc c * (fracBandwidth (normFreq f fc) * (L / wavelength c fc))
      ≤ c * |2 * γ₁ * γ₂ / Real.sin θ_worst| := by gcongr
    _ = |c| * |2 * γ₁ * γ₂ / Real.sin θ_worst| := by rw [abs_of_pos hc]
    _ = |c * (2 * γ₁ * γ₂ / Real.sin θ_worst)| := (abs_mul _ _).symm
    _ = |2 * c * γ₁ * γ₂ / Real.sin θ_worst| := by congr 1; ring

/-- Propagation-delay-to-symbol-duration representation of the normalized aperture-bandwidth
product: when $B = 2 |f| = 1 / T_{\mathrm{s}}$ for symbol duration $T_{\mathrm{s}} \ne 0$,
$f_{\mathrm{c}} > 0$, and $c \ne 0$,
$f_{\mathrm{B}} \bar{L} = \frac{N d / c}{T_{\mathrm{s}}}$. -/
theorem fracBandwidth_mul_normAperture_eq_delay_ratio (N : ℕ) {B f Ts d fc c : ℝ}
    (hB : B = 2 * |f|) (hBT : B = 1 / Ts) (hTs : Ts ≠ 0) (hfc : 0 < fc) (hc : c ≠ 0) :
    fracBandwidth (normFreq f fc) * normAperture N d c fc = ((N : ℝ) * d / c) / Ts := by
  rw [fracBandwidth_normFreq_eq hB hfc, hBT, normAperture_apply, normSpacing_apply,
    wavelength_apply]
  field_simp [hTs, hfc.ne', hc]

/-- Set of achievable hyperbolic products $|\gamma_1 \gamma_2|$ on the gain superlevel set
$\{(\gamma_1, \gamma_2) : \mathcal{G}(\gamma_1, \gamma_2) \ge \tau\}$. -/
def gammaProdSet (τ : ℝ) : Set ℝ :=
  {p : ℝ | ∃ γ₁ γ₂ : ℝ, τ ≤ fresnelGain γ₁ γ₂ ∧ p = |γ₁ * γ₂|}

/-- Maximum hyperbolic product $[\gamma_1 \gamma_2]_{\max}(\tau) =
\sup \{|\gamma_1 \gamma_2| : \mathcal{G}(\gamma_1, \gamma_2) \ge \tau\}$. -/
noncomputable def maxGammaProd (τ : ℝ) : ℝ :=
  sSup (gammaProdSet τ)

theorem maxGammaProd_def (τ : ℝ) : maxGammaProd τ = sSup (gammaProdSet τ) := by rfl

/-- For every $\tau > 0$, `gammaProdSet τ` is bounded above by
$\frac{4}{\tau^2} + \frac{1}{\pi \tau}$. -/
theorem bddAbove_gammaProdSet {τ : ℝ} (hτ : 0 < τ) : BddAbove (gammaProdSet τ) := by
  refine ⟨4 / τ ^ 2 + 1 / (Real.pi * τ), ?_⟩
  rintro p ⟨γ₁, γ₂, hgain, rfl⟩
  exact abs_mul_le_of_le_fresnelGain hτ hgain

/-- For every $\tau \le 1$, `gammaProdSet τ` is nonempty (witnessed at $(0, 0)$ where
$\mathcal{G}(0, 0) = 1$). -/
theorem nonempty_gammaProdSet {τ : ℝ} (hτ : τ ≤ 1) : (gammaProdSet τ).Nonempty :=
  ⟨0, 0, 0, by simpa using hτ, by simp⟩

theorem maxGammaProd_nonneg {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) : 0 ≤ maxGammaProd τ := by
  rw [maxGammaProd_def]
  exact le_csSup (bddAbove_gammaProdSet hτ0) ⟨0, 0, by simpa using hτ1, by simp⟩

/-- Every point $(\gamma_1, \gamma_2)$ achieving gain at least $\tau > 0$ satisfies
$|\gamma_1 \gamma_2| \le [\gamma_1 \gamma_2]_{\max}(\tau)$. -/
theorem abs_mul_le_maxGammaProd {τ γ₁ γ₂ : ℝ} (hτ : 0 < τ)
    (hgain : τ ≤ fresnelGain γ₁ γ₂) :
    |γ₁ * γ₂| ≤ maxGammaProd τ :=
  le_csSup (bddAbove_gammaProdSet hτ) ⟨γ₁, γ₂, hgain, rfl⟩

/-- Strict positivity of $[\gamma_1 \gamma_2]_{\max}(\tau)$ for every nontrivial gain threshold
$\tau \in (0, 1)$. -/
theorem maxGammaProd_pos {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) : 0 < maxGammaProd τ := by
  have hcont : Continuous fun δ : ℝ ↦ fresnelGain δ δ :=
    continuous_fresnelGain.comp (continuous_id.prodMk continuous_id)
  have h0 : fresnelGain 0 0 = 1 := fresnelGain_zero_right 0
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), τ < fresnelGain δ δ :=
    (tendsto_order.mp hcont.continuousAt).1 τ (by simpa [h0] using hτ1)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr_pos, hr⟩ := hev
  set δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hdist : dist δ 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact half_lt_self hr_pos
  have hgain : τ ≤ fresnelGain δ δ := (hr hdist).le
  have hprod_pos : 0 < |δ * δ| := abs_pos.mpr (mul_ne_zero hδ_pos.ne' hδ_pos.ne')
  exact hprod_pos.trans_le (abs_mul_le_maxGammaProd hτ0 hgain)

/-- Antitonicity of $[\gamma_1 \gamma_2]_{\max}(\tau)$ in the gain threshold $\tau \in (0, 1]$:
higher gain thresholds restrict the aperture-bandwidth product more tightly. -/
theorem maxGammaProd_anti {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (h₁₂ : τ₁ ≤ τ₂) (hτ₂ : τ₂ ≤ 1) :
    maxGammaProd τ₂ ≤ maxGammaProd τ₁ := by
  rw [maxGammaProd_def, maxGammaProd_def]
  refine csSup_le_csSup (bddAbove_gammaProdSet hτ₁) (nonempty_gammaProdSet hτ₂) ?_
  rintro p ⟨γ₁, γ₂, hg, rfl⟩
  exact ⟨γ₁, γ₂, h₁₂.trans hg, rfl⟩

/-- Far-field sinc lower bound on $[\gamma_1 \gamma_2]_{\max}(\tau)$: for any beam-squint parameter
$\beta \in \mathbb{R}$ and threshold $\tau > 0$ with $\tau < |\mathrm{sinc}(\pi \beta)|$, the
far-field limit along the hyperbola $\gamma_1 \gamma_2 = -\beta$ yields
$|\beta| \le [\gamma_1 \gamma_2]_{\max}(\tau)$. -/
theorem abs_le_maxGammaProd_of_lt_abs_sinc {β τ : ℝ} (hτ : 0 < τ)
    (hsinc : τ < |Real.sinc (Real.pi * β)|) :
    |β| ≤ maxGammaProd τ := by
  have hev : ∀ᶠ γ₂ in 𝓝[>] (0 : ℝ), τ < fresnelGain (-β / γ₂) γ₂ :=
    (tendsto_order.mp (tendsto_fresnelGain_zero_right β)).1 τ hsinc
  have hpos : ∀ᶠ γ₂ in 𝓝[>] (0 : ℝ), (0 : ℝ) < γ₂ := self_mem_nhdsWithin
  obtain ⟨γ₂, hγ₂_pos, hgain⟩ := (hpos.and hev).exists
  have hprod : |(-β / γ₂) * γ₂| = |β| := by
    rw [div_mul_cancel₀ (-β) hγ₂_pos.ne', abs_neg]
  simpa [hprod] using abs_mul_le_maxGammaProd hτ hgain.le

/-- Maximum usable passband bandwidth
$B_{\max}(\tau, c, L, \theta_{\mathrm{worst}}) =
\left|\frac{2 c [\gamma_1 \gamma_2]_{\max}(\tau)}{L \sin \theta_{\mathrm{worst}}}\right|$. -/
noncomputable def maxBandwidth (τ c L θ_worst : ℝ) : ℝ :=
  |2 * c * maxGammaProd τ / (L * Real.sin θ_worst)|

theorem maxBandwidth_def (τ c L θ_worst : ℝ) :
    maxBandwidth τ c L θ_worst = |2 * c * maxGammaProd τ / (L * Real.sin θ_worst)| := by rfl

/-- Strict positivity of $B_{\max}$ for every nontrivial threshold $\tau \in (0, 1)$, positive
propagation speed $c > 0$, nonzero aperture $L \ne 0$, and off-broadside worst-case angle
$\sin \theta_{\mathrm{worst}} \ne 0$. -/
theorem maxBandwidth_pos {τ c L θ_worst : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hc : 0 < c) (hL : L ≠ 0)
    (hworst_ne : Real.sin θ_worst ≠ 0) :
    0 < maxBandwidth τ c L θ_worst := by
  rw [maxBandwidth_def]
  have hm : 0 < maxGammaProd τ := maxGammaProd_pos hτ0 hτ1
  exact abs_pos.mpr (div_ne_zero (mul_ne_zero (by positivity) hm.ne') (mul_ne_zero hL hworst_ne))

/-- Antitonicity of $B_{\max}(\tau, c, L, \theta_{\mathrm{worst}})$ in the gain threshold
$\tau \in (0, 1]$: increasing the required beamforming gain lowers the maximum usable bandwidth. -/
theorem maxBandwidth_anti {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (h₁₂ : τ₁ ≤ τ₂) (hτ₂ : τ₂ ≤ 1)
    (c L θ_worst : ℝ) :
    maxBandwidth τ₂ c L θ_worst ≤ maxBandwidth τ₁ c L θ_worst := by
  rw [maxBandwidth_def, maxBandwidth_def]
  have hm₁ : 0 ≤ maxGammaProd τ₁ := maxGammaProd_nonneg hτ₁ (h₁₂.trans hτ₂)
  have hm₂ : 0 ≤ maxGammaProd τ₂ := maxGammaProd_nonneg (hτ₁.trans_le h₁₂) hτ₂
  have hanti : maxGammaProd τ₂ ≤ maxGammaProd τ₁ := maxGammaProd_anti hτ₁ h₁₂ hτ₂
  have hrw : ∀ x : ℝ,
      |2 * c * x / (L * Real.sin θ_worst)| =
        |2 * c / (L * Real.sin θ_worst)| * |x| := fun x ↦ by
    rw [← abs_mul]; congr 1; ring
  rw [hrw, hrw, abs_of_nonneg hm₁, abs_of_nonneg hm₂]
  gcongr

/-- Aperture-bandwidth product invariance of $B_{\max}$: for every positive aperture $L > 0$,
$B_{\max}(\tau, c, L, \theta_{\mathrm{worst}}) \cdot L =
\left|\frac{2 c [\gamma_1 \gamma_2]_{\max}(\tau)}{\sin \theta_{\mathrm{worst}}}\right|$. -/
theorem maxBandwidth_mul_aperture {τ c L θ_worst : ℝ} (hL : 0 < L) :
    maxBandwidth τ c L θ_worst * L = |2 * c * maxGammaProd τ / Real.sin θ_worst| := by
  rw [maxBandwidth_def, abs_div, abs_mul L, abs_of_pos hL, div_mul_eq_div_div_swap,
    div_mul_cancel₀ _ hL.ne', ← abs_div]

/-- Sharpness (near-attainability) of $B_{\max}$: for every nontrivial gain threshold
$\tau \in (0, 1)$, $c > 0$, $L > 0$, $\theta_{\mathrm{worst}} \in (0, \pi / 2)$, and every
bandwidth $B' < B_{\max}(\tau, c, L, \theta_{\mathrm{worst}})$, there exists a contour pair
$(\gamma_1, \gamma_2)$ achieving gain at least $\tau$ whose hyperbolic bandwidth bound strictly
exceeds $B'$. -/
theorem exists_gamma_of_lt_maxBandwidth {τ c L θ_worst B' : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hc : 0 < c) (hL : 0 < L)
    (hθ_pos : 0 < θ_worst) (hθ_lt : θ_worst < Real.pi / 2)
    (hB' : B' < maxBandwidth τ c L θ_worst) :
    ∃ γ₁ γ₂ : ℝ, τ ≤ fresnelGain γ₁ γ₂ ∧
      B' < |2 * c * γ₁ * γ₂ / (L * Real.sin θ_worst)| := by
  have hsin_pos : 0 < Real.sin θ_worst :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith)
  set k : ℝ := 2 * c / (L * Real.sin θ_worst)
  have hk_pos : 0 < k := by dsimp only [k]; positivity
  have hm_nonneg : 0 ≤ maxGammaProd τ := maxGammaProd_nonneg hτ0 hτ1.le
  have hmax_eq : maxBandwidth τ c L θ_worst = k * maxGammaProd τ := by
    rw [maxBandwidth_def]
    have heq : 2 * c * maxGammaProd τ / (L * Real.sin θ_worst) = k * maxGammaProd τ := by
      dsimp only [k]; ring
    rw [heq, abs_of_nonneg (mul_nonneg hk_pos.le hm_nonneg)]
  have hdiv_lt : B' / k < sSup (gammaProdSet τ) := by
    rw [← maxGammaProd_def, div_lt_iff₀ hk_pos]
    linarith [hB', hmax_eq]
  obtain ⟨p, ⟨γ₁, γ₂, hgain, rfl⟩, hp⟩ :=
    (lt_csSup_iff (bddAbove_gammaProdSet hτ0) (nonempty_gammaProdSet hτ1.le)).mp hdiv_lt
  refine ⟨γ₁, γ₂, hgain, ?_⟩
  have hlt : B' < |γ₁ * γ₂| * k := (div_lt_iff₀ hk_pos).mp hp
  have hrhs : |γ₁ * γ₂| * k = |2 * c * γ₁ * γ₂ / (L * Real.sin θ_worst)| := by
    rw [← abs_of_pos hk_pos, ← abs_mul]
    congr 1
    dsimp only [k]
    ring
  linarith

/-- Worst-case usable-bandwidth bound: if the continuum beamforming gain at band edge $f$
($B = 2 |f|$) and worst-case incidence angle $\theta_{\mathrm{worst}}$ meets threshold $\tau > 0$,
then $B \le B_{\max}(\tau, c, L, \theta_{\mathrm{worst}})$. -/
theorem bandwidth_le_maxBandwidth_of_gain_ge {B L f fc c rbar θ_worst τ : ℝ}
    (hB : B = 2 * |f|) (hL : 0 < L) (hfc : 0 < fc) (hc : 0 < c) (hτ : 0 < τ)
    (hcos : Real.cos θ_worst ≠ 0) (hworst_ne : Real.sin θ_worst ≠ 0)
    (hrbar : 0 < rbar) (hfbar : 0 < 1 + normFreq f fc)
    (hgain : τ ≤ fresnelGain (gamma1 (normFreq f fc) rbar θ_worst)
      (gamma2 (normFreq f fc) rbar (L / wavelength c fc) θ_worst)) :
    B ≤ maxBandwidth τ c L θ_worst := by
  have hτ1 : τ ≤ 1 := hgain.trans (fresnelGain_le_one _ _)
  have hm_nonneg : 0 ≤ maxGammaProd τ := maxGammaProd_nonneg hτ hτ1
  have hprod : |gamma1 (normFreq f fc) rbar θ_worst *
        gamma2 (normFreq f fc) rbar (L / wavelength c fc) θ_worst| ≤
      |(maxGammaProd τ) * 1| := by
    rw [mul_one, abs_of_nonneg hm_nonneg]
    exact abs_mul_le_maxGammaProd hτ hgain
  have hBL := aperture_bandwidth_le hB hL.le hfc hc hcos hworst_ne hrbar hfbar hprod
  rw [mul_one] at hBL
  rw [maxBandwidth_def, abs_div, abs_mul L, abs_of_pos hL, le_div_iff₀ (by positivity)]
  rw [abs_div] at hBL
  have hsin_pos : 0 < |Real.sin θ_worst| := abs_pos.mpr hworst_ne
  have hBL' : B * L * |Real.sin θ_worst| ≤ |2 * c * maxGammaProd τ| :=
    (le_div_iff₀ hsin_pos).mp hBL
  linarith

/-- Contrapositive threshold drop at the worst-case incidence angle $\theta_{\mathrm{worst}}$: if
$B = 2 |f|$ strictly exceeds $B_{\max}(\tau, c, L, \theta_{\mathrm{worst}})$, then the continuum
beamforming gain at $\theta_{\mathrm{worst}}$ drops strictly below $\tau$. -/
theorem fresnelGain_lt_of_maxBandwidth_lt {B L f fc c rbar θ_worst τ : ℝ}
    (hB : B = 2 * |f|) (hL : 0 < L) (hfc : 0 < fc) (hc : 0 < c) (hτ : 0 < τ)
    (hcos : Real.cos θ_worst ≠ 0) (hworst_ne : Real.sin θ_worst ≠ 0)
    (hrbar : 0 < rbar) (hfbar : 0 < 1 + normFreq f fc)
    (hB_gt : maxBandwidth τ c L θ_worst < B) :
    fresnelGain (gamma1 (normFreq f fc) rbar θ_worst)
      (gamma2 (normFreq f fc) rbar (L / wavelength c fc) θ_worst) < τ := by
  by_contra hge
  exact not_le_of_gt hB_gt
    (bandwidth_le_maxBandwidth_of_gain_ge hB hL hfc hc hτ hcos hworst_ne hrbar hfbar
      (not_lt.mp hge))

/-- Sector-wide usable-bandwidth bound: if the continuum beamforming gain at band edge $f$
($B = 2 |f|$) meets threshold $\tau > 0$ across an entire angular sector
$[-\theta_{\mathrm{worst}}, \theta_{\mathrm{worst}}]$ ($\theta_{\mathrm{worst}} > 0$), then
$B \le B_{\max}(\tau, c, L, \theta_{\mathrm{worst}})$. -/
theorem bandwidth_le_maxBandwidth_of_forall_sector_gain_ge {B L f fc c rbar θ_worst τ : ℝ}
    (hB : B = 2 * |f|) (hL : 0 < L) (hfc : 0 < fc) (hc : 0 < c) (hτ : 0 < τ)
    (hθ_pos : 0 < θ_worst) (hcos : Real.cos θ_worst ≠ 0) (hworst_ne : Real.sin θ_worst ≠ 0)
    (hrbar : 0 < rbar) (hfbar : 0 < 1 + normFreq f fc)
    (hsector : ∀ θ ∈ Set.Icc (-θ_worst) θ_worst,
      τ ≤ fresnelGain (gamma1 (normFreq f fc) rbar θ)
        (gamma2 (normFreq f fc) rbar (L / wavelength c fc) θ)) :
    B ≤ maxBandwidth τ c L θ_worst :=
  bandwidth_le_maxBandwidth_of_gain_ge hB hL hfc hc hτ hcos hworst_ne hrbar hfbar
    (hsector θ_worst ⟨by linarith, le_rfl⟩)

/-- Sector-wide threshold-drop converse: if $B = 2 |f|$ strictly exceeds
$B_{\max}(\tau, c, L, \theta_{\mathrm{worst}})$ on an angular sector
$[-\theta_{\mathrm{worst}}, \theta_{\mathrm{worst}}]$ ($\theta_{\mathrm{worst}} > 0$), then there
exists an angle $\theta \in [-\theta_{\mathrm{worst}}, \theta_{\mathrm{worst}}]$ at which the
continuum beamforming gain falls strictly below $\tau$. -/
theorem exists_sector_fresnelGain_lt_of_maxBandwidth_lt {B L f fc c rbar θ_worst τ : ℝ}
    (hB : B = 2 * |f|) (hL : 0 < L) (hfc : 0 < fc) (hc : 0 < c) (hτ : 0 < τ)
    (hθ_pos : 0 < θ_worst) (hcos : Real.cos θ_worst ≠ 0) (hworst_ne : Real.sin θ_worst ≠ 0)
    (hrbar : 0 < rbar) (hfbar : 0 < 1 + normFreq f fc)
    (hB_gt : maxBandwidth τ c L θ_worst < B) :
    ∃ θ ∈ Set.Icc (-θ_worst) θ_worst,
      fresnelGain (gamma1 (normFreq f fc) rbar θ)
        (gamma2 (normFreq f fc) rbar (L / wavelength c fc) θ) < τ :=
  ⟨θ_worst, ⟨by linarith, le_rfl⟩,
    fresnelGain_lt_of_maxBandwidth_lt hB hL hfc hc hτ hcos hworst_ne hrbar hfbar hB_gt⟩

/-- Halving the physical aperture $L \mapsto L / 2$ doubles the maximum usable bandwidth $B_{\max}$
for any gain threshold $\tau$. -/
theorem maxBandwidth_aperture_div_two (τ c L θ_worst : ℝ) :
    maxBandwidth τ c (L / 2) θ_worst = 2 * maxBandwidth τ c L θ_worst := by
  rw [maxBandwidth_def, maxBandwidth_def,
    show 2 * c * maxGammaProd τ / (L / 2 * Real.sin θ_worst) =
      2 * (2 * c * maxGammaProd τ / (L * Real.sin θ_worst)) by ring,
    abs_mul, abs_of_pos two_pos]

end Papers.arxiv_2206_14323
