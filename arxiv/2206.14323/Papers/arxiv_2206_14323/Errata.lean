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
public import Papers.arxiv_2206_14323.NarrowbandReductions
public import Papers.arxiv_2206_14323.NearFieldDistance

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Counterexamples for Source Discrepancies (`arXiv:2206.14323v1`)

This module formalizes self-contained mathematical counterexamples demonstrating the two imprecise
claims in `arXiv:2206.14323v1` recorded in `README.md#formalization-notes`:

1. **Lemma 2 fixed-spacing wording**: Lemma 2 writes
   "for large $N$ with fixed $d$", whereas its proof holds the normalized aperture
   $\bar{L} = N \bar{d}$ (and hence $\gamma_2$ in Equation (7)) constant as $N \to \infty$. When
   $\bar{d} > 0$ is literally held fixed ($\bar{d} = 1, \bar{r} = 1/2, \theta = 0, \bar{f} = 0$),
   every odd array size $N = 2k + 1$ has integer near-field phases
   $\phi_{\mathrm{nf}}(n) = (n - k)^2 \in \mathbb{Z}$
   and therefore satisfies $\mu_{\mathrm{nf,wb}}^{\mathrm{approx}}(2k + 1, 1, 1/2, 0, 0) = 1$,
   whereas $\gamma_2(2k + 1) = 2k + 1 \to \infty$ forces
   $\mathcal{G}(\gamma_1, \gamma_2(2k + 1)) \to 0$.
2. **Minimum-at-$f_{\mathrm{c}}$ claim for $\mathsf{BAND}$ (Sections V & VI)**: the caption of
   Fig. 5 and the Conclusion state that $\mathsf{BAND}$ (Equation (15)) attains a minimum at
   $f_{\mathrm{c}}$ ($f = 0$) and increases away from $f_{\mathrm{c}}$.
   - At broadside $\theta = 0$, $\sin 0 = 0$ makes $\gamma_1 = 0$ for all frequencies while
     Equation (14) gives $\bar{r} \propto 1 + f / f_{\mathrm{c}}$, so
     $\mathsf{BAND}(f, f_{\mathrm{c}}, c, \tau, L, 0) =
     (1 + f / f_{\mathrm{c}}) \, \mathsf{BAND}(0, f_{\mathrm{c}}, c, \tau, L, 0)$ is strictly
     smaller on $f \in (-f_{\mathrm{c}}, 0)$ than at $f = 0$ for every $\tau \in (0, 1)$.
   - For **every** angle $\theta$ and every $|f| < f_{\mathrm{c}}$, evenness of $\mathcal{G}$ in
     $\gamma_1$ forces the exact asymmetry
     $\mathsf{BAND}(-f, f_{\mathrm{c}}, c, \tau, L, \theta) =
     \frac{1 - f / f_{\mathrm{c}}}{1 + f / f_{\mathrm{c}}}
     \mathsf{BAND}(f, f_{\mathrm{c}}, c, \tau, L, \theta)$.
   - Moreover, for **every** non-endfire angle $\theta$ ($\cos \theta \ne 0$) — including the
     Fig. 5 configuration $\theta = \pi / 3$ ($60^\circ$) and $\tau = 0.95$ — beam squint lowers
     $\mathcal{G}(-\beta / \gamma_2, \gamma_2)^2$ only quadratically in $\bar{f}$
     ($\mathcal{O}(\bar{f}^2)$), whereas the $(1 + \bar{f})$ prefactor in Equation (14) lowers
     $\bar{r}$ linearly in $\bar{f}$. Consequently, there always exists $f \in (-f_{\mathrm{c}}, 0)$
     with $\mathsf{BAND}(f, f_{\mathrm{c}}, c, \tau, L, \theta) <
     \mathsf{BAND}(0, f_{\mathrm{c}}, c, \tau, L, \theta)$.

## Source correspondence

* `main_Nitish_ieee_wcl_v10_sc.tex` (`arXiv:2206.14323v1`):
  - Section III Lemma 2 (`\label{lem: mu r theta f fresnel}`, `L677`):
    `gainNfWbApprox_odd_fixed_spacing_eq_one`, `tendsto_fresnelGain_odd_fixed_spacing_zero`,
    `not_tendsto_gainNfWbApprox_sub_fresnelGain_fixed_spacing`.
  - Section V Fig. 5 caption (`L831`) and Section VI (`L860`):
    `bandDist_broadside_lt_at_neg_freq`, `bandDist_neg_freq_eq`,
    `exists_neg_freq_bandDist_lt_of_fresnelGainNb`, `exists_neg_freq_bandDist_lt_erd`,
    `exists_neg_freq_bandDist_lt_erd_pi_div_three`.
-/

public section

namespace Papers.arxiv_2206_14323

open Complex Filter MeasureTheory Real Set
open scoped Topology

/-! ### 1. Disproof of Literally Fixed-$d$ Convergence -/

/-- At $\bar{d} = 1, \bar{r} = 1/2, \theta = 0, \bar{f} = 0$, every odd array size $N = 2k + 1$
achieves exact constructive coherence $\mu_{\mathrm{nf,wb}}^{\mathrm{approx}}(2k + 1, 1, 1/2, 0, 0)
= 1$ due to integer-cycle phase aliasing $\phi_{\mathrm{nf}}(n) = (n - k)^2 \in \mathbb{Z}$. -/
theorem gainNfWbApprox_odd_fixed_spacing_eq_one (k : ℕ) :
    gainNfWbApprox (2 * k + 1) 1 (1 / 2) 0 0 = 1 := by
  rw [gainNfWbApprox_def]
  have hterm : ∀ n : Fin (2 * k + 1),
      Complex.exp (2 * Real.pi * Complex.I *
        ((phaseWb 1 0 0 n + phaseNf (2 * k + 1) 1 (1 / 2) 0 0 n : ℝ) : ℂ)) = 1 := by
    intro n
    have hph :
        phaseWb 1 0 0 n + phaseNf (2 * k + 1) 1 (1 / 2) 0 0 n =
          (((n : ℤ) - (k : ℤ)) ^ 2 : ℤ) := by
      rw [phaseWb_apply, phaseNf_apply, Real.sin_zero, Real.cos_zero]
      push_cast
      ring
    rw [hph]
    have hcast :
        2 * Real.pi * Complex.I * (((((n : ℤ) - (k : ℤ)) ^ 2 : ℤ) : ℝ) : ℂ) =
          ((((n : ℤ) - (k : ℤ)) ^ 2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hcast]
    exact Complex.exp_int_mul_two_pi_mul_I (((n : ℤ) - (k : ℤ)) ^ 2)
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hN_ne : ((2 * k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * k)
  rw [inv_mul_cancel₀ hN_ne, norm_one]

/-- Along the fixed-spacing odd-$N$ family ($\bar{d} = 1, \bar{r} = 1/2, \theta = 0, \bar{f} = 0$),
the continuum Fresnel gain $\mathcal{G}(\gamma_1, \gamma_2(2k + 1))$ with $\bar{L}_k = (2k + 1)
\bar{d}$ converges to $0$ as $k \to \infty$. -/
theorem tendsto_fresnelGain_odd_fixed_spacing_zero :
    Tendsto
      (fun k : ℕ ↦
        fresnelGain (gamma1 0 (1 / 2) 0) (gamma2 0 (1 / 2) (((2 * k + 1 : ℕ) : ℝ) * 1) 0))
      atTop (𝓝 0) := by
  have hγ₁ : gamma1 0 (1 / 2) 0 = 0 := by simp [gamma1_apply]
  have hγ₂ : ∀ k : ℕ, gamma2 0 (1 / 2) (((2 * k + 1 : ℕ) : ℝ) * 1) 0 = (2 * k + 1 : ℕ) := by
    intro k
    rw [gamma2_apply, Real.cos_zero]
    norm_num
  simp_rw [hγ₁, hγ₂, fresnelGain_zero_left]
  have hsubseq : Tendsto (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℝ)) atTop atTop := by
    refine Filter.tendsto_atTop.mpr fun B ↦ ?_
    obtain ⟨K, hK⟩ := exists_nat_gt B
    filter_upwards [eventually_ge_atTop K] with k hk
    have hle : (K : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K ≤ 2 * k + 1)
    linarith
  exact tendsto_fresnelGainNb_atTop.comp hsubseq

/-- Under literally fixed spacing $\bar{d} = 1$ ($\bar{r} = 1/2, \theta = 0, \bar{f} = 0$), the
difference between $\mu_{\mathrm{nf,wb}}^{\mathrm{approx}}(N, \bar{d}, \bar{r}, \theta, \bar{f})$
and $\mathcal{G}(\gamma_1, \gamma_2(N \bar{d}))$ does not converge to $0$ as $N \to \infty$. -/
theorem not_tendsto_gainNfWbApprox_sub_fresnelGain_fixed_spacing :
    ¬ Tendsto
      (fun N : ℕ ↦
        gainNfWbApprox N 1 (1 / 2) 0 0 -
          fresnelGain (gamma1 0 (1 / 2) 0) (gamma2 0 (1 / 2) ((N : ℝ) * 1) 0))
      atTop (𝓝 0) := by
  intro hconv
  have hodd_idx : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    Filter.tendsto_atTop.mpr fun M ↦ by
      filter_upwards [eventually_ge_atTop M] with k hk
      omega
  have hsub := hconv.comp hodd_idx
  have hone :
      Tendsto
        (fun k : ℕ ↦
          gainNfWbApprox (2 * k + 1) 1 (1 / 2) 0 0 -
            fresnelGain (gamma1 0 (1 / 2) 0) (gamma2 0 (1 / 2) (((2 * k + 1 : ℕ) : ℝ) * 1) 0))
        atTop (𝓝 (1 - 0)) := by
    refine Tendsto.sub ?_ tendsto_fresnelGain_odd_fixed_spacing_zero
    simp_rw [gainNfWbApprox_odd_fixed_spacing_eq_one]
    exact tendsto_const_nhds
  rw [sub_zero] at hone
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hsub hone
  norm_num at h01

/-! ### 2. Frequency Asymmetry and Non-Endfire Counterexample to Minimum of $\mathsf{BAND}$ at
$f_{\mathrm{c}}$ -/

/-- For every physical system ($f_{\mathrm{c}} > 0, c > 0, L > 0$) and every nontrivial threshold
$\tau \in (0, 1)$, at broadside $\theta = 0$ and any negative baseband offset
$f \in (-f_{\mathrm{c}}, 0)$, the bandwidth-aware near-field distance satisfies
$\mathsf{BAND}(f, f_{\mathrm{c}}, c, \tau, L, 0) <
\mathsf{BAND}(0, f_{\mathrm{c}}, c, \tau, L, 0)$. -/
theorem bandDist_broadside_lt_at_neg_freq {f fc c τ L : ℝ}
    (hfc : 0 < fc) (hc : 0 < c) (hL : 0 < L) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hf_low : -fc < f) (hf_neg : f < 0) :
    bandDist f fc c τ L 0 < bandDist 0 fc c τ L 0 := by
  have h1f : 0 < 1 + f / fc := by
    have hdiv : -1 < f / fc := (lt_div_iff₀ hfc).mpr (by linarith)
    linarith
  have h1f_lt : 1 + f / fc < 1 := by
    have hdiv : f / fc < 0 := div_neg_of_neg_of_pos hf_neg hfc
    linarith
  rw [bandDist_broadside_eq hfc hc h1f.le]
  have hpos := bandDist_zero_broadside_pos hfc hc hL hτ0 hτ1
  nlinarith

/-- Exact frequency-asymmetry identity for $\mathsf{BAND}$ at **every** angle $\theta$: for
$f_{\mathrm{c}} > 0$, $c > 0$, and $|f| < f_{\mathrm{c}}$ (i.e., $1 - f / f_{\mathrm{c}} > 0$
and $1 + f / f_{\mathrm{c}} > 0$),
$\mathsf{BAND}(-f, f_{\mathrm{c}}, c, \tau, L, \theta) =
\frac{1 - f / f_{\mathrm{c}}}{1 + f / f_{\mathrm{c}}}
\mathsf{BAND}(f, f_{\mathrm{c}}, c, \tau, L, \theta)$. -/
theorem bandDist_neg_freq_eq {f fc c τ L : ℝ}
    (hfc : 0 < fc) (hc : 0 < c) (hneg : 0 < 1 - f / fc) (hpos : 0 < 1 + f / fc) (θ : ℝ) :
    bandDist (-f) fc c τ L θ = ((1 - f / fc) / (1 + f / fc)) * bandDist f fc c τ L θ := by
  have hlam : 0 < wavelength c fc := by rw [wavelength_apply]; positivity
  set s : ℝ := (1 - f / fc) / (1 + f / fc)
  have hs_pos : 0 < s := div_pos hneg hpos
  have hnorm_scale : ∀ γ₂ : ℝ,
      normDistOfGamma2 (normFreq (-f) fc) γ₂ (L / wavelength c fc) θ =
        s * normDistOfGamma2 (normFreq f fc) γ₂ (L / wavelength c fc) θ := by
    intro γ₂
    rw [normDistOfGamma2_apply, normDistOfGamma2_apply, normFreq_apply, normFreq_apply]
    have hs_mul : s * (1 + f / fc) = 1 - f / fc := div_mul_cancel₀ _ hpos.ne'
    calc (L / wavelength c fc) ^ 2 * Real.cos θ ^ 2 * (1 + -f / fc) / (2 * γ₂ ^ 2)
        = (L / wavelength c fc) ^ 2 * Real.cos θ ^ 2 * (1 - f / fc) / (2 * γ₂ ^ 2) := by ring
      _ = (L / wavelength c fc) ^ 2 * Real.cos θ ^ 2 * (s * (1 + f / fc)) / (2 * γ₂ ^ 2) := by
          rw [hs_mul]
      _ = s * ((L / wavelength c fc) ^ 2 * Real.cos θ ^ 2 * (1 + f / fc) / (2 * γ₂ ^ 2)) := by
          ring
  have hgain_eq : ∀ γ₂ : ℝ,
      fresnelGain (-normFreq (-f) fc * (L / wavelength c fc) * Real.sin θ / γ₂) γ₂ =
        fresnelGain (-normFreq f fc * (L / wavelength c fc) * Real.sin θ / γ₂) γ₂ := by
    intro γ₂
    have harg : -normFreq (-f) fc * (L / wavelength c fc) * Real.sin θ / γ₂ =
        -(-normFreq f fc * (L / wavelength c fc) * Real.sin θ / γ₂) := by
      rw [normFreq_apply, normFreq_apply]; ring
    rw [harg, fresnelGain_neg_left]
  have hset : bandSet (-f) fc c τ L θ = (fun r ↦ s * r) '' bandSet f fc c τ L θ := by
    ext r
    constructor
    · intro hr
      rw [mem_bandSet_iff] at hr
      refine ⟨r / s, ?_, mul_div_cancel₀ r hs_pos.ne'⟩
      rw [mem_bandSet_iff]
      refine ⟨div_nonneg hr.1 hs_pos.le, fun γ₂ hγ₂ hle ↦ ?_⟩
      have hle' : r / wavelength c fc ≤
          normDistOfGamma2 (normFreq (-f) fc) γ₂ (L / wavelength c fc) θ := by
        rw [hnorm_scale]
        have h1 := mul_le_mul_of_nonneg_left hle hs_pos.le
        calc r / wavelength c fc = s * (r / s / wavelength c fc) := by
              field_simp [hs_pos.ne', hlam.ne']
          _ ≤ s * normDistOfGamma2 (normFreq f fc) γ₂ (L / wavelength c fc) θ := h1
      rw [← hgain_eq γ₂]
      exact hr.2 γ₂ hγ₂ hle'
    · rintro ⟨r₀, hr₀, rfl⟩
      rw [mem_bandSet_iff] at hr₀ ⊢
      refine ⟨mul_nonneg hs_pos.le hr₀.1, fun γ₂ hγ₂ hle ↦ ?_⟩
      rw [hnorm_scale] at hle
      have hle₀ : r₀ / wavelength c fc ≤
          normDistOfGamma2 (normFreq f fc) γ₂ (L / wavelength c fc) θ := by
        have h1 : s * (r₀ / wavelength c fc) ≤
            s * normDistOfGamma2 (normFreq f fc) γ₂ (L / wavelength c fc) θ := by
          rwa [← mul_div_assoc]
        exact le_of_mul_le_mul_left h1 hs_pos
      rw [hgain_eq γ₂]
      exact hr₀.2 γ₂ hγ₂ hle₀
  rw [bandDist_def, bandDist_def, hset]
  exact Real.sInf_smul_of_nonneg hs_pos.le (bandSet f fc c τ L θ)

private lemma fresnelGain_div_sq_eq_double_integral (β : ℝ) {γ₂ : ℝ} (hγ₂ : γ₂ ≠ 0) :
    fresnelGain (-β / γ₂) γ₂ ^ 2 =
      ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
        Real.cos (2 * Real.pi * γ₂ ^ 2 * ((t ^ 2 - t) - (s ^ 2 - s)) -
          2 * Real.pi * β * (t - s)) := by
  rw [fresnelGain_eq_norm_expanded_integral, div_mul_cancel₀ _ hγ₂]
  set φ : ℝ → ℝ := fun t ↦ 2 * Real.pi * (γ₂ ^ 2 * (t ^ 2 - t) - β * t)
  have hpt : ∀ t : ℝ,
      Complex.exp (2 * Real.pi * Complex.I *
          ((((-β - γ₂ ^ 2) * t + γ₂ ^ 2 * t ^ 2 : ℝ)) : ℂ)) =
        ((Real.cos (φ t) : ℝ) : ℂ) + Complex.I * ((Real.sin (φ t) : ℝ) : ℂ) := by
    intro t
    have harg : 2 * Real.pi * Complex.I *
        ((((-β - γ₂ ^ 2) * t + γ₂ ^ 2 * t ^ 2 : ℝ)) : ℂ) = ((φ t : ℝ) : ℂ) * Complex.I := by
      dsimp only [φ]; push_cast; ring
    rw [harg, Complex.exp_mul_I, mul_comm _ Complex.I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hc : IntervalIntegrable (fun t : ℝ ↦ ((Real.cos (φ t) : ℝ) : ℂ)) volume 0 1 :=
    (by dsimp only [φ]; fun_prop : Continuous fun t : ℝ ↦
      ((Real.cos (φ t) : ℝ) : ℂ)).intervalIntegrable 0 1
  have hs : IntervalIntegrable (fun t : ℝ ↦ Complex.I * ((Real.sin (φ t) : ℝ) : ℂ)) volume 0 1 :=
    (by dsimp only [φ]; fun_prop : Continuous fun t : ℝ ↦
      Complex.I * ((Real.sin (φ t) : ℝ) : ℂ)).intervalIntegrable 0 1
  simp_rw [hpt]
  rw [intervalIntegral.integral_add hc hs, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  set Ic : ℝ := ∫ t in (0 : ℝ)..1, Real.cos (φ t)
  set Is : ℝ := ∫ t in (0 : ℝ)..1, Real.sin (φ t)
  have hnorm : ‖(Ic : ℂ) + Complex.I * (Is : ℂ)‖ ^ 2 = Ic * Ic + Is * Is := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, one_mul, Complex.ofReal_im, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
  rw [hnorm]
  have hIc : Ic * Ic =
      ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, Real.cos (φ t) * Real.cos (φ s) := by
    dsimp only [Ic]
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
  have hIs : Is * Is =
      ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, Real.sin (φ t) * Real.sin (φ s) := by
    dsimp only [Is]
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
  rw [hIc, hIs]
  have hci : IntervalIntegrable
      (fun t : ℝ ↦ ∫ s in (0 : ℝ)..1, Real.cos (φ t) * Real.cos (φ s)) volume 0 1 :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by dsimp only [φ]; fun_prop : Continuous fun p : ℝ × ℝ ↦
        Real.cos (φ p.1) * Real.cos (φ p.2)) 0 1).intervalIntegrable 0 1
  have hsi : IntervalIntegrable
      (fun t : ℝ ↦ ∫ s in (0 : ℝ)..1, Real.sin (φ t) * Real.sin (φ s)) volume 0 1 :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by dsimp only [φ]; fun_prop : Continuous fun p : ℝ × ℝ ↦
        Real.sin (φ p.1) * Real.sin (φ p.2)) 0 1).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_add hci hsi]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [← intervalIntegral.integral_add
    ((by dsimp only [φ]; fun_prop : Continuous fun s : ℝ ↦
      Real.cos (φ t) * Real.cos (φ s)).intervalIntegrable 0 1)
    ((by dsimp only [φ]; fun_prop : Continuous fun s : ℝ ↦
      Real.sin (φ t) * Real.sin (φ s)).intervalIntegrable 0 1)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← Real.cos_sub]
  congr 1
  dsimp only [φ]
  ring

private lemma double_integral_sin_odd_eq_zero (β γ₂ : ℝ) :
    ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
        Real.sin (2 * Real.pi * γ₂ ^ 2 * ((t ^ 2 - t) - (s ^ 2 - s))) *
          Real.sin (2 * Real.pi * β * (t - s)) = 0 := by
  set F : ℝ → ℝ → ℝ := fun t s ↦
    Real.sin (2 * Real.pi * γ₂ ^ 2 * ((t ^ 2 - t) - (s ^ 2 - s))) *
      Real.sin (2 * Real.pi * β * (t - s))
  have hodd : ∀ t s : ℝ, F (1 - t) (1 - s) = -F t s := by
    intro t s
    dsimp only [F]
    have hA : (1 - t) ^ 2 - (1 - t) - ((1 - s) ^ 2 - (1 - s)) = (t ^ 2 - t) - (s ^ 2 - s) := by
      ring
    have hB : 2 * Real.pi * β * ((1 - t) - (1 - s)) = -(2 * Real.pi * β * (t - s)) := by ring
    rw [hA, hB, Real.sin_neg, mul_neg]
  set I : ℝ := ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, F t s
  have hsym : I = -I := by
    calc I = ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, F (1 - t) s := by
          dsimp only [I]
          have h := intervalIntegral.integral_comp_sub_left
            (f := fun t : ℝ ↦ ∫ s in (0 : ℝ)..1, F t s) (a := (0 : ℝ)) (b := 1) (1 : ℝ)
          simp only [sub_zero, sub_self] at h
          exact h.symm
      _ = ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, F (1 - t) (1 - s) := by
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          have h := intervalIntegral.integral_comp_sub_left
            (f := fun s : ℝ ↦ F (1 - t) s) (a := (0 : ℝ)) (b := 1) (1 : ℝ)
          simp only [sub_zero, sub_self] at h
          exact h.symm
      _ = ∫ t in (0 : ℝ)..1, -(∫ s in (0 : ℝ)..1, F t s) := by
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          simp_rw [hodd t]
          exact intervalIntegral.integral_neg
      _ = -I := intervalIntegral.integral_neg
  linarith

private lemma fresnelGainNb_sq_sub_fresnelGain_div_sq_le (β : ℝ) {γ₂ : ℝ} (hγ₂ : γ₂ ≠ 0) :
    fresnelGainNb γ₂ ^ 2 - fresnelGain (-β / γ₂) γ₂ ^ 2 ≤ 2 * Real.pi ^ 2 * β ^ 2 := by
  set A : ℝ → ℝ → ℝ := fun t s ↦ 2 * Real.pi * γ₂ ^ 2 * ((t ^ 2 - t) - (s ^ 2 - s))
  set B : ℝ → ℝ → ℝ := fun t s ↦ 2 * Real.pi * β * (t - s)
  have hnb : fresnelGainNb γ₂ ^ 2 = ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, Real.cos (A t s) := by
    have h0 := fresnelGain_div_sq_eq_double_integral 0 hγ₂
    simp only [neg_zero, zero_div, fresnelGain_zero_left, mul_zero, zero_mul, sub_zero] at h0
    exact h0
  have hwb :
      fresnelGain (-β / γ₂) γ₂ ^ 2 =
        ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, Real.cos (A t s) * Real.cos (B t s) := by
    rw [fresnelGain_div_sq_eq_double_integral β hγ₂]
    have hsplit : ∀ t s : ℝ,
        Real.cos (A t s - B t s) =
          Real.cos (A t s) * Real.cos (B t s) + Real.sin (A t s) * Real.sin (B t s) :=
      fun t s ↦ Real.cos_sub (A t s) (B t s)
    simp_rw [show ∀ t s : ℝ,
      Real.cos (2 * Real.pi * γ₂ ^ 2 * ((t ^ 2 - t) - (s ^ 2 - s)) -
        2 * Real.pi * β * (t - s)) = Real.cos (A t s - B t s) from fun _ _ ↦ rfl, hsplit]
    have hcc : Continuous fun t : ℝ ↦ ∫ s in (0 : ℝ)..1, Real.cos (A t s) * Real.cos (B t s) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (by dsimp only [A, B]; fun_prop) 0 1
    have hss : Continuous fun t : ℝ ↦ ∫ s in (0 : ℝ)..1, Real.sin (A t s) * Real.sin (B t s) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (by dsimp only [A, B]; fun_prop) 0 1
    have hinner : ∀ t : ℝ,
        (∫ s in (0 : ℝ)..1,
            Real.cos (A t s) * Real.cos (B t s) + Real.sin (A t s) * Real.sin (B t s)) =
          (∫ s in (0 : ℝ)..1, Real.cos (A t s) * Real.cos (B t s)) +
            ∫ s in (0 : ℝ)..1, Real.sin (A t s) * Real.sin (B t s) := fun t ↦
      intervalIntegral.integral_add
        ((by dsimp only [A, B]; fun_prop : Continuous fun s : ℝ ↦
          Real.cos (A t s) * Real.cos (B t s)).intervalIntegrable 0 1)
        ((by dsimp only [A, B]; fun_prop : Continuous fun s : ℝ ↦
          Real.sin (A t s) * Real.sin (B t s)).intervalIntegrable 0 1)
    simp_rw [hinner]
    rw [intervalIntegral.integral_add (hcc.intervalIntegrable 0 1) (hss.intervalIntegrable 0 1),
      double_integral_sin_odd_eq_zero β γ₂, add_zero]
  rw [hnb, hwb]
  have hcA : Continuous fun t : ℝ ↦ ∫ s in (0 : ℝ)..1, Real.cos (A t s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by dsimp only [A]; fun_prop) 0 1
  have hcAB : Continuous fun t : ℝ ↦ ∫ s in (0 : ℝ)..1, Real.cos (A t s) * Real.cos (B t s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by dsimp only [A, B]; fun_prop) 0 1
  rw [← intervalIntegral.integral_sub (hcA.intervalIntegrable 0 1) (hcAB.intervalIntegrable 0 1)]
  have hdiff : ∀ t : ℝ,
      (∫ s in (0 : ℝ)..1, Real.cos (A t s)) -
          (∫ s in (0 : ℝ)..1, Real.cos (A t s) * Real.cos (B t s)) =
        ∫ s in (0 : ℝ)..1, Real.cos (A t s) * (1 - Real.cos (B t s)) := by
    intro t
    rw [← intervalIntegral.integral_sub
      ((by dsimp only [A]; fun_prop : Continuous fun s : ℝ ↦ Real.cos (A t s)).intervalIntegrable
        0 1)
      ((by dsimp only [A, B]; fun_prop : Continuous fun s : ℝ ↦
        Real.cos (A t s) * Real.cos (B t s)).intervalIntegrable 0 1)]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  simp_rw [hdiff]
  have hcd : Continuous fun t : ℝ ↦
      ∫ s in (0 : ℝ)..1, Real.cos (A t s) * (1 - Real.cos (B t s)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by dsimp only [A, B]; fun_prop) 0 1
  calc (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, Real.cos (A t s) * (1 - Real.cos (B t s)))
      ≤ ∫ _t in (0 : ℝ)..1, (2 * Real.pi ^ 2 * β ^ 2 : ℝ) := by
        refine intervalIntegral.integral_mono_on zero_le_one (hcd.intervalIntegrable 0 1)
          (intervalIntegrable_const (μ := volume)) fun t ht ↦ ?_
        calc (∫ s in (0 : ℝ)..1, Real.cos (A t s) * (1 - Real.cos (B t s)))
            ≤ ∫ _s in (0 : ℝ)..1, (2 * Real.pi ^ 2 * β ^ 2 : ℝ) := by
              refine intervalIntegral.integral_mono_on zero_le_one
                ((by dsimp only [A, B]; fun_prop : Continuous fun s : ℝ ↦
                  Real.cos (A t s) * (1 - Real.cos (B t s))).intervalIntegrable 0 1)
                (intervalIntegrable_const (μ := volume)) fun s hs ↦ ?_
              have h1 : Real.cos (A t s) * (1 - Real.cos (B t s)) ≤ 1 - Real.cos (B t s) :=
                mul_le_of_le_one_left (sub_nonneg.mpr (Real.cos_le_one _)) (Real.cos_le_one _)
              have h2 : 1 - Real.cos (B t s) ≤ B t s ^ 2 / 2 := by
                linarith [Real.one_sub_sq_div_two_le_cos (x := B t s)]
              have hts : (t - s) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2, hs.1, hs.2]
              have hB : B t s ^ 2 / 2 ≤ 2 * Real.pi ^ 2 * β ^ 2 := by
                dsimp only [B]
                have heq : (2 * Real.pi * β * (t - s)) ^ 2 / 2 =
                    2 * Real.pi ^ 2 * β ^ 2 * (t - s) ^ 2 := by ring
                rw [heq]
                exact mul_le_of_le_one_right (by positivity) hts
              linarith
          _ = 2 * Real.pi ^ 2 * β ^ 2 := by simp
    _ = 2 * Real.pi ^ 2 * β ^ 2 := by simp

private lemma min_sin_le_sin {a x b : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b)
    (hb : b ≤ Real.pi) :
    min (Real.sin a) (Real.sin b) ≤ Real.sin x := by
  rcases le_total x (Real.pi / 2) with hx | hx
  · refine (min_le_left _ _).trans ?_
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith⟩ ⟨by linarith [Real.pi_pos], hx⟩ hax
  · refine (min_le_right _ _).trans ?_
    rw [← Real.sin_pi_sub b, ← Real.sin_pi_sub x]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

private lemma fresnelGainNb_sq_sub_ge_linear {γ₀ γ₁ : ℝ}
    (hγ₀_pos : 0 < γ₀) (hγ₀_lt : γ₀ < Real.sqrt 2)
    (hγ₁_pos : 0 < γ₁) (hγ₁_lt : γ₁ < γ₀)
    (hγ₁_sq_ge : γ₀ ^ 2 / 2 ≤ γ₁ ^ 2) :
    min (Real.sin (Real.pi / 2 * γ₀ ^ 2 / 8)) (Real.sin (Real.pi / 2 * γ₀ ^ 2)) *
        (Real.pi / 2 * (γ₀ ^ 2 - γ₁ ^ 2)) / 32 ≤
      fresnelGainNb γ₁ ^ 2 - fresnelGainNb γ₀ ^ 2 := by
  rw [fresnelGainNb_sq_eq_double_integral, fresnelGainNb_sq_eq_double_integral]
  set k₀ : ℝ := Real.pi / 2 * γ₀ ^ 2
  set k₁ : ℝ := Real.pi / 2 * γ₁ ^ 2
  set m : ℝ := min (Real.sin (k₀ / 8)) (Real.sin k₀)
  have hk₀_pos : 0 < k₀ := by dsimp only [k₀]; positivity
  have hγ₀_sq_lt : γ₀ ^ 2 < 2 := by
    calc γ₀ ^ 2 < Real.sqrt 2 ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg 2]) hγ₀_lt
      _ = 2 := Real.sq_sqrt (by norm_num)
  have hk₀_lt_pi : k₀ < Real.pi := by dsimp only [k₀]; nlinarith [Real.pi_pos]
  have hk₁_pos : 0 < k₁ := by dsimp only [k₁]; positivity
  have hk₁_lt : k₁ < k₀ := by
    have hsq : γ₁ ^ 2 < γ₀ ^ 2 := sq_lt_sq' (by linarith) hγ₁_lt
    dsimp only [k₁, k₀]; nlinarith [Real.pi_pos]
  have hk₁_ge : k₀ / 2 ≤ k₁ := by dsimp only [k₀, k₁]; nlinarith [Real.pi_pos]
  set D : ℝ → ℝ → ℝ := fun t s ↦
    Real.cos (k₁ * (t ^ 2 - s ^ 2)) - Real.cos (k₀ * (t ^ 2 - s ^ 2))
  have hc1 : Continuous fun t : ℝ ↦ ∫ s in (0 : ℝ)..1, Real.cos (k₁ * (t ^ 2 - s ^ 2)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1
  have hc0 : Continuous fun t : ℝ ↦ ∫ s in (0 : ℝ)..1, Real.cos (k₀ * (t ^ 2 - s ^ 2)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1
  rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1) (hc0.intervalIntegrable 0 1)]
  have hsub_in : ∀ t : ℝ,
      (∫ s in (0 : ℝ)..1, Real.cos (k₁ * (t ^ 2 - s ^ 2))) -
          (∫ s in (0 : ℝ)..1, Real.cos (k₀ * (t ^ 2 - s ^ 2))) =
        ∫ s in (0 : ℝ)..1, D t s := fun t ↦ by
    rw [← intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.cos (k₁ * (t ^ 2 - s ^ 2))).intervalIntegrable
        0 1)
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.cos (k₀ * (t ^ 2 - s ^ 2))).intervalIntegrable
        0 1)]
  simp_rw [hsub_in]
  have hD_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ D t s := by
    intro t ht s hs
    dsimp only [D]
    have hcos_abs : ∀ k : ℝ, Real.cos (k * (t ^ 2 - s ^ 2)) = Real.cos (k * |t ^ 2 - s ^ 2|) := by
      intro k
      rcases le_or_gt 0 (t ^ 2 - s ^ 2) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, mul_neg, Real.cos_neg]
    rw [hcos_abs k₁, hcos_abs k₀]
    have ht_sq : 0 ≤ t ^ 2 ∧ t ^ 2 ≤ 1 := ⟨sq_nonneg t, by nlinarith [ht.1, ht.2]⟩
    have hs_sq : 0 ≤ s ^ 2 ∧ s ^ 2 ≤ 1 := ⟨sq_nonneg s, by nlinarith [hs.1, hs.2]⟩
    have habs_le : |t ^ 2 - s ^ 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have habs_nonneg : 0 ≤ |t ^ 2 - s ^ 2| := abs_nonneg _
    have hle : Real.cos (k₀ * |t ^ 2 - s ^ 2|) ≤ Real.cos (k₁ * |t ^ 2 - s ^ 2|) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by positivity, by nlinarith⟩ ⟨by positivity, by nlinarith⟩ (by nlinarith)
    linarith
  have hD_box : ∀ t ∈ Set.Icc (3 / 4 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2),
      m * (k₀ - k₁) / 4 ≤ D t s := by
    intro t ht s hs
    dsimp only [D]
    set u : ℝ := t ^ 2 - s ^ 2
    have hu_lo : 1 / 4 ≤ u := by dsimp only [u]; nlinarith [ht.1, ht.2, hs.1, hs.2]
    have hu_hi : u ≤ 1 := by dsimp only [u]; nlinarith [ht.1, ht.2, sq_nonneg s]
    have hftc : Real.cos (k₁ * u) - Real.cos (k₀ * u) = ∫ x in (k₁ * u)..(k₀ * u), Real.sin x :=
      (integral_sin (a := k₁ * u) (b := k₀ * u)).symm
    rw [hftc]
    have hle_ab : k₁ * u ≤ k₀ * u := by nlinarith
    have hge_int :
        (∫ _x in (k₁ * u)..(k₀ * u), m) ≤ ∫ x in (k₁ * u)..(k₀ * u), Real.sin x := by
      refine intervalIntegral.integral_mono_on hle_ab (intervalIntegrable_const (μ := volume))
        (Real.continuous_sin.intervalIntegrable _ _) fun x hx ↦ ?_
      exact min_sin_le_sin (by positivity) (by nlinarith [hx.1]) (by nlinarith [hx.2]) hk₀_lt_pi.le
    rw [intervalIntegral.integral_const, smul_eq_mul] at hge_int
    have hm_pos : 0 < m :=
      lt_min (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
        (Real.sin_pos_of_pos_of_lt_pi hk₀_pos hk₀_lt_pi)
    have hmk_pos : 0 < m * (k₀ - k₁) := mul_pos hm_pos (sub_pos.mpr hk₁_lt)
    have hdiff_eq : (k₀ * u - k₁ * u) * m = m * (k₀ - k₁) * u := by ring
    rw [hdiff_eq] at hge_int
    have hmul : m * (k₀ - k₁) * (1 / 4) ≤ m * (k₀ - k₁) * u :=
      mul_le_mul_of_nonneg_left hu_lo hmk_pos.le
    linarith
  set F : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..1, D t s
  have hF_cont : Continuous F :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by dsimp only [D]; fun_prop) 0 1
  have hF_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ F t := fun t ht ↦
    intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ hD_nonneg t ht s hs
  have hF_box : ∀ t ∈ Set.Icc (3 / 4 : ℝ) 1, m * (k₀ - k₁) / 8 ≤ F t := by
    intro t ht
    dsimp only [F]
    have hD_int (a b : ℝ) : IntervalIntegrable (fun s : ℝ ↦ D t s) volume a b :=
      (by dsimp only [D]; fun_prop : Continuous fun s : ℝ ↦ D t s).intervalIntegrable a b
    rw [← intervalIntegral.integral_add_adjacent_intervals (hD_int 0 (1 / 2)) (hD_int (1 / 2) 1)]
    have h1 : m * (k₀ - k₁) / 8 ≤ ∫ s in (0 : ℝ)..(1 / 2), D t s := by
      calc m * (k₀ - k₁) / 8
          = ∫ _s in (0 : ℝ)..(1 / 2), m * (k₀ - k₁) / 4 := by simp; ring
        _ ≤ ∫ s in (0 : ℝ)..(1 / 2), D t s :=
            intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_const (μ := volume))
              (hD_int 0 (1 / 2)) (hD_box t ht)
    have h2 : 0 ≤ ∫ s in (1 / 2 : ℝ)..1, D t s :=
      intervalIntegral.integral_nonneg (by norm_num) fun s hs ↦
        hD_nonneg t ⟨by linarith [ht.1], ht.2⟩ s ⟨by linarith [hs.1], hs.2⟩
    linarith
  change m * (Real.pi / 2 * (γ₀ ^ 2 - γ₁ ^ 2)) / 32 ≤ ∫ t in (0 : ℝ)..1, F t
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hF_cont.intervalIntegrable 0 (3 / 4)) (hF_cont.intervalIntegrable (3 / 4) 1)]
  have hlow : 0 ≤ ∫ t in (0 : ℝ)..(3 / 4), F t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦
      hF_nonneg t ⟨ht.1, by linarith [ht.2]⟩
  have hhigh : m * (k₀ - k₁) / 32 ≤ ∫ t in (3 / 4 : ℝ)..1, F t := by
    calc m * (k₀ - k₁) / 32
        = ∫ _t in (3 / 4 : ℝ)..1, m * (k₀ - k₁) / 8 := by simp; ring
      _ ≤ ∫ t in (3 / 4 : ℝ)..1, F t :=
          intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_const (μ := volume))
            (hF_cont.intervalIntegrable (3 / 4) 1) hF_box
  have hk_diff : k₀ - k₁ = Real.pi / 2 * (γ₀ ^ 2 - γ₁ ^ 2) := by dsimp only [k₀, k₁]; ring
  rw [hk_diff] at hhigh
  linarith

private lemma normDist_mem_bandSet_of_gain_margin {f fc c L θ γ₀ γ₁ : ℝ}
    (hfc : 0 < fc) (hc : 0 < c) (hL : 0 < L) (hcos : Real.cos θ ≠ 0)
    (hf1 : 0 < 1 + normFreq f fc) (hγ₁_pos : 0 < γ₁) (hγ₁_le : γ₁ ≤ Real.sqrt 2)
    (hmargin : 2 * Real.pi ^ 2 * (normFreq f fc * (L / wavelength c fc) * Real.sin θ) ^ 2 ≤
      fresnelGainNb γ₁ ^ 2 - fresnelGainNb γ₀ ^ 2) :
    normDistOfGamma2 (normFreq f fc) γ₁ (L / wavelength c fc) θ * wavelength c fc ∈
      bandSet f fc c (fresnelGainNb γ₀) L θ := by
  have hlam : 0 < wavelength c fc := by rw [wavelength_apply]; positivity
  set Lbar : ℝ := L / wavelength c fc
  have hLbar : 0 < Lbar := div_pos hL hlam
  rw [mem_bandSet_iff]
  refine ⟨by rw [normDistOfGamma2_apply]; positivity, fun γ₂ hγ₂ hle ↦ ?_⟩
  rw [mul_div_cancel_right₀ _ hlam.ne', normDistOfGamma2_apply, normDistOfGamma2_apply] at hle
  have hnum_pos : 0 < Lbar ^ 2 * Real.cos θ ^ 2 * (1 + normFreq f fc) := by
    have hcos_sq : 0 < Real.cos θ ^ 2 := sq_pos_of_ne_zero hcos
    positivity
  have hγ₂_sq_le : γ₂ ^ 2 ≤ γ₁ ^ 2 := by
    have h1 := (div_le_div_iff₀ (by positivity) (by positivity)).mp hle
    have h2 : Lbar ^ 2 * Real.cos θ ^ 2 * (1 + normFreq f fc) * (2 * γ₂ ^ 2) ≤
        Lbar ^ 2 * Real.cos θ ^ 2 * (1 + normFreq f fc) * (2 * γ₁ ^ 2) := h1
    have h3 : 2 * γ₂ ^ 2 ≤ 2 * γ₁ ^ 2 := le_of_mul_le_mul_left h2 hnum_pos
    linarith
  have habs_le : |γ₂| ≤ γ₁ := by
    have hsq : |γ₂| ^ 2 ≤ γ₁ ^ 2 := by rwa [sq_abs]
    exact (sq_le_sq₀ (abs_nonneg γ₂) hγ₁_pos.le).mp hsq
  have hnb_mono : fresnelGainNb γ₁ ≤ fresnelGainNb γ₂ := by
    have h1 : fresnelGainNb γ₁ ≤ fresnelGainNb |γ₂| :=
      strictAntiOn_fresnelGainNb.antitoneOn
        ⟨abs_nonneg γ₂, habs_le.trans hγ₁_le⟩ ⟨hγ₁_pos.le, hγ₁_le⟩ habs_le
    rcases le_or_gt 0 γ₂ with hnn | hneg
    · rwa [abs_of_nonneg hnn] at h1
    · rw [abs_of_neg hneg, ← fresnelGain_zero_left (-γ₂), fresnelGain_neg_right,
        fresnelGain_zero_left] at h1
      exact h1
  have hnn1 : 0 ≤ fresnelGainNb γ₁ := by
    rw [← fresnelGain_zero_left]; exact fresnelGain_nonneg 0 _
  have hnn2 : 0 ≤ fresnelGainNb γ₂ := by
    rw [← fresnelGain_zero_left]; exact fresnelGain_nonneg 0 _
  have hnb_sq : fresnelGainNb γ₁ ^ 2 ≤ fresnelGainNb γ₂ ^ 2 :=
    (sq_le_sq₀ hnn1 hnn2).mpr hnb_mono
  set β : ℝ := normFreq f fc * Lbar * Real.sin θ
  have hquad := fresnelGainNb_sq_sub_fresnelGain_div_sq_le β hγ₂
  have harg : -normFreq f fc * (L / wavelength c fc) * Real.sin θ / γ₂ = -β / γ₂ := by
    dsimp only [β, Lbar]; ring
  rw [harg]
  have hsq_ge : fresnelGainNb γ₀ ^ 2 ≤ fresnelGain (-β / γ₂) γ₂ ^ 2 := by
    dsimp only [β, Lbar] at hquad
    linarith
  have hnn0 : 0 ≤ fresnelGainNb γ₀ := by
    rw [← fresnelGain_zero_left]; exact fresnelGain_nonneg 0 _
  exact (sq_le_sq₀ hnn0 (fresnelGain_nonneg _ _)).mp hsq_ge

/-- **Non-endfire counterexample to the minimum-at-$f_{\mathrm{c}}$ claim**: for **every**
physical system ($f_{\mathrm{c}} > 0, c > 0, L > 0$), **every** non-endfire angle $\theta$
($\cos \theta \ne 0$), and **every** narrowband threshold $\tau =
\mathcal{G}^{\mathrm{nb}}(\gamma_0)$
with $\gamma_0 \in (0, \sqrt{2})$, there exists a negative baseband offset $f \in (-f_{\mathrm{c}},
0)$
such that
$\mathsf{BAND}(f, f_{\mathrm{c}}, c, \mathcal{G}^{\mathrm{nb}}(\gamma_0), L, \theta) <
\mathsf{BAND}(0, f_{\mathrm{c}}, c, \mathcal{G}^{\mathrm{nb}}(\gamma_0), L, \theta)$. -/
theorem exists_neg_freq_bandDist_lt_of_fresnelGainNb {fc c L γ₀ : ℝ}
    (hfc : 0 < fc) (hc : 0 < c) (hL : 0 < L) {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (hγ₀_pos : 0 < γ₀) (hγ₀_lt : γ₀ < Real.sqrt 2) :
    ∃ f : ℝ, -fc < f ∧ f < 0 ∧
      bandDist f fc c (fresnelGainNb γ₀) L θ < bandDist 0 fc c (fresnelGainNb γ₀) L θ := by
  have hlam : 0 < wavelength c fc := by rw [wavelength_apply]; positivity
  set Lbar : ℝ := L / wavelength c fc
  have hLbar : 0 < Lbar := div_pos hL hlam
  set k₀ : ℝ := Real.pi / 2 * γ₀ ^ 2
  have hk₀_pos : 0 < k₀ := by dsimp only [k₀]; positivity
  have hγ₀_sq_lt : γ₀ ^ 2 < 2 := by
    calc γ₀ ^ 2 < Real.sqrt 2 ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg 2]) hγ₀_lt
      _ = 2 := Real.sq_sqrt (by norm_num)
  have hk₀_lt_pi : k₀ < Real.pi := by dsimp only [k₀]; nlinarith [Real.pi_pos]
  set m : ℝ := min (Real.sin (k₀ / 8)) (Real.sin k₀)
  have hm_pos : 0 < m :=
    lt_min (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      (Real.sin_pos_of_pos_of_lt_pi hk₀_pos hk₀_lt_pi)
  set c₁ : ℝ := m * k₀ / 64
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  set C₂ : ℝ := 2 * Real.pi ^ 2 * (Lbar * Real.sin θ) ^ 2
  have hC₂_nonneg : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  set ε : ℝ := min (1 / 2) (c₁ / (C₂ + 1))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hc₁_pos (by linarith))
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le_ratio : ε ≤ c₁ / (C₂ + 1) := min_le_right _ _
  have hquad_le_lin : C₂ * ε ^ 2 ≤ c₁ * ε := by
    have h1 : ε * (C₂ + 1) ≤ c₁ := (le_div_iff₀ (by linarith)).mp hε_le_ratio
    have h2 : C₂ * ε ≤ c₁ := by linarith
    have h3 : C₂ * ε * ε ≤ c₁ * ε := mul_le_mul_of_nonneg_right h2 hε_pos.le
    linarith [show C₂ * ε ^ 2 = C₂ * ε * ε by ring]
  set f : ℝ := -ε * fc
  have hf_low : -fc < f := by
    dsimp only [f]; linarith [mul_lt_mul_of_pos_right (by linarith : ε < 1) hfc]
  have hf_neg : f < 0 := by dsimp only [f]; linarith [mul_pos hε_pos hfc]
  refine ⟨f, hf_low, hf_neg, ?_⟩
  have hfbar : normFreq f fc = -ε := by
    dsimp only [f]; rw [normFreq_apply]; field_simp [hfc.ne']
  set γ₁ : ℝ := γ₀ * Real.sqrt (1 - ε / 2)
  have h1e2_pos : 0 < 1 - ε / 2 := by linarith
  have hγ₁_pos : 0 < γ₁ := mul_pos hγ₀_pos (Real.sqrt_pos.mpr h1e2_pos)
  have hγ₁_sq : γ₁ ^ 2 = γ₀ ^ 2 * (1 - ε / 2) := by
    dsimp only [γ₁]; rw [mul_pow, Real.sq_sqrt h1e2_pos.le]
  have hγ₁_lt : γ₁ < γ₀ := by
    have hsq : γ₁ ^ 2 < γ₀ ^ 2 := by
      rw [hγ₁_sq]
      linarith [mul_lt_mul_of_pos_left (by linarith : 1 - ε / 2 < 1) (sq_pos_of_pos hγ₀_pos)]
    exact (sq_lt_sq₀ hγ₁_pos.le hγ₀_pos.le).mp hsq
  have hγ₁_sq_ge : γ₀ ^ 2 / 2 ≤ γ₁ ^ 2 := by
    rw [hγ₁_sq]
    linarith [mul_le_mul_of_nonneg_left (by linarith : (1 / 2 : ℝ) ≤ 1 - ε / 2)
      (sq_nonneg γ₀)]
  have hlin_gain : c₁ * ε ≤ fresnelGainNb γ₁ ^ 2 - fresnelGainNb γ₀ ^ 2 := by
    have h := fresnelGainNb_sq_sub_ge_linear hγ₀_pos hγ₀_lt hγ₁_pos hγ₁_lt hγ₁_sq_ge
    have heq :
        min (Real.sin (Real.pi / 2 * γ₀ ^ 2 / 8)) (Real.sin (Real.pi / 2 * γ₀ ^ 2)) *
            (Real.pi / 2 * (γ₀ ^ 2 - γ₁ ^ 2)) / 32 = c₁ * ε := by
      rw [hγ₁_sq]; dsimp only [c₁, m, k₀]; ring
    linarith
  have hmargin : 2 * Real.pi ^ 2 * (normFreq f fc * (L / wavelength c fc) * Real.sin θ) ^ 2 ≤
      fresnelGainNb γ₁ ^ 2 - fresnelGainNb γ₀ ^ 2 := by
    have hβ_sq : 2 * Real.pi ^ 2 * (normFreq f fc * (L / wavelength c fc) * Real.sin θ) ^ 2 =
        C₂ * ε ^ 2 := by
      rw [hfbar]; dsimp only [C₂, Lbar]; ring
    linarith
  have hr'_mem := normDist_mem_bandSet_of_gain_margin hfc hc hL hcos (by rw [hfbar]; linarith)
    hγ₁_pos (hγ₁_lt.le.trans hγ₀_lt.le) hmargin
  have hband_le : bandDist f fc c (fresnelGainNb γ₀) L θ ≤
      normDistOfGamma2 (normFreq f fc) γ₁ Lbar θ * wavelength c fc := by
    rw [bandDist_def]
    exact csInf_le (bddBelow_bandSet f fc c (fresnelGainNb γ₀) L θ) hr'_mem
  have hr'_lt : normDistOfGamma2 (normFreq f fc) γ₁ Lbar θ * wavelength c fc <
      bandDist 0 fc c (fresnelGainNb γ₀) L θ := by
    rw [bandDist_narrowband_fresnelGainNb hfc hc hL hγ₀_pos hγ₀_lt θ, hfbar,
      normDistOfGamma2_apply, normDistOfGamma2_apply, hγ₁_sq]
    have hcos_sq : 0 < Real.cos θ ^ 2 := sq_pos_of_ne_zero hcos
    have hbase_pos : 0 < Lbar ^ 2 * Real.cos θ ^ 2 / (2 * γ₀ ^ 2) * wavelength c fc := by
      positivity
    have hfrac_lt : (1 + -ε) / (1 - ε / 2) < 1 := by
      rw [div_lt_one h1e2_pos]; linarith
    have h1 :
        Lbar ^ 2 * Real.cos θ ^ 2 * (1 + -ε) / (2 * (γ₀ ^ 2 * (1 - ε / 2))) * wavelength c fc =
          (1 + -ε) / (1 - ε / 2) *
            (Lbar ^ 2 * Real.cos θ ^ 2 / (2 * γ₀ ^ 2) * wavelength c fc) := by
      have hsub :
          (1 + -ε) / (1 - ε / 2) * (Lbar ^ 2 * Real.cos θ ^ 2 / (2 * γ₀ ^ 2)) =
            Lbar ^ 2 * Real.cos θ ^ 2 * (1 + -ε) / (2 * (γ₀ ^ 2 * (1 - ε / 2))) := by
        rw [div_mul_div_comm]
        congr 1 <;> ring
      rw [← mul_assoc ((1 + -ε) / (1 - ε / 2)), hsub]
    have h2 :
        Lbar ^ 2 * Real.cos θ ^ 2 * (1 + 0) / (2 * γ₀ ^ 2) * wavelength c fc =
          Lbar ^ 2 * Real.cos θ ^ 2 / (2 * γ₀ ^ 2) * wavelength c fc := by ring
    dsimp only [Lbar] at h1 h2 hbase_pos ⊢
    rw [h1, h2]
    exact (mul_lt_iff_lt_one_left hbase_pos).mpr hfrac_lt
  exact lt_of_le_of_lt hband_le hr'_lt

/-- Off-broadside counterexample at the $0.95$ ($-0.2\text{ dB}$) effective-Rayleigh threshold
used in Fig. 5: for **every** non-endfire angle $\theta$ ($\cos \theta \ne 0$), there exists
$f \in (-f_{\mathrm{c}}, 0)$ with
$\mathsf{BAND}(f, f_{\mathrm{c}}, c, 0.95, L, \theta) <
\mathsf{BAND}(0, f_{\mathrm{c}}, c, 0.95, L, \theta)$. -/
theorem exists_neg_freq_bandDist_lt_erd {fc c L : ℝ}
    (hfc : 0 < fc) (hc : 0 < c) (hL : 0 < L) {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    ∃ f : ℝ, -fc < f ∧ f < 0 ∧
      bandDist f fc c (95 / 100) L θ < bandDist 0 fc c (95 / 100) L θ := by
  rw [← fresnelGainNb_gamma2Erd]
  exact exists_neg_freq_bandDist_lt_of_fresnelGainNb hfc hc hL hcos
    gamma2Erd_pos gamma2Erd_lt_sqrt_two

/-- Concrete Fig. 5 specialization ($\theta = 60^\circ = \pi / 3$, $\tau = 0.95$): even at the
paper's own Fig. 5 steering angle and threshold, $\mathsf{BAND}$ fails to attain a minimum at
$f = 0$ ($f_{\mathrm{c}}$). -/
theorem exists_neg_freq_bandDist_lt_erd_pi_div_three {fc c L : ℝ}
    (hfc : 0 < fc) (hc : 0 < c) (hL : 0 < L) :
    ∃ f : ℝ, -fc < f ∧ f < 0 ∧
      bandDist f fc c (95 / 100) L (Real.pi / 3) <
        bandDist 0 fc c (95 / 100) L (Real.pi / 3) :=
  exists_neg_freq_bandDist_lt_erd hfc hc hL (by rw [Real.cos_pi_div_three]; norm_num)

end Papers.arxiv_2206_14323
