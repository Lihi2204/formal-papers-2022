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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Papers.arxiv_2206_14323.FresnelGain

import PaperLib.Analysis.SpecialFunctions.Sinc

/-!
# Far-Field Sinc Limit, Endfire Asymptotics, and Stationary-Phase Confinement

This module formalizes the asymptotic and decay properties of the continuum Fresnel beamforming
gain $\mathcal{G}(\gamma_1, \gamma_2)$ from Section III and Section IV of Deshpande et al.,
*A wideband generalization of the near-field region for extremely large phased-arrays*
(`arXiv:2206.14323v1`), including the far-field sinc limit along constant beam-squint hyperbolas,
the endfire ($\cos \theta = 0$) fixed-aperture continuum limit, van der Corput /
integration-by-parts stationary-phase bounds, narrowband decay at infinity, and hyperbolic
confinement of $|\gamma_1 \gamma_2|$ on positive gain superlevel sets.

## Main declarations

* `tendsto_fresnelGain_div_zero_punctured`, `tendsto_fresnelGain_zero_right`: far-field limit
  $\lim_{\gamma_2 \to 0^+} \mathcal{G}(-\beta / \gamma_2, \gamma_2) = |\mathrm{sinc}(\pi \beta)|$.
* `tendsto_gainNfWbApprox_of_cos_eq_zero`: endfire ($\cos \theta = 0$) continuum limit of
  $\mu_{\mathrm{nf,wb}}^{\mathrm{approx}}(N, \bar{L}/N, \bar{r}, \theta, \bar{f})$.
* `norm_integral_cexp_pi_div_two_sq_le`, `fresnelGain_le_inv_pi_mul_sub`,
  `fresnelGain_le_two_div_abs`, `tendsto_fresnelGainNb_atTop`: stationary-phase and global decay
  bounds on $\mathcal{G}$ and $\mathcal{G}^{\mathrm{nb}}$.
* `abs_mul_le_of_le_fresnelGain`: hyperbolic confinement $|\gamma_1 \gamma_2| \le
  \frac{4}{\tau^2} + \frac{1}{\pi \tau}$ whenever $\mathcal{G}(\gamma_1, \gamma_2) \ge \tau > 0$.
* `continuous_fresnelGainNb`, `fresnelGainNb_sq_eq_double_integral`, `strictAntiOn_fresnelGainNb`:
  narrowband double-integral representation and strict antitonicity on $[0, \sqrt{2}]$.

## Source correspondence

* `main_Nitish_ieee_wcl_v10_sc.tex` (`arXiv:2206.14323v1`):
  - Section III (`Beamforming gain analysis`, Figs. 1–2 decay and narrowband monotonicity,
    `L697-742`): `tendsto_fresnelGain_div_zero_punctured`, `tendsto_fresnelGain_zero_right`,
    `tendsto_gainNfWbApprox_of_cos_eq_zero`, `norm_integral_cexp_pi_div_two_sq_le`,
    `fresnelGain_le_inv_pi_mul_sub`, `fresnelGain_le_two_div_abs`, `tendsto_fresnelGainNb_atTop`,
    `continuous_fresnelGainNb`, `fresnelGainNb_sq_eq_double_integral`, `strictAntiOn_fresnelGainNb`.
  - Section IV-A (`Aperture-bandwidth product`, Fig. 3 hyperbolic upper bound, `L760-767`):
    `abs_mul_le_of_le_fresnelGain`.

## Formalization Notes

None for these asymptotic and monotonicity results.
-/

public section

namespace Papers.arxiv_2206_14323

open Complex Filter MeasureTheory Real Set
open scoped Topology

/-! ### 4. Far-Field Sinc Limit and Endfire Specialization -/

private lemma norm_integral_cexp_two_pi_I_mul_eq_abs_sinc (β : ℝ) :
    ‖∫ t in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (((β * t : ℝ)) : ℂ))‖ =
      |Real.sinc (Real.pi * β)| := by
  by_cases hβ : β = 0
  · subst hβ
    simp
  · have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
    have hc : 2 * Real.pi * Complex.I * (β : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hβ]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt
          (fun s : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (((β * s : ℝ)) : ℂ)) /
            (2 * Real.pi * Complex.I * (β : ℂ)))
          (Complex.exp (2 * Real.pi * Complex.I * (((β * t : ℝ)) : ℂ))) t := by
      intro t _
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * Complex.I * (((β * s : ℝ)) : ℂ))
          (2 * Real.pi * Complex.I * (β : ℂ)) t := by
        have h1 : (fun s : ℝ ↦ 2 * Real.pi * Complex.I * (((β * s : ℝ)) : ℂ)) =
            fun s : ℝ ↦ (2 * Real.pi * Complex.I * (β : ℂ)) * (s : ℂ) := by
          ext s; push_cast; ring
        rw [h1]
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
          (2 * Real.pi * Complex.I * (β : ℂ))
      refine ((hlin.cexp).div_const (2 * Real.pi * Complex.I * (β : ℂ))).congr_deriv ?_
      exact mul_div_cancel_right₀ _ hc
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (((β * t : ℝ)) : ℂ))) volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (((β * t : ℝ)) : ℂ))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one, ← sub_div, norm_div]
    set u : ℝ := Real.pi * β
    have hnum :
        ‖Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) - 1‖ =
          2 * |Real.sin u| := by
      have harg : 2 * Real.pi * Complex.I * (β : ℂ) = (((2 * u : ℝ) : ℂ) * Complex.I) := by
        dsimp only [u]; push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hsq :
          ‖(Real.cos (2 * u) : ℂ) + (Real.sin (2 * u) : ℂ) * Complex.I - 1‖ ^ 2 =
            (2 * |Real.sin u|) ^ 2 := by
        have hre : ((Real.cos (2 * u) : ℂ) + (Real.sin (2 * u) : ℂ) * Complex.I - 1).re =
            Real.cos (2 * u) - 1 := by
          simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, Complex.one_re]
          ring
        have him : ((Real.cos (2 * u) : ℂ) + (Real.sin (2 * u) : ℂ) * Complex.I - 1).im =
            Real.sin (2 * u) := by
          simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
            Complex.I_re, mul_zero, Complex.ofReal_re, Complex.I_im, mul_one, zero_add,
            Complex.one_im, sub_zero]
          ring
        rw [Complex.sq_norm, Complex.normSq_apply, hre, him, Real.cos_two_mul', Real.sin_two_mul]
        nlinarith [Real.sin_sq_add_cos_sq u, sq_abs (Real.sin u)]
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by simpa using hsq)
    have hden : ‖2 * (Real.pi : ℂ) * Complex.I * (β : ℂ)‖ = 2 * |u| := by
      dsimp only [u]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_one,
        abs_of_pos Real.pi_pos, abs_mul, abs_of_pos Real.pi_pos]
      ring
    have hu_ne : u ≠ 0 := mul_ne_zero Real.pi_ne_zero hβ
    rw [hnum, hden, Real.sinc_of_ne_zero hu_ne, abs_div]
    have habs_u : |u| ≠ 0 := abs_ne_zero.mpr hu_ne
    field_simp [habs_u]

/-- **Far-field limit of $\mathcal{G}$ along constant beam-squint hyperbolas**: as $\gamma_2 \to 0$
through nonzero values ($r \to \infty$), $\mathcal{G}(-\beta / \gamma_2, \gamma_2)$ converges to
the continuum far-field sinc pattern $|\mathrm{sinc}(\pi \beta)|$. -/
theorem tendsto_fresnelGain_div_zero_punctured (β : ℝ) :
    Tendsto (fun γ₂ : ℝ ↦ fresnelGain (-β / γ₂) γ₂) (𝓝[≠] 0)
      (𝓝 |Real.sinc (Real.pi * β)|) := by
  set F : ℝ → ℝ := fun γ₂ ↦
    ‖∫ t in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I *
        ((((-β - γ₂ ^ 2) * t + γ₂ ^ 2 * t ^ 2 : ℝ)) : ℂ))‖
  have hcont_F : Continuous F := by
    dsimp only [F]
    refine Continuous.norm ?_
    have hc : Continuous fun p : ℝ × ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I *
          ((((-β - p.1 ^ 2) * p.2 + p.1 ^ 2 * p.2 ^ 2 : ℝ)) : ℂ)) := by fun_prop
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1
  have hF0 : F 0 = |Real.sinc (Real.pi * β)| := by
    dsimp only [F]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, zero_mul,
      add_zero]
    rw [norm_integral_cexp_two_pi_I_mul_eq_abs_sinc (-β), mul_neg, Real.sinc_neg]
  have heq : F =ᶠ[𝓝[≠] 0] (fun γ₂ : ℝ ↦ fresnelGain (-β / γ₂) γ₂) := by
    filter_upwards [self_mem_nhdsWithin] with γ₂ hγ₂
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hγ₂
    rw [fresnelGain_eq_norm_expanded_integral, div_mul_cancel₀ _ hγ₂]
  have hlim : Tendsto F (𝓝[≠] 0) (𝓝 |Real.sinc (Real.pi * β)|) := by
    rw [← hF0]
    exact (hcont_F.tendsto 0).mono_left nhdsWithin_le_nhds
  exact hlim.congr' heq

/-- Right-hand far-field limit $\lim_{\gamma_2 \to 0^+} \mathcal{G}(-\beta / \gamma_2, \gamma_2)
= |\mathrm{sinc}(\pi \beta)|$. -/
theorem tendsto_fresnelGain_zero_right (β : ℝ) :
    Tendsto (fun γ₂ : ℝ ↦ fresnelGain (-β / γ₂) γ₂) (𝓝[>] 0)
      (𝓝 |Real.sinc (Real.pi * β)|) :=
  (tendsto_fresnelGain_div_zero_punctured β).mono_left
    (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)

/-- **Endfire continuum limit ($\cos \theta = 0$)**: when $\cos \theta = 0$, the near-field
quadratic phase $\phi_{\mathrm{nf}}$ vanishes identically and the fixed-aperture limit of
$\mu_{\mathrm{nf,wb}}^{\mathrm{approx}}(N, \bar{L}/N, \bar{r}, \theta, \bar{f})$ equals the
pure wideband sinc factor $|\mathrm{sinc}(\pi \bar{f} \bar{L} \sin \theta)|$. -/
theorem tendsto_gainNfWbApprox_of_cos_eq_zero {Lbar rbar θ fbar : ℝ} (hcos : Real.cos θ = 0) :
    Tendsto (fun N : ℕ ↦ gainNfWbApprox N (Lbar / (N : ℝ)) rbar θ fbar) atTop
      (𝓝 |Real.sinc (Real.pi * (fbar * Lbar * Real.sin θ))|) := by
  set β : ℝ := -fbar * Lbar * Real.sin θ
  set Llim : ℝ := |Real.sinc (Real.pi * (fbar * Lbar * Real.sin θ))|
  have hbound : ∀ {N : ℕ}, 0 < N →
      |gainNfWbApprox N (Lbar / (N : ℝ)) rbar θ fbar - Llim| ≤
        2 * Real.pi * |fbar * Lbar * Real.sin θ| / (N : ℝ) := by
    intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    have hdisc :
        gainNfWbApprox N (Lbar / (N : ℝ)) rbar θ fbar =
          ‖((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N,
            Complex.exp (2 * Real.pi * Complex.I * (((β * ((k : ℝ) / (N : ℝ)) : ℝ)) : ℂ))‖ := by
      rw [gainNfWbApprox_def, Fin.sum_univ_eq_sum_range
        (fun k : ℕ ↦ Complex.exp (2 * Real.pi * Complex.I *
          ((phaseWb (Lbar / (N : ℝ)) θ fbar k +
            phaseNf N (Lbar / (N : ℝ)) rbar θ fbar k : ℝ) : ℂ))) N]
      congr 2
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hreal :
          phaseWb (Lbar / (N : ℝ)) θ fbar k + phaseNf N (Lbar / (N : ℝ)) rbar θ fbar k =
            β * ((k : ℝ) / (N : ℝ)) := by
        dsimp only [β]
        rw [phaseWb_apply, phaseNf_apply, hcos]
        field_simp [hN_ne]
        ring
      rw [hreal]
    have hsinc :
        Llim =
          ‖∫ t in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (((β * t : ℝ)) : ℂ))‖ := by
      dsimp only [Llim]
      rw [norm_integral_cexp_two_pi_I_mul_eq_abs_sinc]
      dsimp only [β]
      rw [show Real.pi * (-fbar * Lbar * Real.sin θ) =
        -(Real.pi * (fbar * Lbar * Real.sin θ)) by ring, Real.sinc_neg]
    rw [hdisc, hsinc]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    set fc_int : ℝ → ℂ := fun t ↦ Complex.exp (2 * Real.pi * Complex.I * (((β * t : ℝ)) : ℂ))
    have hcont_fc : Continuous fc_int := by dsimp only [fc_int]; fun_prop
    have hpart :
        ∫ t in (0 : ℝ)..1, fc_int t =
          ∑ k ∈ Finset.range N,
            ∫ t in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)), fc_int t := by
      have hadj := intervalIntegral.sum_integral_adjacent_intervals
        (f := fc_int) (μ := volume) (a := fun k : ℕ ↦ (k : ℝ) / (N : ℝ)) (n := N)
        (fun k _ ↦ hcont_fc.intervalIntegrable _ _)
      simpa [div_self hN_ne] using hadj.symm
    have hconst_int : ∀ k : ℕ,
        ((N : ℂ)⁻¹) * Complex.exp (2 * Real.pi * Complex.I *
            (((β * ((k : ℝ) / (N : ℝ)) : ℝ)) : ℂ)) =
          ∫ _t in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)),
            Complex.exp (2 * Real.pi * Complex.I * (((β * ((k : ℝ) / (N : ℝ)) : ℝ)) : ℂ)) := by
      intro k
      rw [intervalIntegral.integral_const, Complex.real_smul]
      congr 1; push_cast; field_simp [hN_ne]; ring
    have hsum_eq :
        ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N,
            Complex.exp (2 * Real.pi * Complex.I * (((β * ((k : ℝ) / (N : ℝ)) : ℝ)) : ℂ)) =
          ∑ k ∈ Finset.range N,
            ∫ _t in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)),
              Complex.exp (2 * Real.pi * Complex.I * (((β * ((k : ℝ) / (N : ℝ)) : ℝ)) : ℂ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ hconst_int k
    rw [hsum_eq, hpart, ← Finset.sum_sub_distrib]
    set Bnd : ℝ := 2 * Real.pi * |fbar * Lbar * Real.sin θ| / (N : ℝ)
    have hsub_le : ∀ k ∈ Finset.range N,
        ‖(∫ _t in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)),
            Complex.exp (2 * Real.pi * Complex.I * (((β * ((k : ℝ) / (N : ℝ)) : ℝ)) : ℂ))) -
          (∫ t in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)), fc_int t)‖ ≤
          Bnd / (N : ℝ) := by
      intro k hk
      have hab : (k : ℝ) / (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) := by
        gcongr; exact Nat.le_succ k
      rw [← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        (hcont_fc.intervalIntegrable _ _)]
      have hpt_le : ∀ t ∈ Set.uIoc ((k : ℝ) / (N : ℝ)) (((k + 1 : ℕ) : ℝ) / (N : ℝ)),
          ‖Complex.exp (2 * Real.pi * Complex.I * (((β * ((k : ℝ) / (N : ℝ)) : ℝ)) : ℂ)) -
            fc_int t‖ ≤ Bnd := by
        intro t ht
        rw [Set.uIoc_of_le hab] at ht
        dsimp only [fc_int, Bnd]
        refine (norm_exp_two_pi_I_sub_le (β * ((k : ℝ) / (N : ℝ))) (β * t)).trans ?_
        rw [mul_div_assoc]
        gcongr
        have htk_le : |((k : ℝ) / (N : ℝ)) - t| ≤ 1 / (N : ℝ) := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
          have h2 := ht.2
          push_cast at h2
          linarith [show ((k : ℝ) + 1) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) by
            field_simp [hN_ne]; ring]
        have habs_b : |β| = |fbar * Lbar * Real.sin θ| := by
          dsimp only [β]
          rw [show -fbar * Lbar * Real.sin θ = -(fbar * Lbar * Real.sin θ) by ring, abs_neg]
        rw [show β * ((k : ℝ) / (N : ℝ)) - β * t = β * (((k : ℝ) / (N : ℝ)) - t) by ring,
          abs_mul, habs_b]
        calc |fbar * Lbar * Real.sin θ| * |(k : ℝ) / (N : ℝ) - t|
            ≤ |fbar * Lbar * Real.sin θ| * (1 / (N : ℝ)) := by gcongr
          _ = |fbar * Lbar * Real.sin θ| / (N : ℝ) := mul_one_div _ _
      refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt_le).trans ?_
      have hlen : |(((k + 1 : ℕ) : ℝ) / (N : ℝ)) - (k : ℝ) / (N : ℝ)| = 1 / (N : ℝ) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hab)]
        push_cast; field_simp [hN_ne]; ring
      rw [hlen, mul_one_div]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range N, ‖_‖
        ≤ ∑ _k ∈ Finset.range N, Bnd / (N : ℝ) := Finset.sum_le_sum hsub_le
      _ = (N : ℝ) * (Bnd / (N : ℝ)) := by simp
      _ = Bnd := mul_div_cancel₀ _ hN_ne
  set C : ℝ := 2 * Real.pi * |fbar * Lbar * Real.sin θ|
  have hzero : Tendsto (fun N : ℕ ↦ C / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hzero ε hε), eventually_gt_atTop 0] with N hN_eps hN_pos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (div_nonneg (by dsimp only [C]; positivity) (Nat.cast_nonneg N))] at hN_eps
  rw [Real.dist_eq]
  exact (hbound hN_pos).trans_lt hN_eps

/-! ### 5. Stationary-Phase Decay and Hyperbolic Confinement of $|\gamma_1 \gamma_2|$ -/

/-- Van der Corput / integration-by-parts stationary-phase bound on the Fresnel integral:
for $0 < a \le b$, $\left|\int_a^b \exp\bigl(j \frac{\pi}{2} u^2\bigr)\,du\right| \le
\frac{2}{\pi a}$. -/
theorem norm_integral_cexp_pi_div_two_sq_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖∫ u in a..b, Complex.exp (((Real.pi / 2 * u ^ 2 : ℝ) : ℂ) * Complex.I)‖ ≤
      2 / (Real.pi * a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hpos : ∀ u ∈ Set.uIcc a b, 0 < u := fun u hu ↦ by
    rw [Set.uIcc_of_le hab] at hu; exact lt_of_lt_of_le ha hu.1
  let g : ℝ → ℂ := fun u ↦
    Complex.exp (((Real.pi / 2 * u ^ 2 : ℝ) : ℂ) * Complex.I) /
      (Complex.I * (Real.pi : ℂ) * (u : ℂ))
  let rem : ℝ → ℂ := fun u ↦
    Complex.exp (((Real.pi / 2 * u ^ 2 : ℝ) : ℂ) * Complex.I) /
      (Complex.I * (Real.pi : ℂ) * (u : ℂ) ^ 2)
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt g (Complex.exp (((Real.pi / 2 * u ^ 2 : ℝ) : ℂ) * Complex.I) - rem u) u := by
    intro u hu
    have hu_ne : u ≠ 0 := (hpos u hu).ne'
    have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_ne
    have hofReal : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt (x := u)
    have harg : HasDerivAt (fun t : ℝ ↦ (((Real.pi / 2 * t ^ 2 : ℝ) : ℂ) * Complex.I))
        (Complex.I * (Real.pi : ℂ) * (u : ℂ)) u := by
      have h1 : (fun t : ℝ ↦ (((Real.pi / 2 * t ^ 2 : ℝ) : ℂ) * Complex.I)) =
          fun t : ℝ ↦ (Complex.I * (Real.pi : ℂ) / 2) * (t : ℂ) ^ 2 := by
        ext t; push_cast; ring
      rw [h1]
      refine ((hofReal.pow 2).const_mul (Complex.I * (Real.pi : ℂ) / 2)).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]; ring
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (((Real.pi / 2 * t ^ 2 : ℝ) : ℂ) * Complex.I))
        ((Complex.I * (Real.pi : ℂ) * (u : ℂ)) *
          Complex.exp (((Real.pi / 2 * u ^ 2 : ℝ) : ℂ) * Complex.I)) u :=
      (harg.cexp).congr_deriv (by ring)
    have hden : HasDerivAt (fun t : ℝ ↦ Complex.I * (Real.pi : ℂ) * (t : ℂ))
        (Complex.I * (Real.pi : ℂ)) u := by
      simpa using hofReal.const_mul (Complex.I * (Real.pi : ℂ))
    have hden_ne : Complex.I * (Real.pi : ℂ) * (u : ℂ) ≠ 0 := by
      simp [Complex.I_ne_zero, Real.pi_ne_zero, huc]
    refine (hexp.div hden hden_ne).congr_deriv ?_
    dsimp only [rem]
    field_simp [Complex.I_ne_zero, Real.pi_ne_zero, huc]
  have hint_exp : IntervalIntegrable
      (fun u : ℝ ↦ Complex.exp (((Real.pi / 2 * u ^ 2 : ℝ) : ℂ) * Complex.I)) volume a b :=
    (by fun_prop : Continuous fun u : ℝ ↦
      Complex.exp (((Real.pi / 2 * u ^ 2 : ℝ) : ℂ) * Complex.I)).intervalIntegrable a b
  have hcont_rem : ContinuousOn rem (Set.uIcc a b) := by
    dsimp only [rem]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu ↦ ?_
    have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos u hu).ne'
    simp [Complex.I_ne_zero, Real.pi_ne_zero, huc]
  have hint_rem : IntervalIntegrable rem volume a b := hcont_rem.intervalIntegrable
  have hftc :
      ∫ u in a..b, (Complex.exp (((Real.pi / 2 * u ^ 2 : ℝ) : ℂ) * Complex.I) - rem u) =
        g b - g a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_exp.sub hint_rem)
  rw [intervalIntegral.integral_sub hint_exp hint_rem] at hftc
  have hid :
      ∫ u in a..b, Complex.exp (((Real.pi / 2 * u ^ 2 : ℝ) : ℂ) * Complex.I) =
        g b - g a + ∫ u in a..b, rem u := by linear_combination hftc
  rw [hid]
  have hg_norm : ∀ {u : ℝ}, 0 < u → ‖g u‖ = 1 / (Real.pi * u) := by
    intro u hu
    dsimp only [g]
    rw [norm_div, Complex.norm_exp_ofReal_mul_I, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, abs_of_pos hu]
  have hrem_bound : ∀ u ∈ Set.Ioc a b, ‖rem u‖ ≤ 1 / (Real.pi * u ^ 2) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1.le
    dsimp only [rem]
    rw [norm_div, Complex.norm_exp_ofReal_mul_I, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, norm_pow, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, abs_of_pos hu_pos]
  have hmaj_cont : ContinuousOn (fun u : ℝ ↦ 1 / (Real.pi * u ^ 2)) (Set.uIcc a b) :=
    ContinuousOn.div continuousOn_const (by fun_prop) fun u hu ↦
      mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 (hpos u hu).ne')
  have hmaj_eval :
      ∫ u in a..b, 1 / (Real.pi * u ^ 2) = 1 / (Real.pi * a) - 1 / (Real.pi * b) := by
    have hd : ∀ u ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ ↦ -(Real.pi * t)⁻¹) (1 / (Real.pi * u ^ 2)) u := by
      intro u hu
      have hu_ne : u ≠ 0 := (hpos u hu).ne'
      have hp : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi u := by
        simpa using (hasDerivAt_id u).const_mul Real.pi
      have hinv := (hp.inv (mul_ne_zero Real.pi_ne_zero hu_ne)).neg
      refine hinv.congr_deriv ?_
      field_simp [Real.pi_ne_zero, hu_ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hmaj_cont.intervalIntegrable]
    ring
  have hnorm_rem : ‖∫ u in a..b, rem u‖ ≤ 1 / (Real.pi * a) - 1 / (Real.pi * b) :=
    (intervalIntegral.norm_integral_le_of_norm_le hab (Eventually.of_forall hrem_bound)
      hmaj_cont.intervalIntegrable).trans_eq hmaj_eval
  have htri : ‖g b - g a + ∫ u in a..b, rem u‖ ≤ ‖g b‖ + ‖g a‖ + ‖∫ u in a..b, rem u‖ := by
    refine (norm_add_le _ _).trans ?_
    gcongr
    exact norm_sub_le _ _
  calc ‖g b - g a + ∫ u in a..b, rem u‖
      ≤ ‖g b‖ + ‖g a‖ + ‖∫ u in a..b, rem u‖ := htri
    _ ≤ 1 / (Real.pi * b) + 1 / (Real.pi * a) + (1 / (Real.pi * a) - 1 / (Real.pi * b)) := by
        rw [hg_norm hb, hg_norm ha]
        gcongr
    _ = 2 / (Real.pi * a) := by ring

/-- Stationary-phase decay bound on $\mathcal{G}(\gamma_1, \gamma_2)$ away from the diagonal
$|\gamma_1| = |\gamma_2|$: whenever $|\gamma_2| < |\gamma_1|$ and $\gamma_2 \ne 0$,
$\mathcal{G}(\gamma_1, \gamma_2) \le \frac{1}{\pi |\gamma_2| (|\gamma_1| - |\gamma_2|)}$. -/
theorem fresnelGain_le_inv_pi_mul_sub {γ₁ γ₂ : ℝ} (hγ₂ : γ₂ ≠ 0) (hlt : |γ₂| < |γ₁|) :
    fresnelGain γ₁ γ₂ ≤ 1 / (Real.pi * |γ₂| * (|γ₁| - |γ₂|)) := by
  have heven : fresnelGain γ₁ γ₂ = fresnelGain |γ₁| |γ₂| := by
    rcases le_total 0 γ₁ with h1 | h1 <;> rcases le_total 0 γ₂ with h2 | h2
    · rw [abs_of_nonneg h1, abs_of_nonneg h2]
    · rw [abs_of_nonneg h1, abs_of_nonpos h2, fresnelGain_neg_right]
    · rw [abs_of_nonpos h1, abs_of_nonneg h2, fresnelGain_neg_left]
    · rw [abs_of_nonpos h1, abs_of_nonpos h2, fresnelGain_neg_left, fresnelGain_neg_right]
  rw [heven]
  have hγ₂_pos : 0 < |γ₂| := abs_pos.mpr hγ₂
  have ha : 0 < |γ₁| - |γ₂| := sub_pos.mpr hlt
  have hab : |γ₁| - |γ₂| ≤ |γ₁| + |γ₂| := by linarith
  rw [fresnelGain_of_ne_zero |γ₁| hγ₂_pos.ne']
  have hint := integral_cexp_pi_div_two_sq (|γ₁| - |γ₂|) (|γ₁| + |γ₂|)
  rw [fresnelCDiff_apply, fresnelSDiff_apply, ← hint, norm_div, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_abs]
  have hbd := norm_integral_cexp_pi_div_two_sq_le ha hab
  calc ‖∫ u in (|γ₁| - |γ₂|)..(|γ₁| + |γ₂|),
          Complex.exp (((Real.pi / 2 * u ^ 2 : ℝ) : ℂ) * Complex.I)‖ / (2 * |γ₂|)
      ≤ (2 / (Real.pi * (|γ₁| - |γ₂|))) / (2 * |γ₂|) := by gcongr
    _ = 1 / (Real.pi * |γ₂| * (|γ₁| - |γ₂|)) := by
        field_simp [Real.pi_ne_zero, hγ₂_pos.ne', ha.ne']

/-- Uniform global bound $|\mathcal{C}(x)| \le 2$ and $|\mathcal{S}(x)| \le 2$, proved by splitting
at $|x| \le 1$ (unit integrand) and $|x| > 1$ (stationary-phase tail bound). -/
private lemma norm_fresnel_vec_le (x : ℝ) :
    ‖((Real.fresnelC x : ℂ) + Complex.I * (Real.fresnelS x : ℂ))‖ ≤ 2 := by
  have hpos_case : ∀ y : ℝ, 0 ≤ y →
      ‖((Real.fresnelC y : ℂ) + Complex.I * (Real.fresnelS y : ℂ))‖ ≤ 2 := by
    intro y hy
    have h0 := integral_cexp_pi_div_two_sq 0 y
    rw [Real.fresnelC_zero, Real.fresnelS_zero, sub_zero, sub_zero] at h0
    rw [← h0]
    rcases le_or_gt y 1 with hy1 | hy1
    · have h1 : ‖∫ u in (0 : ℝ)..y,
          Complex.exp (((Real.pi / 2 * u ^ 2 : ℝ) : ℂ) * Complex.I)‖ ≤ 1 * |y - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦
          (Complex.norm_exp_ofReal_mul_I _).le
      rw [sub_zero, abs_of_nonneg hy, one_mul] at h1
      linarith
    · have hadj :
          (∫ u in (0 : ℝ)..1,
              Complex.exp (((Real.pi / 2 * u ^ 2 : ℝ) : ℂ) * Complex.I)) +
            (∫ u in (1 : ℝ)..y,
              Complex.exp (((Real.pi / 2 * u ^ 2 : ℝ) : ℂ) * Complex.I)) =
            ∫ u in (0 : ℝ)..y,
              Complex.exp (((Real.pi / 2 * u ^ 2 : ℝ) : ℂ) * Complex.I) :=
        intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          ((by fun_prop : Continuous fun u : ℝ ↦
            Complex.exp (((Real.pi / 2 * u ^ 2 : ℝ) : ℂ) * Complex.I)).intervalIntegrable 0 1)
          ((by fun_prop : Continuous fun u : ℝ ↦
            Complex.exp (((Real.pi / 2 * u ^ 2 : ℝ) : ℂ) * Complex.I)).intervalIntegrable 1 y)
      rw [← hadj]
      have h1 : ‖∫ u in (0 : ℝ)..1,
          Complex.exp (((Real.pi / 2 * u ^ 2 : ℝ) : ℂ) * Complex.I)‖ ≤ 1 * |(1 : ℝ) - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦
          (Complex.norm_exp_ofReal_mul_I _).le
      have h2 := norm_integral_cexp_pi_div_two_sq_le one_pos hy1.le
      have h2' : 2 / (Real.pi * 1) ≤ 1 := by
        rw [mul_one, div_le_one Real.pi_pos]
        exact Real.two_le_pi
      refine (norm_add_le _ _).trans ?_
      simp only [sub_zero, abs_one, mul_one] at h1
      linarith
  rcases le_total 0 x with hx | hx
  · exact hpos_case x hx
  · have hneg :
        ((Real.fresnelC x : ℂ) + Complex.I * (Real.fresnelS x : ℂ)) =
          -((Real.fresnelC (-x) : ℂ) + Complex.I * (Real.fresnelS (-x) : ℂ)) := by
      have hcx : Real.fresnelC x = -Real.fresnelC (-x) := by
        rw [Real.fresnelC_neg, neg_neg]
      have hsx : Real.fresnelS x = -Real.fresnelS (-x) := by
        rw [Real.fresnelS_neg, neg_neg]
      rw [hcx, hsx]; push_cast; ring
    rw [hneg, norm_neg]
    exact hpos_case (-x) (neg_nonneg.mpr hx)

/-- Global decay $\mathcal{G}(\gamma_1, \gamma_2) \le \frac{2}{|\gamma_2|}$ when
$\gamma_2 \ne 0$. -/
theorem fresnelGain_le_two_div_abs (γ₁ : ℝ) {γ₂ : ℝ} (hγ₂ : γ₂ ≠ 0) :
    fresnelGain γ₁ γ₂ ≤ 2 / |γ₂| := by
  rw [fresnelGain_of_ne_zero γ₁ hγ₂, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, fresnelCDiff_apply, fresnelSDiff_apply]
  have hsplit :
      ((Real.fresnelC (γ₁ + γ₂) - Real.fresnelC (γ₁ - γ₂) : ℝ) : ℂ) +
        Complex.I * ((Real.fresnelS (γ₁ + γ₂) - Real.fresnelS (γ₁ - γ₂) : ℝ) : ℂ) =
        ((Real.fresnelC (γ₁ + γ₂) : ℂ) + Complex.I * (Real.fresnelS (γ₁ + γ₂) : ℂ)) -
          ((Real.fresnelC (γ₁ - γ₂) : ℂ) + Complex.I * (Real.fresnelS (γ₁ - γ₂) : ℂ)) := by
    push_cast; ring
  rw [hsplit]
  have hnum :
      ‖((Real.fresnelC (γ₁ + γ₂) : ℂ) + Complex.I * (Real.fresnelS (γ₁ + γ₂) : ℂ)) -
          ((Real.fresnelC (γ₁ - γ₂) : ℂ) + Complex.I * (Real.fresnelS (γ₁ - γ₂) : ℂ))‖ ≤ 4 := by
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_fresnel_vec_le (γ₁ + γ₂), norm_fresnel_vec_le (γ₁ - γ₂)]
  have hγ₂_pos : 0 < |γ₂| := abs_pos.mpr hγ₂
  calc ‖_‖ / (2 * |γ₂|) ≤ 4 / (2 * |γ₂|) := by gcongr
    _ = 2 / |γ₂| := by field_simp [hγ₂_pos.ne']; ring

/-- Narrowband decay $\lim_{\gamma_2 \to \infty} \mathcal{G}^{\mathrm{nb}}(\gamma_2) = 0$. -/
theorem tendsto_fresnelGainNb_atTop : Tendsto fresnelGainNb atTop (𝓝 0) := by
  have hzero : Tendsto (fun γ₂ : ℝ ↦ 2 / γ₂) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hzero ε hε), eventually_gt_atTop 0] with γ₂ hγ_eps hγ_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos two_pos hγ_pos)] at hγ_eps
  rw [Real.dist_eq, sub_zero, ← fresnelGain_zero_left, abs_of_nonneg (fresnelGain_nonneg 0 γ₂)]
  have hbd := fresnelGain_le_two_div_abs 0 hγ_pos.ne'
  rw [abs_of_pos hγ_pos] at hbd
  exact hbd.trans_lt hγ_eps

/-- Hyperbolic confinement of $|\gamma_1 \gamma_2|$ on superlevel sets: for every threshold
$\tau > 0$ and every $(\gamma_1, \gamma_2) \in \mathbb{R}^2$ with $\mathcal{G}(\gamma_1, \gamma_2)
\ge \tau$, the product $|\gamma_1 \gamma_2|$ is bounded above by $\frac{4}{\tau^2} +
\frac{1}{\pi \tau}$. -/
theorem abs_mul_le_of_le_fresnelGain {τ γ₁ γ₂ : ℝ} (hτ : 0 < τ)
    (hgain : τ ≤ fresnelGain γ₁ γ₂) :
    |γ₁ * γ₂| ≤ 4 / τ ^ 2 + 1 / (Real.pi * τ) := by
  by_cases hγ₂ : γ₂ = 0
  · subst hγ₂; rw [mul_zero, abs_zero]; positivity
  · have hγ₂_pos : 0 < |γ₂| := abs_pos.mpr hγ₂
    have hγ₂_le : |γ₂| ≤ 2 / τ := by
      have h1 := hgain.trans (fresnelGain_le_two_div_abs γ₁ hγ₂)
      exact (le_div_iff₀ hτ).mpr (by rw [mul_comm]; exact (le_div_iff₀ hγ₂_pos).mp h1)
    have hγ₂_sq : |γ₂| ^ 2 ≤ 4 / τ ^ 2 := by
      calc |γ₂| ^ 2 ≤ (2 / τ) ^ 2 := sq_le_sq' (by linarith) hγ₂_le
        _ = 4 / τ ^ 2 := by ring
    rcases le_or_gt |γ₁| |γ₂| with hle | hlt
    · rw [abs_mul]
      have hprod : |γ₁| * |γ₂| ≤ |γ₂| ^ 2 := by nlinarith
      have hpos_term : 0 ≤ 1 / (Real.pi * τ) := by positivity
      linarith
    · have hsub := hgain.trans (fresnelGain_le_inv_pi_mul_sub hγ₂ hlt)
      have ha : 0 < |γ₁| - |γ₂| := sub_pos.mpr hlt
      have h1 : τ * (Real.pi * |γ₂| * (|γ₁| - |γ₂|)) ≤ 1 :=
        (le_div_iff₀ (by positivity)).mp hsub
      have hdiff_prod : |γ₂| * (|γ₁| - |γ₂|) ≤ 1 / (Real.pi * τ) := by
        refine (le_div_iff₀ (mul_pos Real.pi_pos hτ)).mpr ?_
        linarith
      rw [abs_mul]
      calc |γ₁| * |γ₂| = |γ₂| ^ 2 + |γ₂| * (|γ₁| - |γ₂|) := by ring
        _ ≤ 4 / τ ^ 2 + 1 / (Real.pi * τ) := add_le_add hγ₂_sq hdiff_prod

/-! ### 6. Narrowband Fresnel Monotonicity -/

/-- Continuity of the narrowband Fresnel gain $\mathcal{G}^{\mathrm{nb}}$ on $\mathbb{R}$. -/
theorem continuous_fresnelGainNb : Continuous fresnelGainNb := by
  have h : fresnelGainNb = fun γ₂ : ℝ ↦ fresnelGain 0 γ₂ :=
    funext fun γ₂ ↦ (fresnelGain_zero_left γ₂).symm
  rw [h]
  exact continuous_fresnelGain.comp (Continuous.prodMk_right 0)

/-- Unit-interval oscillatory integral representation of the narrowband Fresnel gain valid for all
$\gamma_2 \in \mathbb{R}$:
$\mathcal{G}^{\mathrm{nb}}(\gamma_2) =
\left|\int_0^1 \exp\bigl(j \frac{\pi}{2} \gamma_2^2 t^2\bigr)\,dt\right|$. -/
theorem fresnelGainNb_eq_norm_unit_integral (γ₂ : ℝ) :
    fresnelGainNb γ₂ =
      ‖∫ t in (0 : ℝ)..1,
        Complex.exp (((Real.pi / 2 * γ₂ ^ 2 * t ^ 2 : ℝ) : ℂ) * Complex.I)‖ := by
  by_cases hγ₂ : γ₂ = 0
  · subst hγ₂
    simp [fresnelGainNb_zero, intervalIntegral.integral_const]
  · rw [fresnelGainNb_of_ne_zero hγ₂]
    have hchg := intervalIntegral.integral_comp_mul_left
      (f := fun u : ℝ ↦ Complex.exp (((Real.pi / 2 * u ^ 2 : ℝ) : ℂ) * Complex.I))
      (a := (0 : ℝ)) (b := 1) hγ₂
    rw [mul_zero, mul_one, integral_cexp_pi_div_two_sq, Real.fresnelC_zero, Real.fresnelS_zero,
      sub_zero, sub_zero] at hchg
    have hpt : ∀ t : ℝ,
        Complex.exp (((Real.pi / 2 * γ₂ ^ 2 * t ^ 2 : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((Real.pi / 2 * (γ₂ * t) ^ 2 : ℝ) : ℂ) * Complex.I) := by
      intro t; congr 3; ring
    simp_rw [hpt]
    rw [hchg, Complex.real_smul, Complex.ofReal_inv, ← div_eq_inv_mul]

/-- Double-integral identity for the squared narrowband Fresnel gain:
$\mathcal{G}^{\mathrm{nb}}(\gamma_2)^2 =
\int_0^1 \int_0^1 \cos\bigl(\frac{\pi}{2} \gamma_2^2 (t^2 - s^2)\bigr)\,ds\,dt$. -/
theorem fresnelGainNb_sq_eq_double_integral (γ₂ : ℝ) :
    fresnelGainNb γ₂ ^ 2 =
      ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
        Real.cos (Real.pi / 2 * γ₂ ^ 2 * (t ^ 2 - s ^ 2)) := by
  rw [fresnelGainNb_eq_norm_unit_integral]
  set k : ℝ := Real.pi / 2 * γ₂ ^ 2
  have hpt : ∀ t : ℝ,
      Complex.exp (((k * t ^ 2 : ℝ) : ℂ) * Complex.I) =
        ((Real.cos (k * t ^ 2) : ℝ) : ℂ) +
          Complex.I * ((Real.sin (k * t ^ 2) : ℝ) : ℂ) := by
    intro t
    rw [Complex.exp_mul_I, mul_comm _ Complex.I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hc : IntervalIntegrable (fun t : ℝ ↦ ((Real.cos (k * t ^ 2) : ℝ) : ℂ)) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ ((Real.cos (k * t ^ 2) : ℝ) : ℂ)).intervalIntegrable 0 1
  have hs : IntervalIntegrable
      (fun t : ℝ ↦ Complex.I * ((Real.sin (k * t ^ 2) : ℝ) : ℂ)) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦
      Complex.I * ((Real.sin (k * t ^ 2) : ℝ) : ℂ)).intervalIntegrable 0 1
  simp_rw [hpt]
  rw [intervalIntegral.integral_add hc hs, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  set Ic : ℝ := ∫ t in (0 : ℝ)..1, Real.cos (k * t ^ 2)
  set Is : ℝ := ∫ t in (0 : ℝ)..1, Real.sin (k * t ^ 2)
  have hnorm : ‖(Ic : ℂ) + Complex.I * (Is : ℂ)‖ ^ 2 = Ic * Ic + Is * Is := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, one_mul, Complex.ofReal_im, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
  rw [hnorm]
  have hIc : Ic * Ic =
      ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, Real.cos (k * t ^ 2) * Real.cos (k * s ^ 2) := by
    dsimp only [Ic]
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
  have hIs : Is * Is =
      ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, Real.sin (k * t ^ 2) * Real.sin (k * s ^ 2) := by
    dsimp only [Is]
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
  rw [hIc, hIs]
  have hci : IntervalIntegrable
      (fun t : ℝ ↦ ∫ s in (0 : ℝ)..1, Real.cos (k * t ^ 2) * Real.cos (k * s ^ 2)) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.cos (k * p.1 ^ 2) * Real.cos (k * p.2 ^ 2))
      0 1
  have hsi : IntervalIntegrable
      (fun t : ℝ ↦ ∫ s in (0 : ℝ)..1, Real.sin (k * t ^ 2) * Real.sin (k * s ^ 2)) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.sin (k * p.1 ^ 2) * Real.sin (k * p.2 ^ 2))
      0 1
  rw [← intervalIntegral.integral_add hci hsi]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [← intervalIntegral.integral_add
    ((by fun_prop : Continuous fun s : ℝ ↦
      Real.cos (k * t ^ 2) * Real.cos (k * s ^ 2)).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun s : ℝ ↦
      Real.sin (k * t ^ 2) * Real.sin (k * s ^ 2)).intervalIntegrable 0 1)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← Real.cos_sub, show k * t ^ 2 - k * s ^ 2 = k * (t ^ 2 - s ^ 2) by ring]

private lemma cos_mul_eq_cos_mul_abs (k x : ℝ) :
    Real.cos (k * x) = Real.cos (k * |x|) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg hx, mul_neg, Real.cos_neg]

/-- Strict antitonicity of the narrowband Fresnel gain $\mathcal{G}^{\mathrm{nb}}$ on
$[0, \sqrt{2}]$. -/
theorem strictAntiOn_fresnelGainNb : StrictAntiOn fresnelGainNb (Set.Icc 0 (Real.sqrt 2)) := by
  intro a ha b hb hab
  have ha_nonneg : 0 ≤ fresnelGainNb a := by
    rw [← fresnelGain_zero_left]; exact fresnelGain_nonneg 0 a
  refine lt_of_pow_lt_pow_left₀ 2 ha_nonneg ?_
  rw [fresnelGainNb_sq_eq_double_integral, fresnelGainNb_sq_eq_double_integral]
  set ka : ℝ := Real.pi / 2 * a ^ 2
  set kb : ℝ := Real.pi / 2 * b ^ 2
  have ha_sq_lt : a ^ 2 < b ^ 2 := sq_lt_sq' (by linarith [ha.1]) hab
  have hb_sq_le : b ^ 2 ≤ 2 := by
    have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    calc b ^ 2 ≤ Real.sqrt 2 ^ 2 := sq_le_sq' (by linarith [ha.1, hab, hs2]) hb.2
      _ = 2 := Real.sq_sqrt (by norm_num)
  have hka_nonneg : 0 ≤ ka := by dsimp only [ka]; positivity
  have hka_lt_kb : ka < kb := by dsimp only [ka, kb]; nlinarith [Real.pi_pos]
  have hkb_le_pi : kb ≤ Real.pi := by dsimp only [kb]; nlinarith [Real.pi_pos]
  have hpt_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Real.cos (kb * (t ^ 2 - s ^ 2)) ≤ Real.cos (ka * (t ^ 2 - s ^ 2)) := by
    intro t ht s hs
    rw [cos_mul_eq_cos_mul_abs kb, cos_mul_eq_cos_mul_abs ka]
    have ht_sq : 0 ≤ t ^ 2 ∧ t ^ 2 ≤ 1 := ⟨sq_nonneg t, by nlinarith [ht.1, ht.2]⟩
    have hs_sq : 0 ≤ s ^ 2 ∧ s ^ 2 ≤ 1 := ⟨sq_nonneg s, by nlinarith [hs.1, hs.2]⟩
    have habs_le : |t ^ 2 - s ^ 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have habs_nonneg : 0 ≤ |t ^ 2 - s ^ 2| := abs_nonneg _
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨by positivity, by nlinarith⟩ ⟨by positivity, by nlinarith⟩ (by nlinarith)
  have hcont_b : Continuous fun t : ℝ ↦
      ∫ s in (0 : ℝ)..1, Real.cos (kb * (t ^ 2 - s ^ 2)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.cos (kb * (p.1 ^ 2 - p.2 ^ 2))) 0 1
  have hcont_a : Continuous fun t : ℝ ↦
      ∫ s in (0 : ℝ)..1, Real.cos (ka * (t ^ 2 - s ^ 2)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.cos (ka * (p.1 ^ 2 - p.2 ^ 2))) 0 1
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    hcont_b.continuousOn hcont_a.continuousOn (fun t ht ↦ ?_) ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  · exact intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous fun s : ℝ ↦
        Real.cos (kb * (t ^ 2 - s ^ 2))).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun s : ℝ ↦
        Real.cos (ka * (t ^ 2 - s ^ 2))).intervalIntegrable 0 1)
      (hpt_le t ⟨ht.1.le, ht.2⟩)
  · refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
      (by fun_prop : ContinuousOn (fun s : ℝ ↦ Real.cos (kb * (1 ^ 2 - s ^ 2))) (Set.Icc 0 1))
      (by fun_prop : ContinuousOn (fun s : ℝ ↦ Real.cos (ka * (1 ^ 2 - s ^ 2))) (Set.Icc 0 1))
      (fun s hs ↦ hpt_le 1 ⟨zero_le_one, le_rfl⟩ s ⟨hs.1.le, hs.2⟩)
      ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    simp only [one_pow, zero_pow (two_ne_zero), sub_zero, mul_one]
    exact Real.strictAntiOn_cos ⟨hka_nonneg, hka_lt_kb.le.trans hkb_le_pi⟩
      ⟨hka_nonneg.trans hka_lt_kb.le, hkb_le_pi⟩ hka_lt_kb

end Papers.arxiv_2206_14323
