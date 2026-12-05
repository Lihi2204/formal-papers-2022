module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. M. Nasir, Khadija Al Hasani, "Analysis
   of a new type of fractional linear multistep method of order two with improved stability",
   arXiv:2201.09103 (v1), https://arxiv.org/abs/2201.09103. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane
public import Papers.arxiv_2201_09103.Preliminaries

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Bromwich Operational Calculus and Master Shifted FLMM Asymptotic Expansion

Establishes the Bromwich operational calculus and causal Riemann–Liouville Taylor-remainder
infrastructure used to prove Theorem 2 and the Grünwald / shifted Grünwald / NFLMM2
asymptotic error expansions in `Papers.arxiv_2201_09103.GeneratingOrder`: identification of
the real Bromwich integral $\mathcal{B}_\sigma(z^{-\gamma})(u)$ with the Riesz kernel
$(u)_+^{\gamma - 1} / \Gamma(\gamma)$, causal higher-order Riemann–Liouville derivative
identities, analytic Taylor remainder bounds, and the master Bromwich asymptotic expansion
`shifted_flmmDiffOp_asymptotic_expansion` across $0 < \beta \le 1$.

## Main declarations

- `Papers.arxiv_2201_09103.flmmScaledSymbol`,
  `Papers.arxiv_2201_09103.IsConsistentFLMMOfOrder`,
  `Papers.arxiv_2201_09103.HasScaledSymbolOrder`,
  `Papers.arxiv_2201_09103.rieszKernel_re_eq_bromwichHalfPlaneReal`,
  `Papers.arxiv_2201_09103.analyticAt_taylor_bound`,
  `Papers.arxiv_2201_09103.eq_zero_of_sum_pow_bound`,
  `Papers.arxiv_2201_09103.analyticAt_eq_of_isBigO`,
  `Papers.arxiv_2201_09103.shifted_flmmDiffOp_asymptotic_expansion`.

## Source correspondence

- `Nasir_Katheejah_21.tex` (`arXiv:2201.09103v1`):
  Section 2.4 (, Theorem 2, lines 418–430).

## Formalization Notes

None in this supporting module (see `README.md#formalization-notes` for paper-wide errata).
-/

@[expose] public section

open Asymptotics Complex Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2201_09103

/-! ### 2. Bromwich Operational Calculus, Causal Taylor Integral, and Theorem 2 -/

section BromwichAndTheorem2

/-- Scaled FLMM symbol $z^{-\beta} \delta(e^{-z})$ appearing in the generating-function consistency
criterion of Theorem 2. -/
noncomputable def flmmScaledSymbol (β : ℝ) (δ : ℂ → ℂ) (z : ℂ) : ℂ :=
  δ (Complex.exp (-z)) / z ^ (β : ℂ)

lemma flmmScaledSymbol_def (β : ℝ) (δ : ℂ → ℂ) (z : ℂ) :
    flmmScaledSymbol β δ z = δ (Complex.exp (-z)) / z ^ (β : ℂ) := rfl

/-- Operator-theoretic consistency of order $p \in \mathbb{N}$ for an FLMM weight sequence `w` at
fractional order $\beta$: for all $t_0 < T$ and every causal $y \in C^{p+3}(\mathbb{R})$ with
$y(\tau) = 0$ for $\tau \le t_0$, there exists $C \ge 0$ such that
$|\Omega_h^\beta y(t) - {}^{RL}_{t_0} D_t^\beta y(t)| \le C h^p$ for all $h \in (0, 1]$ and
$t \in [t_0, T]$. -/
def IsConsistentFLMMOfOrder (β : ℝ) (w : ℕ → ℝ) (p : ℕ) : Prop :=
  ∀ ⦃t₀ T : ℝ⦄, t₀ < T → ∀ ⦃y : ℝ → ℝ⦄, ContDiff ℝ (p + 3) y → (∀ τ ≤ t₀, y τ = 0) →
    ∃ C ≥ 0, ∀ h ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc t₀ T,
      |flmmDiffOp β h w y t - rlDeriv β t₀ y t| ≤ C * h ^ p

lemma isConsistentFLMMOfOrder_def (β : ℝ) (w : ℕ → ℝ) (p : ℕ) :
    IsConsistentFLMMOfOrder β w p ↔
      ∀ ⦃t₀ T : ℝ⦄, t₀ < T → ∀ ⦃y : ℝ → ℝ⦄, ContDiff ℝ (p + 3) y → (∀ τ ≤ t₀, y τ = 0) →
        ∃ C ≥ 0, ∀ h ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc t₀ T,
          |flmmDiffOp β h w y t - rlDeriv β t₀ y t| ≤ C * h ^ p := Iff.rfl

private lemma one_le_norm_one_add_mul_I (y : ℝ) : 1 ≤ ‖(1 : ℂ) + (y : ℂ) * Complex.I‖ := by
  have hre : ((1 : ℂ) + (y : ℂ) * Complex.I).re = 1 := by simp
  calc (1 : ℝ) = ((1 : ℂ) + (y : ℂ) * Complex.I).re := hre.symm
    _ ≤ ‖(1 : ℂ) + (y : ℂ) * Complex.I‖ := Complex.re_le_norm _

private lemma re_sigma_add_mul_I_pos {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    0 < ((σ : ℂ) + (y : ℂ) * Complex.I).re := by
  simpa using hσ

private lemma norm_cpow_neg_real_le {σ₀ : ℝ} (hσ₀ : 0 < σ₀) {γ : ℝ}
    {z : ℂ} (hz : σ₀ ≤ z.re) :
    ‖z ^ (-(γ : ℂ))‖ ≤ ‖z‖ ^ (-γ) := by
  have hz_pos : 0 < z.re := hσ₀.trans_le hz
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hz_pos; exact lt_irrefl 0 hz_pos
  rw [Complex.cpow_def_of_ne_zero hz0, Complex.norm_exp]
  have hre : (Complex.log z * -(γ : ℂ)).re = -γ * Real.log ‖z‖ := by
    rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.log_re]
    ring
  rw [hre, mul_comm (-γ) (Real.log ‖z‖), ← Real.rpow_def_of_pos (norm_pos_iff.mpr hz0)]

private lemma hasHalfPlaneDecay_cpow_neg_of_le {γ : ℝ} {m : ℕ} (hγ : ((m + 2 : ℕ) : ℝ) ≤ γ) :
    HasHalfPlaneDecay 0 m (fun z : ℂ ↦ z ^ (-(γ : ℂ))) := by
  rw [hasHalfPlaneDecay_iff]
  refine ⟨?_, fun σ₁ hσ₁ ↦ ?_⟩
  · intro z hz
    have hz_slit : z ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (show (0 : ℝ) < z.re from hz))
    exact (DifferentiableAt.cpow differentiableAt_id (differentiableAt_const _)
      hz_slit).differentiableWithinAt
  · have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hγ
    refine ⟨(1 + σ₁) ^ (m + 2) / σ₁ ^ γ, by positivity, fun z hz ↦ ?_⟩
    have hnorm_ge : σ₁ ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
    have hznorm_pos : 0 < ‖z‖ := hσ₁.trans_le hnorm_ge
    have hzγ_pos : 0 < ‖z‖ ^ γ := Real.rpow_pos_of_pos hznorm_pos γ
    have h1z_pos : 0 < (1 + ‖z‖) ^ (m + 2) := by positivity
    have hnorm_cpow : ‖z ^ (-(γ : ℂ))‖ ≤ ‖z‖ ^ (-γ) :=
      norm_cpow_neg_real_le hσ₁ hz
    have h1z : 1 + ‖z‖ ≤ (1 + σ₁) / σ₁ * ‖z‖ := by
      have h1 : 1 ≤ ‖z‖ / σ₁ := (one_le_div hσ₁).mpr hnorm_ge
      calc 1 + ‖z‖ ≤ ‖z‖ / σ₁ + ‖z‖ := by linarith
        _ = (1 + σ₁) / σ₁ * ‖z‖ := by field_simp [hσ₁.ne']
    have h1z_pow : (1 + ‖z‖) ^ (m + 2) ≤ (1 + σ₁) ^ (m + 2) * (‖z‖ / σ₁) ^ (m + 2) := by
      calc (1 + ‖z‖) ^ (m + 2) ≤ ((1 + σ₁) / σ₁ * ‖z‖) ^ (m + 2) :=
            pow_le_pow_left₀ (by positivity) h1z (m + 2)
        _ = (1 + σ₁) ^ (m + 2) * (‖z‖ / σ₁) ^ (m + 2) := by
            rw [mul_pow, div_pow, div_pow]; ring
    have hrpow_cmp : (‖z‖ / σ₁) ^ (m + 2) ≤ (‖z‖ / σ₁) ^ γ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le ((one_le_div hσ₁).mpr hnorm_ge) hγ
    have hbound : (1 + ‖z‖) ^ (m + 2) ≤ ‖z‖ ^ γ * ((1 + σ₁) ^ (m + 2) / σ₁ ^ γ) := by
      refine h1z_pow.trans ?_
      have h1 : (1 + σ₁) ^ (m + 2) * (‖z‖ / σ₁) ^ (m + 2) ≤
          (1 + σ₁) ^ (m + 2) * (‖z‖ / σ₁) ^ γ :=
        mul_le_mul_of_nonneg_left hrpow_cmp (by positivity)
      refine h1.trans_eq ?_
      rw [Real.div_rpow (norm_nonneg z) hσ₁.le]
      ring
    calc ‖z ^ (-(γ : ℂ))‖ ≤ ‖z‖ ^ (-γ) := hnorm_cpow
      _ = (‖z‖ ^ γ)⁻¹ := Real.rpow_neg (norm_nonneg z) γ
      _ ≤ ((1 + σ₁) ^ (m + 2) / σ₁ ^ γ) / (1 + ‖z‖) ^ (m + 2) := by
          rw [le_div_iff₀ h1z_pos, inv_mul_le_iff₀ hzγ_pos]
          exact hbound

private lemma cpow_neg_ofReal_eq_inv {r γ : ℝ} :
    ((r : ℂ) ^ (-(γ : ℂ))).re = (1 / (r : ℂ) ^ (γ : ℂ)).re := by
  rw [Complex.cpow_neg, one_div]

/-- Identification of the real part of the Bromwich integral $\mathcal{B}_\sigma(z^{-\gamma})(u)$
with the Riesz kernel $(u)_+^{\gamma - 1} / \Gamma(\gamma)$ for $\gamma \ge 2$ and $\sigma > 0$,
proved via `BromwichRieszKernel`, `BromwichHalfPlane`, and `LerchLaplaceUniqueness`. -/
theorem rieszKernel_re_eq_bromwichHalfPlaneReal {γ σ : ℝ} (hγ : 2 ≤ γ) (hσ : 0 < σ) (u : ℝ) :
    (laplaceRieszKernel 0 (γ : ℂ) u).re =
      bromwichHalfPlaneReal σ (fun z : ℂ ↦ z ^ (-(γ : ℂ))) u := by
  have hF : HasHalfPlaneDecay 0 0 (fun z : ℂ ↦ z ^ (-(γ : ℂ))) :=
    hasHalfPlaneDecay_cpow_neg_of_le (m := 0) (by simpa using hγ)
  rcases le_or_gt u 0 with hu | hu
  · rw [laplaceRieszKernel_of_nonpos 0 (γ : ℂ) hu, Complex.zero_re,
      bromwichHalfPlaneReal_eq_zero_of_nonpos hF hσ hu]
  · let f : ℝ → ℝ := fun t ↦ (laplaceRieszKernel 0 (γ : ℂ) t).re
    let g : ℝ → ℝ := bromwichHalfPlaneReal σ (fun z : ℂ ↦ z ^ (-(γ : ℂ)))
    have hf_cont : ContinuousOn f (Ioi 0) :=
      (Complex.continuous_re.comp
        (continuous_laplaceRieszKernel (a := 0) (s := (γ : ℂ)) (by simp; linarith))).continuousOn
    have hg_cont : ContinuousOn g (Ioi 0) :=
      (continuous_bromwichHalfPlaneReal hF hσ).continuousOn
    have hγ_pos : 0 < (γ : ℂ).re := by simp; linarith
    have hcexp : ∀ r t : ℝ, Complex.exp (-((r : ℂ) * (t : ℂ))) =
        ((Real.exp (-(r * t)) : ℝ) : ℂ) := fun r t ↦ by
      rw [show -((r : ℂ) * (t : ℂ)) = ((-(r * t) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_exp]
    have hf_int : IntegrableOn (fun t ↦ Real.exp (-(1 * t)) * f t) (Ioi 0) := by
      have hc := (integrable_laplaceRieszKernel_mul_exp_neg_mul (a := 0) (b := 1)
        (by norm_num) hγ_pos).integrableOn (s := Ioi 0)
      refine (Complex.reCLM.integrableOn_comp hc).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      dsimp only [Function.comp_apply, Complex.reCLM_apply, f]
      have h1 : Complex.exp (-(((1 : ℝ) : ℂ) * (t : ℂ))) = ((Real.exp (-(1 * t)) : ℝ) : ℂ) :=
        hcexp 1 t
      rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_comm]
    have hg_int : IntegrableOn (fun t ↦ Real.exp (-(1 * t)) * g t) (Ioi 0) := by
      simpa using integrableOn_exp_neg_mul_bromwichHalfPlaneReal hF hσ zero_lt_one
    have hlap : ∀ r ≥ (1 : ℝ),
        ∫ t in Ioi (0 : ℝ), Real.exp (-(r * t)) * f t =
          ∫ t in Ioi (0 : ℝ), Real.exp (-(r * t)) * g t := by
      intro r hr
      have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
      have hl_f : (∫ t in Ioi (0 : ℝ), Real.exp (-(r * t)) * f t) =
          (1 / (r : ℂ) ^ (γ : ℂ)).re := by
        have hc := integral_laplaceRieszKernel_mul_exp_neg_mul (a := 0) (b := r)
          (by simpa using hr0) hγ_pos
        have hint := integrable_laplaceRieszKernel_mul_exp_neg_mul (a := 0) (b := r)
          (by simpa using hr0) hγ_pos
        have hcomm := Complex.reCLM.integral_comp_comm hint
        simp only [Complex.reCLM_apply] at hcomm
        have hre := congrArg Complex.re hc
        rw [← hcomm] at hre
        have hsupp : (∫ t in Ioi (0 : ℝ), Real.exp (-(r * t)) * f t) =
            ∫ t : ℝ, (laplaceRieszKernel 0 (γ : ℂ) t *
              Complex.exp (-((r : ℂ) * (t : ℂ)))).re := by
          rw [← integral_indicator measurableSet_Ioi]
          refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
          by_cases ht : 0 < t
          · simp only [Set.indicator_of_mem (mem_Ioi.mpr ht), f]
            rw [hcexp r t, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
              sub_zero, mul_comm]
          · have htle : t ≤ 0 := not_lt.mp ht
            simp only [Set.indicator_of_notMem (mt mem_Ioi.mp ht),
              laplaceRieszKernel_of_nonpos 0 (γ : ℂ) htle, zero_mul, Complex.zero_re]
        rw [hsupp, hre]; simp
      have hl_g : (∫ t in Ioi (0 : ℝ), Real.exp (-(r * t)) * g t) =
          ((r : ℂ) ^ (-(γ : ℂ))).re := by
        have heq : (fun t : ℝ ↦ Real.exp (-(r * t)) * g t) =
            fun t : ℝ ↦ Real.exp (-r * t) * g t := by
          ext t; simp [neg_mul]
        rw [heq]
        exact integral_Ioi_exp_neg_mul_bromwichHalfPlaneReal_eq hF hσ hr0
      rw [hl_f, hl_g, cpow_neg_ofReal_eq_inv]
    exact eq_of_laplace_eq_of_continuousOn hf_cont hg_cont hf_int hg_int hlap hu

/-- Helper lemma: for any causal $y \in C^m(\mathbb{R})$ with $y(\tau) = 0$ for $\tau \le t_0$,
the first $m$ iterated derivatives of $y$ at $t_0$ vanish. -/
private lemma iteratedDeriv_eq_zero_of_le {m : ℕ} {t₀ : ℝ} {y : ℝ → ℝ}
    (hy : ContDiff ℝ m y) (hsupp : ∀ τ ≤ t₀, y τ = 0) {k : ℕ} (hk : k ≤ m) :
    iteratedDeriv k y t₀ = 0 := by
  have hzero : ∀ j : ℕ, ∀ τ < t₀, iteratedDeriv j y τ = 0 := by
    intro j
    induction j with
    | zero => intro τ hτ; exact hsupp τ hτ.le
    | succ j ih =>
      intro τ hτ
      have hev : iteratedDeriv j y =ᶠ[𝓝 τ] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hτ] with s hs
        exact ih s (mem_Iio.mp hs)
      rw [iteratedDeriv_succ, hev.deriv_eq, deriv_const]
  have hcont : Continuous (iteratedDeriv k y) :=
    hy.continuous_iteratedDeriv k (by exact_mod_cast hk)
  have hlim : Tendsto (iteratedDeriv k y) (𝓝[<] t₀) (𝓝 (iteratedDeriv k y t₀)) :=
    hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim0 : Tendsto (iteratedDeriv k y) (𝓝[<] t₀) (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact (hzero k τ (mem_Iio.mp hτ)).symm)
  exact tendsto_nhds_unique hlim hlim0

/-- Causal integral Taylor formula: for $m \ge 1$ and $y \in C^m(\mathbb{R})$ with $y(\tau) = 0$
for $\tau \le t_0$,
$y(t) = \frac{1}{(m - 1)!} \int_{t_0}^t (t - s)^{m - 1} y^{(m)}(s)\,\mathrm{d}s$
for all $t \ge t_0$. -/
private lemma causal_taylor_integral {m : ℕ} (hm : 1 ≤ m) {t₀ t : ℝ} {y : ℝ → ℝ}
    (hy : ContDiff ℝ m y) (hsupp : ∀ τ ≤ t₀, y τ = 0) (ht : t₀ ≤ t) :
    y t =
      ∫ s in Ioo t₀ t,
        ((t - s) ^ (m - 1) / ((m - 1).factorial : ℝ)) * iteratedDeriv m y s := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  subst hr
  have htay := taylor_integral_remainder
    (hy.contDiffOn : ContDiffOn ℝ (r + 1 : ℕ) y (uIcc t₀ t))
  have hpoly : taylorWithinEval y r (uIcc t₀ t) t₀ t = 0 := by
    rw [taylor_within_apply]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_le : k ≤ r + 1 := by
      have := Finset.mem_range.mp hk
      omega
    rcases eq_or_lt_of_le ht with rfl | ht_lt
    · rcases k with _ | k
      · simp [hsupp t₀ le_rfl]
      · simp [sub_self]
    · have hder : iteratedDerivWithin k y (uIcc t₀ t) t₀ = iteratedDeriv k y t₀ := by
        rw [uIcc_of_le ht_lt.le]
        exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht_lt)
          (hy.contDiffAt.of_le (by exact_mod_cast hk_le)) ⟨le_rfl, ht_lt.le⟩
      rw [hder, iteratedDeriv_eq_zero_of_le hy hsupp hk_le, smul_zero]
  rw [hpoly, sub_zero] at htay
  rw [htay, intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hlt : t₀ < t := hs.1.trans hs.2
  have hder : iteratedDerivWithin (r + 1) y (uIcc t₀ t) s = iteratedDeriv (r + 1) y s := by
    rw [uIcc_of_le hlt.le]
    exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hlt)
      (hy.contDiffAt.of_le le_rfl) (Ioo_subset_Icc_self hs)
  rw [Nat.succ_sub_one, smul_eq_mul, hder, Nat.succ_eq_add_one]

/-- Complex function $G$ has causal generating-function Taylor remainder of order $p$ at $z = 0$
for symbol $\delta$ at order $\beta$ if there exist $r > 0$ and a holomorphic function $G$ on
`Metric.ball (0 : ℂ) r` with $G(0) = 1$, $G^{(j)}(0) = 0$ for $1 \le j < p$, and
$G(z) = \delta(e^{-z}) / z^\beta$ on `{z ∈ Metric.ball 0 r | 0 < z.re}`. -/
def HasScaledSymbolOrder (β : ℝ) (δ : ℂ → ℂ) (p : ℕ) : Prop :=
  ∃ r > 0, ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) r) ∧
    G 0 = 1 ∧ (∀ j : ℕ, 1 ≤ j → j < p → iteratedDeriv j G 0 = 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) r, 0 < z.re → G z = flmmScaledSymbol β δ z

lemma hasScaledSymbolOrder_def (β : ℝ) (δ : ℂ → ℂ) (p : ℕ) :
    HasScaledSymbolOrder β δ p ↔
      ∃ r > 0, ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) r) ∧
        G 0 = 1 ∧ (∀ j : ℕ, 1 ≤ j → j < p → iteratedDeriv j G 0 = 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) r, 0 < z.re → G z = flmmScaledSymbol β δ z := Iff.rfl

private lemma norm_exp_neg_le_one_of_re_nonneg {z : ℂ} (hz : 0 ≤ z.re) :
    ‖Complex.exp (-z)‖ ≤ 1 := by
  rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff]
  linarith

private lemma hasSum_exp_neg_mul {w : ℕ → ℝ} {δ : ℂ → ℂ}
    (hδ : ∀ ξ : ℂ, ‖ξ‖ ≤ 1 → HasSum (fun k : ℕ ↦ (w k : ℂ) * ξ ^ k) (δ ξ))
    {z : ℂ} (hz : 0 ≤ z.re) :
    HasSum (fun k : ℕ ↦ (w k : ℂ) * Complex.exp (-((k : ℂ) * z))) (δ (Complex.exp (-z))) := by
  refine (hδ (Complex.exp (-z)) (norm_exp_neg_le_one_of_re_nonneg hz)).congr_fun fun k ↦ ?_
  rw [← Complex.exp_nat_mul]
  congr 1; ring_nf

private lemma causal_taylor_eq_riemannLiouvilleIntegral {m : ℕ} (hm : 1 ≤ m) {t₀ t : ℝ}
    {y : ℝ → ℝ} (hy : ContDiff ℝ m y) (hsupp : ∀ τ ≤ t₀, y τ = 0) :
    y t = MeasureTheory.riemannLiouvilleIntegral (m : ℝ) t₀ (iteratedDeriv m y) t := by
  rcases le_or_gt t t₀ with hle | hlt
  · rw [hsupp t hle, MeasureTheory.riemannLiouvilleIntegral_of_le hle]
  · rw [causal_taylor_integral hm hy hsupp hlt.le, MeasureTheory.riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
    subst hr
    rw [Nat.succ_sub_one, Nat.cast_succ, add_sub_cancel_right, Real.rpow_natCast,
      Real.Gamma_nat_eq_factorial, smul_eq_mul]

private lemma riemannLiouvilleIntegral_shift_base {γ : ℝ} (_hγ : 0 < γ) {a b : ℝ} (hab : a ≤ b)
    {g : ℝ → ℝ} (hg : ∀ τ ≤ b, g τ = 0) (u : ℝ) :
    MeasureTheory.riemannLiouvilleIntegral γ a g u =
      MeasureTheory.riemannLiouvilleIntegral γ b g u := by
  rcases le_or_gt u b with hu | hu
  · rw [MeasureTheory.riemannLiouvilleIntegral_of_le hu]
    rcases le_or_gt u a with hua | hua
    · exact MeasureTheory.riemannLiouvilleIntegral_of_le hua g
    · rw [MeasureTheory.riemannLiouvilleIntegral_def]
      exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
        rw [hg s (hs.2.le.trans hu), smul_zero]
  · rw [MeasureTheory.riemannLiouvilleIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def]
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [MeasureTheory.volume.ae_ne b] with s _
    by_cases h1 : s ∈ Ioo b u
    · have h2 : s ∈ Ioo a u := ⟨hab.trans_lt h1.1, h1.2⟩
      simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · simp only [Set.indicator_of_notMem h1]
      by_cases h2 : s ∈ Ioo a u
      · have hsb : s ≤ b := by
          by_contra hgt
          exact h1 ⟨not_le.mp hgt, h2.2⟩
        simp [Set.indicator_of_mem h2, hg s hsb]
      · simp [Set.indicator_of_notMem h2]

private lemma ceil_add_nat_eq {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (j : ℕ) :
    ⌈β + (j : ℝ)⌉₊ = j + 1 := by
  refine ((mem_Ioc_sub_one_iff_eq_ceil (by positivity : 0 < β + (j : ℝ))).mp ?_).symm
  push_cast
  constructor <;> linarith

/-- Uniform Riemann–Liouville formula for higher-order derivatives
${}^{RL}_{t_0} D_t^{\beta + j} y$:
for $0 < \beta \le 1$, $j \in \mathbb{N}$, $m \ge j + 2$, $y \in C^m(\mathbb{R})$ with
$y(\tau) = 0$ for $\tau \le t_0$, and $t_0 \le t$,
$${}^{RL}_{t_0} D_t^{\beta + j} y(t) =
\left(I_{t_0^+}^{m - (\beta + j)} y^{(m)}\right)(t).$$ -/
private lemma rlDeriv_add_nat_eq_riemannLiouvilleIntegral {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    {j m : ℕ} (hm : j + 2 ≤ m) {t₀ T t : ℝ} (ht₀T : t₀ < T) {y : ℝ → ℝ}
    (hy : ContDiff ℝ m y) (hsupp : ∀ τ ≤ t₀, y τ = 0) (ht : t ∈ Icc t₀ T) :
    rlDeriv (β + (j : ℝ)) t₀ y t =
      MeasureTheory.riemannLiouvilleIntegral ((m : ℝ) - (β + (j : ℝ))) t₀
        (iteratedDeriv m y) t := by
  let g : ℝ → ℝ := iteratedDeriv m y
  have hg_cont : Continuous g := hy.continuous_iteratedDeriv m le_rfl
  have hg_supp : ∀ τ ≤ t₀, g τ = 0 := fun τ hτ ↦ by
    refine iteratedDeriv_eq_zero_of_le hy (fun s hs ↦ hsupp s (hs.trans hτ)) le_rfl
  have hceil : ⌈β + (j : ℝ)⌉₊ = j + 1 := ceil_add_nat_eq hβ₀ hβ₁ j
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
  have hγ_pos : 0 < (m : ℝ) - (β + (j : ℝ)) := by
    have : (j + 2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hshift_γ : ∀ u : ℝ,
      MeasureTheory.riemannLiouvilleIntegral ((m : ℝ) - (β + (j : ℝ))) (t₀ - 1) g u =
        MeasureTheory.riemannLiouvilleIntegral ((m : ℝ) - (β + (j : ℝ))) t₀ g u :=
    riemannLiouvilleIntegral_shift_base hγ_pos (by linarith) hg_supp
  have hH_cont : ContinuousOn
      (MeasureTheory.riemannLiouvilleIntegral ((m : ℝ) - (β + (j : ℝ))) (t₀ - 1) g)
      (Icc (t₀ - 1) (T + 1)) :=
    MeasureTheory.continuousOn_riemannLiouvilleIntegral hγ_pos (by linarith) hg_cont.continuousOn
  have ht_Ioo : t ∈ Ioo (t₀ - 1) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [rlDeriv_def, hceil]
  rcases eq_or_lt_of_le hβ₁ with rfl | hβ_lt
  · have hord : ((j + 1 : ℕ) : ℝ) - (1 + (j : ℝ)) = 0 := by push_cast; ring
    rw [hord]
    have hy_eq : rlIntegral 0 t₀ y =
        MeasureTheory.riemannLiouvilleIntegral ((j + 1 : ℕ) : ℝ) (t₀ - 1)
          (MeasureTheory.riemannLiouvilleIntegral ((m : ℝ) - (1 + (j : ℝ))) (t₀ - 1) g) := by
      ext u
      rw [rlIntegral_zero, causal_taylor_eq_riemannLiouvilleIntegral (by omega) hy hsupp,
        ← riemannLiouvilleIntegral_shift_base hm_pos (by linarith : t₀ - 1 ≤ t₀) hg_supp]
      rcases le_or_gt u (t₀ - 1) with hu | hu
      · rw [MeasureTheory.riemannLiouvilleIntegral_of_le hu,
          MeasureTheory.riemannLiouvilleIntegral_of_le hu]
      · rw [MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleIntegral hj_pos hγ_pos
          (hg_cont.continuousOn (s := Icc (t₀ - 1) (max (t₀ - 1) u))) ⟨hu.le, le_max_right _ _⟩]
        congr 1; push_cast; ring
    rw [hy_eq, iteratedDeriv_riemannLiouvilleIntegral_nat (Nat.succ_pos j) hH_cont ht_Ioo,
      hshift_γ]
  · have hord_pos : 0 < ((j + 1 : ℕ) : ℝ) - (β + (j : ℝ)) := by push_cast; linarith
    have h_eq : rlIntegral (((j + 1 : ℕ) : ℝ) - (β + (j : ℝ))) t₀ y =
        MeasureTheory.riemannLiouvilleIntegral ((j + 1 : ℕ) : ℝ) (t₀ - 1)
          (MeasureTheory.riemannLiouvilleIntegral ((m : ℝ) - (β + (j : ℝ))) (t₀ - 1) g) := by
      ext u
      rw [rlIntegral_of_pos hord_pos]
      have hy_eq : ∀ s : ℝ, y s = MeasureTheory.riemannLiouvilleIntegral (m : ℝ) (t₀ - 1) g s :=
        fun s ↦ (causal_taylor_eq_riemannLiouvilleIntegral (by omega) hy hsupp).trans
          (riemannLiouvilleIntegral_shift_base hm_pos (by linarith) hg_supp s).symm
      have hcongr :
          MeasureTheory.riemannLiouvilleIntegral (((j + 1 : ℕ) : ℝ) - (β + (j : ℝ))) t₀ y u =
            MeasureTheory.riemannLiouvilleIntegral (((j + 1 : ℕ) : ℝ) - (β + (j : ℝ))) (t₀ - 1)
              (MeasureTheory.riemannLiouvilleIntegral (m : ℝ) (t₀ - 1) g) u := by
        rw [← riemannLiouvilleIntegral_shift_base hord_pos (by linarith : t₀ - 1 ≤ t₀) hsupp u]
        exact MeasureTheory.riemannLiouvilleIntegral_congr fun s _ ↦ hy_eq s
      rw [hcongr]
      rcases le_or_gt u (t₀ - 1) with hu | hu
      · rw [MeasureTheory.riemannLiouvilleIntegral_of_le hu,
          MeasureTheory.riemannLiouvilleIntegral_of_le hu]
      · rw [MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleIntegral hord_pos
            hm_pos (hg_cont.continuousOn (s := Icc (t₀ - 1) (max (t₀ - 1) u)))
            ⟨hu.le, le_max_right _ _⟩,
          MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleIntegral hj_pos hγ_pos
            (hg_cont.continuousOn (s := Icc (t₀ - 1) (max (t₀ - 1) u)))
            ⟨hu.le, le_max_right _ _⟩]
        congr 1; push_cast; ring
    rw [h_eq, iteratedDeriv_riemannLiouvilleIntegral_nat (Nat.succ_pos j) hH_cont ht_Ioo, hshift_γ]

private lemma im_iteratedDeriv_eq_zero_of_realOn {H : ℂ → ℂ} (hH : AnalyticAt ℂ H 0)
    (hreal : ∃ r₁ > 0, ∀ x : ℝ, 0 < x → x < r₁ → (H (x : ℂ)).im = 0) (j : ℕ) :
    (iteratedDeriv j H 0).im = 0 := by
  induction j generalizing H with
  | zero =>
    obtain ⟨r₁, hr₁, hrx⟩ := hreal
    have hcont_c : ContinuousAt (fun x : ℝ ↦ H (x : ℂ)) (0 : ℝ) :=
      ContinuousAt.comp (g := H) (f := Complex.ofReal) (by simpa using hH.continuousAt)
        Complex.continuous_ofReal.continuousAt
    have hlim : Tendsto (fun x : ℝ ↦ (H (x : ℂ)).im) (𝓝[>] 0) (𝓝 (H 0).im) :=
      ((Complex.continuous_im.tendsto (H ((0 : ℝ) : ℂ))).comp hcont_c).mono_left
        nhdsWithin_le_nhds
    have hlim0 : Tendsto (fun x : ℝ ↦ (H (x : ℂ)).im) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [Ioo_mem_nhdsGT hr₁] with x hx
        exact (hrx x hx.1 hx.2).symm)
    simpa using tendsto_nhds_unique hlim hlim0
  | succ j ih =>
    obtain ⟨r₁, hr₁, hrx⟩ := hreal
    obtain ⟨r₂, hr₂, hball⟩ := Metric.eventually_nhds_iff_ball.mp hH.eventually_analyticAt
    let r : ℝ := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    have hderiv_im : ∀ x : ℝ, 0 < x → x < r → (deriv H (x : ℂ)).im = 0 := by
      intro x hx₀ hx₁
      have hx_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) r₂ := by
        simpa [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hx₀.le] using
          hx₁.trans_le (min_le_right _ _)
      have hd_c : HasDerivAt H (deriv H (x : ℂ)) (x : ℂ) :=
        (hball (x : ℂ) hx_ball).differentiableAt.hasDerivAt
      have hd_r : HasDerivAt (fun t : ℝ ↦ (H (t : ℂ)).im) (deriv H (x : ℂ)).im x := by
        have hcomp := hd_c.comp_ofReal
        have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hcomp
        simpa only [Function.comp_def, Complex.imCLM_apply] using him
      have hev : (fun t : ℝ ↦ (H (t : ℂ)).im) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds hx₀ (hx₁.trans_le (min_le_left _ _))] with t ht
        exact hrx t ht.1 ht.2
      have h0 : HasDerivAt (fun t : ℝ ↦ (H (t : ℂ)).im) 0 x :=
        (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
      exact hd_r.unique h0
    rw [iteratedDeriv_succ']
    exact ih hH.deriv ⟨r, hr, hderiv_im⟩

/-- Local Taylor remainder bound `‖H(z) - ∑_{j < q} (H^(j)(0) / j!) z^j‖ ≤ C ‖z‖^q` on a disk
around `0` for any function `H` complex-analytic at `0`. -/
theorem analyticAt_taylor_bound {H : ℂ → ℂ} (hH : AnalyticAt ℂ H 0) (q : ℕ) :
    ∃ r₁ > 0, ∃ C ≥ 0, ∀ z ∈ Metric.ball (0 : ℂ) r₁,
      ‖H z - ∑ j ∈ Finset.range q, (iteratedDeriv j H 0 / (j.factorial : ℂ)) * z ^ j‖ ≤
        C * ‖z‖ ^ q := by
  obtain ⟨F, hFa, hF⟩ := hH.exists_eq_sum_add_pow_mul q
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hFa.continuousAt.norm.eventually_le_const (by linarith : ‖F 0‖ < ‖F 0‖ + 1))
  refine ⟨r₁, hr₁, ‖F 0‖ + 1, by positivity, fun z hz ↦ ?_⟩
  have hz_eq := hF z
  have hsum : (∑ i ∈ Finset.range q, (z ^ i / (i.factorial : ℂ)) • iteratedDeriv i H 0) =
      ∑ i ∈ Finset.range q, (iteratedDeriv i H 0 / (i.factorial : ℂ)) * z ^ i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_eq_mul]; ring
  rw [hz_eq, hsum, add_sub_cancel_left, smul_eq_mul, norm_mul, norm_pow, mul_comm (‖z‖ ^ q)]
  exact mul_le_mul_of_nonneg_right (hball z hz) (pow_nonneg (norm_nonneg z) q)

/-- Vanishing of polynomial coefficients `d j = 0` (`j < p`) whenever `‖∑_{j < p} d_j x^j‖ ≤ K x^p`
eventually as `x → 0⁺`. -/
theorem eq_zero_of_sum_pow_bound {p : ℕ} {d : ℕ → ℂ} {K : ℝ}
    (hbd : ∀ᶠ x : ℝ in 𝓝[>] 0, ‖∑ j ∈ Finset.range p, d j * (x : ℂ) ^ j‖ ≤ K * x ^ p) :
    ∀ j < p, d j = 0 := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_contra hne
    have hdiv : ∀ᶠ x : ℝ in 𝓝[>] 0,
        0 ≤ K * x ^ (p - j) + ∑ k ∈ Finset.Ico (j + 1) p, ‖d k‖ * x ^ (k - j) - ‖d j‖ := by
      filter_upwards [hbd, Ioo_mem_nhdsGT zero_lt_one] with x _ hx
      have hx0 : 0 < x := hx.1
      have hsplit : ∑ k ∈ Finset.range p, d k * (x : ℂ) ^ k =
          d j * (x : ℂ) ^ j + ∑ k ∈ Finset.Ico (j + 1) p, d k * (x : ℂ) ^ k := by
        rw [← Finset.sum_range_add_sum_Ico _ hj.le,
          Finset.sum_eq_zero (fun k hk ↦ by
            have hkj : k < j := Finset.mem_range.mp hk
            rw [ih k hkj (hkj.trans hj), zero_mul]),
          zero_add, Finset.sum_eq_sum_Ico_succ_bot hj]
      have hnorm : ‖d j‖ * x ^ j ≤ K * x ^ p +
          ∑ k ∈ Finset.Ico (j + 1) p, ‖d k‖ * x ^ k := by
        have h1 : ‖d j * (x : ℂ) ^ j‖ ≤
            ‖∑ k ∈ Finset.range p, d k * (x : ℂ) ^ k‖ +
              ‖∑ k ∈ Finset.Ico (j + 1) p, d k * (x : ℂ) ^ k‖ := by
          have heq : d j * (x : ℂ) ^ j =
              (∑ k ∈ Finset.range p, d k * (x : ℂ) ^ k) -
                ∑ k ∈ Finset.Ico (j + 1) p, d k * (x : ℂ) ^ k := by
            rw [hsplit, add_sub_cancel_right]
          rw [heq]; exact norm_sub_le _ _
        have h2 : ‖d j * (x : ℂ) ^ j‖ = ‖d j‖ * x ^ j := by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx0.le]
        have h3 : ‖∑ k ∈ Finset.Ico (j + 1) p, d k * (x : ℂ) ^ k‖ ≤
            ∑ k ∈ Finset.Ico (j + 1) p, ‖d k‖ * x ^ k := by
          refine (norm_sum_le _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx0.le]
        linarith
      have hxj : 0 < x ^ j := pow_pos hx0 j
      rw [← le_div_iff₀ hxj] at hnorm
      have hdiv_eq : (K * x ^ p + ∑ k ∈ Finset.Ico (j + 1) p, ‖d k‖ * x ^ k) / x ^ j =
          K * x ^ (p - j) + ∑ k ∈ Finset.Ico (j + 1) p, ‖d k‖ * x ^ (k - j) := by
        rw [add_div, Finset.sum_div]
        congr 1
        · rw [mul_div_assoc, div_eq_mul_inv, ← pow_sub₀ _ hx0.ne' hj.le]
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hjk : j ≤ k := by have := Finset.mem_Ico.mp hk; omega
          rw [mul_div_assoc, div_eq_mul_inv, ← pow_sub₀ _ hx0.ne' hjk]
      linarith
    have hlim : Tendsto (fun x : ℝ ↦
        K * x ^ (p - j) + ∑ k ∈ Finset.Ico (j + 1) p, ‖d k‖ * x ^ (k - j) - ‖d j‖)
        (𝓝[>] 0) (𝓝 (0 - ‖d j‖)) := by
      have hpj : p - j ≠ 0 := by omega
      have h2_zero : (∑ k ∈ Finset.Ico (j + 1) p, ‖d k‖ * (0 : ℝ) ^ (k - j)) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hkj : k - j ≠ 0 := by have := Finset.mem_Ico.mp hk; omega
          rw [zero_pow hkj, mul_zero]
      have h_cont : Continuous fun x : ℝ ↦
          K * x ^ (p - j) + ∑ k ∈ Finset.Ico (j + 1) p, ‖d k‖ * x ^ (k - j) - ‖d j‖ := by
        fun_prop
      have h_val : K * (0 : ℝ) ^ (p - j) +
          ∑ k ∈ Finset.Ico (j + 1) p, ‖d k‖ * (0 : ℝ) ^ (k - j) - ‖d j‖ = 0 - ‖d j‖ := by
        rw [zero_pow hpj, mul_zero, h2_zero, zero_add]
      have ht := (h_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [h_val] at ht
    have hle0 : 0 ≤ 0 - ‖d j‖ := ge_of_tendsto hlim hdiv
    exact hne (norm_le_zero_iff.mp (by linarith))

/-- Uniqueness of Taylor coefficients at `0` for an analytic function `H` matching
`∑_{j < p} a_j x^j + O(x^p)` as `x → 0⁺`. -/
theorem analyticAt_eq_of_isBigO {H : ℂ → ℂ} (hH : AnalyticAt ℂ H 0) {p : ℕ}
    {a : ℕ → ℂ}
    (hO : (fun x : ℝ ↦ H (x : ℂ) - ∑ j ∈ Finset.range p, a j * (x : ℂ) ^ j) =O[𝓝[>] (0 : ℝ)]
      fun x ↦ x ^ p) :
    ∀ j < p, iteratedDeriv j H 0 / (j.factorial : ℂ) = a j := by
  obtain ⟨r₁, hr₁, C, _, hbd⟩ := analyticAt_taylor_bound hH p
  let c : ℕ → ℂ := fun j ↦ iteratedDeriv j H 0 / (j.factorial : ℂ)
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨M, hM⟩ := hO
  have hbound : ∀ᶠ x : ℝ in 𝓝[>] 0,
      ‖∑ j ∈ Finset.range p, (c j - a j) * (x : ℂ) ^ j‖ ≤ (C + M) * x ^ p := by
    filter_upwards [hM, Ioo_mem_nhdsGT hr₁] with x hxM hx
    have hx_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) r₁ := by
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hx.1.le] using hx.2
    have hxc : ‖H (x : ℂ) - ∑ k ∈ Finset.range p, c k * (x : ℂ) ^ k‖ ≤ C * x ^ p := by
      simpa [c, Real.norm_of_nonneg hx.1.le] using hbd (x : ℂ) hx_ball
    have hxM' : ‖H (x : ℂ) - ∑ k ∈ Finset.range p, a k * (x : ℂ) ^ k‖ ≤ M * x ^ p := by
      simpa [Real.norm_of_nonneg (pow_nonneg hx.1.le p)] using hxM
    have htri : (∑ k ∈ Finset.range p, (c k - a k) * (x : ℂ) ^ k) =
        (H (x : ℂ) - ∑ k ∈ Finset.range p, a k * (x : ℂ) ^ k) -
          (H (x : ℂ) - ∑ k ∈ Finset.range p, c k * (x : ℂ) ^ k) := by
      rw [sub_sub_sub_cancel_left]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [htri]
    exact (norm_sub_le _ _).trans (by linarith)
  intro j hj
  exact sub_eq_zero.mp (eq_zero_of_sum_pow_bound hbound j hj)

private lemma norm_cpow_eq_rpow_of_ne_zero {z : ℂ} (hz : z ≠ 0) (γ : ℝ) :
    ‖z ^ (γ : ℂ)‖ = ‖z‖ ^ γ := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]

private lemma cpow_mul_ofReal_pos {z : ℂ} (hz : z ≠ 0) {h : ℝ} (hh : 0 < h) (β : ℝ) :
    (z * (h : ℂ)) ^ (β : ℂ) = z ^ (β : ℂ) * ((h ^ β : ℝ) : ℂ) := by
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hlog : Complex.log (h : ℂ) = (Real.log h : ℂ) :=
    Complex.ext (Complex.log_ofReal_re h)
      (by simp [Complex.log_im, Complex.arg_ofReal_of_nonneg hh.le])
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hz hhC), Complex.cpow_def_of_ne_zero hz,
    Complex.log_mul_ofReal h hh z hz, add_mul, Complex.exp_add, Complex.ofReal_cpow hh.le,
    Complex.cpow_def_of_ne_zero hhC, hlog]
  ring

private lemma integrable_norm_one_add_mul_I_rpow {α : ℝ} (hα : α < -1) :
    Integrable (fun v : ℝ ↦ ‖(1 : ℂ) + (v : ℂ) * Complex.I‖ ^ α) volume := by
  have heq : (fun v : ℝ ↦ ‖(1 : ℂ) + (v : ℂ) * Complex.I‖ ^ α) =
      fun v : ℝ ↦ (1 + ‖v‖ ^ 2) ^ (-(-α) / 2) := by
    ext v
    have hsq : ‖(1 : ℂ) + (v : ℂ) * Complex.I‖ = (1 + ‖v‖ ^ 2) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      have hnorm : Complex.normSq ((1 : ℂ) + (v : ℂ) * Complex.I) = 1 + ‖v‖ ^ 2 := by
        simp [Complex.normSq_apply, sq]
      rw [Complex.norm_def, hnorm]
    rw [hsq, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  rw [heq]
  exact integrable_rpow_neg_one_add_norm_sq (E := ℝ) (r := -α) (by simp; linarith)

private lemma norm_one_add_mul_I_cpow_neg_le {m : ℕ} (hm : 2 ≤ m) (v : ℝ) :
    ‖((1 : ℂ) + (v : ℂ) * Complex.I) ^ (-((m : ℝ) : ℂ))‖ ≤ (1 + v ^ 2)⁻¹ := by
  have hz_ne : (1 : ℂ) + (v : ℂ) * Complex.I ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  have h1 : 1 ≤ ‖(1 : ℂ) + (v : ℂ) * Complex.I‖ := one_le_norm_one_add_mul_I v
  have hsq : 1 + v ^ 2 = ‖(1 : ℂ) + (v : ℂ) * Complex.I‖ ^ 2 := by
    simpa [sq, Complex.normSq_apply] using Complex.normSq_eq_norm_sq ((1 : ℂ) + (v : ℂ) * Complex.I)
  rw [show -((m : ℝ) : ℂ) = ((-(m : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    norm_cpow_eq_rpow_of_ne_zero hz_ne (-(m : ℝ)), hsq]
  calc ‖(1 : ℂ) + (v : ℂ) * Complex.I‖ ^ (-(m : ℝ))
      ≤ ‖(1 : ℂ) + (v : ℂ) * Complex.I‖ ^ (-(2 : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le h1 ?_
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
    _ = (‖(1 : ℂ) + (v : ℂ) * Complex.I‖ ^ (2 : ℝ)) ^ (-1 : ℝ) := by
        rw [← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
    _ = (‖(1 : ℂ) + (v : ℂ) * Complex.I‖ ^ 2)⁻¹ := by
        rw [Real.rpow_neg_one]; norm_num

private lemma norm_delta_exp_neg_le {w : ℕ → ℝ} (hw : Summable (fun k : ℕ ↦ |w k|))
    {δ : ℂ → ℂ} (hδ : ∀ ξ : ℂ, ‖ξ‖ ≤ 1 → HasSum (fun k : ℕ ↦ (w k : ℂ) * ξ ^ k) (δ ξ))
    {ζ : ℂ} (hζ : 0 ≤ ζ.re) :
    ‖δ (Complex.exp (-ζ))‖ ≤ ∑' k : ℕ, |w k| := by
  have hs := hasSum_exp_neg_mul hδ hζ
  have hsum_norm : Summable (fun k : ℕ ↦ ‖(w k : ℂ) * Complex.exp (-((k : ℂ) * ζ))‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hw
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (by simp [mul_nonneg (Nat.cast_nonneg k) hζ]))
  refine ((norm_tsum_le_tsum_norm hsum_norm).trans_eq' (by rw [hs.tsum_eq])).trans
    (Summable.tsum_le_tsum (fun k ↦ ?_) hsum_norm hw)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (Real.exp_le_one_iff.mpr (by simp [mul_nonneg (Nat.cast_nonneg k) hζ]))

private lemma causal_riemannLiouvilleIntegral_eq_bromwich (g : ℝ → ℝ) {L γ : ℝ}
    (hγ : 2 ≤ γ) {u : ℝ} (hu : u ≤ L) :
    MeasureTheory.riemannLiouvilleIntegral γ 0 g u =
      ∫ s in Icc 0 L, bromwichHalfPlaneReal 1 (fun z : ℂ ↦ z ^ (-(γ : ℂ))) (u - s) * g s := by
  rcases le_or_gt u 0 with hu₀ | hu₀
  · rw [MeasureTheory.riemannLiouvilleIntegral_of_le hu₀]
    refine (setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_).symm
    rw [← rieszKernel_re_eq_bromwichHalfPlaneReal hγ zero_lt_one,
      laplaceRieszKernel_of_nonpos 0 (γ : ℂ) (by linarith [hs.1]), Complex.zero_re, zero_mul]
  · rw [MeasureTheory.riemannLiouvilleIntegral_def, ← integral_indicator measurableSet_Ioo,
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae ?_
    filter_upwards [MeasureTheory.volume.ae_ne 0, MeasureTheory.volume.ae_ne u] with s hs0 _
    by_cases hs_Ioo : s ∈ Ioo 0 u
    · have hs_Icc : s ∈ Icc 0 L := ⟨hs_Ioo.1.le, hs_Ioo.2.le.trans hu⟩
      rw [Set.indicator_of_mem hs_Ioo, Set.indicator_of_mem hs_Icc, smul_eq_mul]
      congr 1
      rw [← rieszKernel_re_eq_bromwichHalfPlaneReal hγ zero_lt_one,
        laplaceRieszKernel_of_pos 0 (γ : ℂ) (sub_pos.mpr hs_Ioo.2)]
      have hpow : ((u - s : ℝ) : ℂ) ^ ((γ : ℂ) - 1) = (((u - s) ^ (γ - 1) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
          ← Complex.ofReal_cpow (sub_pos.mpr hs_Ioo.2).le]
      rw [hpow, Complex.Gamma_ofReal γ, ← Complex.ofReal_div]
      simp [Complex.ofReal_re]
    · rw [Set.indicator_of_notMem hs_Ioo]
      by_cases hs_Icc : s ∈ Icc 0 L
      · rw [Set.indicator_of_mem hs_Icc]
        have hle : u - s ≤ 0 := by
          by_contra hgt
          exact hs_Ioo ⟨lt_of_le_of_ne hs_Icc.1 (Ne.symm hs0), by linarith⟩
        rw [← rieszKernel_re_eq_bromwichHalfPlaneReal hγ zero_lt_one,
          laplaceRieszKernel_of_nonpos 0 (γ : ℂ) hle, Complex.zero_re, zero_mul]
      · rw [Set.indicator_of_notMem hs_Icc]

private lemma bromwich_inner_diff_bound {β : ℝ} (hβ₀ : 0 < β)
    {q m : ℕ} (hm : q + 2 ≤ m) (hdecay : β - (m : ℝ) + (q : ℝ) < -1)
    (r : ℝ) {w : ℕ → ℝ} (hw_abs : Summable (fun k : ℕ ↦ |w k|))
    {δ : ℂ → ℂ} (hδ : ∀ ξ : ℂ, ‖ξ‖ ≤ 1 → HasSum (fun k : ℕ ↦ (w k : ℂ) * ξ ^ k) (δ ξ))
    {r₀ r₂ C_H b : ℝ} (_hr₀ : 0 < r₀) (hr₂ : 0 < r₂) (hr₂₀ : r₂ ≤ r₀) (hC_H : 0 ≤ C_H)
    {H : ℂ → ℂ}
    (hH_eq : ∀ ζ ∈ Metric.ball (0 : ℂ) r₀, 0 < ζ.re →
      H ζ = Complex.exp (r * ζ) * flmmScaledSymbol β δ ζ)
    (a : ℕ → ℂ) (ha_real : ∀ j : ℕ, (a j).im = 0)
    (hH_bd : ∀ ζ ∈ Metric.ball (0 : ℂ) r₂,
      ‖H ζ - ∑ j ∈ Finset.range q, a j * ζ ^ j‖ ≤ C_H * ‖ζ‖ ^ q)
    {h t' s L : ℝ} (hh₀ : 0 < h) (hh₁ : h ≤ 1) (ht'b : t' ≤ b) (hs0 : 0 ≤ s)
    (_huL : t' + r * h ≤ L) {N : ℕ} (hk_tail : ∀ k : ℕ, N ≤ k → t' + r * h < (k : ℝ) * h) :
    |h ^ (-β) * ∑ k ∈ Finset.range N,
        w k * bromwichHalfPlaneReal 1 (fun ζ : ℂ ↦ ζ ^ (-((m : ℝ) : ℂ)))
          (t' + r * h - (k : ℝ) * h - s) -
      ∑ j ∈ Finset.range q, (a j).re * h ^ j *
        bromwichHalfPlaneReal 1 (fun ζ : ℂ ↦ ζ ^ (-((m : ℝ) - (β + (j : ℝ)) : ℂ))) (t' - s)| ≤
      (Real.exp b / (2 * Real.pi)) *
        (C_H * Real.exp |r| + (∑' k : ℕ, |w k|) * Real.exp |r| * r₂ ^ (-((q : ℝ) + β)) +
          ∑ j ∈ Finset.range q, ‖a j‖ * r₂ ^ (-((q - j : ℕ) : ℝ))) *
        (∫ v : ℝ, ‖(1 : ℂ) + (v : ℂ) * Complex.I‖ ^ (β - (m : ℝ) + (q : ℝ))) * h ^ q := by
  let Φ : ℝ → ℝ → ℝ := fun γ u ↦ bromwichHalfPlaneReal 1 (fun ζ : ℂ ↦ ζ ^ (-(γ : ℂ))) u
  let z : ℝ → ℂ := fun v ↦ (1 : ℂ) + (v : ℂ) * Complex.I
  have hz_ne : ∀ v : ℝ, z v ≠ 0 := fun v h ↦ by have := congrArg Complex.re h; simp [z] at this
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
  have hm2_nat : 2 ≤ m := by omega
  have hF_m : HasHalfPlaneDecay 0 0 (fun ζ : ℂ ↦ ζ ^ (-((m : ℝ) : ℂ))) :=
    hasHalfPlaneDecay_cpow_neg_of_le (m := 0) (by simpa using hm2)
  let u : ℝ := t' + r * h
  let C_w : ℝ := ∑' k : ℕ, |w k|
  let I_int : ℝ := ∫ v : ℝ, ‖z v‖ ^ (β - (m : ℝ) + (q : ℝ))
  have hInt_ble : Integrable (fun v : ℝ ↦ ‖z v‖ ^ (β - (m : ℝ) + (q : ℝ))) volume :=
    integrable_norm_one_add_mul_I_rpow hdecay
  let C_low : ℝ := C_H * Real.exp |r|
  let C_tail_w : ℝ := C_w * Real.exp |r| * r₂ ^ (-((q : ℝ) + β))
  let C_tail_P : ℝ := ∑ j ∈ Finset.range q, ‖a j‖ * r₂ ^ (-((q - j : ℕ) : ℝ))
  have htsum_N : (∑ k ∈ Finset.range N, w k * Φ (m : ℝ) (u - (k : ℝ) * h - s)) =
      ∑' k : ℕ, w k * Φ (m : ℝ) (u - (k : ℝ) * h - s) := by
    refine (tsum_eq_sum fun k hk ↦ ?_).symm
    rw [show Φ (m : ℝ) (u - (k : ℝ) * h - s) = 0 from
      bromwichHalfPlaneReal_eq_zero_of_nonpos hF_m zero_lt_one
        (by linarith [hk_tail k (by simpa using hk)]), mul_zero]
  let F_k : ℕ → ℝ → ℂ := fun k v ↦
    (w k : ℂ) * Complex.exp (z v * ((u - (k : ℝ) * h - s : ℝ) : ℂ)) * (z v) ^ (-((m : ℝ) : ℂ))
  have hFk_int : ∀ k : ℕ, Integrable (F_k k) volume := fun k ↦
    ((hF_m.verticalIntegrable_cexp_mul zero_lt_one (u - (k : ℝ) * h - s)).const_mul
      (w k : ℂ)).congr (Eventually.of_forall fun v ↦ by dsimp [F_k, z]; ring)
  have hFk_sum : Summable fun k : ℕ ↦ ∫ v : ℝ, ‖F_k k v‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) (hw_abs.mul_right (Real.exp (u - s) * ∫ v : ℝ, (1 + v ^ 2)⁻¹))
    calc ∫ v : ℝ, ‖F_k k v‖
        ≤ ∫ v : ℝ, |w k| * (Real.exp (u - s) * (1 + v ^ 2)⁻¹) := by
          refine integral_mono (hFk_int k).norm
            ((integrable_inv_one_add_sq.const_mul _).const_mul _) fun v ↦ ?_
          have hre : (z v * ((u - (k : ℝ) * h - s : ℝ) : ℂ)).re = u - (k : ℝ) * h - s := by simp [z]
          have hexp : Real.exp (u - (k : ℝ) * h - s) ≤ Real.exp (u - s) :=
            Real.exp_le_exp.mpr (by linarith [mul_nonneg (Nat.cast_nonneg k) hh₀.le])
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, hre]
          have h1 := norm_one_add_mul_I_cpow_neg_le hm2_nat v
          calc |w k| * Real.exp (u - (k : ℝ) * h - s) * ‖(z v) ^ (-((m : ℝ) : ℂ))‖
              ≤ |w k| * Real.exp (u - s) * (1 + v ^ 2)⁻¹ := by gcongr
            _ = _ := by ring
      _ = |w k| * (Real.exp (u - s) * ∫ v : ℝ, (1 + v ^ 2)⁻¹) := by
          rw [integral_const_mul, integral_const_mul]
  have htsum_int := integral_tsum_of_summable_integral_norm hFk_int hFk_sum
  let G_lhs : ℝ → ℂ := fun v ↦ Complex.exp (z v * ((t' - s : ℝ) : ℂ)) *
    Complex.exp ((r : ℂ) * (z v * (h : ℂ))) *
      δ (Complex.exp (-(z v * (h : ℂ)))) * (z v) ^ (-((m : ℝ) : ℂ))
  have hpt : ∀ v : ℝ, (∑' k : ℕ, F_k k v) = G_lhs v := fun v ↦ by
    have hre_zh : 0 ≤ (z v * (h : ℂ)).re := by
      have : (z v * (h : ℂ)).re = h := by simp [z]
      linarith
    have hmul_w := (hasSum_exp_neg_mul hδ hre_zh).mul_left
      (Complex.exp (z v * ((u - s : ℝ) : ℂ)) * (z v) ^ (-((m : ℝ) : ℂ)))
    have hEq : ∀ k : ℕ, F_k k v = Complex.exp (z v * ((u - s : ℝ) : ℂ)) *
        (z v) ^ (-((m : ℝ) : ℂ)) *
        ((w k : ℂ) * Complex.exp (-((k : ℂ) * (z v * (h : ℂ))))) := fun k ↦ by
      dsimp [F_k]
      rw [show Complex.exp (z v * ((u - (k : ℝ) * h - s : ℝ) : ℂ)) =
          Complex.exp (z v * ((u - s : ℝ) : ℂ)) * Complex.exp (-((k : ℂ) * (z v * (h : ℂ)))) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]
      ring
    have hGl : Complex.exp (z v * ((u - s : ℝ) : ℂ)) * (z v) ^ (-((m : ℝ) : ℂ)) *
        δ (Complex.exp (-(z v * (h : ℂ)))) = G_lhs v := by
      dsimp [G_lhs, u]
      rw [show Complex.exp (z v * ((t' + r * h - s : ℝ) : ℂ)) =
          Complex.exp (z v * ((t' - s : ℝ) : ℂ)) * Complex.exp ((r : ℂ) * (z v * (h : ℂ))) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]
      ring
    rw [← hGl]
    exact (hmul_w.congr_fun hEq).tsum_eq
  have hGlhs_int : Integrable G_lhs volume := by
    have hmeas : AEStronglyMeasurable G_lhs volume := by
      rw [show G_lhs = fun v ↦ ∑' k : ℕ, F_k k v from funext fun v ↦ (hpt v).symm]
      exact AEStronglyMeasurable.tsum fun k ↦ (hFk_int k).aestronglyMeasurable
    refine (integrable_inv_one_add_sq.const_mul (C_w * Real.exp (u - s))).mono' hmeas
      (Eventually.of_forall fun v ↦ ?_)
    have hexp1 : ‖Complex.exp (z v * ((t' - s : ℝ) : ℂ))‖ = Real.exp (t' - s) := by
      rw [Complex.norm_exp]; simp [z]
    have hexp2 : ‖Complex.exp ((r : ℂ) * (z v * (h : ℂ)))‖ = Real.exp (r * h) := by
      rw [Complex.norm_exp]; simp [z]
    have hre_zh : 0 ≤ (z v * (h : ℂ)).re := by
      have : (z v * (h : ℂ)).re = h := by simp [z]
      linarith
    dsimp [G_lhs]
    rw [norm_mul, norm_mul, norm_mul, hexp1, hexp2]
    have h1 := norm_delta_exp_neg_le hw_abs hδ hre_zh
    have h2 := norm_one_add_mul_I_cpow_neg_le hm2_nat v
    calc Real.exp (t' - s) * Real.exp (r * h) * ‖δ (Complex.exp (-(z v * (h : ℂ))))‖ *
          ‖(z v) ^ (-((m : ℝ) : ℂ))‖
        ≤ Real.exp (t' - s) * Real.exp (r * h) * C_w * (1 + v ^ 2)⁻¹ := by gcongr
      _ = C_w * Real.exp (u - s) * (1 + v ^ 2)⁻¹ := by
          dsimp [u]; rw [show t' + r * h - s = (t' - s) + r * h by ring, Real.exp_add]; ring
  have htsum_Φ : (∑' k : ℕ, w k * Φ (m : ℝ) (u - (k : ℝ) * h - s)) =
      (1 / (2 * Real.pi)) * ∫ v : ℝ, (G_lhs v).re := by
    have h1 : ∀ k : ℕ, w k * Φ (m : ℝ) (u - (k : ℝ) * h - s) =
        (1 / (2 * Real.pi)) * (∫ v : ℝ, F_k k v).re := fun k ↦ by
      simp only [Φ, bromwichHalfPlaneReal_def, bromwichHalfPlane_def, verticalLineIntegral_def]
      have hFk_eq : F_k k = fun v : ℝ ↦ (w k : ℂ) *
          (Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) * ((u - (k : ℝ) * h - s : ℝ) : ℂ)) *
            ((1 : ℂ) + (v : ℂ) * Complex.I) ^ (-((m : ℝ) : ℂ))) := by
        ext v; dsimp [F_k, z]; ring
      rw [hFk_eq, integral_const_mul, Complex.re_ofReal_mul]
      have hpi_re : (1 / (2 * (Real.pi : ℂ)) *
            ∫ y : ℝ, Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) *
                ((u - (k : ℝ) * h - s : ℝ) : ℂ)) *
              ((1 : ℂ) + (y : ℂ) * Complex.I) ^ (-((m : ℝ) : ℂ))).re =
          (1 / (2 * Real.pi)) * (∫ y : ℝ, Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) *
              ((u - (k : ℝ) * h - s : ℝ) : ℂ)) *
            ((1 : ℂ) + (y : ℂ) * Complex.I) ^ (-((m : ℝ) : ℂ))).re := by
        have hcast : (1 / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hcast, Complex.re_ofReal_mul]
      calc w k * (1 / (2 * (Real.pi : ℂ)) * ∫ y : ℝ, Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) *
              ((u - (k : ℝ) * h - s : ℝ) : ℂ)) *
              ((1 : ℂ) + (y : ℂ) * Complex.I) ^ (-((m : ℝ) : ℂ))).re
          = w k * ((1 / (2 * Real.pi)) * (∫ y : ℝ, Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) *
              ((u - (k : ℝ) * h - s : ℝ) : ℂ)) *
              ((1 : ℂ) + (y : ℂ) * Complex.I) ^ (-((m : ℝ) : ℂ))).re) := by rw [hpi_re]
        _ = (1 / (2 * Real.pi)) * (w k * (∫ y : ℝ, Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) *
              ((u - (k : ℝ) * h - s : ℝ) : ℂ)) *
              ((1 : ℂ) + (y : ℂ) * Complex.I) ^ (-((m : ℝ) : ℂ))).re) := by ring
    have hsum_F : Summable (fun k : ℕ ↦ ∫ v : ℝ, F_k k v) :=
      (hasSum_integral_of_summable_integral_norm hFk_int hFk_sum).summable
    have htsum_re : (∑' x : ℕ, (∫ v : ℝ, F_k x v).re) = (∑' x : ℕ, ∫ v : ℝ, F_k x v).re :=
      (Complex.reCLM.map_tsum hsum_F).symm
    have hre_comm := Complex.reCLM.integral_comp_comm hGlhs_int
    simp only [Complex.reCLM_apply] at hre_comm
    calc (∑' k : ℕ, w k * Φ (m : ℝ) (u - (k : ℝ) * h - s))
        = ∑' k : ℕ, (1 / (2 * Real.pi)) * (∫ v : ℝ, F_k k v).re := tsum_congr h1
      _ = (1 / (2 * Real.pi)) * ∑' k : ℕ, (∫ v : ℝ, F_k k v).re := tsum_mul_left
      _ = (1 / (2 * Real.pi)) * ∫ v : ℝ, (G_lhs v).re := by
          rw [htsum_re, htsum_int,
            show (∫ v : ℝ, ∑' k : ℕ, F_k k v) = ∫ v : ℝ, G_lhs v from
              integral_congr_ae (Eventually.of_forall hpt), ← hre_comm]
  let E : ℝ → ℂ := fun v ↦
    Complex.exp ((r : ℂ) * (z v * (h : ℂ))) * flmmScaledSymbol β δ (z v * (h : ℂ)) -
      ∑ j ∈ Finset.range q, a j * (z v * (h : ℂ)) ^ j
  let G_diff : ℝ → ℂ := fun v ↦
    Complex.exp (z v * ((t' - s : ℝ) : ℂ)) * E v * (z v) ^ (-((m : ℝ) - β : ℂ))
  have hpow_j : ∀ (j : ℕ) (v : ℝ),
      (z v * (h : ℂ)) ^ j * (z v) ^ (-((m : ℝ) - β : ℂ)) =
        (h : ℂ) ^ j * (z v) ^ (-((m : ℝ) - (β + (j : ℝ)) : ℂ)) := fun j v ↦ by
    rw [mul_pow, ← Complex.cpow_natCast (z v) j]
    calc (z v) ^ (j : ℂ) * (h : ℂ) ^ j * (z v) ^ (-((m : ℝ) - β : ℂ))
        = (h : ℂ) ^ j * ((z v) ^ (j : ℂ) * (z v) ^ (-((m : ℝ) - β : ℂ))) := by ring
      _ = (h : ℂ) ^ j * (z v) ^ (-((m : ℝ) - (β + (j : ℝ)) : ℂ)) := by
          rw [← Complex.cpow_add _ _ (hz_ne v)]; congr 2; push_cast; ring
  have hG_rhs_int : ∀ j ∈ Finset.range q, Integrable (fun v : ℝ ↦
      Complex.exp (z v * ((t' - s : ℝ) : ℂ)) *
        (a j * (z v * (h : ℂ)) ^ j * (z v) ^ (-((m : ℝ) - β : ℂ)))) volume := fun j hj ↦ by
    have hj_mem : j < q := Finset.mem_range.mp hj
    have hγ₂ : 2 ≤ (m : ℝ) - (β + (j : ℝ)) := by
      have : ((q : ℝ) + 2) ≤ (m : ℝ) := by exact_mod_cast hm
      have : ((j : ℝ) + 1) ≤ (q : ℝ) := by exact_mod_cast hj_mem
      linarith
    have hdec := hasHalfPlaneDecay_cpow_neg_of_le (m := 0) (by simpa using hγ₂)
    refine ((hdec.verticalIntegrable_cexp_mul zero_lt_one (t' - s)).const_mul
      (a j * (h : ℂ) ^ j)).congr (Eventually.of_forall fun v ↦ ?_)
    calc a j * (h : ℂ) ^ j *
          (Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) * ((t' - s : ℝ) : ℂ)) *
            ((1 : ℂ) + (v : ℂ) * Complex.I) ^ (-(((m : ℝ) - (β + (j : ℝ)) : ℝ) : ℂ)))
        = Complex.exp (z v * ((t' - s : ℝ) : ℂ)) * a j *
            ((h : ℂ) ^ j * (z v) ^ (-((m : ℝ) - (β + (j : ℝ)) : ℂ))) := by
          dsimp [z]; push_cast; ring
      _ = Complex.exp (z v * ((t' - s : ℝ) : ℂ)) *
            (a j * (z v * (h : ℂ)) ^ j * (z v) ^ (-((m : ℝ) - β : ℂ))) := by
          rw [← hpow_j j v]; ring
  have hGdiff_eq : ∀ v : ℝ, G_diff v = ((h ^ (-β) : ℝ) : ℂ) * G_lhs v -
      ∑ j ∈ Finset.range q, Complex.exp (z v * ((t' - s : ℝ) : ℂ)) *
        (a j * (z v * (h : ℂ)) ^ j * (z v) ^ (-((m : ℝ) - β : ℂ))) := by
    intro v
    have hzh_ne : (z v * (h : ℂ)) ^ (β : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr
      (Or.inl (mul_ne_zero (hz_ne v) (Complex.ofReal_ne_zero.mpr hh₀.ne')))
    have hterm1 : Complex.exp (z v * ((t' - s : ℝ) : ℂ)) *
        (Complex.exp ((r : ℂ) * (z v * (h : ℂ))) * flmmScaledSymbol β δ (z v * (h : ℂ))) *
        (z v) ^ (-((m : ℝ) - β : ℂ)) = ((h ^ (-β) : ℝ) : ℂ) * G_lhs v := by
      rw [flmmScaledSymbol_def, cpow_mul_ofReal_pos (hz_ne v) hh₀ β]
      have hz_comb : (z v) ^ (-((m : ℝ) - β : ℂ)) =
          (z v) ^ (β : ℂ) * (z v) ^ (-((m : ℝ) : ℂ)) := by
        rw [← Complex.cpow_add _ _ (hz_ne v)]; congr 1; push_cast; ring
      rw [hz_comb]
      have hdiv_eq :
          (z v) ^ (β : ℂ) / ((z v) ^ (β : ℂ) * ((h ^ β : ℝ) : ℂ)) = ((h ^ (-β) : ℝ) : ℂ) := by
        have hzβ_ne : (z v) ^ (β : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (hz_ne v))
        calc (z v) ^ (β : ℂ) / ((z v) ^ (β : ℂ) * ((h ^ β : ℝ) : ℂ))
            = ((h ^ β : ℝ) : ℂ)⁻¹ := by rw [div_mul_cancel_left₀ hzβ_ne]
          _ = ((h ^ (-β) : ℝ) : ℂ) := by rw [Real.rpow_neg hh₀.le, Complex.ofReal_inv]
      calc Complex.exp (z v * ((t' - s : ℝ) : ℂ)) *
            (Complex.exp ((r : ℂ) * (z v * (h : ℂ))) *
              (δ (Complex.exp (-(z v * (h : ℂ)))) / ((z v) ^ (β : ℂ) * ((h ^ β : ℝ) : ℂ)))) *
            ((z v) ^ (β : ℂ) * (z v) ^ (-((m : ℝ) : ℂ)))
          = (Complex.exp (z v * ((t' - s : ℝ) : ℂ)) * Complex.exp ((r : ℂ) * (z v * (h : ℂ))) *
              δ (Complex.exp (-(z v * (h : ℂ)))) * (z v) ^ (-((m : ℝ) : ℂ))) *
              ((z v) ^ (β : ℂ) / ((z v) ^ (β : ℂ) * ((h ^ β : ℝ) : ℂ))) := by ring
        _ = ((h ^ (-β) : ℝ) : ℂ) * G_lhs v := by rw [hdiv_eq]; dsimp [G_lhs]; ring
    have hG_lhs_sub : G_diff v =
        Complex.exp (z v * ((t' - s : ℝ) : ℂ)) *
          (Complex.exp ((r : ℂ) * (z v * (h : ℂ))) * flmmScaledSymbol β δ (z v * (h : ℂ))) *
          (z v) ^ (-((m : ℝ) - β : ℂ)) -
        ∑ j ∈ Finset.range q, Complex.exp (z v * ((t' - s : ℝ) : ℂ)) *
          (a j * (z v * (h : ℂ)) ^ j * (z v) ^ (-((m : ℝ) - β : ℂ))) := by
      dsimp [G_diff, E]
      rw [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [hG_lhs_sub, hterm1]
  have hdiff_int_eq : h ^ (-β) * ∑ k ∈ Finset.range N, w k * Φ (m : ℝ) (u - (k : ℝ) * h - s) -
      ∑ j ∈ Finset.range q, (a j).re * h ^ j * Φ ((m : ℝ) - (β + (j : ℝ))) (t' - s) =
      (1 / (2 * Real.pi)) * ∫ v : ℝ, (G_diff v).re := by
    have hterm_lhs : h ^ (-β) * ∑ k ∈ Finset.range N, w k * Φ (m : ℝ) (u - (k : ℝ) * h - s) =
        (1 / (2 * Real.pi)) * ∫ v : ℝ, (((h ^ (-β) : ℝ) : ℂ) * G_lhs v).re := by
      rw [htsum_N, htsum_Φ]
      have hcomm := Complex.reCLM.integral_comp_comm (hGlhs_int.const_mul ((h ^ (-β) : ℝ) : ℂ))
      simp only [Complex.reCLM_apply] at hcomm
      rw [hcomm, integral_const_mul, Complex.re_ofReal_mul]
      have hcomm2 := Complex.reCLM.integral_comp_comm hGlhs_int
      simp only [Complex.reCLM_apply] at hcomm2; rw [← hcomm2]; ring
    have hterm_rhs : (∑ j ∈ Finset.range q, (a j).re * h ^ j *
          Φ ((m : ℝ) - (β + (j : ℝ))) (t' - s)) =
        (1 / (2 * Real.pi)) * ∫ v : ℝ,
          (∑ j ∈ Finset.range q, Complex.exp (z v * ((t' - s : ℝ) : ℂ)) *
            (a j * (z v * (h : ℂ)) ^ j * (z v) ^ (-((m : ℝ) - β : ℂ)))).re := by
      have hterm_j : ∀ j ∈ Finset.range q, (a j).re * h ^ j * Φ ((m : ℝ) - (β + (j : ℝ))) (t' - s) =
          (1 / (2 * Real.pi)) * ∫ v : ℝ, (Complex.exp (z v * ((t' - s : ℝ) : ℂ)) *
            (a j * (z v * (h : ℂ)) ^ j * (z v) ^ (-((m : ℝ) - β : ℂ)))).re := fun j hj ↦ by
        have ha_eq : (((a j).re : ℝ) : ℂ) = a j := Complex.ext rfl (ha_real j).symm
        have ha_mul : (((a j).re * h ^ j : ℝ) : ℂ) = a j * (h : ℂ) ^ j := by
          push_cast; rw [ha_eq]
        simp only [Φ, bromwichHalfPlaneReal_def, bromwichHalfPlane_def, verticalLineIntegral_def]
        have hcomm := Complex.reCLM.integral_comp_comm (hG_rhs_int j hj)
        simp only [Complex.reCLM_apply] at hcomm
        have hpow_int : (∫ v : ℝ, Complex.exp (z v * ((t' - s : ℝ) : ℂ)) *
              (a j * (z v * (h : ℂ)) ^ j * (z v) ^ (-((m : ℝ) - β : ℂ)))) =
            (a j * (h : ℂ) ^ j) * ∫ v : ℝ,
              Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) * ((t' - s : ℝ) : ℂ)) *
                ((1 : ℂ) + (v : ℂ) * Complex.I) ^ (-(((m : ℝ) - (β + (j : ℝ)) : ℝ) : ℂ)) := by
          rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
          have hj_eq : (z v * (h : ℂ)) ^ j * (z v) ^ (-((m : ℝ) - β : ℂ)) =
              (h : ℂ) ^ j * (z v) ^ (-((m : ℝ) - (β + (j : ℝ)) : ℂ)) := hpow_j j v
          calc Complex.exp (z v * ((t' - s : ℝ) : ℂ)) *
                (a j * (z v * (h : ℂ)) ^ j * (z v) ^ (-((m : ℝ) - β : ℂ)))
              = Complex.exp (z v * ((t' - s : ℝ) : ℂ)) * a j *
                  ((z v * (h : ℂ)) ^ j * (z v) ^ (-((m : ℝ) - β : ℂ))) := by ring
            _ = Complex.exp (z v * ((t' - s : ℝ) : ℂ)) * a j *
                  ((h : ℂ) ^ j * (z v) ^ (-((m : ℝ) - (β + (j : ℝ)) : ℂ))) := by rw [hj_eq]
            _ = (a j * (h : ℂ) ^ j) *
                  (Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) * ((t' - s : ℝ) : ℂ)) *
                    ((1 : ℂ) + (v : ℂ) * Complex.I) ^ (-(((m : ℝ) - (β + (j : ℝ)) : ℝ) : ℂ))) := by
                dsimp [z]; push_cast; ring
        have hI_re : ((a j * (h : ℂ) ^ j) * ∫ v : ℝ,
              Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) * ((t' - s : ℝ) : ℂ)) *
                ((1 : ℂ) + (v : ℂ) * Complex.I) ^ (-(((m : ℝ) - (β + (j : ℝ)) : ℝ) : ℂ))).re =
            ((a j).re * h ^ j) * (∫ v : ℝ,
              Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) * ((t' - s : ℝ) : ℂ)) *
                ((1 : ℂ) + (v : ℂ) * Complex.I) ^ (-(((m : ℝ) - (β + (j : ℝ)) : ℝ) : ℂ))).re := by
          rw [← ha_mul, Complex.re_ofReal_mul]
        have hpi_re : (1 / (2 * (Real.pi : ℂ)) *
              ∫ y : ℝ, Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) * ((t' - s : ℝ) : ℂ)) *
                ((1 : ℂ) + (y : ℂ) * Complex.I) ^ (-(((m : ℝ) - (β + (j : ℝ)) : ℝ) : ℂ))).re =
            (1 / (2 * Real.pi)) * (∫ y : ℝ,
              Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) * ((t' - s : ℝ) : ℂ)) *
                ((1 : ℂ) + (y : ℂ) * Complex.I) ^ (-(((m : ℝ) - (β + (j : ℝ)) : ℝ) : ℂ))).re := by
          have hcast : (1 / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
            push_cast; rfl
          rw [hcast, Complex.re_ofReal_mul]
        rw [hcomm, hpow_int, hI_re]
        calc (a j).re * h ^ j * (1 / (2 * (Real.pi : ℂ)) *
              ∫ y : ℝ, Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) * ((t' - s : ℝ) : ℂ)) *
                ((1 : ℂ) + (y : ℂ) * Complex.I) ^ (-(((m : ℝ) - (β + (j : ℝ)) : ℝ) : ℂ))).re
            = (a j).re * h ^ j * ((1 / (2 * Real.pi)) * (∫ y : ℝ,
                Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) * ((t' - s : ℝ) : ℂ)) *
                  ((1 : ℂ) + (y : ℂ) * Complex.I) ^
                    (-(((m : ℝ) - (β + (j : ℝ)) : ℝ) : ℂ))).re) := by rw [hpi_re]
          _ = (1 / (2 * Real.pi)) * ((a j).re * h ^ j * (∫ y : ℝ,
                Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) * ((t' - s : ℝ) : ℂ)) *
                  ((1 : ℂ) + (y : ℂ) * Complex.I) ^
                    (-(((m : ℝ) - (β + (j : ℝ)) : ℝ) : ℂ))).re) := by ring
      rw [Finset.sum_congr rfl hterm_j, ← Finset.mul_sum]
      congr 1
      have hsum_int : (∑ j ∈ Finset.range q, ∫ v : ℝ,
            (Complex.exp (z v * ((t' - s : ℝ) : ℂ)) *
              (a j * (z v * (h : ℂ)) ^ j * (z v) ^ (-((m : ℝ) - β : ℂ)))).re) =
          ∫ v : ℝ, ∑ j ∈ Finset.range q,
            (Complex.exp (z v * ((t' - s : ℝ) : ℂ)) *
              (a j * (z v * (h : ℂ)) ^ j * (z v) ^ (-((m : ℝ) - β : ℂ)))).re :=
        (integral_finsetSum _ fun j hj ↦ Complex.reCLM.integrable_comp (hG_rhs_int j hj)).symm
      rw [hsum_int]
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      exact (Complex.re_sum _ _).symm
    rw [hterm_lhs, hterm_rhs, ← mul_sub]
    congr 1
    have hsub_int : (∫ v : ℝ, (((h ^ (-β) : ℝ) : ℂ) * G_lhs v).re) -
          ∫ v : ℝ, (∑ j ∈ Finset.range q, Complex.exp (z v * ((t' - s : ℝ) : ℂ)) *
            (a j * (z v * (h : ℂ)) ^ j * (z v) ^ (-((m : ℝ) - β : ℂ)))).re =
        ∫ v : ℝ, ((((h ^ (-β) : ℝ) : ℂ) * G_lhs v).re -
          (∑ j ∈ Finset.range q, Complex.exp (z v * ((t' - s : ℝ) : ℂ)) *
            (a j * (z v * (h : ℂ)) ^ j * (z v) ^ (-((m : ℝ) - β : ℂ)))).re) :=
      (integral_sub
        (Complex.reCLM.integrable_comp (hGlhs_int.const_mul ((h ^ (-β) : ℝ) : ℂ)))
        (Complex.reCLM.integrable_comp (integrable_finsetSum _ hG_rhs_int))).symm
    rw [hsub_int]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    exact congrArg Complex.re (hGdiff_eq v).symm
  have hGdiff_int : Integrable G_diff volume := by
    rw [show G_diff = fun v ↦ ((h ^ (-β) : ℝ) : ℂ) * G_lhs v -
        ∑ j ∈ Finset.range q, Complex.exp (z v * ((t' - s : ℝ) : ℂ)) *
          (a j * (z v * (h : ℂ)) ^ j * (z v) ^ (-((m : ℝ) - β : ℂ))) from funext hGdiff_eq]
    exact (hGlhs_int.const_mul _).sub (integrable_finsetSum _ hG_rhs_int)
  have hGdiff_norm : ∀ v : ℝ, ‖G_diff v‖ ≤
      Real.exp b * (C_low + C_tail_w + C_tail_P) * h ^ q * ‖z v‖ ^ (β - (m : ℝ) + (q : ℝ)) := by
    intro v
    have hexp_ts : ‖Complex.exp (z v * ((t' - s : ℝ) : ℂ))‖ ≤ Real.exp b := by
      rw [Complex.norm_exp]; simp only [z, Complex.mul_re, Complex.add_re, Complex.one_re,
        Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
        Complex.I_im, mul_one, add_zero, sub_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    have hz_pow : ‖(z v) ^ (-((m : ℝ) - β : ℂ))‖ = ‖z v‖ ^ (β - (m : ℝ)) := by
      rw [show -((m : ℝ) - β : ℂ) = ((β - (m : ℝ) : ℝ) : ℂ) by push_cast; ring,
        norm_cpow_eq_rpow_of_ne_zero (hz_ne v)]
    have hE_bd : ‖E v‖ ≤ (C_low + C_tail_w + C_tail_P) * h ^ q * ‖z v‖ ^ (q : ℝ) := by
      by_cases hball : ‖z v * (h : ℂ)‖ < r₂
      · have hz_ball : z v * (h : ℂ) ∈ Metric.ball (0 : ℂ) r₀ := by
          simpa [Metric.mem_ball, dist_zero_right] using hball.trans_le hr₂₀
        have hz_ball1 : z v * (h : ℂ) ∈ Metric.ball (0 : ℂ) r₂ := by
          simpa [Metric.mem_ball, dist_zero_right] using hball
        have hE_eq : E v = H (z v * (h : ℂ)) -
            ∑ j ∈ Finset.range q, a j * (z v * (h : ℂ)) ^ j := by
          dsimp [E]; rw [hH_eq _ hz_ball (by simp [z, hh₀])]
        rw [hE_eq]
        have h1 := hH_bd _ hz_ball1
        rw [norm_mul, Complex.norm_of_nonneg hh₀.le, mul_pow, mul_comm (‖z v‖ ^ q)] at h1
        have hC_le : C_H ≤ C_low + C_tail_w + C_tail_P := by
          have hCl : C_H ≤ C_low := le_mul_of_one_le_right hC_H (Real.one_le_exp (abs_nonneg r))
          have hCw_nn : 0 ≤ C_tail_w := by
            dsimp [C_tail_w]; exact mul_nonneg (mul_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _)
              (Real.exp_pos _).le) (Real.rpow_nonneg hr₂.le _)
          have hCtP : 0 ≤ C_tail_P := Finset.sum_nonneg fun j _ ↦ by positivity
          linarith
        rw [Real.rpow_natCast]
        exact h1.trans (by rw [← mul_assoc]; gcongr)
      · have hge' : r₂ / h ≤ ‖z v‖ := by
          rw [div_le_iff₀ hh₀, ← Complex.norm_of_nonneg hh₀.le, ← norm_mul]
          exact not_lt.mp hball
        have hexp_rh : ‖Complex.exp ((r : ℂ) * (z v * (h : ℂ)))‖ ≤ Real.exp |r| := by
          rw [Complex.norm_exp]
          have hre : ((r : ℂ) * (z v * (h : ℂ))).re = r * h := by
            simp [z]
          rw [hre]
          exact Real.exp_le_exp.mpr (by
            calc r * h ≤ |r * h| := le_abs_self _
              _ = |r| * h := by rw [abs_mul, abs_of_pos hh₀]
              _ ≤ |r| * 1 := mul_le_mul_of_nonneg_left hh₁ (abs_nonneg r)
              _ = |r| := mul_one _)
        have hflmm_bd : ‖flmmScaledSymbol β δ (z v * (h : ℂ))‖ ≤ C_w * (h * ‖z v‖) ^ (-β) := by
          rw [flmmScaledSymbol_def, norm_div, norm_cpow_eq_rpow_of_ne_zero
              (mul_ne_zero (hz_ne v) (Complex.ofReal_ne_zero.mpr hh₀.ne')) β,
            norm_mul, Complex.norm_of_nonneg hh₀.le, mul_comm ‖z v‖ h,
            div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
          exact mul_le_mul_of_nonneg_right
            (norm_delta_exp_neg_le hw_abs hδ (by simp [z, hh₀.le]))
            (Real.rpow_nonneg (by positivity) (-β))
        have hterm1 : ‖Complex.exp ((r : ℂ) * (z v * (h : ℂ))) *
              flmmScaledSymbol β δ (z v * (h : ℂ))‖ ≤ C_tail_w * h ^ q * ‖z v‖ ^ (q : ℝ) := by
          have hz_neg_exp : ‖z v‖ ^ (-β) ≤
              r₂ ^ (-((q : ℝ) + β)) * h ^ ((q : ℝ) + β) * ‖z v‖ ^ (q : ℝ) := by
            have hrpow_cmp := Real.rpow_le_rpow_of_nonpos (div_pos hr₂ hh₀) hge'
              (by linarith : -((q : ℝ) + β) ≤ 0)
            have hrpow_div : (r₂ / h) ^ (-((q : ℝ) + β)) =
                r₂ ^ (-((q : ℝ) + β)) * h ^ ((q : ℝ) + β) := by
              rw [Real.div_rpow hr₂.le hh₀.le, div_eq_mul_inv, ← Real.rpow_neg hh₀.le, neg_neg]
            have hz_split : ‖z v‖ ^ (-β) = ‖z v‖ ^ (-((q : ℝ) + β)) * ‖z v‖ ^ (q : ℝ) := by
              rw [← Real.rpow_add (norm_pos_iff.mpr (hz_ne v))]; congr 1; ring
            rw [hz_split, ← hrpow_div]
            exact mul_le_mul_of_nonneg_right hrpow_cmp (Real.rpow_nonneg (norm_nonneg _) _)
          calc ‖Complex.exp ((r : ℂ) * (z v * (h : ℂ))) *
                  flmmScaledSymbol β δ (z v * (h : ℂ))‖
              = ‖Complex.exp ((r : ℂ) * (z v * (h : ℂ)))‖ *
                  ‖flmmScaledSymbol β δ (z v * (h : ℂ))‖ := norm_mul _ _
            _ ≤ Real.exp |r| * (C_w * (h ^ (-β) * ‖z v‖ ^ (-β))) := by
                rw [← Real.mul_rpow hh₀.le (norm_nonneg _)]; gcongr
            _ ≤ Real.exp |r| * (C_w * (h ^ (-β) *
                  (r₂ ^ (-((q : ℝ) + β)) * h ^ ((q : ℝ) + β) * ‖z v‖ ^ (q : ℝ)))) := by
                have hCw_nn : 0 ≤ C_w := tsum_nonneg fun _ ↦ abs_nonneg _
                gcongr
            _ = C_tail_w * (h ^ (-β) * h ^ ((q : ℝ) + β)) * ‖z v‖ ^ (q : ℝ) := by
                dsimp [C_tail_w]; ring
            _ = C_tail_w * h ^ q * ‖z v‖ ^ (q : ℝ) := by
                rw [← Real.rpow_add hh₀, show -β + ((q : ℝ) + β) = (q : ℝ) by ring,
                  Real.rpow_natCast]
        have hterm2 : ‖∑ j ∈ Finset.range q, a j * (z v * (h : ℂ)) ^ j‖ ≤
            C_tail_P * h ^ q * ‖z v‖ ^ (q : ℝ) := by
          refine (norm_sum_le _ _).trans ?_
          have hsum_bd : (∑ j ∈ Finset.range q, ‖a j * (z v * (h : ℂ)) ^ j‖) ≤
              ∑ j ∈ Finset.range q,
                ‖a j‖ * r₂ ^ (-((q - j : ℕ) : ℝ)) * h ^ q * ‖z v‖ ^ (q : ℝ) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_mem : j < q := Finset.mem_range.mp hj
            have hrpow_cmp := Real.rpow_le_rpow_of_nonpos (div_pos hr₂ hh₀) hge'
              (by linarith [Nat.cast_nonneg (α := ℝ) (q - j)] : -((q - j : ℕ) : ℝ) ≤ 0)
            have hrpow_div : (r₂ / h) ^ (-((q - j : ℕ) : ℝ)) =
                r₂ ^ (-((q - j : ℕ) : ℝ)) * h ^ (q - j) := by
              rw [Real.div_rpow hr₂.le hh₀.le, div_eq_mul_inv, ← Real.rpow_neg hh₀.le, neg_neg,
                Real.rpow_natCast]
            have hz_split : ‖z v‖ ^ (j : ℝ) =
                ‖z v‖ ^ (-((q - j : ℕ) : ℝ)) * ‖z v‖ ^ (q : ℝ) := by
              rw [← Real.rpow_add (norm_pos_iff.mpr (hz_ne v))]
              congr 1; rw [Nat.cast_sub hj_mem.le]; ring
            rw [norm_mul, norm_pow, norm_mul, Complex.norm_of_nonneg hh₀.le, mul_pow,
              ← Real.rpow_natCast ‖z v‖ j, hz_split]
            calc ‖a j‖ * (‖z v‖ ^ (-((q - j : ℕ) : ℝ)) * ‖z v‖ ^ (q : ℝ) * h ^ j)
                ≤ ‖a j‖ * ((r₂ ^ (-((q - j : ℕ) : ℝ)) * h ^ (q - j)) *
                    ‖z v‖ ^ (q : ℝ) * h ^ j) := by
                  rw [← hrpow_div]; gcongr
              _ = (‖a j‖ * r₂ ^ (-((q - j : ℕ) : ℝ))) *
                    (h ^ (q - j) * h ^ j) * ‖z v‖ ^ (q : ℝ) := by
                  ring
              _ = (‖a j‖ * r₂ ^ (-((q - j : ℕ) : ℝ))) * h ^ q * ‖z v‖ ^ (q : ℝ) := by
                  rw [← pow_add, Nat.sub_add_cancel hj_mem.le]
          exact hsum_bd.trans_eq (by dsimp [C_tail_P]; rw [Finset.sum_mul, Finset.sum_mul])
        dsimp [E]; refine (norm_sub_le _ _).trans ?_
        have hCl_nn : 0 ≤ C_low := by positivity
        have hz_nn : 0 ≤ ‖z v‖ ^ (q : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
        linarith [mul_nonneg (mul_nonneg hCl_nn (pow_nonneg hh₀.le q)) hz_nn]
    have hz_sum : ‖z v‖ ^ (q : ℝ) * ‖z v‖ ^ (β - (m : ℝ)) =
        ‖z v‖ ^ (β - (m : ℝ) + (q : ℝ)) := by
      rw [← Real.rpow_add (norm_pos_iff.mpr (hz_ne v))]; congr 1; ring
    rw [norm_mul, norm_mul, hz_pow]
    calc ‖Complex.exp (z v * ((t' - s : ℝ) : ℂ))‖ * ‖E v‖ * ‖z v‖ ^ (β - (m : ℝ))
        ≤ Real.exp b * ((C_low + C_tail_w + C_tail_P) * h ^ q * ‖z v‖ ^ (q : ℝ)) *
            ‖z v‖ ^ (β - (m : ℝ)) := by gcongr
      _ = Real.exp b * (C_low + C_tail_w + C_tail_P) * h ^ q *
            ‖z v‖ ^ (β - (m : ℝ) + (q : ℝ)) := by rw [← hz_sum]; ring
  have hgoal_lhs : h ^ (-β) * ∑ k ∈ Finset.range N, w k *
        bromwichHalfPlaneReal 1 (fun ζ : ℂ ↦ ζ ^ (-((m : ℝ) : ℂ)))
          (t' + r * h - (k : ℝ) * h - s) -
      ∑ j ∈ Finset.range q, (a j).re * h ^ j *
        bromwichHalfPlaneReal 1 (fun ζ : ℂ ↦ ζ ^ (-((m : ℝ) - (β + (j : ℝ)) : ℂ))) (t' - s) =
      (1 / (2 * Real.pi)) * ∫ v : ℝ, (G_diff v).re := by
    simpa [Φ, u] using hdiff_int_eq
  rw [hgoal_lhs, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
  have hre_int : |∫ v : ℝ, (G_diff v).re| ≤ ∫ v : ℝ, ‖G_diff v‖ :=
    (abs_integral_le_integral_abs).trans (integral_mono
      (Complex.reCLM.integrable_comp hGdiff_int).abs hGdiff_int.norm
      (fun v ↦ Complex.abs_re_le_norm _))
  have hnorm_int : ∫ v : ℝ, ‖G_diff v‖ ≤
      Real.exp b * (C_low + C_tail_w + C_tail_P) * h ^ q * I_int := by
    calc ∫ v : ℝ, ‖G_diff v‖
        ≤ ∫ v : ℝ, Real.exp b * (C_low + C_tail_w + C_tail_P) * h ^ q *
            ‖z v‖ ^ (β - (m : ℝ) + (q : ℝ)) :=
          integral_mono hGdiff_int.norm (hInt_ble.const_mul _) hGdiff_norm
      _ = Real.exp b * (C_low + C_tail_w + C_tail_P) * h ^ q * I_int := integral_const_mul _ _
  calc (1 / (2 * Real.pi)) * |∫ v : ℝ, (G_diff v).re|
      ≤ (1 / (2 * Real.pi)) * (Real.exp b * (C_low + C_tail_w + C_tail_P) * h ^ q * I_int) :=
        mul_le_mul_of_nonneg_left (hre_int.trans hnorm_int) (by positivity)
    _ = (Real.exp b / (2 * Real.pi)) * (C_low + C_tail_w + C_tail_P) * I_int * h ^ q := by ring

/-- Master Bromwich asymptotic expansion for shifted FLMM operators across $0 < \beta \le 1$. -/
theorem shifted_flmmDiffOp_asymptotic_expansion {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    {q m : ℕ} (hm : q + 2 ≤ m) (hdecay : β - (m : ℝ) + (q : ℝ) < -1)
    (r : ℝ) {w : ℕ → ℝ} (hw_abs : Summable (fun k : ℕ ↦ |w k|))
    {δ : ℂ → ℂ} (hδ : ∀ ξ : ℂ, ‖ξ‖ ≤ 1 → HasSum (fun k : ℕ ↦ (w k : ℂ) * ξ ^ k) (δ ξ))
    {r₀ : ℝ} (hr₀ : 0 < r₀) {H : ℂ → ℂ} (hH : AnalyticOnNhd ℂ H (Metric.ball (0 : ℂ) r₀))
    (hH_eq : ∀ ζ ∈ Metric.ball (0 : ℂ) r₀, 0 < ζ.re →
      H ζ = Complex.exp (r * ζ) * flmmScaledSymbol β δ ζ)
    {t₀ T : ℝ} (ht₀T : t₀ < T) {y : ℝ → ℝ} (hy : ContDiff ℝ m y) (hsupp : ∀ τ ≤ t₀, y τ = 0) :
    ∃ C ≥ 0, ∀ h ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc t₀ T,
      |flmmDiffOp β h w y (t + r * h) -
        ∑ j ∈ Finset.range q,
          (iteratedDeriv j H 0 / (j.factorial : ℂ)).re * h ^ j *
            rlDeriv (β + (j : ℝ)) t₀ y t| ≤ C * h ^ q := by
  have hH0 : AnalyticAt ℂ H 0 := hH 0 (Metric.mem_ball_self hr₀)
  obtain ⟨r₁, hr₁, C_H, hC_H, hH_bd⟩ := analyticAt_taylor_bound hH0 q
  let r₂ : ℝ := min r₀ r₁
  have hr₂ : 0 < r₂ := lt_min hr₀ hr₁
  let a : ℕ → ℂ := fun j ↦ iteratedDeriv j H 0 / (j.factorial : ℂ)
  have hreal_H : ∀ x : ℝ, 0 < x → x < r₀ → (H (x : ℂ)).im = 0 := fun x hx₀ hx₁ ↦ by
    have hx_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) r₀ := by
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hx₀.le] using hx₁
    rw [hH_eq (x : ℂ) hx_ball (by simpa using hx₀), flmmScaledSymbol_def]
    have hδ_re : (δ (Complex.exp (-(x : ℂ)))).im = 0 := by
      have hs := hδ (Complex.exp (-(x : ℂ)))
        (norm_exp_neg_le_one_of_re_nonneg (by simpa using hx₀.le))
      have hs' : HasSum (fun k : ℕ ↦ ((w k * (Real.exp (-x)) ^ k : ℝ) : ℂ))
          (δ (Complex.exp (-(x : ℂ)))) := by
        refine hs.congr_fun fun k ↦ ?_
        rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp, Complex.ofReal_neg]
      have h0 := Complex.imCLM.hasSum hs'
      have him : HasSum (fun _ : ℕ ↦ (0 : ℝ)) (δ (Complex.exp (-(x : ℂ)))).im := by
        refine h0.congr_fun fun k ↦ ?_
        exact Complex.ofReal_im (w k * (Real.exp (-x)) ^ k)
      exact (hasSum_zero.unique him).symm
    have hpow : ((x : ℂ) ^ (β : ℂ)) = ((x ^ β : ℝ) : ℂ) := (Complex.ofReal_cpow hx₀.le β).symm
    have hexp : Complex.exp ((r : ℂ) * (x : ℂ)) = ((Real.exp (r * x) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Complex.ofReal_exp]
    rw [hexp, hpow]
    have hδ_eq : δ (Complex.exp (-(x : ℂ))) = ((δ (Complex.exp (-(x : ℂ)))).re : ℂ) :=
      Complex.ext rfl hδ_re
    rw [hδ_eq, ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_im]
  have ha_real : ∀ j : ℕ, (a j).im = 0 := fun j ↦ by
    have him := im_iteratedDeriv_eq_zero_of_realOn hH0 ⟨r₀, hr₀, hreal_H⟩ j
    dsimp [a]; rw [Complex.div_natCast_im, him, zero_div]
  let b : ℝ := T - t₀
  have hb : 0 < b := sub_pos.mpr ht₀T
  let y₀ : ℝ → ℝ := fun τ ↦ y (τ + t₀)
  have hy₀ : ContDiff ℝ m y₀ := hy.comp (contDiff_id.add contDiff_const)
  have hsupp₀ : ∀ τ ≤ 0, y₀ τ = 0 := fun τ hτ ↦ hsupp (τ + t₀) (by linarith)
  have hflmm_shift : ∀ h t, flmmDiffOp β h w y (t + r * h) =
      flmmDiffOp β h w y₀ ((t - t₀) + r * h) := fun h t ↦ by
    simp only [flmmDiffOp_def, y₀]; congr 1; refine tsum_congr fun k ↦ ?_; congr 2; ring
  have hrl_shift : ∀ j t, rlDeriv (β + (j : ℝ)) t₀ y t =
      rlDeriv (β + (j : ℝ)) 0 y₀ (t - t₀) := fun j t ↦ by
    have hfun : (fun τ ↦ y₀ (τ - t₀)) = y := funext fun τ ↦ by dsimp [y₀]; rw [sub_add_cancel]
    simpa [hfun] using rlDeriv_comp_sub_right (β := β + (j : ℝ)) (t₀ := 0) (c := t₀) y₀ (t - t₀)
  let L : ℝ := b + |r|
  have hL : 0 < L := by positivity
  let g : ℝ → ℝ := iteratedDeriv m y₀
  have hg_cont : Continuous g := hy₀.continuous_iteratedDeriv m le_rfl
  obtain ⟨M_g, hM_g⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hg_cont.continuousOn (s := Icc 0 L))
  let M : ℝ := max M_g 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM_bd : ∀ s ∈ Icc 0 L, |g s| ≤ M := fun s hs ↦ (hM_g s hs).trans (le_max_left _ _)
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
  let Φ : ℝ → ℝ → ℝ := fun γ u ↦ bromwichHalfPlaneReal 1 (fun ζ : ℂ ↦ ζ ^ (-(γ : ℂ))) u
  let I_int : ℝ := ∫ v : ℝ, ‖(1 : ℂ) + (v : ℂ) * Complex.I‖ ^ (β - (m : ℝ) + (q : ℝ))
  let C_tot : ℝ := L * M * (Real.exp b / (2 * Real.pi)) *
    (C_H * Real.exp |r| + (∑' k : ℕ, |w k|) * Real.exp |r| * r₂ ^ (-((q : ℝ) + β)) +
      ∑ j ∈ Finset.range q, ‖a j‖ * r₂ ^ (-((q - j : ℕ) : ℝ))) * I_int
  have hInt_nn : 0 ≤ I_int := integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hCw_nn : 0 ≤ ∑' k : ℕ, |w k| := tsum_nonneg fun _ ↦ abs_nonneg _
  refine ⟨C_tot, by positivity, fun h hh t ht ↦ ?_⟩
  have hh₀ : 0 < h := hh.1
  have ht₀ : t - t₀ ∈ Icc 0 b := ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 t₀⟩
  rw [hflmm_shift h t,
    show (∑ j ∈ Finset.range q, (a j).re * h ^ j * rlDeriv (β + (j : ℝ)) t₀ y t) =
      ∑ j ∈ Finset.range q, (a j).re * h ^ j * rlDeriv (β + (j : ℝ)) 0 y₀ (t - t₀) from
    Finset.sum_congr rfl fun j _ ↦ by rw [hrl_shift j t]]
  let t' : ℝ := t - t₀
  let u : ℝ := t' + r * h
  have huL : u ≤ L := by
    have hrh : r * h ≤ |r| := (le_abs_self _).trans (by
      rw [abs_mul, abs_of_pos hh₀]; exact mul_le_of_le_one_right (abs_nonneg r) hh.2)
    linarith [ht₀.2]
  have hy_eq : ∀ v ≤ L, y₀ v = ∫ s in Icc 0 L, Φ (m : ℝ) (v - s) * g s := fun v hv ↦ by
    rw [causal_taylor_eq_riemannLiouvilleIntegral (by omega) hy₀ hsupp₀,
      causal_riemannLiouvilleIntegral_eq_bromwich g hm2 hv]
  have hrl_eq : ∀ j ∈ Finset.range q,
      rlDeriv (β + (j : ℝ)) 0 y₀ t' =
        ∫ s in Icc 0 L, Φ ((m : ℝ) - (β + (j : ℝ))) (t' - s) * g s := by
    intro j hj
    have hj_mem : j < q := Finset.mem_range.mp hj
    have hγ₂ : 2 ≤ (m : ℝ) - (β + (j : ℝ)) := by
      have : ((q : ℝ) + 2) ≤ (m : ℝ) := by exact_mod_cast hm
      have : ((j : ℝ) + 1) ≤ (q : ℝ) := by exact_mod_cast hj_mem
      linarith
    rw [rlDeriv_add_nat_eq_riemannLiouvilleIntegral hβ₀ hβ₁ (by omega) hb hy₀ hsupp₀ ht₀,
      causal_riemannLiouvilleIntegral_eq_bromwich g hγ₂
        (ht₀.2.trans (le_add_of_nonneg_right (abs_nonneg r)))]
  let N : ℕ := ⌊L / h⌋₊ + 1
  have hk_tail : ∀ k : ℕ, N ≤ k → u < (k : ℝ) * h := fun k hk ↦ huL.trans_lt
    ((div_lt_iff₀ hh₀).mp ((Nat.lt_floor_add_one (L / h)).trans_le (by exact_mod_cast hk)))
  have hΦ_cont : ∀ γ : ℝ, 2 ≤ γ → Continuous (Φ γ) := fun γ hγ ↦
    continuous_bromwichHalfPlaneReal
      (hasHalfPlaneDecay_cpow_neg_of_le (m := 0) (by simpa using hγ)) zero_lt_one
  have hflmm_int : flmmDiffOp β h w y₀ u =
      ∫ s in Icc 0 L,
        g s * (h ^ (-β) * ∑ k ∈ Finset.range N, w k * Φ (m : ℝ) (u - (k : ℝ) * h - s)) := by
    have hfin : flmmDiffOp β h w y₀ u =
        h ^ (-β) * ∑ k ∈ Finset.range N, w k * y₀ (u - (k : ℝ) * h) := by
      rw [flmmDiffOp_def]; congr 1
      refine tsum_eq_sum fun k hk ↦ by
        rw [hsupp₀ _ (by linarith [hk_tail k (by simpa using hk)]), mul_zero]
    rw [hfin]
    have hsum_int : ∑ k ∈ Finset.range N, w k * y₀ (u - (k : ℝ) * h) =
        ∑ k ∈ Finset.range N, ∫ s in Icc 0 L, w k * (Φ (m : ℝ) (u - (k : ℝ) * h - s) * g s) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [hy_eq (u - (k : ℝ) * h) (by linarith [mul_nonneg (Nat.cast_nonneg k) hh₀.le]),
          ← integral_const_mul]
    have hint_k : ∀ k ∈ Finset.range N,
        IntegrableOn (fun s ↦ w k * (Φ (m : ℝ) (u - (k : ℝ) * h - s) * g s)) (Icc 0 L) :=
      fun k _ ↦ ((continuous_const.mul (((hΦ_cont (m : ℝ) hm2).comp
        (continuous_const.sub continuous_id)).mul hg_cont)).continuousOn).integrableOn_Icc
    rw [hsum_int, ← integral_finsetSum _ hint_k, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
    rw [Finset.mul_sum]; simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hrl_int : (∑ j ∈ Finset.range q, (a j).re * h ^ j * rlDeriv (β + (j : ℝ)) 0 y₀ t') =
      ∫ s in Icc 0 L,
        g s * ∑ j ∈ Finset.range q, (a j).re * h ^ j * Φ ((m : ℝ) - (β + (j : ℝ))) (t' - s) := by
    have hsum_int : (∑ j ∈ Finset.range q, (a j).re * h ^ j * rlDeriv (β + (j : ℝ)) 0 y₀ t') =
        ∑ j ∈ Finset.range q, ∫ s in Icc 0 L,
          ((a j).re * h ^ j) * (Φ ((m : ℝ) - (β + (j : ℝ))) (t' - s) * g s) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hrl_eq j hj, ← integral_const_mul]
    rw [hsum_int, ← integral_finsetSum _ (fun j hj ↦ ?_)]
    · refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    · have hj_mem : j < q := Finset.mem_range.mp hj
      have hγ₂ : 2 ≤ (m : ℝ) - (β + (j : ℝ)) := by
        have : ((q : ℝ) + 2) ≤ (m : ℝ) := by exact_mod_cast hm
        have : ((j : ℝ) + 1) ≤ (q : ℝ) := by exact_mod_cast hj_mem
        linarith
      exact ((continuous_const.mul (((hΦ_cont _ hγ₂).comp
        (continuous_const.sub continuous_id)).mul hg_cont)).continuousOn).integrableOn_Icc
  have hint1 : IntegrableOn (fun s ↦
      g s * (h ^ (-β) * ∑ k ∈ Finset.range N, w k * Φ (m : ℝ) (u - (k : ℝ) * h - s)))
      (Icc 0 L) :=
    ((hg_cont.mul (continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
      continuous_const.mul ((hΦ_cont (m : ℝ) hm2).comp
        (continuous_const.sub continuous_id))))).continuousOn).integrableOn_Icc
  have hint2 : IntegrableOn (fun s ↦ g s * ∑ j ∈ Finset.range q,
      (a j).re * h ^ j * Φ ((m : ℝ) - (β + (j : ℝ))) (t' - s)) (Icc 0 L) := by
    refine ((hg_cont.mul (continuous_finsetSum _ fun j hj ↦ ?_)).continuousOn).integrableOn_Icc
    have hj_mem : j < q := Finset.mem_range.mp hj
    have hγ₂ : 2 ≤ (m : ℝ) - (β + (j : ℝ)) := by
      have : ((q : ℝ) + 2) ≤ (m : ℝ) := by exact_mod_cast hm
      have : ((j : ℝ) + 1) ≤ (q : ℝ) := by exact_mod_cast hj_mem
      linarith
    exact continuous_const.mul ((hΦ_cont _ hγ₂).comp (continuous_const.sub continuous_id))
  rw [hflmm_int, hrl_int, ← integral_sub hint1 hint2]
  calc |∫ s in Icc 0 L, _|
      ≤ ∫ s in Icc 0 L, |_| := abs_integral_le_integral_abs
    _ ≤ ∫ _ in Icc 0 L, M * ((Real.exp b / (2 * Real.pi)) *
          (C_H * Real.exp |r| + (∑' k : ℕ, |w k|) * Real.exp |r| * r₂ ^ (-((q : ℝ) + β)) +
            ∑ j ∈ Finset.range q, ‖a j‖ * r₂ ^ (-((q - j : ℕ) : ℝ))) * I_int * h ^ q) := by
        refine setIntegral_mono_on (hint1.sub hint2).abs
          (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun s hs ↦ ?_
        rw [← mul_sub, abs_mul]
        have hbd := bromwich_inner_diff_bound hβ₀ hm hdecay r hw_abs hδ
          hr₀ hr₂ (min_le_left _ _) hC_H hH_eq a ha_real
          (fun ζ hζ ↦ hH_bd ζ (Metric.mem_ball.mpr
            ((Metric.mem_ball.mp hζ).trans_le (min_le_right _ _))))
          hh₀ hh.2 ht₀.2 hs.1 huL hk_tail
        exact mul_le_mul (hM_bd s hs) (by simpa [Φ, u, I_int] using hbd) (abs_nonneg _) hM_nn
    _ = C_tot * h ^ q := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le hL.le, sub_zero, smul_eq_mul]
        dsimp [C_tot]; ring

end BromwichAndTheorem2

end Papers.arxiv_2201_09103
