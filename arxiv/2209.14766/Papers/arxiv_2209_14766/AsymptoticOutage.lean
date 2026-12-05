module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Zhang, Zhengtao Liao, Zheng Shi,
   Guanghua Yang, Qingping Dou, Shaodan Ma, "Outage Performance Analysis of Type-I HARQ Aided
   V2V Communications", arXiv:2209.14766 (v1), https://arxiv.org/abs/2209.14766. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14766.ExactOutage

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# High-SNR Asymptotic Outage Probability of Type-I HARQ Aided MIMO-V2V Systems

Formalization of Section IV of Huan Zhang, Zhengtao Liao, Zheng Shi, Guanghua Yang, Qingping Dou,
and Shaodan Ma, *Outage Performance Analysis of Type-I HARQ Aided V2V Communications*
(`arXiv:2209.14766v1`):

1. **Small-argument asymptotics of the modified Bessel function $K_\tau(x)$ (Eq. (8))**:
   - Positive-order small-argument asymptotic
     $\lim_{x \to 0^+} \frac{K_\tau(x)}{\frac{1}{2}\Gamma(\tau)(x/2)^{-\tau}} = 1$ for $\tau > 0$
     (`tendsto_besselK_div_small_arg_pos`).
   - Zero-order small-argument logarithmic lower bound $-\ln x - \frac{1}{2} \le K_0(x)$ for
     $0 < x \le 1$ (`neg_log_sub_one_half_le_besselK_zero`) and asymptotic equivalence
     $\lim_{x \to 0^+} \frac{K_0(x)}{-\ln x} = 1$ (`tendsto_besselK_zero_div_neg_log`).
2. **Asymptotic outage integral and closed-form high-SNR expression (Eqs. (9)–(11))**:
   - Asymptotic integral expressions (`asympOutageIntegral`) and closed-form high-SNR asymptotic
     outage probability $P_{\mathrm{out}}^{\mathrm{Type-I}}$ (`asympOutageProb`) in both antenna
     regimes $N_T = N_R$ and $N_T \ne N_R$.
   - Exact evaluation of the $\tau > 0$ asymptotic integral
     (`asympOutageIntegral_eq_asympOutageProb_of_ne`), the $\tau = 0$ rescaled logarithmic integral
     and high-SNR equivalence (`asympOutageIntegral_eq_rescaled_of_eq`,
     `tendsto_asympOutageIntegral_div_asympOutageProb_of_eq`).
3. **Theorem 1 (Eq. (12))**:
   - Proof that
     $\lim_{\gamma_k \to \infty} P_{\mathrm{out}} / P_{\mathrm{out}}^{\mathrm{Type-I}} = 1$
     in both equal-antenna and unequal-antenna regimes (`tendsto_outageProb_div_asympOutageProb`,
     `tendsto_outageProb_const_div_asympOutageProb`), together with positivity and
     rate-factorization identities (`asympOutageProb_eq_const_mul_two_rpow_sub_one_pow`,
     `asympOutageProb_pos`, `asympOutageProb_pos_of_ne`).

## Main declarations

- `Papers.«arxiv-2209.14766».tendsto_besselK_div_small_arg_pos`
- `Papers.«arxiv-2209.14766».neg_log_sub_one_half_le_besselK_zero`
- `Papers.«arxiv-2209.14766».tendsto_besselK_zero_div_neg_log`
- `Papers.«arxiv-2209.14766».asympOutageIntegral`
- `Papers.«arxiv-2209.14766».asympOutageProb`
- `Papers.«arxiv-2209.14766».asympOutageIntegral_eq_asympOutageProb_of_ne`
- `Papers.«arxiv-2209.14766».asympOutageIntegral_eq_rescaled_of_eq`
- `Papers.«arxiv-2209.14766».tendsto_asympOutageIntegral_div_asympOutageProb_of_eq`
- `Papers.«arxiv-2209.14766».tendsto_outageProb_div_asympOutageProb`
- `Papers.«arxiv-2209.14766».tendsto_outageProb_const_div_asympOutageProb`
- `Papers.«arxiv-2209.14766».asympOutageProb_eq_const_mul_two_rpow_sub_one_pow`
- `Papers.«arxiv-2209.14766».asympOutageProb_pos`
- `Papers.«arxiv-2209.14766».asympOutageProb_pos_of_ne`

## Source correspondence

- `main_conference.tex`:
  - `\label{sec:out_asy}`, `\label{eqn:asyp_Kv}` (Eq. (8)): `tendsto_besselK_div_small_arg_pos`,
    `neg_log_sub_one_half_le_besselK_zero`, `tendsto_besselK_zero_div_neg_log`.
  - Eqs. (9)–(10) and `\label{eqn:27}` (Eq. (11)): `asympOutageIntegral`,
    `asympOutageIntegral_eq_asympOutageProb_of_ne`, `asympOutageIntegral_eq_rescaled_of_eq`,
    `tendsto_asympOutageIntegral_div_asympOutageProb_of_eq`.
  - `\label{The:asy_I}`, `\label{eqn:asy I}` (Theorem 1 / Eq. (12)): `asympOutageProb`,
    `tendsto_outageProb_div_asympOutageProb`, `tendsto_outageProb_const_div_asympOutageProb`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped Topology BigOperators

namespace Papers.arxiv_2209_14766

/-! ### Section IV: Small-Argument Modified Bessel Asymptotics -/

/-- **Positive-order small-argument asymptotic of $K_\tau(x)$**: for $\tau > 0$,
$\lim_{x \to 0^+} \frac{K_\tau(x)}{\frac{1}{2} \Gamma(\tau) (x / 2)^{-\tau}} = 1$. -/
theorem tendsto_besselK_div_small_arg_pos {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun x : ℝ ↦ Real.besselK τ x / ((1 / 2) * Real.Gamma τ * (x / 2) ^ (-τ)))
      (𝓝[>] 0) (𝓝 1) := by
  have hlim := Real.tendsto_rpow_mul_besselK_nhdsGT_zero hτ
  have hpos : 0 < (2 : ℝ) ^ (τ - 1) * Real.Gamma τ :=
    mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos hτ)
  have hdiv :
      Tendsto (fun x : ℝ ↦ (x ^ τ * Real.besselK τ x) / ((2 : ℝ) ^ (τ - 1) * Real.Gamma τ))
        (𝓝[>] 0) (𝓝 1) := by
    simpa [div_self hpos.ne'] using hlim.div_const ((2 : ℝ) ^ (τ - 1) * Real.Gamma τ)
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have hx2 : (x / 2) ^ (-τ) = x ^ (-τ) * (2 : ℝ) ^ τ := by
    rw [div_eq_mul_inv, Real.mul_rpow hx.le (by positivity), Real.inv_rpow zero_le_two,
      ← Real.rpow_neg zero_le_two, neg_neg]
  have h2 : (1 / 2 : ℝ) * (2 : ℝ) ^ τ = (2 : ℝ) ^ (τ - 1) := by
    rw [show τ - 1 = -1 + τ by ring, Real.rpow_add two_pos, Real.rpow_neg_one, one_div]
  have hxx : x ^ τ * x ^ (-τ) = 1 := by
    rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
  rw [hx2, ← h2]
  field_simp [(Real.rpow_pos_of_pos hx (-τ)).ne', (Real.Gamma_pos_of_pos hτ).ne',
    (Real.rpow_pos_of_pos two_pos τ).ne']
  linear_combination Real.besselK τ x * hxx

/-- Small-argument logarithmic lower bound for $K_0(x)$: for $0 < x \le 1$,
$-\ln x - \frac{1}{2} \le K_0(x)$. -/
theorem neg_log_sub_one_half_le_besselK_zero {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    -Real.log x - 1 / 2 ≤ Real.besselK 0 x := by
  set T : ℝ := -Real.log x
  have hT_nonneg : 0 ≤ T := neg_nonneg.mpr (Real.log_nonpos hx.le hx1)
  have hint := Real.integrableOn_exp_neg_mul_cosh_mul_cosh 0 hx
  have hset : ∫ t in Ioc (0 : ℝ) T, Real.exp (-x * Real.cosh t) * Real.cosh (0 * t) ≤
      Real.besselK 0 x := by
    rw [Real.besselK_def]
    exact setIntegral_mono_set hint
      (ae_of_all _ fun t ↦ (mul_pos (Real.exp_pos _) (Real.cosh_pos _)).le)
      Ioc_subset_Ioi_self.eventuallySubset
  have hp_int : IntegrableOn (fun t : ℝ ↦ 1 - x * Real.cosh t) (Ioc 0 T) :=
    (by fun_prop : Continuous fun t : ℝ ↦ 1 - x * Real.cosh t).continuousOn.integrableOn_Icc
      |>.mono_set Ioc_subset_Icc_self
  have hmono : ∫ t in Ioc (0 : ℝ) T, (1 - x * Real.cosh t) ≤
      ∫ t in Ioc (0 : ℝ) T, Real.exp (-x * Real.cosh t) * Real.cosh (0 * t) := by
    refine setIntegral_mono_on hp_int (hint.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
      fun t _ ↦ ?_
    simp only [zero_mul, Real.cosh_zero, mul_one]
    linarith [Real.add_one_le_exp (-x * Real.cosh t)]
  have heval : ∫ t in Ioc (0 : ℝ) T, (1 - x * Real.cosh t) = T - x * Real.sinh T := by
    rw [← intervalIntegral.integral_of_le hT_nonneg]
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) T,
        HasDerivAt (fun u : ℝ ↦ u - x * Real.sinh u) (1 - x * Real.cosh t) t := fun t _ ↦
      (hasDerivAt_id t).sub ((Real.hasDerivAt_sinh t).const_mul x)
    have hi : IntervalIntegrable (fun t : ℝ ↦ 1 - x * Real.cosh t) volume 0 T :=
      (by fun_prop : Continuous fun t : ℝ ↦ 1 - x * Real.cosh t).intervalIntegrable 0 T
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi, Real.sinh_zero, mul_zero,
      sub_zero, sub_zero]
  have hsinh : x * Real.sinh T ≤ 1 / 2 := by
    rw [Real.sinh_eq, show T = -Real.log x from rfl, neg_neg, Real.exp_neg, Real.exp_log hx]
    have h1 : x * (x⁻¹ - x) / 2 = (1 - x ^ 2) / 2 := by
      field_simp [hx.ne']
    linarith [sq_nonneg x]
  linarith

/-- **Zero-order small-argument asymptotic of $K_0(x)$**:
$\lim_{x \to 0^+} \frac{K_0(x)}{-\ln x} = 1$. -/
theorem tendsto_besselK_zero_div_neg_log :
    Tendsto (fun x : ℝ ↦ Real.besselK 0 x / (-Real.log x)) (𝓝[>] 0) (𝓝 1) := by
  have hlog_top : Tendsto (fun x : ℝ ↦ -Real.log x) (𝓝[>] 0) atTop :=
    Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hinv_zero : Tendsto (fun x : ℝ ↦ (-Real.log x)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog_top
  have hlow : Tendsto (fun x : ℝ ↦ 1 - (1 / 2 : ℝ) * (-Real.log x)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hinv_zero.const_mul (1 / 2 : ℝ))
  have hhigh : Tendsto (fun x : ℝ ↦ 1 + (Real.log 2 + Real.exp (-1)) * (-Real.log x)⁻¹)
      (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hinv_zero.const_mul (Real.log 2 + Real.exp (-1)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
    have hlog_neg : Real.log x < 0 := Real.log_neg hx.1 hx.2
    have hlog_pos : 0 < -Real.log x := neg_pos.mpr hlog_neg
    have hle := neg_log_sub_one_half_le_besselK_zero hx.1 hx.2.le
    rw [show 1 - (1 / 2 : ℝ) * (-Real.log x)⁻¹ = (-Real.log x - 1 / 2) / (-Real.log x) by
      field_simp [hlog_neg.ne]; ring]
    exact div_le_div_of_nonneg_right hle hlog_pos.le
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
    have hlog_neg : Real.log x < 0 := Real.log_neg hx.1 hx.2
    have hlog_pos : 0 < -Real.log x := neg_pos.mpr hlog_neg
    have hle := Real.besselK_zero_le_log_two_div_add_exp_neg_one hx.1 (hx.2.le.trans one_le_two)
    rw [Real.log_div two_ne_zero hx.1.ne'] at hle
    rw [show 1 + (Real.log 2 + Real.exp (-1)) * (-Real.log x)⁻¹ =
      (Real.log 2 - Real.log x + Real.exp (-1)) / (-Real.log x) by
      field_simp [hlog_neg.ne]; ring]
    exact div_le_div_of_nonneg_right (by linarith) hlog_pos.le

/-! ### Section IV: Asymptotic Outage Probability in the High-SNR Regime -/

/-- Asymptotic integral expression for the Type-I HARQ outage probability obtained by substituting
the small-argument modified Bessel expansion into the exact PDF integral. -/
def asympOutageIntegral (N_T N_R K : ℕ) (γ : Fin K → ℝ) (R : ℝ) : ℝ :=
  let τ : ℝ := |(N_T : ℝ) - (N_R : ℝ)|
  if N_T ≠ N_R then
    ∏ k : Fin K, ∫ x in (0 : ℝ)..((N_T : ℝ) / γ k * ((2 : ℝ) ^ R - 1)),
      2 * x ^ (((N_T : ℝ) + (N_R : ℝ)) / 2 - 1) *
        ((1 / 2) * Real.Gamma τ * (Real.sqrt x) ^ (-τ)) /
        (Real.Gamma (N_T : ℝ) * Real.Gamma (N_R : ℝ))
  else
    (-1 : ℝ) ^ K * ∏ k : Fin K, ∫ x in (0 : ℝ)..((N_T : ℝ) / γ k * ((2 : ℝ) ^ R - 1)),
      2 * x ^ ((N_T : ℝ) - 1) * Real.log (2 * Real.sqrt x) /
        (Real.Gamma (N_T : ℝ)) ^ 2

/-- Unfolding formula for `asympOutageIntegral`. -/
theorem asympOutageIntegral_def (N_T N_R K : ℕ) (γ : Fin K → ℝ) (R : ℝ) :
    asympOutageIntegral N_T N_R K γ R =
      let τ : ℝ := |(N_T : ℝ) - (N_R : ℝ)|
      if N_T ≠ N_R then
        ∏ k : Fin K, ∫ x in (0 : ℝ)..((N_T : ℝ) / γ k * ((2 : ℝ) ^ R - 1)),
          2 * x ^ (((N_T : ℝ) + (N_R : ℝ)) / 2 - 1) *
            ((1 / 2) * Real.Gamma τ * (Real.sqrt x) ^ (-τ)) /
            (Real.Gamma (N_T : ℝ) * Real.Gamma (N_R : ℝ))
      else
        (-1 : ℝ) ^ K * ∏ k : Fin K, ∫ x in (0 : ℝ)..((N_T : ℝ) / γ k * ((2 : ℝ) ^ R - 1)),
          2 * x ^ ((N_T : ℝ) - 1) * Real.log (2 * Real.sqrt x) /
            (Real.Gamma (N_T : ℝ)) ^ 2 := by rfl

/-- Closed-form high-SNR asymptotic outage probability $P_{\mathrm{out}}^{\mathrm{Type-I}}$ of the
Type-I HARQ aided MIMO-V2V communication system with keyhole effect. -/
def asympOutageProb (N_T N_R K : ℕ) (γ : Fin K → ℝ) (R : ℝ) : ℝ :=
  let τ : ℝ := |(N_T : ℝ) - (N_R : ℝ)|
  if N_T = N_R then
    ∏ k : Fin K,
      (((N_T : ℝ) / γ k * ((2 : ℝ) ^ R - 1)) ^ (N_T : ℝ) * Real.log (γ k)) /
        ((N_T : ℝ) * (Real.Gamma (N_T : ℝ)) ^ 2)
  else
    ∏ k : Fin K,
      (Real.Gamma τ / (Real.Gamma (N_T : ℝ) * Real.Gamma (N_R : ℝ))) *
        (((N_T : ℝ) / γ k * ((2 : ℝ) ^ R - 1)) ^ (((N_T : ℝ) + (N_R : ℝ)) / 2 - τ / 2) /
          (((N_T : ℝ) + (N_R : ℝ)) / 2 - τ / 2))

/-- Unfolding formula for `asympOutageProb`. -/
theorem asympOutageProb_def (N_T N_R K : ℕ) (γ : Fin K → ℝ) (R : ℝ) :
    asympOutageProb N_T N_R K γ R =
      let τ : ℝ := |(N_T : ℝ) - (N_R : ℝ)|
      if N_T = N_R then
        ∏ k : Fin K,
          (((N_T : ℝ) / γ k * ((2 : ℝ) ^ R - 1)) ^ (N_T : ℝ) * Real.log (γ k)) /
            ((N_T : ℝ) * (Real.Gamma (N_T : ℝ)) ^ 2)
      else
        ∏ k : Fin K,
          (Real.Gamma τ / (Real.Gamma (N_T : ℝ) * Real.Gamma (N_R : ℝ))) *
            (((N_T : ℝ) / γ k * ((2 : ℝ) ^ R - 1)) ^ (((N_T : ℝ) + (N_R : ℝ)) / 2 - τ / 2) /
              (((N_T : ℝ) + (N_R : ℝ)) / 2 - τ / 2)) := by rfl

/-- When $N_T = N_R$, `asympOutageProb` takes the logarithmic equal-antenna form. -/
@[simp, grind =]
theorem asympOutageProb_of_eq (N_T K : ℕ) (γ : Fin K → ℝ) (R : ℝ) :
    asympOutageProb N_T N_T K γ R =
      ∏ k : Fin K,
        (((N_T : ℝ) / γ k * ((2 : ℝ) ^ R - 1)) ^ (N_T : ℝ) * Real.log (γ k)) /
          ((N_T : ℝ) * (Real.Gamma (N_T : ℝ)) ^ 2) := by
  rw [asympOutageProb_def]
  simp

/-- When $N_T \ne N_R$, `asympOutageProb` takes the unequal-antenna power-law form. -/
theorem asympOutageProb_of_ne {N_T N_R : ℕ} (hne : N_T ≠ N_R) (K : ℕ) (γ : Fin K → ℝ) (R : ℝ) :
    asympOutageProb N_T N_R K γ R =
      let τ : ℝ := |(N_T : ℝ) - (N_R : ℝ)|
      ∏ k : Fin K,
        (Real.Gamma τ / (Real.Gamma (N_T : ℝ) * Real.Gamma (N_R : ℝ))) *
          (((N_T : ℝ) / γ k * ((2 : ℝ) ^ R - 1)) ^ (((N_T : ℝ) + (N_R : ℝ)) / 2 - τ / 2) /
            (((N_T : ℝ) + (N_R : ℝ)) / 2 - τ / 2)) := by
  rw [asympOutageProb_def]
  simp [hne]

/-- The spatial exponent $((N_T + N_R)/2 - |N_T - N_R|/2)$ equals $\min(N_T, N_R)$. -/
theorem half_add_sub_half_abs_eq_min (N_T N_R : ℕ) :
    ((N_T : ℝ) + (N_R : ℝ)) / 2 - |(N_T : ℝ) - (N_R : ℝ)| / 2 =
      ((min N_T N_R : ℕ) : ℝ) := by
  rw [Nat.cast_min]
  rcases le_total (N_T : ℝ) (N_R : ℝ) with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

private lemma integral_rpow_nat_sub_one {m : ℕ} (hm : 0 < m) (u : ℝ) :
    ∫ x in (0 : ℝ)..u, x ^ ((m : ℝ) - 1) = u ^ (m : ℝ) / (m : ℝ) := by
  rw [integral_rpow (Or.inl (by
    have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    linarith)),
    show (m : ℝ) - 1 + 1 = (m : ℝ) by ring,
    Real.zero_rpow (Nat.cast_pos.mpr hm).ne', sub_zero]

/-- For $\tau = |N_T - N_R| > 0$ ($N_T \ne N_R$), the asymptotic integral `asympOutageIntegral`
evaluates in closed form to `asympOutageProb`. -/
theorem asympOutageIntegral_eq_asympOutageProb_of_ne {N_T N_R K : ℕ}
    (hNT : 0 < N_T) (hNR : 0 < N_R) (hne : N_T ≠ N_R)
    {γ : Fin K → ℝ} (hγ : ∀ k : Fin K, 0 < γ k) {R : ℝ} (hR : 0 ≤ R) :
    asympOutageIntegral N_T N_R K γ R = asympOutageProb N_T N_R K γ R := by
  rw [asympOutageIntegral_def, ite_eq_left hne, asympOutageProb_of_ne hne]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  set u : ℝ := (N_T : ℝ) / γ k * ((2 : ℝ) ^ R - 1)
  set τ : ℝ := |(N_T : ℝ) - (N_R : ℝ)|
  set m : ℕ := min N_T N_R
  have hm_pos : 0 < m := lt_min hNT hNR
  have hu_nonneg : 0 ≤ u :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg N_T) (hγ k).le)
      (sub_nonneg.mpr (Real.one_le_rpow one_le_two hR))
  have hexp : ((N_T : ℝ) + (N_R : ℝ)) / 2 - τ / 2 = (m : ℝ) :=
    half_add_sub_half_abs_eq_min N_T N_R
  have hcongr : (∫ x in (0 : ℝ)..u,
      2 * x ^ (((N_T : ℝ) + (N_R : ℝ)) / 2 - 1) *
        ((1 / 2) * Real.Gamma τ * (Real.sqrt x) ^ (-τ)) /
        (Real.Gamma (N_T : ℝ) * Real.Gamma (N_R : ℝ))) =
      (Real.Gamma τ / (Real.Gamma (N_T : ℝ) * Real.Gamma (N_R : ℝ))) *
        ∫ x in (0 : ℝ)..u, x ^ ((m : ℝ) - 1) := by
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hu_nonneg,
      intervalIntegral.integral_of_le hu_nonneg]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.1.le]
    have hpow : x ^ (((N_T : ℝ) + (N_R : ℝ)) / 2 - 1) * x ^ (1 / 2 * -τ) =
        x ^ ((m : ℝ) - 1) := by
      rw [← Real.rpow_add hx.1]
      congr 1; linarith
    calc 2 * x ^ (((N_T : ℝ) + (N_R : ℝ)) / 2 - 1) *
            ((1 / 2) * Real.Gamma τ * x ^ (1 / 2 * -τ)) /
            (Real.Gamma (N_T : ℝ) * Real.Gamma (N_R : ℝ))
        = (Real.Gamma τ / (Real.Gamma (N_T : ℝ) * Real.Gamma (N_R : ℝ))) *
            (x ^ (((N_T : ℝ) + (N_R : ℝ)) / 2 - 1) * x ^ (1 / 2 * -τ)) := by ring
      _ = (Real.Gamma τ / (Real.Gamma (N_T : ℝ) * Real.Gamma (N_R : ℝ))) *
            x ^ ((m : ℝ) - 1) := by rw [hpow]
  rw [hcongr, integral_rpow_nat_sub_one hm_pos u, hexp]

/-- For $\tau = 0$ ($N_T = N_R$), rescaling $x \mapsto \frac{N_T}{\gamma_k}(2^R - 1) x$ rewrites
`asympOutageIntegral` into the unit-interval logarithmic integral form. -/
theorem asympOutageIntegral_eq_rescaled_of_eq {N_T K : ℕ} (hNT : 0 < N_T)
    {γ : Fin K → ℝ} (hγ : ∀ k : Fin K, 0 < γ k) {R : ℝ} (hR : 0 < R) :
    asympOutageIntegral N_T N_T K γ R =
      (-1 : ℝ) ^ K * ∏ k : Fin K,
        2 * ((N_T : ℝ) / γ k * ((2 : ℝ) ^ R - 1)) ^ (N_T : ℝ) / (Real.Gamma (N_T : ℝ)) ^ 2 *
          ∫ x in (0 : ℝ)..1,
            x ^ ((N_T : ℝ) - 1) *
              Real.log (2 * Real.sqrt ((N_T : ℝ) / γ k * ((2 : ℝ) ^ R - 1) * x)) := by
  rw [asympOutageIntegral_def, ite_eq_right (by simp)]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  set u : ℝ := (N_T : ℝ) / γ k * ((2 : ℝ) ^ R - 1)
  have hu_pos : 0 < u :=
    mul_pos (div_pos (Nat.cast_pos.mpr hNT) (hγ k))
      (sub_pos.mpr (Real.one_lt_rpow one_lt_two hR))
  have hsub' := (intervalIntegral.smul_integral_comp_mul_left
    (fun y : ℝ ↦ 2 * y ^ ((N_T : ℝ) - 1) * Real.log (2 * Real.sqrt y) /
      (Real.Gamma (N_T : ℝ)) ^ 2) (a := 0) (b := 1) u).symm
  rw [mul_zero, mul_one, smul_eq_mul] at hsub'
  rw [hsub', ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
  rw [Real.mul_rpow hu_pos.le hx.1.le]
  have hu_pow : u * u ^ ((N_T : ℝ) - 1) = u ^ (N_T : ℝ) := by
    conv_rhs => rw [show (N_T : ℝ) = 1 + ((N_T : ℝ) - 1) by ring, Real.rpow_add hu_pos,
      Real.rpow_one]
  calc u * (2 * (u ^ ((N_T : ℝ) - 1) * x ^ ((N_T : ℝ) - 1)) *
          Real.log (2 * Real.sqrt (u * x)) / (Real.Gamma (N_T : ℝ)) ^ 2)
      = 2 * (u * u ^ ((N_T : ℝ) - 1)) / (Real.Gamma (N_T : ℝ)) ^ 2 *
          (x ^ ((N_T : ℝ) - 1) * Real.log (2 * Real.sqrt (u * x))) := by ring
    _ = 2 * u ^ (N_T : ℝ) / (Real.Gamma (N_T : ℝ)) ^ 2 *
          (x ^ ((N_T : ℝ) - 1) * Real.log (2 * Real.sqrt (u * x))) := by rw [hu_pow]

private lemma tendsto_finset_prod_one {ι α : Type*} {l : Filter ι}
    (s : Finset α) {f : α → ι → ℝ} (hf : ∀ a ∈ s, Tendsto (f a) l (𝓝 1)) :
    Tendsto (fun i ↦ ∏ a ∈ s, f a i) l (𝓝 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma integrableOn_rpow_sub_one_Ioc {n : ℕ} (hn : 0 < n) :
    IntegrableOn (fun x : ℝ ↦ x ^ ((n : ℝ) - 1)) (Ioc 0 1) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact intervalIntegral.intervalIntegrable_rpow' (by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    linarith)

private lemma integral_Ioc_rpow_sub_one {n : ℕ} (hn : 0 < n) :
    ∫ x in Ioc (0 : ℝ) 1, x ^ ((n : ℝ) - 1) = 1 / (n : ℝ) := by
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow_nat_sub_one hn 1,
    Real.one_rpow]

private lemma integrableOn_rpow_sub_one_mul_log_Ioc {n : ℕ} (hn : 0 < n) :
    IntegrableOn (fun x : ℝ ↦ x ^ ((n : ℝ) - 1) * Real.log x) (Ioc 0 1) := by
  have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ (n - 1) * Real.log x) volume 0 1 :=
    intervalIntegral.intervalIntegrable_log'.continuousOn_mul (continuous_pow (n - 1)).continuousOn
  refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint).congr_fun
    (fun x _ ↦ ?_) measurableSet_Ioc
  dsimp only
  rw [← Real.rpow_natCast x (n - 1), Nat.cast_sub hn, Nat.cast_one]

private lemma log_two_mul_sqrt_mul {u x : ℝ} (hu : 0 < u) (hx : 0 < x) :
    Real.log (2 * Real.sqrt (u * x)) =
      (Real.log 2 + (1 / 2) * Real.log u) + (1 / 2) * Real.log x := by
  have hux : 0 < u * x := mul_pos hu hx
  rw [Real.log_mul two_ne_zero (Real.sqrt_pos.mpr hux).ne', Real.log_sqrt hux.le,
    Real.log_mul hu.ne' hx.ne']
  ring

private lemma integrableOn_rpow_sub_one_mul_log_two_sqrt_Ioc {n : ℕ} (hn : 0 < n)
    {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun x : ℝ ↦ x ^ ((n : ℝ) - 1) * Real.log (2 * Real.sqrt (u * x))) (Ioc 0 1) := by
  have hsum : IntegrableOn
      (fun x : ℝ ↦ (Real.log 2 + (1 / 2) * Real.log u) * x ^ ((n : ℝ) - 1) +
        (1 / 2) * (x ^ ((n : ℝ) - 1) * Real.log x)) (Ioc 0 1) :=
    ((integrableOn_rpow_sub_one_Ioc hn).const_mul _).add
      ((integrableOn_rpow_sub_one_mul_log_Ioc hn).const_mul _)
  refine hsum.congr_fun (fun x hx ↦ ?_) measurableSet_Ioc
  dsimp only
  rw [log_two_mul_sqrt_mul hu hx.1]
  ring

private lemma integral_rpow_sub_one_mul_log_two_sqrt {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : 0 < u) :
    ∫ x in (0 : ℝ)..1, x ^ ((n : ℝ) - 1) * Real.log (2 * Real.sqrt (u * x)) =
      (Real.log 2 + (1 / 2) * Real.log u) / (n : ℝ) +
        (1 / 2) * ∫ x in Ioc (0 : ℝ) 1, x ^ ((n : ℝ) - 1) * Real.log x := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hcongr : (∫ x in Ioc (0 : ℝ) 1,
      x ^ ((n : ℝ) - 1) * Real.log (2 * Real.sqrt (u * x))) =
      ∫ x in Ioc (0 : ℝ) 1,
        ((Real.log 2 + (1 / 2) * Real.log u) * x ^ ((n : ℝ) - 1) +
          (1 / 2) * (x ^ ((n : ℝ) - 1) * Real.log x)) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [log_two_mul_sqrt_mul hu hx.1]
    ring
  rw [hcongr, integral_add ((integrableOn_rpow_sub_one_Ioc hn).const_mul _)
    ((integrableOn_rpow_sub_one_mul_log_Ioc hn).const_mul _),
    integral_const_mul, integral_const_mul, integral_Ioc_rpow_sub_one hn, mul_one_div]

private lemma tendsto_neg_integral_log_two_sqrt_div_log {n : ℕ} (hn : 0 < n)
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun g : ℝ ↦
      (-(∫ x in (0 : ℝ)..1, x ^ ((n : ℝ) - 1) * Real.log (2 * Real.sqrt (a / g * x)))) /
        (Real.log g / (2 * (n : ℝ))))
      atTop (𝓝 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set c : ℝ := ∫ x in Ioc (0 : ℝ) 1, x ^ ((n : ℝ) - 1) * Real.log x
  have hinv : Tendsto (fun g : ℝ ↦ (Real.log g)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hlim : Tendsto (fun g : ℝ ↦ 1 - (2 * Real.log 2 + Real.log a + (n : ℝ) * c) *
      (Real.log g)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      (hinv.const_mul (2 * Real.log 2 + Real.log a + (n : ℝ) * c))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with g hg
  have hg_pos : 0 < g := zero_lt_one.trans hg
  have hu_pos : 0 < a / g := div_pos ha hg_pos
  have hlog_pos : 0 < Real.log g := Real.log_pos hg
  rw [integral_rpow_sub_one_mul_log_two_sqrt hn hu_pos, Real.log_div ha.ne' hg_pos.ne']
  field_simp [hn_pos.ne', hlog_pos.ne']
  ring

/-- For $\tau = 0$ ($N_T = N_R$), the asymptotic integral `asympOutageIntegral` is asymptotically
equivalent to the closed-form expression `asympOutageProb` in the high-SNR regime
$\gamma_k \to \infty$:
$\lim_{\iota \to l} \frac{\text{asympOutageIntegral}(N_T, N_T, K, \gamma(\iota), R)}
{\text{asympOutageProb}(N_T, N_T, K, \gamma(\iota), R)} = 1$. -/
theorem tendsto_asympOutageIntegral_div_asympOutageProb_of_eq {ι : Type*} {l : Filter ι}
    {N_T K : ℕ} (hNT : 0 < N_T) {R : ℝ} (hR : 0 < R)
    {γ : ι → Fin K → ℝ} (hγ : ∀ k : Fin K, Tendsto (fun i ↦ γ i k) l atTop) :
    Tendsto (fun i ↦ asympOutageIntegral N_T N_T K (γ i) R /
      asympOutageProb N_T N_T K (γ i) R) l (𝓝 1) := by
  have hNT_pos : (0 : ℝ) < (N_T : ℝ) := Nat.cast_pos.mpr hNT
  have hGamma_pos : 0 < (Real.Gamma (N_T : ℝ)) ^ 2 := sq_pos_of_pos (Real.Gamma_pos_of_pos hNT_pos)
  set a : ℝ := (N_T : ℝ) * ((2 : ℝ) ^ R - 1)
  have ha_pos : 0 < a :=
    mul_pos hNT_pos (sub_pos.mpr (Real.one_lt_rpow one_lt_two hR))
  have hprod : Tendsto (fun i ↦ ∏ k : Fin K,
      ((-(∫ x in (0 : ℝ)..1,
        x ^ ((N_T : ℝ) - 1) * Real.log (2 * Real.sqrt (a / γ i k * x)))) /
        (Real.log (γ i k) / (2 * (N_T : ℝ))))) l (𝓝 1) :=
    tendsto_finset_prod_one (Finset.univ : Finset (Fin K)) (fun k _ ↦
      (tendsto_neg_integral_log_two_sqrt_div_log hNT ha_pos).comp (hγ k))
  refine hprod.congr' ?_
  have hev : ∀ᶠ i in l, ∀ k : Fin K, 1 < γ i k :=
    eventually_all.mpr fun k ↦ (hγ k).eventually_gt_atTop 1
  filter_upwards [hev] with i hi
  have hi_pos : ∀ k : Fin K, 0 < γ i k := fun k ↦ zero_lt_one.trans (hi k)
  rw [asympOutageIntegral_eq_rescaled_of_eq hNT hi_pos hR, asympOutageProb_of_eq]
  have hneg : (-1 : ℝ) ^ K * (∏ k : Fin K,
      2 * ((N_T : ℝ) / γ i k * ((2 : ℝ) ^ R - 1)) ^ (N_T : ℝ) / (Real.Gamma (N_T : ℝ)) ^ 2 *
        ∫ x in (0 : ℝ)..1,
          x ^ ((N_T : ℝ) - 1) *
            Real.log (2 * Real.sqrt ((N_T : ℝ) / γ i k * ((2 : ℝ) ^ R - 1) * x))) =
      ∏ k : Fin K,
        2 * ((N_T : ℝ) / γ i k * ((2 : ℝ) ^ R - 1)) ^ (N_T : ℝ) / (Real.Gamma (N_T : ℝ)) ^ 2 *
          (-(∫ x in (0 : ℝ)..1,
            x ^ ((N_T : ℝ) - 1) *
              Real.log (2 * Real.sqrt (a / γ i k * x)))) := by
    have hpow1 : (-1 : ℝ) ^ K = ∏ _ : Fin K, (-1 : ℝ) := by simp [Finset.prod_const]
    rw [hpow1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hdiv : (N_T : ℝ) / γ i k * ((2 : ℝ) ^ R - 1) = a / γ i k := by dsimp [a]; ring
    rw [hdiv]
    ring
  rw [hneg, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hdiv : (N_T : ℝ) / γ i k * ((2 : ℝ) ^ R - 1) = a / γ i k := by dsimp [a]; ring
  rw [hdiv]
  have hu_pow_pos : 0 < (a / γ i k) ^ (N_T : ℝ) :=
    Real.rpow_pos_of_pos (div_pos ha_pos (hi_pos k)) _
  have hlog_pos : 0 < Real.log (γ i k) := Real.log_pos (hi k)
  field_simp [hu_pow_pos.ne', hGamma_pos.ne', hNT_pos.ne', hlog_pos.ne']

/-! ### Proof of Theorem 1: High-SNR Asymptotic Outage Equivalence -/

private lemma keyholeGainCDF_eq_rescaled {N_T N_R : ℕ} (hNT : 0 < N_T) (hNR : 0 < N_R)
    {u : ℝ} (hu : 0 < u) :
    keyholeGainCDF N_T N_R u =
      2 / (Real.Gamma (N_T : ℝ) * Real.Gamma (N_R : ℝ)) *
        ∫ x in Ioc (0 : ℝ) 1,
          u * (u * x) ^ (((N_T : ℝ) + (N_R : ℝ)) / 2 - 1) *
            Real.besselK |(N_T : ℝ) - (N_R : ℝ)| (2 * Real.sqrt (u * x)) := by
  rw [keyholeGainCDF_eq_integral hNT hNR hu.le]
  have hsub := (intervalIntegral.smul_integral_comp_mul_left
    (keyholeGainPDF N_T N_R) (a := 0) (b := 1) u).symm
  rw [mul_zero, mul_one, smul_eq_mul] at hsub
  rw [hsub, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
  rw [keyholeGainPDF_of_pos N_T N_R (mul_pos hu hx.1)]
  ring

private lemma keyholeGainCDF_eq_rescaled_of_eq {N_T : ℕ} (hNT : 0 < N_T) {u : ℝ} (hu : 0 < u) :
    keyholeGainCDF N_T N_T u =
      2 * u ^ (N_T : ℝ) / (Real.Gamma (N_T : ℝ)) ^ 2 *
        ∫ x in Ioc (0 : ℝ) 1,
          x ^ ((N_T : ℝ) - 1) * Real.besselK 0 (2 * Real.sqrt (u * x)) := by
  rw [keyholeGainCDF_eq_rescaled hNT hNT hu, ← sq, sub_self, abs_zero]
  have hcongr : (∫ x in Ioc (0 : ℝ) 1,
      u * (u * x) ^ (((N_T : ℝ) + (N_T : ℝ)) / 2 - 1) *
        Real.besselK 0 (2 * Real.sqrt (u * x))) =
      u ^ (N_T : ℝ) * ∫ x in Ioc (0 : ℝ) 1,
        x ^ ((N_T : ℝ) - 1) * Real.besselK 0 (2 * Real.sqrt (u * x)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [show ((N_T : ℝ) + (N_T : ℝ)) / 2 - 1 = (N_T : ℝ) - 1 by ring,
      Real.mul_rpow hu.le hx.1.le]
    have hu_pow : u * u ^ ((N_T : ℝ) - 1) = u ^ (N_T : ℝ) := by
      conv_rhs => rw [show (N_T : ℝ) = 1 + ((N_T : ℝ) - 1) by ring, Real.rpow_add hu,
        Real.rpow_one]
    linear_combination x ^ ((N_T : ℝ) - 1) * Real.besselK 0 (2 * Real.sqrt (u * x)) * hu_pow
  rw [hcongr]
  ring

private lemma tendsto_integral_besselK_zero_div_log {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun g : ℝ ↦
      (∫ x in Ioc (0 : ℝ) 1, x ^ ((n : ℝ) - 1) * Real.besselK 0 (2 * Real.sqrt (a / g * x))) /
        (Real.log g / (2 * (n : ℝ))))
      atTop (𝓝 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbase := tendsto_neg_integral_log_two_sqrt_div_log hn ha
  have hinv : Tendsto (fun g : ℝ ↦ (Real.log g)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hlow : Tendsto (fun g : ℝ ↦
      (-(∫ x in (0 : ℝ)..1, x ^ ((n : ℝ) - 1) * Real.log (2 * Real.sqrt (a / g * x)))) /
        (Real.log g / (2 * (n : ℝ))) - (Real.log g)⁻¹) atTop (𝓝 1) := by
    simpa using hbase.sub hinv
  have hhigh : Tendsto (fun g : ℝ ↦
      (-(∫ x in (0 : ℝ)..1, x ^ ((n : ℝ) - 1) * Real.log (2 * Real.sqrt (a / g * x)))) /
        (Real.log g / (2 * (n : ℝ))) +
        2 * (Real.log 2 + Real.exp (-1)) * (Real.log g)⁻¹) atTop (𝓝 1) := by
    simpa using hbase.add (hinv.const_mul (2 * (Real.log 2 + Real.exp (-1))))
  have hint_K : ∀ {u : ℝ}, 0 < u → u ≤ 1 / 4 →
      IntegrableOn (fun x : ℝ ↦ x ^ ((n : ℝ) - 1) * Real.besselK 0 (2 * Real.sqrt (u * x)))
        (Ioc 0 1) := by
    intro u hu hu4
    have hdom : IntegrableOn
        (fun x : ℝ ↦ -(x ^ ((n : ℝ) - 1) * Real.log (2 * Real.sqrt (u * x))) +
          (Real.log 2 + Real.exp (-1)) * x ^ ((n : ℝ) - 1)) (Ioc 0 1) :=
      (integrableOn_rpow_sub_one_mul_log_two_sqrt_Ioc hn hu).neg.add
        ((integrableOn_rpow_sub_one_Ioc hn).const_mul _)
    have hcont : ContinuousOn
        (fun x : ℝ ↦ x ^ ((n : ℝ) - 1) * Real.besselK 0 (2 * Real.sqrt (u * x))) (Ioc 0 1) := by
      have harg : ContinuousOn (fun x : ℝ ↦ 2 * Real.sqrt (u * x)) (Ioc 0 1) :=
        (continuous_const.mul (Real.continuous_sqrt.comp
          (continuous_const.mul continuous_id))).continuousOn
      have hK : ContinuousOn (fun x : ℝ ↦ Real.besselK 0 (2 * Real.sqrt (u * x))) (Ioc 0 1) :=
        (Real.contDiffOn_besselK_Ioi 0).continuousOn.comp harg
          (fun x hx ↦ mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hu hx.1)))
      exact (continuousOn_id.rpow_const fun x (hx : x ∈ Ioc (0 : ℝ) 1) ↦ Or.inl hx.1.ne').mul hK
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have harg_pos : 0 < 2 * Real.sqrt (u * x) :=
      mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hu hx.1))
    have harg_le1 : 2 * Real.sqrt (u * x) ≤ 1 := by
      have hux : u * x ≤ (1 / 2 : ℝ) ^ 2 := by
        calc u * x ≤ (1 / 4 : ℝ) * 1 := mul_le_mul hu4 hx.2 hx.1.le (by positivity)
          _ = (1 / 2 : ℝ) ^ 2 := by norm_num
      have hsq := Real.sqrt_le_sqrt hux
      rw [Real.sqrt_sq (by positivity)] at hsq
      linarith
    have hnn : 0 ≤ x ^ ((n : ℝ) - 1) * Real.besselK 0 (2 * Real.sqrt (u * x)) :=
      mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.besselK_pos 0 harg_pos).le
    rw [Real.norm_of_nonneg hnn]
    have hup := Real.besselK_zero_le_log_two_div_add_exp_neg_one harg_pos
      (harg_le1.trans one_le_two)
    rw [Real.log_div two_ne_zero harg_pos.ne'] at hup
    have hmul := mul_le_mul_of_nonneg_left hup (Real.rpow_nonneg hx.1.le ((n : ℝ) - 1))
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [eventually_gt_atTop (max 1 (4 * a))] with g hg
    have hg1 : 1 < g := (le_max_left 1 (4 * a)).trans_lt hg
    have hg4 : 4 * a < g := (le_max_right 1 (4 * a)).trans_lt hg
    have hg_pos : 0 < g := zero_lt_one.trans hg1
    have hu_pos : 0 < a / g := div_pos ha hg_pos
    have hu4 : a / g ≤ 1 / 4 := by
      rw [div_le_iff₀ hg_pos]
      linarith
    have hlog_pos : 0 < Real.log g := Real.log_pos hg1
    have hdenom_pos : 0 < Real.log g / (2 * (n : ℝ)) := by positivity
    have hint1 : IntegrableOn
        (fun x : ℝ ↦ -(x ^ ((n : ℝ) - 1) * Real.log (2 * Real.sqrt (a / g * x)))) (Ioc 0 1) :=
      (integrableOn_rpow_sub_one_mul_log_two_sqrt_Ioc hn hu_pos).neg
    have hint2 : IntegrableOn (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ ((n : ℝ) - 1)) (Ioc 0 1) :=
      (integrableOn_rpow_sub_one_Ioc hn).const_mul _
    have hmono : ∫ x in Ioc (0 : ℝ) 1,
        (-(x ^ ((n : ℝ) - 1) * Real.log (2 * Real.sqrt (a / g * x))) -
          (1 / 2) * x ^ ((n : ℝ) - 1)) ≤
        ∫ x in Ioc (0 : ℝ) 1,
          x ^ ((n : ℝ) - 1) * Real.besselK 0 (2 * Real.sqrt (a / g * x)) := by
      refine setIntegral_mono_on (hint1.sub hint2) (hint_K hu_pos hu4) measurableSet_Ioc
        fun x hx ↦ ?_
      have harg_pos : 0 < 2 * Real.sqrt (a / g * x) :=
        mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hu_pos hx.1))
      have harg_le1 : 2 * Real.sqrt (a / g * x) ≤ 1 := by
        have hux : a / g * x ≤ (1 / 2 : ℝ) ^ 2 := by
          calc a / g * x ≤ (1 / 4 : ℝ) * 1 := mul_le_mul hu4 hx.2 hx.1.le (by positivity)
            _ = (1 / 2 : ℝ) ^ 2 := by norm_num
        have hsq := Real.sqrt_le_sqrt hux
        rw [Real.sqrt_sq (by positivity)] at hsq
        linarith
      have hle := neg_log_sub_one_half_le_besselK_zero harg_pos harg_le1
      have hmul := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hx.1.le ((n : ℝ) - 1))
      linarith
    have hsub_eq : (∫ x in Ioc (0 : ℝ) 1,
        (-(x ^ ((n : ℝ) - 1) * Real.log (2 * Real.sqrt (a / g * x))) -
          (1 / 2) * x ^ ((n : ℝ) - 1))) =
        -(∫ x in (0 : ℝ)..1, x ^ ((n : ℝ) - 1) * Real.log (2 * Real.sqrt (a / g * x))) -
          (1 / 2) * (1 / (n : ℝ)) := by
      rw [integral_sub hint1 hint2, integral_neg, integral_const_mul,
        integral_Ioc_rpow_sub_one hn, ← intervalIntegral.integral_of_le zero_le_one]
    rw [hsub_eq] at hmono
    have hdiv := div_le_div_of_nonneg_right hmono hdenom_pos.le
    refine le_trans ?_ hdiv
    apply le_of_eq
    field_simp [hn_pos.ne', hlog_pos.ne']
  · filter_upwards [eventually_gt_atTop (max 1 (4 * a))] with g hg
    have hg1 : 1 < g := (le_max_left 1 (4 * a)).trans_lt hg
    have hg4 : 4 * a < g := (le_max_right 1 (4 * a)).trans_lt hg
    have hg_pos : 0 < g := zero_lt_one.trans hg1
    have hu_pos : 0 < a / g := div_pos ha hg_pos
    have hu4 : a / g ≤ 1 / 4 := by
      rw [div_le_iff₀ hg_pos]
      linarith
    have hlog_pos : 0 < Real.log g := Real.log_pos hg1
    have hdenom_pos : 0 < Real.log g / (2 * (n : ℝ)) := by positivity
    have hint1 : IntegrableOn
        (fun x : ℝ ↦ -(x ^ ((n : ℝ) - 1) * Real.log (2 * Real.sqrt (a / g * x)))) (Ioc 0 1) :=
      (integrableOn_rpow_sub_one_mul_log_two_sqrt_Ioc hn hu_pos).neg
    have hint2 : IntegrableOn
        (fun x : ℝ ↦ (Real.log 2 + Real.exp (-1)) * x ^ ((n : ℝ) - 1)) (Ioc 0 1) :=
      (integrableOn_rpow_sub_one_Ioc hn).const_mul _
    have hmono : ∫ x in Ioc (0 : ℝ) 1,
        x ^ ((n : ℝ) - 1) * Real.besselK 0 (2 * Real.sqrt (a / g * x)) ≤
        ∫ x in Ioc (0 : ℝ) 1,
          (-(x ^ ((n : ℝ) - 1) * Real.log (2 * Real.sqrt (a / g * x))) +
            (Real.log 2 + Real.exp (-1)) * x ^ ((n : ℝ) - 1)) := by
      refine setIntegral_mono_on (hint_K hu_pos hu4) (hint1.add hint2)
        measurableSet_Ioc fun x hx ↦ ?_
      have harg_pos : 0 < 2 * Real.sqrt (a / g * x) :=
        mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hu_pos hx.1))
      have harg_le1 : 2 * Real.sqrt (a / g * x) ≤ 1 := by
        have hux : a / g * x ≤ (1 / 2 : ℝ) ^ 2 := by
          calc a / g * x ≤ (1 / 4 : ℝ) * 1 := mul_le_mul hu4 hx.2 hx.1.le (by positivity)
            _ = (1 / 2 : ℝ) ^ 2 := by norm_num
        have hsq := Real.sqrt_le_sqrt hux
        rw [Real.sqrt_sq (by positivity)] at hsq
        linarith
      have hup := Real.besselK_zero_le_log_two_div_add_exp_neg_one harg_pos
        (harg_le1.trans one_le_two)
      rw [Real.log_div two_ne_zero harg_pos.ne'] at hup
      have hmul := mul_le_mul_of_nonneg_left hup (Real.rpow_nonneg hx.1.le ((n : ℝ) - 1))
      linarith
    have hadd_eq : (∫ x in Ioc (0 : ℝ) 1,
        (-(x ^ ((n : ℝ) - 1) * Real.log (2 * Real.sqrt (a / g * x))) +
          (Real.log 2 + Real.exp (-1)) * x ^ ((n : ℝ) - 1))) =
        -(∫ x in (0 : ℝ)..1, x ^ ((n : ℝ) - 1) * Real.log (2 * Real.sqrt (a / g * x))) +
          (Real.log 2 + Real.exp (-1)) * (1 / (n : ℝ)) := by
      rw [integral_add hint1 hint2, integral_neg, integral_const_mul,
        integral_Ioc_rpow_sub_one hn, ← intervalIntegral.integral_of_le zero_le_one]
    rw [hadd_eq] at hmono
    have hdiv := div_le_div_of_nonneg_right hmono hdenom_pos.le
    refine hdiv.trans ?_
    apply le_of_eq
    field_simp [hn_pos.ne', hlog_pos.ne']

private lemma keyholeGainCDF_eq_rescaled_of_ne {N_T N_R : ℕ} (hNT : 0 < N_T) (hNR : 0 < N_R)
    {u : ℝ} (hu : 0 < u) :
    let τ : ℝ := |(N_T : ℝ) - (N_R : ℝ)|
    let m : ℕ := min N_T N_R
    keyholeGainCDF N_T N_R u =
      (2 : ℝ) ^ (1 - τ) * u ^ (m : ℝ) / (Real.Gamma (N_T : ℝ) * Real.Gamma (N_R : ℝ)) *
        ∫ x in Ioc (0 : ℝ) 1,
          x ^ ((m : ℝ) - 1) *
            ((2 * Real.sqrt (u * x)) ^ τ *
              Real.besselK τ (2 * Real.sqrt (u * x))) := by
  intro τ m
  rw [keyholeGainCDF_eq_rescaled hNT hNR hu]
  have hexp : ((N_T : ℝ) + (N_R : ℝ)) / 2 - 1 = ((m : ℝ) - 1) + τ / 2 := by
    have hmin := half_add_sub_half_abs_eq_min N_T N_R
    dsimp [τ, m] at hmin ⊢
    linarith
  have hcongr : (∫ x in Ioc (0 : ℝ) 1,
      u * (u * x) ^ (((N_T : ℝ) + (N_R : ℝ)) / 2 - 1) *
        Real.besselK τ (2 * Real.sqrt (u * x))) =
      (2 : ℝ) ^ (-τ) * u ^ (m : ℝ) *
        ∫ x in Ioc (0 : ℝ) 1,
          x ^ ((m : ℝ) - 1) *
            ((2 * Real.sqrt (u * x)) ^ τ *
              Real.besselK τ (2 * Real.sqrt (u * x))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have hux : 0 < u * x := mul_pos hu hx.1
    rw [hexp, Real.rpow_add hux, Real.mul_rpow hu.le hx.1.le,
      Real.mul_rpow zero_le_two (Real.sqrt_nonneg (u * x)),
      Real.sqrt_eq_rpow, ← Real.rpow_mul hux.le, show (1 / 2 : ℝ) * τ = τ / 2 by ring]
    have hu_pow : u * u ^ ((m : ℝ) - 1) = u ^ (m : ℝ) := by
      conv_rhs => rw [show (m : ℝ) = 1 + ((m : ℝ) - 1) by ring, Real.rpow_add hu,
        Real.rpow_one]
    have h2_pow : (2 : ℝ) ^ (-τ) * (2 : ℝ) ^ τ = 1 := by
      rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
    calc u * (u ^ ((m : ℝ) - 1) * x ^ ((m : ℝ) - 1) * (u * x) ^ (τ / 2)) *
            Real.besselK τ (2 * (u * x) ^ (1 / 2 : ℝ))
        = (u * u ^ ((m : ℝ) - 1)) * ((2 : ℝ) ^ (-τ) * (2 : ℝ) ^ τ) *
            x ^ ((m : ℝ) - 1) * (u * x) ^ (τ / 2) *
            Real.besselK τ (2 * (u * x) ^ (1 / 2 : ℝ)) := by
            rw [h2_pow, mul_one]; ring
      _ = (2 : ℝ) ^ (-τ) * u ^ (m : ℝ) *
            (x ^ ((m : ℝ) - 1) *
              ((2 : ℝ) ^ τ * (u * x) ^ (τ / 2) *
                Real.besselK τ (2 * (u * x) ^ (1 / 2 : ℝ)))) := by
            rw [hu_pow]; ring
  rw [hcongr, show (2 : ℝ) ^ (1 - τ) = 2 * (2 : ℝ) ^ (-τ) by
    rw [show 1 - τ = 1 + -τ by ring, Real.rpow_add two_pos, Real.rpow_one]]
  ring

private lemma tendsto_integral_rpow_mul_besselK_nhdsGT_zero {m : ℕ} (hm : 0 < m)
    {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun u : ℝ ↦ ∫ x in Ioc (0 : ℝ) 1,
      x ^ ((m : ℝ) - 1) *
        ((2 * Real.sqrt (u * x)) ^ τ * Real.besselK τ (2 * Real.sqrt (u * x))))
      (𝓝[>] 0) (𝓝 ((2 : ℝ) ^ (τ - 1) * Real.Gamma τ / (m : ℝ))) := by
  set L : ℝ := (2 : ℝ) ^ (τ - 1) * Real.Gamma τ
  have hlim_K := Real.tendsto_rpow_mul_besselK_nhdsGT_zero hτ
  have hev_lt : ∀ᶠ z in 𝓝[>] (0 : ℝ), z ^ τ * Real.besselK τ z < L + 1 :=
    hlim_K.eventually (gt_mem_nhds (by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_lt
  obtain ⟨δ, hδ_pos, hδ⟩ := hev_lt
  let F : ℝ → ℝ → ℝ := fun u x ↦
    x ^ ((m : ℝ) - 1) * ((2 * Real.sqrt (u * x)) ^ τ * Real.besselK τ (2 * Real.sqrt (u * x)))
  have hdom : Tendsto (fun u : ℝ ↦ ∫ x in Ioc (0 : ℝ) 1, F u x) (𝓝[>] 0)
      (𝓝 (∫ x in Ioc (0 : ℝ) 1, x ^ ((m : ℝ) - 1) * L)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ ↦ x ^ ((m : ℝ) - 1) * (L + 1)) ?_ ?_
      ((integrableOn_rpow_sub_one_Ioc hm).mul_const (L + 1)) ?_
    · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      have harg : ContinuousOn (fun x : ℝ ↦ 2 * Real.sqrt (u * x)) (Ioc 0 1) :=
        (continuous_const.mul (Real.continuous_sqrt.comp
          (continuous_const.mul continuous_id))).continuousOn
      have hK : ContinuousOn
          (fun x : ℝ ↦ (2 * Real.sqrt (u * x)) ^ τ * Real.besselK τ (2 * Real.sqrt (u * x)))
          (Ioc 0 1) :=
        (harg.rpow_const fun x hx ↦
          Or.inl (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hu hx.1))).ne').mul
          ((Real.contDiffOn_besselK_Ioi τ).continuousOn.comp harg
            fun x hx ↦ mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hu hx.1)))
      exact ((continuousOn_id.rpow_const
        fun x (hx : x ∈ Ioc (0 : ℝ) 1) ↦ Or.inl hx.1.ne').mul hK).aestronglyMeasurable
        measurableSet_Ioc
    · filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < δ ^ 2 / 4)] with u hu
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      dsimp only [F]
      have hux_pos : 0 < u * x := mul_pos hu.1 hx.1
      have harg_pos : 0 < 2 * Real.sqrt (u * x) :=
        mul_pos two_pos (Real.sqrt_pos.mpr hux_pos)
      have harg_lt : 2 * Real.sqrt (u * x) < δ := by
        have hux_lt : u * x < (δ / 2) ^ 2 := by
          calc u * x ≤ u * 1 := mul_le_mul_of_nonneg_left hx.2 hu.1.le
            _ < δ ^ 2 / 4 := by linarith [hu.2]
            _ = (δ / 2) ^ 2 := by ring
        have hsq := Real.sqrt_lt_sqrt hux_pos.le hux_lt
        rw [Real.sqrt_sq (by positivity)] at hsq
        linarith
      have hbound : (2 * Real.sqrt (u * x)) ^ τ * Real.besselK τ (2 * Real.sqrt (u * x)) < L + 1 :=
        hδ (by rw [Real.dist_0_eq_abs, abs_of_pos harg_pos]; exact harg_lt) harg_pos
      have hnn : 0 ≤ x ^ ((m : ℝ) - 1) *
          ((2 * Real.sqrt (u * x)) ^ τ * Real.besselK τ (2 * Real.sqrt (u * x))) :=
        mul_nonneg (Real.rpow_nonneg hx.1.le _)
          (mul_pos (Real.rpow_pos_of_pos harg_pos τ) (Real.besselK_pos τ harg_pos)).le
      rw [Real.norm_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_left hbound.le (Real.rpow_nonneg hx.1.le _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      dsimp only [F]
      have harg_tendsto : Tendsto (fun u : ℝ ↦ 2 * Real.sqrt (u * x)) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : Continuous fun u : ℝ ↦ 2 * Real.sqrt (u * x) := by fun_prop
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
          exact mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hu hx.1))
      exact (hlim_K.comp harg_tendsto).const_mul (x ^ ((m : ℝ) - 1))
  rw [integral_mul_const, integral_Ioc_rpow_sub_one hm] at hdom
  simpa [div_eq_inv_mul, mul_comm] using hdom

/-- **Theorem 1** (`arXiv:2209.14766v1`, Eq. (12) / `\label{The:asy_I}`): In the high-SNR regime
($\gamma_k \to \infty$ for all $k$), the exact outage probability `outageProb` of the $K$-round
Type-I HARQ aided MIMO-V2V system with keyhole effect is asymptotically equivalent to the
closed-form expression `asympOutageProb`:
$\lim_{\iota \to l} P_{\mathrm{out}}(\gamma(\iota)) /
P_{\mathrm{out}}^{\mathrm{Type-I}}(\gamma(\iota)) = 1$. -/
theorem tendsto_outageProb_div_asympOutageProb {ι : Type*} {l : Filter ι}
    {N_T N_R K : ℕ} [NeZero K] (hNT : 0 < N_T) (hNR : 0 < N_R) {R : ℝ} (hR : 0 < R)
    {γ : ι → Fin K → ℝ} (hγ : ∀ k : Fin K, Tendsto (fun i ↦ γ i k) l atTop) :
    Tendsto (fun i ↦ outageProb N_T N_R K (γ i) R /
      asympOutageProb N_T N_R K (γ i) R) l (𝓝 1) := by
  have hNT_pos : (0 : ℝ) < (N_T : ℝ) := Nat.cast_pos.mpr hNT
  have hNR_pos : (0 : ℝ) < (N_R : ℝ) := Nat.cast_pos.mpr hNR
  set a : ℝ := (N_T : ℝ) * ((2 : ℝ) ^ R - 1)
  have ha_pos : 0 < a :=
    mul_pos hNT_pos (sub_pos.mpr (Real.one_lt_rpow one_lt_two hR))
  by_cases hne : N_T = N_R
  · subst hne
    have hGamma_pos : 0 < (Real.Gamma (N_T : ℝ)) ^ 2 :=
      sq_pos_of_pos (Real.Gamma_pos_of_pos hNT_pos)
    have hprod : Tendsto (fun i ↦ ∏ k : Fin K,
        ((∫ x in Ioc (0 : ℝ) 1,
          x ^ ((N_T : ℝ) - 1) * Real.besselK 0 (2 * Real.sqrt (a / γ i k * x))) /
          (Real.log (γ i k) / (2 * (N_T : ℝ))))) l (𝓝 1) :=
      tendsto_finset_prod_one (Finset.univ : Finset (Fin K)) (fun k _ ↦
        (tendsto_integral_besselK_zero_div_log hNT ha_pos).comp (hγ k))
    refine hprod.congr' ?_
    have hev : ∀ᶠ i in l, ∀ k : Fin K, 1 < γ i k :=
      eventually_all.mpr fun k ↦ (hγ k).eventually_gt_atTop 1
    filter_upwards [hev] with i hi
    have hi_pos : ∀ k : Fin K, 0 < γ i k := fun k ↦ zero_lt_one.trans (hi k)
    rw [(outageProb_eq_prod_round_and_cdf hNT hNT hi_pos R).2, asympOutageProb_of_eq,
      ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hdiv : (N_T : ℝ) / γ i k * ((2 : ℝ) ^ R - 1) = a / γ i k := by dsimp [a]; ring
    have hu_pos : 0 < a / γ i k := div_pos ha_pos (hi_pos k)
    rw [hdiv, keyholeGainCDF_eq_rescaled_of_eq hNT hu_pos]
    have hu_pow_pos : 0 < (a / γ i k) ^ (N_T : ℝ) := Real.rpow_pos_of_pos hu_pos _
    have hlog_pos : 0 < Real.log (γ i k) := Real.log_pos (hi k)
    field_simp [hu_pow_pos.ne', hGamma_pos.ne', hNT_pos.ne', hlog_pos.ne']
  · set τ : ℝ := |(N_T : ℝ) - (N_R : ℝ)|
    set m : ℕ := min N_T N_R
    have hm_pos : 0 < m := lt_min hNT hNR
    have hm_cast_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hτ_pos : 0 < τ := abs_pos.mpr (sub_ne_zero.mpr (Nat.cast_injective.ne hne))
    have hL_pos : 0 < (2 : ℝ) ^ (τ - 1) * Real.Gamma τ / (m : ℝ) :=
      div_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos hτ_pos)) hm_cast_pos
    have hint_lim : Tendsto (fun u : ℝ ↦
        (∫ x in Ioc (0 : ℝ) 1,
          x ^ ((m : ℝ) - 1) *
            ((2 * Real.sqrt (u * x)) ^ τ * Real.besselK τ (2 * Real.sqrt (u * x)))) /
          ((2 : ℝ) ^ (τ - 1) * Real.Gamma τ / (m : ℝ))) (𝓝[>] 0) (𝓝 1) := by
      simpa [div_self hL_pos.ne'] using
        (tendsto_integral_rpow_mul_besselK_nhdsGT_zero hm_pos hτ_pos).div_const
          ((2 : ℝ) ^ (τ - 1) * Real.Gamma τ / (m : ℝ))
    have hu_tendsto (k : Fin K) : Tendsto (fun i ↦ a / γ i k) l (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using tendsto_const_nhds.div_atTop (hγ k)
      · filter_upwards [(hγ k).eventually_gt_atTop 0] with i hi
        exact div_pos ha_pos hi
    have hprod : Tendsto (fun i ↦ ∏ k : Fin K,
        ((∫ x in Ioc (0 : ℝ) 1,
          x ^ ((m : ℝ) - 1) *
            ((2 * Real.sqrt (a / γ i k * x)) ^ τ *
              Real.besselK τ (2 * Real.sqrt (a / γ i k * x)))) /
          ((2 : ℝ) ^ (τ - 1) * Real.Gamma τ / (m : ℝ)))) l (𝓝 1) :=
      tendsto_finset_prod_one (Finset.univ : Finset (Fin K))
        (fun k _ ↦ hint_lim.comp (hu_tendsto k))
    refine hprod.congr' ?_
    have hev : ∀ᶠ i in l, ∀ k : Fin K, 0 < γ i k :=
      eventually_all.mpr fun k ↦ (hγ k).eventually_gt_atTop 0
    filter_upwards [hev] with i hi
    rw [(outageProb_eq_prod_round_and_cdf hNT hNR hi R).2, asympOutageProb_of_ne hne,
      ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hdiv : (N_T : ℝ) / γ i k * ((2 : ℝ) ^ R - 1) = a / γ i k := by dsimp [a]; ring
    have hu_pos : 0 < a / γ i k := div_pos ha_pos (hi k)
    have hexp : ((N_T : ℝ) + (N_R : ℝ)) / 2 - τ / 2 = (m : ℝ) :=
      half_add_sub_half_abs_eq_min N_T N_R
    rw [hdiv, keyholeGainCDF_eq_rescaled_of_ne hNT hNR hu_pos,
      show |(N_T : ℝ) - (N_R : ℝ)| = τ from rfl,
      show min N_T N_R = m from rfl, hexp]
    set I : ℝ := ∫ x in Ioc (0 : ℝ) 1,
      x ^ ((m : ℝ) - 1) *
        ((2 * Real.sqrt (a / γ i k * x)) ^ τ *
          Real.besselK τ (2 * Real.sqrt (a / γ i k * x)))
    have h2 : (2 : ℝ) ^ (1 - τ) * (2 : ℝ) ^ (τ - 1) = 1 := by
      rw [← Real.rpow_add two_pos, show 1 - τ + (τ - 1) = 0 by ring, Real.rpow_zero]
    have hu_pow_pos : 0 < (a / γ i k) ^ (m : ℝ) := Real.rpow_pos_of_pos hu_pos _
    have hGam_pos : 0 < Real.Gamma (N_T : ℝ) * Real.Gamma (N_R : ℝ) :=
      mul_pos (Real.Gamma_pos_of_pos hNT_pos) (Real.Gamma_pos_of_pos hNR_pos)
    have hGamτ_pos : 0 < Real.Gamma τ := Real.Gamma_pos_of_pos hτ_pos
    field_simp [hu_pow_pos.ne', hGam_pos.ne', hGamτ_pos.ne', hm_cast_pos.ne',
      (Real.rpow_pos_of_pos two_pos (τ - 1)).ne']
    linear_combination -I * h2

/-- Specialization of **Theorem 1** to equal average transmit SNR across all HARQ rounds
($\gamma_1 = \dots = \gamma_K = \gamma \to \infty$). -/
theorem tendsto_outageProb_const_div_asympOutageProb {N_T N_R K : ℕ} [NeZero K]
    (hNT : 0 < N_T) (hNR : 0 < N_R) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun γ : ℝ ↦ outageProb N_T N_R K (fun _ ↦ γ) R /
      asympOutageProb N_T N_R K (fun _ ↦ γ) R) atTop (𝓝 1) :=
  tendsto_outageProb_div_asympOutageProb hNT hNR hR (fun _ ↦ tendsto_id)

/-! ### Rate Factorization and Positivity of `asympOutageProb` -/

/-- Rate factorization of `asympOutageProb`: for $\gamma_k > 0$ and $R \ge 0$,
$P_{\mathrm{out}}^{\mathrm{Type-I}}(R) = P_{\mathrm{out}}^{\mathrm{Type-I}}(1)
\cdot (2^R - 1)^{K \min(N_T, N_R)}$. -/
theorem asympOutageProb_eq_const_mul_two_rpow_sub_one_pow (N_T N_R K : ℕ)
    {γ : Fin K → ℝ} (hγ : ∀ k : Fin K, 0 < γ k) {R : ℝ} (hR : 0 ≤ R) :
    asympOutageProb N_T N_R K γ R =
      asympOutageProb N_T N_R K γ 1 * ((2 : ℝ) ^ R - 1) ^ (K * min N_T N_R) := by
  have h2R : 0 ≤ (2 : ℝ) ^ R - 1 := sub_nonneg.mpr (Real.one_le_rpow one_le_two hR)
  have h1 : (2 : ℝ) ^ (1 : ℝ) - 1 = 1 := by norm_num
  by_cases hne : N_T = N_R
  · subst hne
    rw [asympOutageProb_of_eq, asympOutageProb_of_eq, Nat.min_self]
    have hfactor : (∏ k : Fin K,
        (((N_T : ℝ) / γ k * ((2 : ℝ) ^ R - 1)) ^ (N_T : ℝ) * Real.log (γ k)) /
          ((N_T : ℝ) * (Real.Gamma (N_T : ℝ)) ^ 2)) =
        ∏ k : Fin K,
          ((((N_T : ℝ) / γ k * ((2 : ℝ) ^ (1 : ℝ) - 1)) ^ (N_T : ℝ) * Real.log (γ k)) /
            ((N_T : ℝ) * (Real.Gamma (N_T : ℝ)) ^ 2) * ((2 : ℝ) ^ R - 1) ^ N_T) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [h1, mul_one,
        Real.mul_rpow (div_nonneg (Nat.cast_nonneg N_T) (hγ k).le) h2R]
      simp only [Real.rpow_natCast]
      ring
    rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul, mul_comm N_T K]
  · set τ : ℝ := |(N_T : ℝ) - (N_R : ℝ)|
    set m : ℕ := min N_T N_R
    have hexp : ((N_T : ℝ) + (N_R : ℝ)) / 2 - τ / 2 = (m : ℝ) :=
      half_add_sub_half_abs_eq_min N_T N_R
    rw [asympOutageProb_of_ne hne, asympOutageProb_of_ne hne]
    dsimp only
    rw [hexp]
    have hfactor : (∏ k : Fin K,
        (Real.Gamma τ / (Real.Gamma (N_T : ℝ) * Real.Gamma (N_R : ℝ))) *
          (((N_T : ℝ) / γ k * ((2 : ℝ) ^ R - 1)) ^ (m : ℝ) / (m : ℝ))) =
        ∏ k : Fin K,
          ((Real.Gamma τ / (Real.Gamma (N_T : ℝ) * Real.Gamma (N_R : ℝ))) *
            (((N_T : ℝ) / γ k * ((2 : ℝ) ^ (1 : ℝ) - 1)) ^ (m : ℝ) / (m : ℝ)) *
            ((2 : ℝ) ^ R - 1) ^ m) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [h1, mul_one,
        Real.mul_rpow (div_nonneg (Nat.cast_nonneg N_T) (hγ k).le) h2R]
      simp only [Real.rpow_natCast]
      ring
    rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul, mul_comm m K]

/-- Strict positivity of `asympOutageProb` in the unequal-antenna regime ($N_T \ne N_R$) for any
positive transmit SNRs $\gamma_k > 0$ and rate $R > 0$. -/
theorem asympOutageProb_pos_of_ne {N_T N_R K : ℕ} (hNT : 0 < N_T) (hNR : 0 < N_R)
    (hne : N_T ≠ N_R) {γ : Fin K → ℝ} (hγ : ∀ k : Fin K, 0 < γ k) {R : ℝ} (hR : 0 < R) :
    0 < asympOutageProb N_T N_R K γ R := by
  have hNT_pos : (0 : ℝ) < (N_T : ℝ) := Nat.cast_pos.mpr hNT
  have h2R : 0 < (2 : ℝ) ^ R - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hR)
  have hGam : 0 < Real.Gamma |(N_T : ℝ) - (N_R : ℝ)| /
      (Real.Gamma (N_T : ℝ) * Real.Gamma (N_R : ℝ)) :=
    div_pos
      (Real.Gamma_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (Nat.cast_injective.ne hne))))
      (mul_pos (Real.Gamma_pos_of_pos hNT_pos) (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hNR)))
  rw [asympOutageProb_of_ne hne]
  dsimp only
  rw [half_add_sub_half_abs_eq_min N_T N_R]
  refine Finset.prod_pos fun k _ ↦ ?_
  have hk : 0 < γ k := hγ k
  have hm : (0 : ℝ) < ((min N_T N_R : ℕ) : ℝ) := Nat.cast_pos.mpr (lt_min hNT hNR)
  positivity

/-- Strict positivity of `asympOutageProb` in both equal-antenna and unequal-antenna regimes for
$\gamma_k > 1$ and $R > 0$. -/
theorem asympOutageProb_pos {N_T N_R K : ℕ} (hNT : 0 < N_T) (hNR : 0 < N_R)
    {γ : Fin K → ℝ} (hγ : ∀ k : Fin K, 1 < γ k) {R : ℝ} (hR : 0 < R) :
    0 < asympOutageProb N_T N_R K γ R := by
  by_cases hne : N_T = N_R
  · subst hne
    have hNT_pos : (0 : ℝ) < (N_T : ℝ) := Nat.cast_pos.mpr hNT
    have h2R : 0 < (2 : ℝ) ^ R - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hR)
    rw [asympOutageProb_of_eq]
    refine Finset.prod_pos fun k _ ↦ ?_
    have hk : 0 < γ k := zero_lt_one.trans (hγ k)
    have hlog : 0 < Real.log (γ k) := Real.log_pos (hγ k)
    have hGam : 0 < (Real.Gamma (N_T : ℝ)) ^ 2 := sq_pos_of_pos (Real.Gamma_pos_of_pos hNT_pos)
    positivity
  · exact asympOutageProb_pos_of_ne hNT hNR hne (fun k ↦ zero_lt_one.trans (hγ k)) hR

end Papers.arxiv_2209_14766
