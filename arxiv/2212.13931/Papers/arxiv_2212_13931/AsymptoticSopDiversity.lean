module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Burhan Wafai, Ankit Dubey, and Chinmoy Kundu, "Transmitter Selection for Secrecy Against
Colluding Eavesdroppers with Backhaul Uncertainty", arXiv:2212.13931 (v3),
https://arxiv.org/abs/2212.13931. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2212_13931.MinEsBka
public import Papers.arxiv_2212_13931.TtsBku
public import Papers.arxiv_2212_13931.TtsBka
public import Papers.arxiv_2212_13931.OtsCdf
public import Papers.arxiv_2212_13931.AsymptoticLimits
public import Papers.arxiv_2212_13931.CanonicalSpace
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.Hypoexponential.Positivity

/-!
# Asymptotic SOP, Asymptotic NZSR, and Diversity Order Analysis

This module formalizes Sections V and VI of `arXiv:2212.13931v3` (`BACKHAUL_BW.tex:792-900`):

- **Section V**: High-SNR ($\lambda_{\mathrm{D}} \to 0^+$) limits of the secrecy outage
  probability (SOP) and non-zero secrecy rate (NZSR) for `MIN-ES`, `TTS`, and `OTS` in both
  the BKU and BKA cases (`1 - s` / `s` for BKU; `(1 - s)^N` / `1 - (1 - s)^N` for BKA).
- **Section VI**: Perfect-backhaul ($s = 1$) high-SNR asymptotic SOP scaling and secrecy
  diversity orders ($d = 1$ for `MIN-ES`; $d = N$ for `TTS` and `OTS`), together with
  counterexamples to three minor typographical omissions in the printed high-SNR approximations.

All results are proved under standard Lean axioms only.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_13931

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Nat Topology

/-! ### Private Helpers: Canonical Space, Limits, Integrals, and Positivity -/

private lemma indepFun_canonicalBackhaul_B_SD_SE_sum (N K : ℕ) {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD) (hlamE : ∀ k, 0 < lamE k) :
    IndepFun
      (fun ω : CanonicalBackhaulOmega N K ↦ fun n ↦ canonicalBackhaulB N K n ω)
      (fun ω ↦ (fun n ↦ canonicalBackhaulSD N K n ω, fun n ↦ canonicalBackhaulSE N K n ω))
      (canonicalBackhaulMeasure N K s lamD lamE) := by
  let πE : (Fin N → Fin K → ℝ) → Fin N → ℝ := fun g n ↦ ∑ k : Fin K, g n k
  have hπE : Measurable πE :=
    Measurable.of_eval fun n ↦
      Finset.measurable_sum Finset.univ fun k _ ↦
        (measurable_pi_apply k).comp (measurable_pi_apply n)
  exact (indepFun_canonicalBackhaul_B_SD_SE N K hs0 hs1 hlamD hlamE).comp
    measurable_id (measurable_id.prodMap hπE)

private lemma indepFun_canonicalBackhaul_SD_B_SE_sum (N K : ℕ) {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD) (hlamE : ∀ k, 0 < lamE k) :
    IndepFun
      (fun ω : CanonicalBackhaulOmega N K ↦ fun n ↦ canonicalBackhaulSD N K n ω)
      (fun ω ↦ (fun n ↦ canonicalBackhaulB N K n ω, fun n ↦ canonicalBackhaulSE N K n ω))
      (canonicalBackhaulMeasure N K s lamD lamE) := by
  let πE : (Fin N → Fin K → ℝ) → Fin N → ℝ := fun g n ↦ ∑ k : Fin K, g n k
  have hπE : Measurable πE :=
    Measurable.of_eval fun n ↦
      Finset.measurable_sum Finset.univ fun k _ ↦
        (measurable_pi_apply k).comp (measurable_pi_apply n)
  exact (indepFun_canonicalBackhaul_SD_B_SE N K hs0 hs1 hlamD hlamE).comp
    measurable_id (measurable_id.prodMap hπE)

private lemma tendsto_finset_sum_real {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds (x := (0 : ℝ)))
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma one_sub_sum_Icc_choose_pow (s : ℝ) (N : ℕ) :
    1 - ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n =
      (1 - s) ^ N := by
  have hbin : (s + (1 - s)) ^ N =
      ∑ n ∈ Finset.range (N + 1), (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [add_sub_cancel, one_pow, Finset.sum_range_eq_add_Ico _ (Nat.zero_lt_succ N)] at hbin
  have hIco : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by
    ext n
    simp
  rw [hIco] at hbin
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, pow_zero, mul_one] at hbin
  linarith

private lemma sum_Icc_choose_alt_one {n : ℕ} (hn : 0 < n) :
    ∑ q ∈ Finset.Icc 1 n, (Nat.choose n q : ℝ) * (-1 : ℝ) ^ (q + 1) = 1 := by
  have h := one_sub_pow_eq_sum_Icc (1 : ℝ) n
  simp only [sub_self, zero_pow hn.ne', one_pow, mul_one] at h
  linarith

private lemma tendsto_exp_div_linear {b c : ℝ} (hb : 0 < b) (a : ℝ) :
    Tendsto (fun lamD : ℝ ↦ Real.exp (-(a * lamD)) / (c * lamD + b))
      (𝓝[>] 0) (𝓝 (1 / b)) := by
  have hcont : ContinuousAt (fun lamD : ℝ ↦ Real.exp (-(a * lamD)) / (c * lamD + b)) 0 := by
    fun_prop (disch := simp [hb.ne'])
  simpa using tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto

private lemma tendsto_one_sub_rate_mul_exp_div {b ρ : ℝ} (hb : 0 < b) :
    Tendsto (fun lam : ℝ ↦
        (1 - b * Real.exp (-(lam * (ρ - 1))) / (ρ * lam + b)) / lam)
      (𝓝[>] 0) (𝓝 (ρ / b + (ρ - 1))) := by
  let g : ℝ → ℝ := fun lam ↦ b * Real.exp (-(lam * (ρ - 1))) / (ρ * lam + b)
  have h1 : HasDerivAt (fun lam : ℝ ↦ -(lam * (ρ - 1))) (-(ρ - 1)) 0 := by
    have h0 : HasDerivAt (fun lam : ℝ ↦ (-(ρ - 1)) * lam) (-(ρ - 1)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-(ρ - 1))
    refine h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun lam ↦ by ring)
  have h2 : HasDerivAt (fun lam : ℝ ↦ b * Real.exp (-(lam * (ρ - 1))))
      (b * (Real.exp 0 * -(ρ - 1))) 0 := by
    simpa using h1.exp.const_mul b
  have h3 : HasDerivAt (fun lam : ℝ ↦ ρ * lam + b) ρ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ρ).add_const b
  have hden0 : ρ * (0 : ℝ) + b ≠ 0 := by simp [hb.ne']
  have hg := h2.div h3 hden0
  have hderiv_eq :
      (-1 : ℝ) * ((b * (Real.exp 0 * -(ρ - 1)) * (ρ * 0 + b) -
          b * Real.exp (-(0 * (ρ - 1))) * ρ) / (ρ * 0 + b) ^ 2) =
        ρ / b + (ρ - 1) := by
    simp only [zero_mul, mul_zero, neg_zero, Real.exp_zero, zero_add, mul_one]
    field_simp [hb.ne']
    ring
  have hf : HasDerivAt (fun lam ↦ 1 - g lam) (ρ / b + (ρ - 1)) 0 := by
    have h0 : HasDerivAt (fun lam ↦ 1 + (-1 : ℝ) * g lam) (ρ / b + (ρ - 1)) 0 := by
      rw [← hderiv_eq]
      exact (hg.const_mul (-1 : ℝ)).const_add 1
    exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun lam ↦ by ring)
  have hslope := hf.tendsto_slope_zero_right
  have hg0 : g 0 = 1 := by simp [g, hb.ne']
  refine hslope.congr fun lam ↦ ?_
  simp only [zero_add, hg0, sub_self, sub_zero, smul_eq_mul]
  ring

private lemma integrableOn_Ioi_const_mul_exp_neg {b : ℝ} (hb : 0 < b) (c : ℝ) :
    IntegrableOn (fun x : ℝ ↦ c * Real.exp (-(b * x))) (Ioi (0 : ℝ)) := by
  have h1 : IntegrableOn (fun x : ℝ ↦ c * Real.exp (-b * x)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0).const_mul c
  refine IntegrableOn.congr_fun h1 (fun x _ ↦ ?_) measurableSet_Ioi
  simp only [neg_mul]

private lemma integrableOn_Ioi_pow_mul_exp_neg {b : ℝ} (hb : 0 < b) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (-(b * x))) (Ioi (0 : ℝ)) := by
  have hb2 : 0 < b / 2 := half_pos hb
  have hdom : IntegrableOn
      (fun x : ℝ ↦ ((n ! : ℝ) / (b / 2) ^ n) * Real.exp (-(b / 2) * x)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb2) 0).const_mul _
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx.le n) (Real.exp_pos _).le)]
  have hle := Real.pow_div_factorial_le_exp (b / 2 * x) (mul_nonneg hb2.le hx.le) n
  have hfac : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hpow_pos : (0 : ℝ) < (b / 2) ^ n := pow_pos hb2 n
  have hx_le : x ^ n ≤ ((n ! : ℝ) / (b / 2) ^ n) * Real.exp (b / 2 * x) := by
    rw [mul_pow] at hle
    have h1 : (b / 2) ^ n * x ^ n ≤ Real.exp (b / 2 * x) * (n ! : ℝ) :=
      (div_le_iff₀ hfac).mp hle
    rw [div_mul_eq_mul_div, le_div_iff₀' hpow_pos]
    linarith
  calc
    x ^ n * Real.exp (-(b * x))
        ≤ (((n ! : ℝ) / (b / 2) ^ n) * Real.exp (b / 2 * x)) * Real.exp (-(b * x)) :=
          mul_le_mul_of_nonneg_right hx_le (Real.exp_pos _).le
    _ = ((n ! : ℝ) / (b / 2) ^ n) * Real.exp (-(b / 2) * x) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring

private lemma pos_integral_Ioi_surv_pow {K : ℕ} [NeZero K]
    {lamE : Fin K → ℝ} (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    {N : ℕ} [NeZero N] :
    0 < ∫ x in Ioi (0 : ℝ),
      (∑ k : Fin K, hypoDistinctWeight lamE k * Real.exp (-(lamE k * x))) ^ N := by
  let surv : ℝ → ℝ := fun x ↦ ∑ k : Fin K, hypoDistinctWeight lamE k * Real.exp (-(lamE k * x))
  have hpow_eq : ∀ x : ℝ, surv x ^ N =
      ∑ i ∈ multiIndexSet K N, hypoMinWeight lamE i * Real.exp (-(tildeLamE lamE i * x)) := by
    intro x
    rw [sum_pow_eq_sum_multiIndexSet]
    exact Finset.sum_congr rfl fun i _ ↦ prod_hypoDistinctWeight_mul_exp lamE i x
  have hint : IntegrableOn (fun x : ℝ ↦ surv x ^ N) (Ioi (0 : ℝ)) := by
    simp_rw [hpow_eq]
    exact integrable_finsetSum _ fun i hi ↦
      integrableOn_Ioi_const_mul_exp_neg (tildeLamE_pos hlamE_pos (NeZero.pos N) hi) _
  have hsurv_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ surv x := by
    intro x hx
    have hcdf := cdf_colludingEavesSNR_eq hlamE_pos hlamE_inj hx
    have hle1 : cdf (TauCeti.Probability.hypoexponentialMeasure lamE) x ≤ 1 := cdf_le_one _ x
    dsimp only [surv]
    linarith
  have hcont : Continuous (fun x : ℝ ↦ surv x ^ N) := by
    dsimp only [surv]
    fun_prop
  have hzero : surv 0 ^ N = 1 := by
    have hs0 : surv 0 = 1 := by
      simp only [surv, mul_zero, neg_zero, Real.exp_zero, mul_one]
      exact sum_hypoDistinctWeight_eq_one hlamE_pos hlamE_inj
    rw [hs0, one_pow]
  have hpos_nhds : ∀ᶠ x in 𝓝 (0 : ℝ), (0 : ℝ) < surv x ^ N :=
    (hcont.tendsto 0).eventually (Ioi_mem_nhds (by rw [hzero]; exact zero_lt_one))
  rcases Metric.eventually_nhds_iff.mp hpos_nhds with ⟨δ, hδ_pos, hδ⟩
  have hsub : Ioo (0 : ℝ) δ ⊆ Function.support (fun x : ℝ ↦ surv x ^ N) ∩ Ioi (0 : ℝ) := by
    intro x hx
    refine ⟨ne_of_gt (hδ ?_), hx.1⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
    exact hx.2
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae _ hint]
  · refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Ioo]
    simpa using ENNReal.ofReal_pos.mpr hδ_pos
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    exact pow_nonneg (hsurv_nonneg x hx.le) N

private lemma pos_sum_hypoMinWeight_div_tildeLamE {N K : ℕ} [NeZero N] [NeZero K]
    {lamE : Fin K → ℝ} (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE) :
    0 < ∑ i ∈ multiIndexSet K N, hypoMinWeight lamE i / tildeLamE lamE i := by
  have hpow_eq : ∀ x : ℝ,
      (∑ k : Fin K, hypoDistinctWeight lamE k * Real.exp (-(lamE k * x))) ^ N =
        ∑ i ∈ multiIndexSet K N, hypoMinWeight lamE i * Real.exp (-(tildeLamE lamE i * x)) := by
    intro x
    rw [sum_pow_eq_sum_multiIndexSet]
    exact Finset.sum_congr rfl fun i _ ↦ prod_hypoDistinctWeight_mul_exp lamE i x
  have hsum_eq : ∑ i ∈ multiIndexSet K N, hypoMinWeight lamE i / tildeLamE lamE i =
      ∫ x in Ioi (0 : ℝ),
        (∑ k : Fin K, hypoDistinctWeight lamE k * Real.exp (-(lamE k * x))) ^ N := by
    simp_rw [hpow_eq]
    rw [integral_finsetSum _ fun i hi ↦
      integrableOn_Ioi_const_mul_exp_neg (tildeLamE_pos hlamE_pos (NeZero.pos N) hi) _]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have htpos := tildeLamE_pos hlamE_pos (NeZero.pos N) hi
    rw [integral_const_mul, integral_Ioi_exp_neg_mul htpos 0]
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one_div]
  rw [hsum_eq]
  exact pos_integral_Ioi_surv_pow hlamE_pos hlamE_inj

private lemma pos_sum_hypoDistinctWeight_div_lamE {K : ℕ} [NeZero K]
    {lamE : Fin K → ℝ} (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE) :
    0 < ∑ k : Fin K, hypoDistinctWeight lamE k / lamE k := by
  have hsum_eq : ∑ k : Fin K, hypoDistinctWeight lamE k / lamE k =
      ∫ x in Ioi (0 : ℝ),
        (∑ k : Fin K, hypoDistinctWeight lamE k * Real.exp (-(lamE k * x))) ^ 1 := by
    simp_rw [pow_one]
    rw [integral_finsetSum _ fun k _ ↦ integrableOn_Ioi_const_mul_exp_neg (hlamE_pos k) _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, integral_Ioi_exp_neg_mul (hlamE_pos k) 0]
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one_div]
  rw [hsum_eq]
  exact pos_integral_Ioi_surv_pow (N := 1) hlamE_pos hlamE_inj

private lemma with_canonicalBackhaul {N K : ℕ} {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD) (hlamE_pos : ∀ k, 0 < lamE k)
    {Q : Prop}
    (h : [IsProbabilityMeasure (canonicalBackhaulMeasure N K s lamD lamE)] →
      iIndepFun (canonicalBackhaulB N K) (canonicalBackhaulMeasure N K s lamD lamE) →
      (∀ n, HasLaw (canonicalBackhaulB N K n) (bernoulliBool s)
        (canonicalBackhaulMeasure N K s lamD lamE)) →
      iIndepFun (canonicalBackhaulSD N K) (canonicalBackhaulMeasure N K s lamD lamE) →
      (∀ n, HasLaw (canonicalBackhaulSD N K n) (expMeasure lamD)
        (canonicalBackhaulMeasure N K s lamD lamE)) →
      iIndepFun (canonicalBackhaulSE N K) (canonicalBackhaulMeasure N K s lamD lamE) →
      (∀ n, HasLaw (canonicalBackhaulSE N K n) (TauCeti.Probability.hypoexponentialMeasure lamE)
        (canonicalBackhaulMeasure N K s lamD lamE)) →
      IndepFun
        (fun ω : CanonicalBackhaulOmega N K ↦ fun n ↦ canonicalBackhaulB N K n ω)
        (fun ω ↦ (fun n ↦ canonicalBackhaulSD N K n ω, fun n ↦ canonicalBackhaulSE N K n ω))
        (canonicalBackhaulMeasure N K s lamD lamE) →
      IndepFun
        (fun ω : CanonicalBackhaulOmega N K ↦ fun n ↦ canonicalBackhaulSD N K n ω)
        (fun ω ↦ (fun n ↦ canonicalBackhaulB N K n ω, fun n ↦ canonicalBackhaulSE N K n ω))
        (canonicalBackhaulMeasure N K s lamD lamE) → Q) : Q := by
  let _ := isProbabilityMeasure_canonicalBackhaulMeasure N K hs0 hs1 hlamD hlamE_pos
  exact h
    (iIndepFun_canonicalBackhaulB N K hs0 hs1 hlamD hlamE_pos)
    (hasLaw_canonicalBackhaulB N K hs0 hs1 hlamD hlamE_pos)
    (iIndepFun_canonicalBackhaulSD N K hs0 hs1 hlamD hlamE_pos)
    (hasLaw_canonicalBackhaulSD N K hs0 hs1 hlamD hlamE_pos)
    (iIndepFun_canonicalBackhaulSE N K hs0 hs1 hlamD hlamE_pos)
    (hasLaw_canonicalBackhaulSE N K hs0 hs1 hlamD hlamE_pos)
    (indepFun_canonicalBackhaul_B_SD_SE_sum N K hs0 hs1 hlamD hlamE_pos)
    (indepFun_canonicalBackhaul_SD_B_SE_sum N K hs0 hs1 hlamD hlamE_pos)

private lemma sop_canonical_minEsBku_eq {N K : ℕ} [NeZero N] [NeZero K]
    {s lamD : ℝ} {lamE : Fin K → ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    {Rth : ℝ} (hRth : 0 ≤ Rth) :
    sop (canonicalBackhaulMeasure N K s lamD lamE)
      (snrRatioMinEsBku (canonicalBackhaulB N K) (canonicalBackhaulSD N K)
        (canonicalBackhaulSE N K)) Rth =
      1 - ∑ i ∈ multiIndexSet K N, hypoMinWeight lamE i *
        (s * tildeLamE lamE i * Real.exp (-(lamD * ((2 : ℝ) ^ Rth - 1))) /
          ((2 : ℝ) ^ Rth * lamD + tildeLamE lamE i)) :=
  with_canonicalBackhaul hs0 hs1 hlamD hlamE_pos fun h1 h2 h3 h4 h5 h6 h7 h8 ↦
    sop_minEsBku_eq hs0 hs1 hlamD hlamE_pos hlamE_inj h1 h2 h3 h4 h5 h6 h7 h8 hRth

private lemma sop_canonical_minEsBka_eq {N K : ℕ} [NeZero K]
    {s lamD : ℝ} {lamE : Fin K → ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    {Rth : ℝ} (hRth : 0 ≤ Rth) :
    sop (canonicalBackhaulMeasure N K s lamD lamE)
      (snrRatioMinEsBka (canonicalBackhaulB N K) (canonicalBackhaulSD N K)
        (canonicalBackhaulSE N K)) Rth =
      1 - ∑ n ∈ Finset.Icc 1 N, ∑ i ∈ multiIndexSet K n,
        (Nat.choose N n : ℝ) * hypoMinWeight lamE i * (1 - s) ^ (N - n) * s ^ n *
          (tildeLamE lamE i * Real.exp (-(lamD * ((2 : ℝ) ^ Rth - 1))) /
            ((2 : ℝ) ^ Rth * lamD + tildeLamE lamE i)) :=
  with_canonicalBackhaul hs0 hs1 hlamD hlamE_pos fun h1 h2 h3 h4 h5 h6 h7 h8 ↦
    sop_minEsBka_eq hs0 hs1 hlamD hlamE_pos hlamE_inj h1 h2 h3 h4 h5 h6 h7 h8 hRth

private lemma sop_canonical_ttsBku_eq {N K : ℕ} [NeZero N] [NeZero K]
    {s lamD : ℝ} {lamE : Fin K → ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    {Rth : ℝ} (hRth : 0 ≤ Rth) :
    sop (canonicalBackhaulMeasure N K s lamD lamE)
      (snrRatioTtsBku (canonicalBackhaulB N K) (canonicalBackhaulSD N K)
        (canonicalBackhaulSE N K)) Rth =
      1 - ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K,
        (Nat.choose N n : ℝ) *
          ((-1 : ℝ) ^ (n + 1) * s * hypoDistinctPDFWeight lamE k *
            Real.exp (-(n * lamD * ((2 : ℝ) ^ Rth - 1))) /
            (n * (2 : ℝ) ^ Rth * lamD + lamE k)) :=
  with_canonicalBackhaul hs0 hs1 hlamD hlamE_pos fun h1 h2 h3 h4 h5 h6 h7 h8 ↦
    sop_ttsBku_eq hs0 hs1 hlamD hlamE_pos hlamE_inj h1 h2 h3 h4 h5 h6 h7 h8 hRth

private lemma sop_canonical_ttsBka_eq {N K : ℕ} [NeZero K]
    {s lamD : ℝ} {lamE : Fin K → ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    {Rth : ℝ} (hRth : 0 ≤ Rth) :
    sop (canonicalBackhaulMeasure N K s lamD lamE)
      (snrRatioTtsBka (canonicalBackhaulB N K) (canonicalBackhaulSD N K)
        (canonicalBackhaulSE N K)) Rth =
      1 - ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K, ∑ q ∈ Finset.Icc 1 n,
        (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
          (-1 : ℝ) ^ (q + 1) *
          (hypoDistinctPDFWeight lamE k * Real.exp (-((q : ℝ) * lamD * ((2 : ℝ) ^ Rth - 1))) /
            ((q : ℝ) * (2 : ℝ) ^ Rth * lamD + lamE k)) :=
  with_canonicalBackhaul hs0 hs1 hlamD hlamE_pos fun h1 h2 h3 h4 h5 h6 h7 h8 ↦
    sop_ttsBka_eq hs0 hs1 hlamD hlamE_pos hlamE_inj h1 h2 h3 h4 h5 h6 h7 h8 hRth

private lemma sop_canonical_otsBku_eq {N K : ℕ} [NeZero N] [NeZero K]
    {s lamD : ℝ} {lamE : Fin K → ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    {Rth : ℝ} (hRth : 0 ≤ Rth) :
    sop (canonicalBackhaulMeasure N K s lamD lamE)
      (snrRatioOtsBku (canonicalBackhaulB N K) (canonicalBackhaulSD N K)
        (canonicalBackhaulSE N K)) Rth =
      1 - s * ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) *
        (∑ k : Fin K, hypoDistinctPDFWeight lamE k *
          Real.exp (-(lamD * ((2 : ℝ) ^ Rth - 1))) / (lamD * (2 : ℝ) ^ Rth + lamE k)) ^ n :=
  with_canonicalBackhaul hs0 hs1 hlamD hlamE_pos fun h1 h2 h3 h4 h5 h6 h7 h8 ↦
    sop_otsBku_eq hs0 hs1 hlamD hlamE_pos hlamE_inj h1 h2 h3 h4 h5 h6 h7 h8 hRth

private lemma sop_canonical_otsBka_eq {N K : ℕ} [NeZero K]
    {s lamD : ℝ} {lamE : Fin K → ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    {Rth : ℝ} (hRth : 0 ≤ Rth) :
    sop (canonicalBackhaulMeasure N K s lamD lamE)
      (snrRatioOtsBka (canonicalBackhaulB N K) (canonicalBackhaulSD N K)
        (canonicalBackhaulSE N K)) Rth =
      1 - ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * s ^ n *
        (∑ k : Fin K, hypoDistinctPDFWeight lamE k *
          Real.exp (-(lamD * ((2 : ℝ) ^ Rth - 1))) / (lamD * (2 : ℝ) ^ Rth + lamE k)) ^ n :=
  with_canonicalBackhaul hs0 hs1 hlamD hlamE_pos fun h1 h2 h3 h4 h5 h6 h7 h8 ↦
    sop_otsBka_eq hs0 hs1 hlamD hlamE_pos hlamE_inj h1 h2 h3 h4 h5 h6 h7 h8 hRth

/-! ### Part 1: Section V — Asymptotic Analysis of SOP and NZSR ($\lambda_{\mathrm{D}} \to 0^+$) -/

/-- Asymptotic SOP for `MIN-ES-BKU` (Section V-A, Eq. (`NZ_MIN-ES_without_asym`)):
as $\lambda_{\mathrm{D}} \to 0^+$ ($1/\lambda_{\mathrm{D}} \to \infty$),
$\mathcal{P}_{\mathrm{out}}(R_{th}) \to 1 - s$. -/
theorem tendsto_sop_minEsBku {N K : ℕ} [NeZero N] [NeZero K] {s : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    {Rth : ℝ} (hRth : 0 ≤ Rth) :
    Tendsto
      (fun lamD ↦ sop (canonicalBackhaulMeasure N K s lamD lamE)
        (snrRatioMinEsBku (canonicalBackhaulB N K) (canonicalBackhaulSD N K)
          (canonicalBackhaulSE N K)) Rth)
      (𝓝[>] 0) (𝓝 (1 - s)) := by
  have hlim : Tendsto
      (fun lamD : ℝ ↦ 1 - ∑ i ∈ multiIndexSet K N, hypoMinWeight lamE i *
        (s * tildeLamE lamE i * Real.exp (-(lamD * ((2 : ℝ) ^ Rth - 1))) /
          ((2 : ℝ) ^ Rth * lamD + tildeLamE lamE i)))
      (𝓝[>] 0)
      (𝓝 (1 - ∑ i ∈ multiIndexSet K N, hypoMinWeight lamE i * s)) := by
    refine tendsto_const_nhds.sub (tendsto_finset_sum_real _ fun i hi ↦ ?_)
    have htpos := tildeLamE_pos hlamE_pos (NeZero.pos N) hi
    have hfrac := (tendsto_exp_div_linear htpos (c := (2 : ℝ) ^ Rth)
      ((2 : ℝ) ^ Rth - 1)).const_mul (s * tildeLamE lamE i)
    have hsimp : s * tildeLamE lamE i * (1 / tildeLamE lamE i) = s := by
      field_simp [htpos.ne']
    rw [hsimp] at hfrac
    refine (hfrac.const_mul (hypoMinWeight lamE i)).congr fun lamD ↦ ?_
    ring_nf
  have hval : 1 - ∑ i ∈ multiIndexSet K N, hypoMinWeight lamE i * s = 1 - s := by
    rw [← Finset.sum_mul, sum_hypoMinWeight_eq_one hlamE_pos hlamE_inj N, one_mul]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lamD (hlamD : 0 < lamD)
  exact (sop_canonical_minEsBku_eq hs0 hs1 hlamD hlamE_pos hlamE_inj hRth).symm

private lemma tendsto_nzsr_of_tendsto_sop_zero {N K : ℕ} {s L : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamE_pos : ∀ k, 0 < lamE k)
    {r : CanonicalBackhaulOmega N K → ℝ}
    (hmeas : ∀ lamD > 0,
      (∀ n, AEMeasurable (canonicalBackhaulB N K n)
        (canonicalBackhaulMeasure N K s lamD lamE)) →
      (∀ n, AEMeasurable (canonicalBackhaulSD N K n)
        (canonicalBackhaulMeasure N K s lamD lamE)) →
      (∀ n, AEMeasurable (canonicalBackhaulSE N K n)
        (canonicalBackhaulMeasure N K s lamD lamE)) →
      AEMeasurable r (canonicalBackhaulMeasure N K s lamD lamE))
    (hpos : ∀ (lamD : ℝ), 0 < lamD →
      ∀ [IsProbabilityMeasure (canonicalBackhaulMeasure N K s lamD lamE)],
      (∀ n, HasLaw (canonicalBackhaulSD N K n) (expMeasure lamD)
        (canonicalBackhaulMeasure N K s lamD lamE)) →
      (∀ n, HasLaw (canonicalBackhaulSE N K n) (TauCeti.Probability.hypoexponentialMeasure lamE)
        (canonicalBackhaulMeasure N K s lamD lamE)) →
      ∀ᵐ ω ∂canonicalBackhaulMeasure N K s lamD lamE, 0 < r ω)
    (hsop : Tendsto (fun lamD ↦ sop (canonicalBackhaulMeasure N K s lamD lamE) r 0)
      (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun lamD ↦ nzsr (canonicalBackhaulMeasure N K s lamD lamE) r)
      (𝓝[>] 0) (𝓝 (1 - L)) := by
  refine ((tendsto_const_nhds (x := (1 : ℝ))).sub hsop).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lamD (hlamD : 0 < lamD)
  let _ := isProbabilityMeasure_canonicalBackhaulMeasure N K hs0 hs1 hlamD hlamE_pos
  have hB := fun n ↦ (hasLaw_canonicalBackhaulB N K hs0 hs1 hlamD hlamE_pos n).aemeasurable
  have hSD := hasLaw_canonicalBackhaulSD N K hs0 hs1 hlamD hlamE_pos
  have hSE := hasLaw_canonicalBackhaulSE N K hs0 hs1 hlamD hlamE_pos
  exact (nzsr_eq_one_sub_sop_zero
    (hmeas lamD hlamD hB (fun n ↦ (hSD n).aemeasurable) (fun n ↦ (hSE n).aemeasurable))
    (hpos lamD hlamD hSD hSE)).symm

/-- Asymptotic NZSR for `MIN-ES-BKU` (Section V-A):
as $\lambda_{\mathrm{D}} \to 0^+$, $\mathcal{P}_{\mathrm{NZ}} \to s$. -/
theorem tendsto_nzsr_minEsBku {N K : ℕ} [NeZero N] [NeZero K] {s : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE) :
    Tendsto
      (fun lamD ↦ nzsr (canonicalBackhaulMeasure N K s lamD lamE)
        (snrRatioMinEsBku (canonicalBackhaulB N K) (canonicalBackhaulSD N K)
          (canonicalBackhaulSE N K)))
      (𝓝[>] 0) (𝓝 s) := by
  simpa only [sub_sub_cancel] using tendsto_nzsr_of_tendsto_sop_zero hs0 hs1 hlamE_pos
    (fun _ _ hB hSD hSE ↦ aemeasurable_snrRatioMinEsBku hB hSD hSE)
    (fun _ hlamD _ hSD hSE ↦ ae_pos_snrRatioMinEsBku hlamD hlamE_pos hSD hSE)
    (tendsto_sop_minEsBku (N := N) hs0 hs1 hlamE_pos hlamE_inj (Rth := 0) le_rfl)

/-- Asymptotic SOP for `MIN-ES-BKA` (Section V-A, Eq. (`NZ_MIN-ES_with_asym`)):
as $\lambda_{\mathrm{D}} \to 0^+$, $\mathcal{P}_{\mathrm{out}}(R_{th}) \to (1 - s)^N$. -/
theorem tendsto_sop_minEsBka {N K : ℕ} [NeZero K] {s : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    {Rth : ℝ} (hRth : 0 ≤ Rth) :
    Tendsto
      (fun lamD ↦ sop (canonicalBackhaulMeasure N K s lamD lamE)
        (snrRatioMinEsBka (canonicalBackhaulB N K) (canonicalBackhaulSD N K)
          (canonicalBackhaulSE N K)) Rth)
      (𝓝[>] 0) (𝓝 ((1 - s) ^ N)) := by
  have hlim : Tendsto
      (fun lamD : ℝ ↦ 1 - ∑ n ∈ Finset.Icc 1 N, ∑ i ∈ multiIndexSet K n,
        (Nat.choose N n : ℝ) * hypoMinWeight lamE i * (1 - s) ^ (N - n) * s ^ n *
          (tildeLamE lamE i * Real.exp (-(lamD * ((2 : ℝ) ^ Rth - 1))) /
            ((2 : ℝ) ^ Rth * lamD + tildeLamE lamE i)))
      (𝓝[>] 0)
      (𝓝 (1 - ∑ n ∈ Finset.Icc 1 N, ∑ i ∈ multiIndexSet K n,
        (Nat.choose N n : ℝ) * hypoMinWeight lamE i * (1 - s) ^ (N - n) * s ^ n)) := by
    refine tendsto_const_nhds.sub (tendsto_finset_sum_real _ fun n hn ↦
      tendsto_finset_sum_real _ fun i hi ↦ ?_)
    have htpos := tildeLamE_pos hlamE_pos (Finset.mem_Icc.mp hn).1 hi
    have hfrac := (tendsto_exp_div_linear htpos (c := (2 : ℝ) ^ Rth)
      ((2 : ℝ) ^ Rth - 1)).const_mul (tildeLamE lamE i)
    have hsimp : tildeLamE lamE i * (1 / tildeLamE lamE i) = 1 := by field_simp [htpos.ne']
    rw [hsimp] at hfrac
    have hmul := hfrac.const_mul
      ((Nat.choose N n : ℝ) * hypoMinWeight lamE i * (1 - s) ^ (N - n) * s ^ n)
    rw [mul_one] at hmul
    refine hmul.congr fun lamD ↦ ?_
    ring_nf
  have hval : 1 - ∑ n ∈ Finset.Icc 1 N, ∑ i ∈ multiIndexSet K n,
      (Nat.choose N n : ℝ) * hypoMinWeight lamE i * (1 - s) ^ (N - n) * s ^ n =
        (1 - s) ^ N := by
    have hinner : ∀ n ∈ Finset.Icc 1 N,
        ∑ i ∈ multiIndexSet K n,
          (Nat.choose N n : ℝ) * hypoMinWeight lamE i * (1 - s) ^ (N - n) * s ^ n =
            (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n := by
      intro n _
      have hfac : ∀ i : Fin K → ℕ,
          (Nat.choose N n : ℝ) * hypoMinWeight lamE i * (1 - s) ^ (N - n) * s ^ n =
            ((Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n) * hypoMinWeight lamE i := fun _ ↦
        by ring
      simp_rw [hfac, ← Finset.mul_sum, sum_hypoMinWeight_eq_one hlamE_pos hlamE_inj n, mul_one]
    rw [Finset.sum_congr rfl hinner, one_sub_sum_Icc_choose_pow]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lamD (hlamD : 0 < lamD)
  exact (sop_canonical_minEsBka_eq hs0 hs1 hlamD hlamE_pos hlamE_inj hRth).symm

/-- Asymptotic NZSR for `MIN-ES-BKA` (Section V-A):
as $\lambda_{\mathrm{D}} \to 0^+$, $\mathcal{P}_{\mathrm{NZ}} \to 1 - (1 - s)^N$. -/
theorem tendsto_nzsr_minEsBka {N K : ℕ} [NeZero K] {s : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE) :
    Tendsto
      (fun lamD ↦ nzsr (canonicalBackhaulMeasure N K s lamD lamE)
        (snrRatioMinEsBka (canonicalBackhaulB N K) (canonicalBackhaulSD N K)
          (canonicalBackhaulSE N K)))
      (𝓝[>] 0) (𝓝 (1 - (1 - s) ^ N)) :=
  tendsto_nzsr_of_tendsto_sop_zero hs0 hs1 hlamE_pos
    (fun _ _ hB hSD hSE ↦ aemeasurable_snrRatioMinEsBka hB hSD hSE)
    (fun _ hlamD _ hSD hSE ↦ ae_pos_snrRatioMinEsBka hlamD hlamE_pos hSD hSE)
    (tendsto_sop_minEsBka (N := N) hs0 hs1 hlamE_pos hlamE_inj (Rth := 0) le_rfl)

/-- Asymptotic SOP for `TTS-BKU` (Section V-B):
as $\lambda_{\mathrm{D}} \to 0^+$, $\mathcal{P}_{\mathrm{out}}(R_{th}) \to 1 - s$. -/
theorem tendsto_sop_ttsBku {N K : ℕ} [NeZero N] [NeZero K] {s : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    {Rth : ℝ} (hRth : 0 ≤ Rth) :
    Tendsto
      (fun lamD ↦ sop (canonicalBackhaulMeasure N K s lamD lamE)
        (snrRatioTtsBku (canonicalBackhaulB N K) (canonicalBackhaulSD N K)
          (canonicalBackhaulSE N K)) Rth)
      (𝓝[>] 0) (𝓝 (1 - s)) := by
  have hlim : Tendsto
      (fun lamD : ℝ ↦ 1 - ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K,
        (Nat.choose N n : ℝ) *
          ((-1 : ℝ) ^ (n + 1) * s * hypoDistinctPDFWeight lamE k *
            Real.exp (-(n * lamD * ((2 : ℝ) ^ Rth - 1))) /
            (n * (2 : ℝ) ^ Rth * lamD + lamE k)))
      (𝓝[>] 0)
      (𝓝 (1 - ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K,
        (Nat.choose N n : ℝ) * ((-1 : ℝ) ^ (n + 1) * s * hypoDistinctWeight lamE k))) := by
    refine tendsto_const_nhds.sub (tendsto_finset_sum_real _ fun n _ ↦
      tendsto_finset_sum_real _ fun k _ ↦ ?_)
    have hk := hlamE_pos k
    have hfrac := (tendsto_exp_div_linear hk (c := (n : ℝ) * (2 : ℝ) ^ Rth)
      ((n : ℝ) * ((2 : ℝ) ^ Rth - 1))).const_mul
      ((Nat.choose N n : ℝ) * ((-1 : ℝ) ^ (n + 1) * s * hypoDistinctPDFWeight lamE k))
    have hsimp : (Nat.choose N n : ℝ) * ((-1 : ℝ) ^ (n + 1) * s * hypoDistinctPDFWeight lamE k) *
        (1 / lamE k) =
        (Nat.choose N n : ℝ) * ((-1 : ℝ) ^ (n + 1) * s * hypoDistinctWeight lamE k) := by
      rw [hypoDistinctPDFWeight_eq_mul hk.ne']
      field_simp [hk.ne']
    rw [hsimp] at hfrac
    refine hfrac.congr fun lamD ↦ ?_
    ring_nf
  have hval : 1 - ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K,
      (Nat.choose N n : ℝ) * ((-1 : ℝ) ^ (n + 1) * s * hypoDistinctWeight lamE k) = 1 - s := by
    have hinner : ∀ n ∈ Finset.Icc 1 N,
        ∑ k : Fin K, (Nat.choose N n : ℝ) * ((-1 : ℝ) ^ (n + 1) * s * hypoDistinctWeight lamE k) =
          s * ((Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1)) := by
      intro n _
      have hfac : ∀ k : Fin K,
          (Nat.choose N n : ℝ) * ((-1 : ℝ) ^ (n + 1) * s * hypoDistinctWeight lamE k) =
            (s * ((Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1))) * hypoDistinctWeight lamE k :=
        fun _ ↦ by ring
      simp_rw [hfac, ← Finset.mul_sum, sum_hypoDistinctWeight_eq_one hlamE_pos hlamE_inj, mul_one]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum,
      sum_Icc_choose_alt_one (NeZero.pos N), mul_one]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lamD (hlamD : 0 < lamD)
  exact (sop_canonical_ttsBku_eq hs0 hs1 hlamD hlamE_pos hlamE_inj hRth).symm

/-- Asymptotic NZSR for `TTS-BKU` (Section V-B):
as $\lambda_{\mathrm{D}} \to 0^+$, $\mathcal{P}_{\mathrm{NZ}} \to s$. -/
theorem tendsto_nzsr_ttsBku {N K : ℕ} [NeZero N] [NeZero K] {s : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE) :
    Tendsto
      (fun lamD ↦ nzsr (canonicalBackhaulMeasure N K s lamD lamE)
        (snrRatioTtsBku (canonicalBackhaulB N K) (canonicalBackhaulSD N K)
          (canonicalBackhaulSE N K)))
      (𝓝[>] 0) (𝓝 s) := by
  simpa only [sub_sub_cancel] using tendsto_nzsr_of_tendsto_sop_zero hs0 hs1 hlamE_pos
    (fun _ _ hB hSD hSE ↦ aemeasurable_snrRatioTtsBku hB hSD hSE)
    (fun _ hlamD _ hSD hSE ↦ ae_pos_snrRatioTtsBku hlamD hlamE_pos hSD hSE)
    (tendsto_sop_ttsBku (N := N) hs0 hs1 hlamE_pos hlamE_inj (Rth := 0) le_rfl)

/-- Asymptotic SOP for `TTS-BKA` (Section V-B, Eq. (`NZ_TTS_with_asym`)):
as $\lambda_{\mathrm{D}} \to 0^+$, $\mathcal{P}_{\mathrm{out}}(R_{th}) \to (1 - s)^N$. -/
theorem tendsto_sop_ttsBka {N K : ℕ} [NeZero K] {s : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    {Rth : ℝ} (hRth : 0 ≤ Rth) :
    Tendsto
      (fun lamD ↦ sop (canonicalBackhaulMeasure N K s lamD lamE)
        (snrRatioTtsBka (canonicalBackhaulB N K) (canonicalBackhaulSD N K)
          (canonicalBackhaulSE N K)) Rth)
      (𝓝[>] 0) (𝓝 ((1 - s) ^ N)) := by
  have hlim : Tendsto
      (fun lamD : ℝ ↦ 1 - ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K, ∑ q ∈ Finset.Icc 1 n,
        (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
          (-1 : ℝ) ^ (q + 1) *
          (hypoDistinctPDFWeight lamE k * Real.exp (-((q : ℝ) * lamD * ((2 : ℝ) ^ Rth - 1))) /
            ((q : ℝ) * (2 : ℝ) ^ Rth * lamD + lamE k)))
      (𝓝[>] 0)
      (𝓝 (1 - ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K, ∑ q ∈ Finset.Icc 1 n,
        (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
          (-1 : ℝ) ^ (q + 1) * hypoDistinctWeight lamE k)) := by
    refine tendsto_const_nhds.sub (tendsto_finset_sum_real _ fun n _ ↦
      tendsto_finset_sum_real _ fun k _ ↦ tendsto_finset_sum_real _ fun q _ ↦ ?_)
    have hk := hlamE_pos k
    have hfrac := (tendsto_exp_div_linear hk (c := (q : ℝ) * (2 : ℝ) ^ Rth)
      ((q : ℝ) * ((2 : ℝ) ^ Rth - 1))).const_mul (hypoDistinctPDFWeight lamE k)
    have hsimp : hypoDistinctPDFWeight lamE k * (1 / lamE k) = hypoDistinctWeight lamE k := by
      rw [hypoDistinctPDFWeight_eq_mul hk.ne']
      field_simp [hk.ne']
    rw [hsimp] at hfrac
    refine (hfrac.const_mul
      ((Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
        (-1 : ℝ) ^ (q + 1))).congr fun lamD ↦ ?_
    ring_nf
  have hval : 1 - ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K, ∑ q ∈ Finset.Icc 1 n,
      (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
        (-1 : ℝ) ^ (q + 1) * hypoDistinctWeight lamE k = (1 - s) ^ N := by
    have hinner : ∀ n ∈ Finset.Icc 1 N,
        ∑ k : Fin K, ∑ q ∈ Finset.Icc 1 n,
          (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
            (-1 : ℝ) ^ (q + 1) * hypoDistinctWeight lamE k =
          (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n := by
      intro n hn
      have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
      have hq : ∀ k : Fin K,
          ∑ q ∈ Finset.Icc 1 n,
            (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
              (-1 : ℝ) ^ (q + 1) * hypoDistinctWeight lamE k =
            ((Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n) * hypoDistinctWeight lamE k := by
        intro k
        have hfac : ∀ q : ℕ,
            (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
              (-1 : ℝ) ^ (q + 1) * hypoDistinctWeight lamE k =
              (((Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n) * hypoDistinctWeight lamE k) *
                ((Nat.choose n q : ℝ) * (-1 : ℝ) ^ (q + 1)) := fun _ ↦ by ring
        simp_rw [hfac, ← Finset.mul_sum, sum_Icc_choose_alt_one hn_pos, mul_one]
      simp_rw [hq, ← Finset.mul_sum, sum_hypoDistinctWeight_eq_one hlamE_pos hlamE_inj, mul_one]
    rw [Finset.sum_congr rfl hinner, one_sub_sum_Icc_choose_pow]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lamD (hlamD : 0 < lamD)
  exact (sop_canonical_ttsBka_eq hs0 hs1 hlamD hlamE_pos hlamE_inj hRth).symm

/-- Asymptotic NZSR for `TTS-BKA` (Section V-B):
as $\lambda_{\mathrm{D}} \to 0^+$, $\mathcal{P}_{\mathrm{NZ}} \to 1 - (1 - s)^N$. -/
theorem tendsto_nzsr_ttsBka {N K : ℕ} [NeZero K] {s : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE) :
    Tendsto
      (fun lamD ↦ nzsr (canonicalBackhaulMeasure N K s lamD lamE)
        (snrRatioTtsBka (canonicalBackhaulB N K) (canonicalBackhaulSD N K)
          (canonicalBackhaulSE N K)))
      (𝓝[>] 0) (𝓝 (1 - (1 - s) ^ N)) :=
  tendsto_nzsr_of_tendsto_sop_zero hs0 hs1 hlamE_pos
    (fun _ _ hB hSD hSE ↦ aemeasurable_snrRatioTtsBka hB hSD hSE)
    (fun _ _ _ hSD hSE ↦ ae_pos_snrRatioTtsBka hSD hSE)
    (tendsto_sop_ttsBka (N := N) hs0 hs1 hlamE_pos hlamE_inj (Rth := 0) le_rfl)

private lemma tendsto_ots_single_sum {K : ℕ} [NeZero K] {lamE : Fin K → ℝ}
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE) (Rth : ℝ) :
    Tendsto
      (fun lamD : ℝ ↦ ∑ k : Fin K, hypoDistinctPDFWeight lamE k *
        Real.exp (-(lamD * ((2 : ℝ) ^ Rth - 1))) / (lamD * (2 : ℝ) ^ Rth + lamE k))
      (𝓝[>] 0) (𝓝 1) := by
  have hlim : Tendsto
      (fun lamD : ℝ ↦ ∑ k : Fin K, hypoDistinctPDFWeight lamE k *
        Real.exp (-(lamD * ((2 : ℝ) ^ Rth - 1))) / (lamD * (2 : ℝ) ^ Rth + lamE k))
      (𝓝[>] 0) (𝓝 (∑ k : Fin K, hypoDistinctWeight lamE k)) := by
    refine tendsto_finset_sum_real _ fun k _ ↦ ?_
    have hk := hlamE_pos k
    have hfrac := (tendsto_exp_div_linear hk (c := (2 : ℝ) ^ Rth)
      ((2 : ℝ) ^ Rth - 1)).const_mul (hypoDistinctPDFWeight lamE k)
    have hsimp : hypoDistinctPDFWeight lamE k * (1 / lamE k) = hypoDistinctWeight lamE k := by
      rw [hypoDistinctPDFWeight_eq_mul hk.ne']
      field_simp [hk.ne']
    rw [hsimp] at hfrac
    refine hfrac.congr fun lamD ↦ ?_
    ring_nf
  rwa [sum_hypoDistinctWeight_eq_one hlamE_pos hlamE_inj] at hlim

/-- Asymptotic SOP for `OTS-BKU` (Section V-C, Eq. (`asym_NZ_OS_without`)):
as $\lambda_{\mathrm{D}} \to 0^+$, $\mathcal{P}_{\mathrm{out}}(R_{th}) \to 1 - s$. -/
theorem tendsto_sop_otsBku {N K : ℕ} [NeZero N] [NeZero K] {s : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    {Rth : ℝ} (hRth : 0 ≤ Rth) :
    Tendsto
      (fun lamD ↦ sop (canonicalBackhaulMeasure N K s lamD lamE)
        (snrRatioOtsBku (canonicalBackhaulB N K) (canonicalBackhaulSD N K)
          (canonicalBackhaulSE N K)) Rth)
      (𝓝[>] 0) (𝓝 (1 - s)) := by
  have hbase := tendsto_ots_single_sum hlamE_pos hlamE_inj Rth
  have hlim : Tendsto
      (fun lamD : ℝ ↦ 1 - s * ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) *
        (∑ k : Fin K, hypoDistinctPDFWeight lamE k *
          Real.exp (-(lamD * ((2 : ℝ) ^ Rth - 1))) /
            (lamD * (2 : ℝ) ^ Rth + lamE k)) ^ n)
      (𝓝[>] 0)
      (𝓝 (1 - s * ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * 1 ^ n)) := by
    refine tendsto_const_nhds.sub ((tendsto_finset_sum_real _ fun n _ ↦ ?_).const_mul s)
    exact (hbase.pow n).const_mul ((Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1))
  simp only [one_pow, mul_one, sum_Icc_choose_alt_one (NeZero.pos N)] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lamD (hlamD : 0 < lamD)
  exact (sop_canonical_otsBku_eq hs0 hs1 hlamD hlamE_pos hlamE_inj hRth).symm

/-- Asymptotic NZSR for `OTS-BKU` (Section V-C):
as $\lambda_{\mathrm{D}} \to 0^+$, $\mathcal{P}_{\mathrm{NZ}} \to s$. -/
theorem tendsto_nzsr_otsBku {N K : ℕ} [NeZero N] [NeZero K] {s : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE) :
    Tendsto
      (fun lamD ↦ nzsr (canonicalBackhaulMeasure N K s lamD lamE)
        (snrRatioOtsBku (canonicalBackhaulB N K) (canonicalBackhaulSD N K)
          (canonicalBackhaulSE N K)))
      (𝓝[>] 0) (𝓝 s) := by
  simpa only [sub_sub_cancel] using tendsto_nzsr_of_tendsto_sop_zero hs0 hs1 hlamE_pos
    (fun _ _ hB hSD hSE ↦ aemeasurable_snrRatioOtsBku hB hSD hSE)
    (fun _ _ _ hSD hSE ↦ ae_pos_snrRatioOtsBku hSD hSE)
    (tendsto_sop_otsBku (N := N) hs0 hs1 hlamE_pos hlamE_inj (Rth := 0) le_rfl)

/-- Asymptotic SOP for `OTS-BKA` (Section V-C):
as $\lambda_{\mathrm{D}} \to 0^+$, $\mathcal{P}_{\mathrm{out}}(R_{th}) \to (1 - s)^N$. -/
theorem tendsto_sop_otsBka {N K : ℕ} [NeZero K] {s : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    {Rth : ℝ} (hRth : 0 ≤ Rth) :
    Tendsto
      (fun lamD ↦ sop (canonicalBackhaulMeasure N K s lamD lamE)
        (snrRatioOtsBka (canonicalBackhaulB N K) (canonicalBackhaulSD N K)
          (canonicalBackhaulSE N K)) Rth)
      (𝓝[>] 0) (𝓝 ((1 - s) ^ N)) := by
  have hbase := tendsto_ots_single_sum hlamE_pos hlamE_inj Rth
  have hlim : Tendsto
      (fun lamD : ℝ ↦ 1 - ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) *
        s ^ n *
        (∑ k : Fin K, hypoDistinctPDFWeight lamE k *
          Real.exp (-(lamD * ((2 : ℝ) ^ Rth - 1))) /
            (lamD * (2 : ℝ) ^ Rth + lamE k)) ^ n)
      (𝓝[>] 0)
      (𝓝 (1 - ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n +
        1) * s ^ n * 1 ^ n)) := by
    refine tendsto_const_nhds.sub (tendsto_finset_sum_real _ fun n _ ↦ ?_)
    exact (hbase.pow n).const_mul ((Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * s ^ n)
  simp only [one_pow, mul_one, ← one_sub_pow_eq_sum_Icc s N] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lamD (hlamD : 0 < lamD)
  exact (sop_canonical_otsBka_eq hs0 hs1 hlamD hlamE_pos hlamE_inj hRth).symm

/-- Asymptotic NZSR for `OTS-BKA` (Section V-C):
as $\lambda_{\mathrm{D}} \to 0^+$, $\mathcal{P}_{\mathrm{NZ}} \to 1 - (1 - s)^N$. -/
theorem tendsto_nzsr_otsBka {N K : ℕ} [NeZero K] {s : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE) :
    Tendsto
      (fun lamD ↦ nzsr (canonicalBackhaulMeasure N K s lamD lamE)
        (snrRatioOtsBka (canonicalBackhaulB N K) (canonicalBackhaulSD N K)
          (canonicalBackhaulSE N K)))
      (𝓝[>] 0) (𝓝 (1 - (1 - s) ^ N)) :=
  tendsto_nzsr_of_tendsto_sop_zero hs0 hs1 hlamE_pos
    (fun _ _ hB hSD hSE ↦ aemeasurable_snrRatioOtsBka hB hSD hSE)
    (fun _ _ _ hSD hSE ↦ ae_pos_snrRatioOtsBka hSD hSE)
    (tendsto_sop_otsBka (N := N) hs0 hs1 hlamE_pos hlamE_inj (Rth := 0) le_rfl)

/-! ### Part 2: Section VI — Diversity Order Analysis with Perfect Backhaul ($s = 1$) -/

/-- High-SNR scaling of the perfect-backhaul SOP for `MIN-ES` (Section VI-A, corrected
Eq. (`sop_mines_high_snr`)): as $\lambda_{\mathrm{D}} \to 0^+$,
$$\frac{\mathcal{P}_{\mathrm{out}}(R_{th})}{\lambda_{\mathrm{D}}} \to
\sum_{\mathbf{i} \in \mathcal{M}^{(N)}} w_{\mathbf{i}}
\left(\frac{\rho}{\tilde{\lambda}_{\mathrm{E}}^{(\mathbf{i})}} + (\rho - 1)\right)$$
where $\rho = 2^{R_{th}}$. -/
theorem tendsto_sop_minEs_perfect_div_lamD {N K : ℕ} [NeZero N] [NeZero K]
    {lamE : Fin K → ℝ} (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    {Rth : ℝ} (hRth : 0 ≤ Rth) :
    Tendsto
      (fun lamD ↦ sop (canonicalBackhaulMeasure N K 1 lamD lamE)
        (snrRatioMinEsBku (canonicalBackhaulB N K) (canonicalBackhaulSD N K)
          (canonicalBackhaulSE N K)) Rth / lamD)
      (𝓝[>] 0)
      (𝓝 (∑ i ∈ multiIndexSet K N, hypoMinWeight lamE i *
        ((2 : ℝ) ^ Rth / tildeLamE lamE i + ((2 : ℝ) ^ Rth - 1)))) := by
  have hlim : Tendsto
      (fun lamD : ℝ ↦ ∑ i ∈ multiIndexSet K N, hypoMinWeight lamE i *
        ((1 - tildeLamE lamE i * Real.exp (-(lamD * ((2 : ℝ) ^ Rth - 1))) /
          ((2 : ℝ) ^ Rth * lamD + tildeLamE lamE i)) / lamD))
      (𝓝[>] 0)
      (𝓝 (∑ i ∈ multiIndexSet K N, hypoMinWeight lamE i *
        ((2 : ℝ) ^ Rth / tildeLamE lamE i + ((2 : ℝ) ^ Rth - 1)))) :=
    tendsto_finset_sum_real _ fun i hi ↦
      (tendsto_one_sub_rate_mul_exp_div
        (tildeLamE_pos hlamE_pos (NeZero.pos N) hi)).const_mul (hypoMinWeight lamE i)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lamD (hlamD : 0 < lamD)
  rw [sop_canonical_minEsBku_eq zero_le_one le_rfl hlamD hlamE_pos hlamE_inj hRth]
  have hw1 := sum_hypoMinWeight_eq_one hlamE_pos hlamE_inj N
  calc
    ∑ i ∈ multiIndexSet K N, hypoMinWeight lamE i *
        ((1 - tildeLamE lamE i * Real.exp (-(lamD * ((2 : ℝ) ^ Rth - 1))) /
          ((2 : ℝ) ^ Rth * lamD + tildeLamE lamE i)) / lamD)
        = (∑ i ∈ multiIndexSet K N, hypoMinWeight lamE i -
            ∑ i ∈ multiIndexSet K N, hypoMinWeight lamE i *
              (1 * tildeLamE lamE i * Real.exp (-(lamD * ((2 : ℝ) ^ Rth - 1))) /
                ((2 : ℝ) ^ Rth * lamD + tildeLamE lamE i))) / lamD := by
          rw [← Finset.sum_sub_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = (1 - ∑ i ∈ multiIndexSet K N, hypoMinWeight lamE i *
          (1 * tildeLamE lamE i * Real.exp (-(lamD * ((2 : ℝ) ^ Rth - 1))) /
            ((2 : ℝ) ^ Rth * lamD + tildeLamE lamE i))) / lamD := by
          rw [hw1]

/-- Secrecy diversity order for `MIN-ES` with perfect backhaul (Section VI-A): $d = 1$. -/
theorem diversityOrder_minEs_eq_one {N K : ℕ} [NeZero N] [NeZero K]
    {lamE : Fin K → ℝ} (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    {Rth : ℝ} (hRth : 0 ≤ Rth) :
    Tendsto
      (fun lamD ↦ -Real.log (sop (canonicalBackhaulMeasure N K 1 lamD lamE)
        (snrRatioMinEsBku (canonicalBackhaulB N K) (canonicalBackhaulSD N K)
          (canonicalBackhaulSE N K)) Rth) / Real.log lamD⁻¹)
      (𝓝[>] 0) (𝓝 1) := by
  have hρ1 : (1 : ℝ) ≤ (2 : ℝ) ^ Rth := Real.one_le_rpow (by norm_num) hRth
  have hρ0 : (0 : ℝ) < (2 : ℝ) ^ Rth := lt_of_lt_of_le zero_lt_one hρ1
  have hC : 0 < ∑ i ∈ multiIndexSet K N, hypoMinWeight lamE i *
      ((2 : ℝ) ^ Rth / tildeLamE lamE i + ((2 : ℝ) ^ Rth - 1)) := by
    have hsplit : ∑ i ∈ multiIndexSet K N, hypoMinWeight lamE i *
        ((2 : ℝ) ^ Rth / tildeLamE lamE i + ((2 : ℝ) ^ Rth - 1)) =
        (2 : ℝ) ^ Rth * (∑ i ∈ multiIndexSet K N, hypoMinWeight lamE i / tildeLamE lamE i) +
          ((2 : ℝ) ^ Rth - 1) := by
      have h1 : ∀ i : Fin K → ℕ,
          hypoMinWeight lamE i * ((2 : ℝ) ^ Rth / tildeLamE lamE i + ((2 : ℝ) ^ Rth - 1)) =
            (2 : ℝ) ^ Rth * (hypoMinWeight lamE i / tildeLamE lamE i) +
              ((2 : ℝ) ^ Rth - 1) * hypoMinWeight lamE i := fun _ ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_hypoMinWeight_eq_one hlamE_pos hlamE_inj N, mul_one]
    rw [hsplit]
    have hpos := pos_sum_hypoMinWeight_div_tildeLamE (N := N) hlamE_pos hlamE_inj
    linarith [mul_pos hρ0 hpos]
  have hdiv := tendsto_sop_minEs_perfect_div_lamD (N := N) hlamE_pos hlamE_inj hRth
  simpa only [pow_one, Nat.cast_one] using
    tendsto_neg_log_div_log_inv (d := 1) hC (by simpa only [pow_one] using hdiv)

private lemma sop_tts_perfect_eq_integral_Ioi {N K : ℕ} [NeZero N] [NeZero K]
    {lamD : ℝ} {lamE : Fin K → ℝ} (hlamD : 0 < lamD)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    {Rth : ℝ} (hRth : 0 ≤ Rth) :
    sop (canonicalBackhaulMeasure N K 1 lamD lamE)
      (snrRatioTtsBku (canonicalBackhaulB N K) (canonicalBackhaulSD N K)
        (canonicalBackhaulSE N K)) Rth =
      ∫ x in Ioi (0 : ℝ),
        (1 - Real.exp (-(lamD * ((2 : ℝ) ^ Rth * (x + 1) - 1)))) ^ N *
          (∑ k : Fin K, hypoDistinctPDFWeight lamE k * Real.exp (-(lamE k * x))) := by
  rw [sop_canonical_ttsBku_eq zero_le_one le_rfl hlamD hlamE_pos hlamE_inj hRth]
  have hρpos : (0 : ℝ) < (2 : ℝ) ^ Rth := Real.rpow_pos_of_pos two_pos Rth
  let p : ℝ → ℝ := fun x ↦ ∑ k : Fin K, hypoDistinctPDFWeight lamE k * Real.exp (-(lamE k * x))
  have hp_int : IntegrableOn p (Ioi (0 : ℝ)) :=
    integrable_finsetSum _ fun k _ ↦ integrableOn_Ioi_const_mul_exp_neg (hlamE_pos k) _
  have hp_eval : ∫ x in Ioi (0 : ℝ), p x = 1 := by
    rw [integral_finsetSum _ fun k _ ↦ integrableOn_Ioi_const_mul_exp_neg (hlamE_pos k) _]
    calc
      ∑ k : Fin K, ∫ x in Ioi (0 : ℝ), hypoDistinctPDFWeight lamE k * Real.exp (-(lamE k * x))
          = ∑ k : Fin K, hypoDistinctWeight lamE k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [integral_const_mul, integral_Ioi_exp_neg_mul (hlamE_pos k) 0,
              hypoDistinctPDFWeight_eq_mul (hlamE_pos k).ne']
            simp only [mul_zero, neg_zero, Real.exp_zero]
            field_simp [(hlamE_pos k).ne']
      _ = 1 := sum_hypoDistinctWeight_eq_one hlamE_pos hlamE_inj
  let g : ℕ → Fin K → ℝ → ℝ := fun n k x ↦
    ((Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * hypoDistinctPDFWeight lamE k *
      Real.exp (-((n : ℝ) * lamD * ((2 : ℝ) ^ Rth - 1)))) *
      Real.exp (-(((n : ℝ) * (2 : ℝ) ^ Rth * lamD + lamE k) * x))
  have hg_int : ∀ n ∈ Finset.Icc 1 N, ∀ k : Fin K, IntegrableOn (g n k) (Ioi (0 : ℝ)) := by
    intro n _ k
    have hrate : 0 < (n : ℝ) * (2 : ℝ) ^ Rth * lamD + lamE k := by
      nlinarith [hlamE_pos k, mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hρpos.le) hlamD.le]
    exact integrableOn_Ioi_const_mul_exp_neg hrate _
  have hexpand : ∀ x : ℝ,
      (1 - Real.exp (-(lamD * ((2 : ℝ) ^ Rth * (x + 1) - 1)))) ^ N * p x =
        p x - ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K, g n k x := by
    intro x
    rw [one_sub_pow_eq_sum_Icc, sub_mul, one_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [g]
    rw [← Real.exp_nat_mul]
    have hexp :
        Real.exp ((n : ℝ) * -(lamD * ((2 : ℝ) ^ Rth * (x + 1) - 1))) *
          Real.exp (-(lamE k * x)) =
        Real.exp (-((n : ℝ) * lamD * ((2 : ℝ) ^ Rth - 1))) *
          Real.exp (-(((n : ℝ) * (2 : ℝ) ^ Rth * lamD + lamE k) * x)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc
      (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) *
          Real.exp ((n : ℝ) * -(lamD * ((2 : ℝ) ^ Rth * (x + 1) - 1))) *
          (hypoDistinctPDFWeight lamE k * Real.exp (-(lamE k * x)))
          = (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * hypoDistinctPDFWeight lamE k *
              (Real.exp ((n : ℝ) * -(lamD * ((2 : ℝ) ^ Rth * (x + 1) - 1))) *
                Real.exp (-(lamE k * x))) := by ring
      _ = ((Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * hypoDistinctPDFWeight lamE k *
            Real.exp (-((n : ℝ) * lamD * ((2 : ℝ) ^ Rth - 1)))) *
            Real.exp (-(((n : ℝ) * (2 : ℝ) ^ Rth * lamD + lamE k) * x)) := by
          rw [hexp]; ring
  change _ = ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-(lamD * ((2 : ℝ) ^ Rth * (x + 1) - 1)))) ^ N * p x
  simp_rw [hexpand]
  have hsum_int : IntegrableOn (fun x ↦ ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K, g n k x)
      (Ioi (0 : ℝ)) :=
    integrable_finsetSum _ fun n hn ↦ integrable_finsetSum _ fun k _ ↦ hg_int n hn k
  rw [integral_sub hp_int hsum_int, hp_eval,
    integral_finsetSum _ fun n hn ↦ integrable_finsetSum _ fun k _ ↦ hg_int n hn k]
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ hg_int n hn k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrate : 0 < (n : ℝ) * (2 : ℝ) ^ Rth * lamD + lamE k := by
    nlinarith [hlamE_pos k, mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hρpos.le) hlamD.le]
  dsimp only [g]
  rw [integral_const_mul, integral_Ioi_exp_neg_mul hrate 0]
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
  ring

private lemma integrableOn_Ioi_tts_poly_exp {N K : ℕ}
    {lamE : Fin K → ℝ} (hlamE_pos : ∀ k, 0 < lamE k) (w : Fin K → ℝ) (Rth : ℝ) :
    IntegrableOn
      (fun x : ℝ ↦ ((2 : ℝ) ^ Rth * (x + 1) - 1) ^ N *
        ∑ k : Fin K, w k * Real.exp (-(lamE k * x)))
      (Ioi (0 : ℝ)) := by
  have hexp : ∀ x : ℝ,
      ((2 : ℝ) ^ Rth * (x + 1) - 1) ^ N * ∑ k : Fin K, w k * Real.exp (-(lamE k * x)) =
        ∑ n ∈ Finset.range (N + 1), ∑ k : Fin K,
          ((Nat.choose N n : ℝ) * ((2 : ℝ) ^ Rth) ^ n * ((2 : ℝ) ^ Rth - 1) ^ (N - n) * w k) *
            (x ^ n * Real.exp (-(lamE k * x))) := by
    intro x
    have hlin : (2 : ℝ) ^ Rth * (x + 1) - 1 = (2 : ℝ) ^ Rth * x + ((2 : ℝ) ^ Rth - 1) := by ring
    rw [hlin, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow]
    ring
  simp_rw [hexp]
  exact integrable_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun k _ ↦
    (integrableOn_Ioi_pow_mul_exp_neg (hlamE_pos k) n).const_mul _

private lemma integral_Ioi_tts_limit_eq {N K : ℕ}
    {lamE : Fin K → ℝ} (hlamE_pos : ∀ k, 0 < lamE k) (Rth : ℝ) :
    ∫ x in Ioi (0 : ℝ),
        ((2 : ℝ) ^ Rth * (x + 1) - 1) ^ N *
          (∑ k : Fin K, hypoDistinctPDFWeight lamE k * Real.exp (-(lamE k * x))) =
      ∑ n ∈ Finset.range (N + 1),
        (Nat.choose N n : ℝ) * ((2 : ℝ) ^ Rth) ^ n * ((2 : ℝ) ^ Rth - 1) ^ (N - n) *
          ∑ k : Fin K, hypoDistinctPDFWeight lamE k * (n ! : ℝ) / lamE k ^ (n + 1) := by
  let term : ℕ → Fin K → ℝ → ℝ := fun n k x ↦
    ((Nat.choose N n : ℝ) * ((2 : ℝ) ^ Rth) ^ n * ((2 : ℝ) ^ Rth - 1) ^ (N - n) *
      hypoDistinctPDFWeight lamE k) * (x ^ n * Real.exp (-(lamE k * x)))
  have hterm_int : ∀ n ∈ Finset.range (N + 1), ∀ k : Fin K,
      IntegrableOn (term n k) (Ioi (0 : ℝ)) := fun n _ k ↦
    (integrableOn_Ioi_pow_mul_exp_neg (hlamE_pos k) n).const_mul _
  have hexp : ∀ x : ℝ,
      ((2 : ℝ) ^ Rth * (x + 1) - 1) ^ N *
          (∑ k : Fin K, hypoDistinctPDFWeight lamE k * Real.exp (-(lamE k * x))) =
        ∑ n ∈ Finset.range (N + 1), ∑ k : Fin K, term n k x := by
    intro x
    have hlin : (2 : ℝ) ^ Rth * (x + 1) - 1 = (2 : ℝ) ^ Rth * x + ((2 : ℝ) ^ Rth - 1) := by ring
    rw [hlin, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [term]
    rw [mul_pow]
    ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun n hn ↦ integrable_finsetSum _ fun k _ ↦ hterm_int n hn k]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ hterm_int n hn k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [term]
  rw [integral_const_mul, integral_Ioi_pow_mul_exp_neg (hlamE_pos k) n]
  ring

/-- High-SNR scaling of the perfect-backhaul SOP for `TTS` (Section VI-B, corrected
Eq. (`sop_tts_high_snr`)): as $\lambda_{\mathrm{D}} \to 0^+$,
$$\frac{\mathcal{P}_{\mathrm{out}}(R_{th})}{\lambda_{\mathrm{D}}^N} \to
\sum_{n=0}^{N} \binom{N}{n} \rho^n (\rho - 1)^{N - n}
\sum_{k=1}^{K} \frac{\left(\prod_{m=1}^{K} \lambda_{\mathrm{E}}^{(m)}\right) n!}
{\left(\prod_{j \ne k} (\lambda_{\mathrm{E}}^{(j)} - \lambda_{\mathrm{E}}^{(k)})\right)
(\lambda_{\mathrm{E}}^{(k)})^{n+1}}.$$ -/
theorem tendsto_sop_tts_perfect_div_lamD_pow {N K : ℕ} [NeZero N] [NeZero K]
    {lamE : Fin K → ℝ} (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    {Rth : ℝ} (hRth : 0 ≤ Rth) :
    Tendsto
      (fun lamD ↦ sop (canonicalBackhaulMeasure N K 1 lamD lamE)
        (snrRatioTtsBku (canonicalBackhaulB N K) (canonicalBackhaulSD N K)
          (canonicalBackhaulSE N K)) Rth / lamD ^ N)
      (𝓝[>] 0)
      (𝓝 (∑ n ∈ Finset.range (N + 1),
        (Nat.choose N n : ℝ) * ((2 : ℝ) ^ Rth) ^ n * ((2 : ℝ) ^ Rth - 1) ^ (N - n) *
          ∑ k : Fin K, hypoDistinctPDFWeight lamE k * (n ! : ℝ) / lamE k ^ (n + 1))) := by
  have hρ1 : (1 : ℝ) ≤ (2 : ℝ) ^ Rth := Real.one_le_rpow (by norm_num) hRth
  let p : ℝ → ℝ := fun x ↦ ∑ k : Fin K, hypoDistinctPDFWeight lamE k * Real.exp (-(lamE k * x))
  let F : ℝ → ℝ → ℝ := fun lamD x ↦
    ((1 - Real.exp (-(lamD * ((2 : ℝ) ^ Rth * (x + 1) - 1)))) / lamD) ^ N * p x
  let f : ℝ → ℝ := fun x ↦ ((2 : ℝ) ^ Rth * (x + 1) - 1) ^ N * p x
  let bound : ℝ → ℝ := fun x ↦
    ((2 : ℝ) ^ Rth * (x + 1) - 1) ^ N *
      ∑ k : Fin K, |hypoDistinctPDFWeight lamE k| * Real.exp (-(lamE k * x))
  have hbound_int : IntegrableOn bound (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_tts_poly_exp hlamE_pos (fun k ↦ |hypoDistinctPDFWeight lamE k|) Rth
  have hdct : Tendsto (fun lamD : ℝ ↦ ∫ x in Ioi (0 : ℝ), F lamD x)
      (𝓝[>] 0) (𝓝 (∫ x in Ioi (0 : ℝ), f x)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · filter_upwards [self_mem_nhdsWithin] with lamD _
      have hcont : Continuous (F lamD) := by
        dsimp only [F, p]
        fun_prop
      exact hcont.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with lamD (hlamD : 0 < lamD)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      have hu_nonneg : 0 ≤ (2 : ℝ) ^ Rth * (x + 1) - 1 := by nlinarith
      have h1 : 0 ≤ 1 - Real.exp (-(lamD * ((2 : ℝ) ^ Rth * (x + 1) - 1))) := by
        have hle1 : Real.exp (-(lamD * ((2 : ℝ) ^ Rth * (x + 1) - 1))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlamD.le hu_nonneg))
        linarith
      have h2 : 1 - Real.exp (-(lamD * ((2 : ℝ) ^ Rth * (x + 1) - 1))) ≤
          lamD * ((2 : ℝ) ^ Rth * (x + 1) - 1) := by
        have hexp := Real.add_one_le_exp (-(lamD * ((2 : ℝ) ^ Rth * (x + 1) - 1)))
        linarith
      have hq_nonneg : 0 ≤ (1 - Real.exp (-(lamD * ((2 : ℝ) ^ Rth * (x + 1) - 1)))) / lamD :=
        div_nonneg h1 hlamD.le
      have hq_le : (1 - Real.exp (-(lamD * ((2 : ℝ) ^ Rth * (x + 1) - 1)))) / lamD ≤
          (2 : ℝ) ^ Rth * (x + 1) - 1 :=
        (div_le_iff₀ hlamD).mpr (by linarith)
      have hpow_le :
          ((1 - Real.exp (-(lamD * ((2 : ℝ) ^ Rth * (x + 1) - 1)))) / lamD) ^ N ≤
            ((2 : ℝ) ^ Rth * (x + 1) - 1) ^ N :=
        pow_le_pow_left₀ hq_nonneg hq_le N
      have hp_abs : |p x| ≤
        ∑ k : Fin K, |hypoDistinctPDFWeight lamE k| * Real.exp (-(lamE k * x)) :=
        calc
          |p x| ≤ ∑ k : Fin K, |hypoDistinctPDFWeight lamE k * Real.exp (-(lamE k * x))| :=
            Finset.abs_sum_le_sum_abs _ _
          _ = ∑ k : Fin K, |hypoDistinctPDFWeight lamE k| * Real.exp (-(lamE k * x)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      dsimp only [F, bound]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hq_nonneg N)]
      exact mul_le_mul hpow_le hp_abs (abs_nonneg _) (pow_nonneg hu_nonneg N)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      let u := (2 : ℝ) ^ Rth * (x + 1) - 1
      have h1 : HasDerivAt (fun lamD : ℝ ↦ -(lamD * u)) (-u) 0 := by
        have h0 : HasDerivAt (fun lamD : ℝ ↦ (-u) * lamD) (-u) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-u)
        exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun lamD ↦ by ring)
      have h2 : HasDerivAt (fun lamD : ℝ ↦ Real.exp (-(lamD * u))) (-u) 0 := by
        simpa using h1.exp
      have hd : HasDerivAt (fun lamD : ℝ ↦ 1 - Real.exp (-(lamD * u))) u 0 := by
        have h0 : HasDerivAt (fun lamD : ℝ ↦ 1 + (-1 : ℝ) * Real.exp (-(lamD * u))) u 0 := by
          simpa using (h2.const_mul (-1 : ℝ)).const_add 1
        exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun lamD ↦ by ring)
      have hq : Tendsto (fun lamD : ℝ ↦ (1 - Real.exp (-(lamD * u))) / lamD) (𝓝[>] 0) (𝓝 u) := by
        refine hd.tendsto_slope_zero_right.congr fun lamD ↦ ?_
        simp only [zero_add, zero_mul, neg_zero, Real.exp_zero, sub_self, sub_zero, smul_eq_mul]
        ring
      exact (hq.pow N).mul_const (p x)
  rw [integral_Ioi_tts_limit_eq hlamE_pos Rth] at hdct
  refine hdct.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lamD (hlamD : 0 < lamD)
  rw [sop_tts_perfect_eq_integral_Ioi hlamD hlamE_pos hlamE_inj hRth, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  dsimp only [F, p]
  rw [div_pow, div_mul_eq_mul_div]

/-- Secrecy diversity order for `TTS` with perfect backhaul (Section VI-B): $d = N$. -/
theorem diversityOrder_tts_eq_N {N K : ℕ} [NeZero N] [NeZero K]
    {lamE : Fin K → ℝ} (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    {Rth : ℝ} (hRth : 0 ≤ Rth) :
    Tendsto
      (fun lamD ↦ -Real.log (sop (canonicalBackhaulMeasure N K 1 lamD lamE)
        (snrRatioTtsBku (canonicalBackhaulB N K) (canonicalBackhaulSD N K)
          (canonicalBackhaulSE N K)) Rth) / Real.log lamD⁻¹)
      (𝓝[>] 0) (𝓝 (N : ℝ)) := by
  have hρ1 : (1 : ℝ) ≤ (2 : ℝ) ^ Rth := Real.one_le_rpow (by norm_num) hRth
  have hC : 0 < ∑ n ∈ Finset.range (N + 1),
      (Nat.choose N n : ℝ) * ((2 : ℝ) ^ Rth) ^ n * ((2 : ℝ) ^ Rth - 1) ^ (N - n) *
        ∑ k : Fin K, hypoDistinctPDFWeight lamE k * (n ! : ℝ) / lamE k ^ (n + 1) := by
    rw [← integral_Ioi_tts_limit_eq hlamE_pos Rth]
    let f : ℝ → ℝ := fun x ↦
      ((2 : ℝ) ^ Rth * (x + 1) - 1) ^ N *
        (∑ k : Fin K, hypoDistinctPDFWeight lamE k * Real.exp (-(lamE k * x)))
    have hf_int : IntegrableOn f (Ioi (0 : ℝ)) :=
      integrableOn_Ioi_tts_poly_exp hlamE_pos (hypoDistinctPDFWeight lamE) Rth
    have hf_pos : ∀ x : ℝ, 0 < x → 0 < f x := by
      intro x hx
      have hu : 0 < (2 : ℝ) ^ Rth * (x + 1) - 1 := by nlinarith
      have hp : 0 < ∑ k : Fin K, hypoDistinctPDFWeight lamE k * Real.exp (-(lamE k * x)) := by
        rw [← pdf_colludingEavesSNR_eq hlamE_pos hlamE_inj hx]
        exact TauCeti.Probability.hypoexponentialPDFReal_pos hlamE_pos hx
      exact mul_pos (pow_pos hu N) hp
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae _ hf_int]
    · have hsupp : Ioi (0 : ℝ) ⊆ Function.support f ∩ Ioi (0 : ℝ) := fun x hx ↦
        ⟨ne_of_gt (hf_pos x hx), hx⟩
      refine lt_of_lt_of_le ?_ (measure_mono hsupp)
      rw [Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact (hf_pos x hx).le
  exact tendsto_neg_log_div_log_inv hC
    (tendsto_sop_tts_perfect_div_lamD_pow (N := N) hlamE_pos hlamE_inj hRth)

/-- High-SNR scaling of the perfect-backhaul SOP for `OTS` (Section VI-C, corrected
Eq. (`sop_ots_high_snr`)): as $\lambda_{\mathrm{D}} \to 0^+$,
$$\frac{\mathcal{P}_{\mathrm{out}}(R_{th})}{\lambda_{\mathrm{D}}^N} \to
\left(\sum_{k=1}^{K} \frac{\prod_{m=1}^{K} \lambda_{\mathrm{E}}^{(m)}}
{\lambda_{\mathrm{E}}^{(k)} \prod_{j \ne k} (\lambda_{\mathrm{E}}^{(j)} -
\lambda_{\mathrm{E}}^{(k)})}
\left(\frac{\rho}{\lambda_{\mathrm{E}}^{(k)}} + (\rho - 1)\right)\right)^N.$$ -/
theorem tendsto_sop_ots_perfect_div_lamD_pow {N K : ℕ} [NeZero N] [NeZero K]
    {lamE : Fin K → ℝ} (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    {Rth : ℝ} (hRth : 0 ≤ Rth) :
    Tendsto
      (fun lamD ↦ sop (canonicalBackhaulMeasure N K 1 lamD lamE)
        (snrRatioOtsBku (canonicalBackhaulB N K) (canonicalBackhaulSD N K)
          (canonicalBackhaulSE N K)) Rth / lamD ^ N)
      (𝓝[>] 0)
      (𝓝 ((∑ k : Fin K, hypoDistinctWeight lamE k *
        ((2 : ℝ) ^ Rth / lamE k + ((2 : ℝ) ^ Rth - 1))) ^ N)) := by
  have hbase : Tendsto
      (fun lamD : ℝ ↦ ∑ k : Fin K, hypoDistinctWeight lamE k *
        ((1 - lamE k * Real.exp (-(lamD * ((2 : ℝ) ^ Rth - 1))) /
          ((2 : ℝ) ^ Rth * lamD + lamE k)) / lamD))
      (𝓝[>] 0)
      (𝓝 (∑ k : Fin K, hypoDistinctWeight lamE k *
        ((2 : ℝ) ^ Rth / lamE k + ((2 : ℝ) ^ Rth - 1)))) :=
    tendsto_finset_sum_real _ fun k _ ↦
      (tendsto_one_sub_rate_mul_exp_div (hlamE_pos k)).const_mul (hypoDistinctWeight lamE k)
  have hpow := hbase.pow N
  refine hpow.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lamD (hlamD : 0 < lamD)
  rw [sop_canonical_otsBku_eq zero_le_one le_rfl hlamD hlamE_pos hlamE_inj hRth]
  simp only [one_mul, ← one_sub_pow_eq_sum_Icc _ N, ← div_pow]
  congr 1
  have hw1 := sum_hypoDistinctWeight_eq_one hlamE_pos hlamE_inj
  calc
    ∑ k : Fin K, hypoDistinctWeight lamE k *
        ((1 - lamE k * Real.exp (-(lamD * ((2 : ℝ) ^ Rth - 1))) /
          ((2 : ℝ) ^ Rth * lamD + lamE k)) / lamD)
        = (∑ k : Fin K, hypoDistinctWeight lamE k -
            ∑ k : Fin K, hypoDistinctPDFWeight lamE k *
              Real.exp (-(lamD * ((2 : ℝ) ^ Rth - 1))) /
                (lamD * (2 : ℝ) ^ Rth + lamE k)) / lamD := by
          rw [← Finset.sum_sub_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hypoDistinctPDFWeight_eq_mul (hlamE_pos k).ne']
          ring
    _ = (1 - ∑ k : Fin K, hypoDistinctPDFWeight lamE k *
          Real.exp (-(lamD * ((2 : ℝ) ^ Rth - 1))) /
            (lamD * (2 : ℝ) ^ Rth + lamE k)) / lamD := by
          rw [hw1]

/-- Secrecy diversity order for `OTS` with perfect backhaul (Section VI-C): $d = N$. -/
theorem diversityOrder_ots_eq_N {N K : ℕ} [NeZero N] [NeZero K]
    {lamE : Fin K → ℝ} (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    {Rth : ℝ} (hRth : 0 ≤ Rth) :
    Tendsto
      (fun lamD ↦ -Real.log (sop (canonicalBackhaulMeasure N K 1 lamD lamE)
        (snrRatioOtsBku (canonicalBackhaulB N K) (canonicalBackhaulSD N K)
          (canonicalBackhaulSE N K)) Rth) / Real.log lamD⁻¹)
      (𝓝[>] 0) (𝓝 (N : ℝ)) := by
  have hρ1 : (1 : ℝ) ≤ (2 : ℝ) ^ Rth := Real.one_le_rpow (by norm_num) hRth
  have hρ0 : (0 : ℝ) < (2 : ℝ) ^ Rth := lt_of_lt_of_le zero_lt_one hρ1
  have hbase_pos : 0 < ∑ k : Fin K, hypoDistinctWeight lamE k *
      ((2 : ℝ) ^ Rth / lamE k + ((2 : ℝ) ^ Rth - 1)) := by
    have hsplit : ∑ k : Fin K, hypoDistinctWeight lamE k *
        ((2 : ℝ) ^ Rth / lamE k + ((2 : ℝ) ^ Rth - 1)) =
        (2 : ℝ) ^ Rth * (∑ k : Fin K, hypoDistinctWeight lamE k / lamE k) +
          ((2 : ℝ) ^ Rth - 1) := by
      have h1 : ∀ k : Fin K,
          hypoDistinctWeight lamE k * ((2 : ℝ) ^ Rth / lamE k + ((2 : ℝ) ^ Rth - 1)) =
            (2 : ℝ) ^ Rth * (hypoDistinctWeight lamE k / lamE k) +
              ((2 : ℝ) ^ Rth - 1) * hypoDistinctWeight lamE k := fun _ ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_hypoDistinctWeight_eq_one hlamE_pos hlamE_inj, mul_one]
    rw [hsplit]
    have hpos := pos_sum_hypoDistinctWeight_div_lamE hlamE_pos hlamE_inj
    linarith [mul_pos hρ0 hpos]
  exact tendsto_neg_log_div_log_inv (pow_pos hbase_pos N)
    (tendsto_sop_ots_perfect_div_lamD_pow (N := N) hlamE_pos hlamE_inj hRth)

/-! ### Part 3: Counterexamples to Literal Printed Section VI High-SNR Approximations -/

/-- Counterexample showing that the literal printed high-SNR SOP coefficient for `MIN-ES`
in Section VI-A (`\label{sop_mines_high_snr}`, `BACKHAUL_BW.tex:860`), which omits the
factor $\rho = 2^{R_{th}}$ multiplying $1/\tilde{\lambda}_{\mathrm{E}}$, does not equal
the true limit $\lim_{\lambda_{\mathrm{D}} \to 0^+} \mathcal{P}_{\mathrm{out}}/\lambda_{\mathrm{D}}$
for $N = 1$, $K = 1$, $\lambda_{\mathrm{E}} = (1)$, and $R_{th} = 1$ ($\rho = 2$). -/
theorem counterexample_sop_mines_high_snr_literal :
    ¬ Tendsto
      (fun lamD ↦ sop (canonicalBackhaulMeasure 1 1 1 lamD ![(1 : ℝ)])
        (snrRatioMinEsBku (canonicalBackhaulB 1 1) (canonicalBackhaulSD 1 1)
          (canonicalBackhaulSE 1 1)) 1 / lamD)
      (𝓝[>] 0)
      (𝓝 (∑ i ∈ multiIndexSet 1 1, hypoMinWeight (![(1 : ℝ)] : Fin 1 → ℝ) i *
        (1 / tildeLamE (![(1 : ℝ)] : Fin 1 → ℝ) i + ((2 : ℝ) ^ (1 : ℝ) - 1)))) := by
  have hlamE_pos : ∀ k : Fin 1, 0 < (![(1 : ℝ)] : Fin 1 → ℝ) k := fun k ↦ by
    fin_cases k; exact zero_lt_one
  have hlamE_inj : Function.Injective (![(1 : ℝ)] : Fin 1 → ℝ) := fun a b _ ↦ Subsingleton.elim a b
  have htrue := tendsto_sop_minEs_perfect_div_lamD (N := 1) hlamE_pos hlamE_inj
    (Rth := 1) zero_le_one
  intro hlit
  have heq := tendsto_nhds_unique htrue hlit
  have hM : multiIndexSet 1 1 = {fun _ : Fin 1 ↦ 1} := by
    ext i
    simp only [mem_multiIndexSet, Fin.sum_univ_one, Finset.mem_singleton]
    exact ⟨fun hi ↦ funext fun k ↦ by fin_cases k; exact hi, fun hi ↦ by rw [hi]⟩
  rw [hM, Finset.sum_singleton, Finset.sum_singleton] at heq
  have hw : hypoMinWeight (![(1 : ℝ)] : Fin 1 → ℝ) (fun _ ↦ 1) = 1 := by
    have h1 := sum_hypoMinWeight_eq_one hlamE_pos hlamE_inj 1
    rwa [hM, Finset.sum_singleton] at h1
  have ht : tildeLamE (![(1 : ℝ)] : Fin 1 → ℝ) (fun _ ↦ 1) = 1 := by
    simp [tildeLamE_apply]
  rw [hw, ht] at heq
  norm_num at heq

/-- Counterexample showing that the literal printed high-SNR SOP coefficient for `TTS`
in Section VI-B (`\label{sop_tts_high_snr}`, `BACKHAUL_BW.tex:875`), which omits the
binomial coefficient $\binom{N}{n}$, does not equal the true limit
$\lim_{\lambda_{\mathrm{D}} \to 0^+} \mathcal{P}_{\mathrm{out}}/\lambda_{\mathrm{D}}^N$
for $N = 2$, $K = 1$, $\lambda_{\mathrm{E}} = (1)$, and $R_{th} = 1$ ($\rho = 2$). -/
theorem counterexample_sop_tts_high_snr_literal :
    ¬ Tendsto
      (fun lamD ↦ sop (canonicalBackhaulMeasure 2 1 1 lamD ![(1 : ℝ)])
        (snrRatioTtsBku (canonicalBackhaulB 2 1) (canonicalBackhaulSD 2 1)
          (canonicalBackhaulSE 2 1)) 1 / lamD ^ 2)
      (𝓝[>] 0)
      (𝓝 (∑ n ∈ Finset.range 3,
        ((2 : ℝ) ^ (1 : ℝ)) ^ n * ((2 : ℝ) ^ (1 : ℝ) - 1) ^ (2 - n) *
          ∑ k : Fin 1, hypoDistinctPDFWeight (![(1 : ℝ)] : Fin 1 → ℝ) k *
            (n ! : ℝ) / ((![(1 : ℝ)] : Fin 1 → ℝ) k) ^ (n + 1))) := by
  have hlamE_pos : ∀ k : Fin 1, 0 < (![(1 : ℝ)] : Fin 1 → ℝ) k := fun k ↦ by
    fin_cases k; exact zero_lt_one
  have hlamE_inj : Function.Injective (![(1 : ℝ)] : Fin 1 → ℝ) := fun a b _ ↦ Subsingleton.elim a b
  have htrue := tendsto_sop_tts_perfect_div_lamD_pow (N := 2) hlamE_pos hlamE_inj
    (Rth := 1) zero_le_one
  intro hlit
  have heq := tendsto_nhds_unique htrue hlit
  have hw0 : hypoDistinctPDFWeight (![(1 : ℝ)] : Fin 1 → ℝ) 0 = 1 := by
    simp [hypoDistinctPDFWeight_apply]
  simp only [Fin.sum_univ_one, hw0, Matrix.cons_val_zero, Finset.sum_range_succ,
    Finset.sum_range_zero, Nat.factorial] at heq
  norm_num [Nat.choose] at heq

/-- Counterexample showing that the literal printed high-SNR SOP coefficient for `OTS`
in Section VI-C (`\label{sop_ots_high_snr}`, `BACKHAUL_BW.tex:891`), which uses the PDF
weight without $1/\lambda_{\mathrm{E}}^{(k)}$ and omits $\rho$ multiplying
$1/\lambda_{\mathrm{E}}^{(k)}$,
does not equal the true limit
$\lim_{\lambda_{\mathrm{D}} \to 0^+} \mathcal{P}_{\mathrm{out}}/\lambda_{\mathrm{D}}^N$
for $N = 1$, $K = 1$, $\lambda_{\mathrm{E}} = (2)$, and $R_{th} = 1$ ($\rho = 2$). -/
theorem counterexample_sop_ots_high_snr_literal :
    ¬ Tendsto
      (fun lamD ↦ sop (canonicalBackhaulMeasure 1 1 1 lamD ![(2 : ℝ)])
        (snrRatioOtsBku (canonicalBackhaulB 1 1) (canonicalBackhaulSD 1 1)
          (canonicalBackhaulSE 1 1)) 1 / lamD ^ 1)
      (𝓝[>] 0)
      (𝓝 ((∑ k : Fin 1, hypoDistinctPDFWeight (![(2 : ℝ)] : Fin 1 → ℝ) k *
        (1 / (![(2 : ℝ)] : Fin 1 → ℝ) k + ((2 : ℝ) ^ (1 : ℝ) - 1))) ^ 1)) := by
  have hlamE_pos : ∀ k : Fin 1, 0 < (![(2 : ℝ)] : Fin 1 → ℝ) k := fun k ↦ by
    fin_cases k; exact two_pos
  have hlamE_inj : Function.Injective (![(2 : ℝ)] : Fin 1 → ℝ) := fun a b _ ↦ Subsingleton.elim a b
  have htrue := tendsto_sop_ots_perfect_div_lamD_pow (N := 1) hlamE_pos hlamE_inj
    (Rth := 1) zero_le_one
  intro hlit
  have heq := tendsto_nhds_unique htrue hlit
  have hw0 : hypoDistinctWeight (![(2 : ℝ)] : Fin 1 → ℝ) 0 = 1 := by
    simp [hypoDistinctWeight_apply]
  have hpw0 : hypoDistinctPDFWeight (![(2 : ℝ)] : Fin 1 → ℝ) 0 = 2 := by
    simp [hypoDistinctPDFWeight_apply]
  simp only [Fin.sum_univ_one, hw0, hpw0, Matrix.cons_val_zero] at heq
  norm_num at heq

end Papers.arxiv_2212_13931
