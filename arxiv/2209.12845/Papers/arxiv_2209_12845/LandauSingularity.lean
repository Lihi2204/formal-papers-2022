module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence C. Washington, "Sums of Powers of
   Primes II", arXiv:2209.12845, https://arxiv.org/abs/2209.12845, DOI:
   https://doi.org/10.1007/s11139-024-00917-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.SelbergDelange.DivisorPower
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2209_12845.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.NumberTheory.LSeries.RiemannZeta
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDerivNearOne

/-!
# Landau's Mellin-Integral Theorem and Mellin Identities (`arXiv:2209.12845`)

This module formalizes Landau's Mellin-integral singularity theorem for eventually nonnegative
functions (`landau_mellin_continuation`), defines the prime-power Dirichlet series
`logZetaSeries`, and derives the Mellin transform identities for $\Pi_k(t)$, $\Pi_0(t^{k+1})$,
$\Pi_k(t) - \Pi_0(t^{k+1})$, and $F(t) = \int_1^t (\Pi_k(u) - \Pi_0(u^{k+1}))\,du$ in
Lawrence C. Washington, *"Sums of Powers of Primes II"* (`arXiv:2209.12845`).

## Main declarations

- `Papers.arxiv_2209_12845.landau_mellin_continuation`: Landau's Mellin-integral nonnegativity
  and analytic continuation theorem.
- `Papers.arxiv_2209_12845.logZetaSeries`: Dirichlet series
  $\sum_{n \ge 2} \frac{\Lambda(n)}{\log n} n^{-w}$ on $\mathrm{Re}(w) > 1$.
- `Papers.arxiv_2209_12845.exp_logZetaSeries`: $\exp(\mathrm{logZetaSeries}(w)) = \zeta(w)$
  for $\mathrm{Re}(w) > 1$.
- `Papers.arxiv_2209_12845.hasDerivAt_logZetaSeries`: derivative of `logZetaSeries` on
  $\mathrm{Re}(w) > 1$.
- `Papers.arxiv_2209_12845.mellin_primePowerCountingPow`: Mellin transform identity for
  $\Pi_k(t)$ when $k \ge 0$ and $\mathrm{Re}(s) > k + 1$.
- `Papers.arxiv_2209_12845.mellin_primePowerCountingPow_rpow`: Mellin transform identity for
  $\Pi_0(t^{k+1})$ when $k > 0$ and $\mathrm{Re}(s) > k + 1$.
- `Papers.arxiv_2209_12845.mellin_primePowerCountingPow_sub`: Mellin transform identity for
  $\Pi_k(t) - \Pi_0(t^{k+1})$ when $k > 0$ and $\mathrm{Re}(s) > k + 1$.
- `Papers.arxiv_2209_12845.mellin_integral_primePowerCountingPow_sub`: Mellin transform identity
  for $F(t) = \int_1^t (\Pi_k(u) - \Pi_0(u^{k+1}))\,du$ when $k > 0$ and $\mathrm{Re}(s) > k + 1$.

## Source correspondence

- `main.tex` (lines 362–385, Section 3):
  `landau_mellin_continuation`, `mellin_primePowerCountingPow`,
  `mellin_primePowerCountingPow_rpow`, `mellin_primePowerCountingPow_sub`,
  `mellin_integral_primePowerCountingPow_sub`.

## Formalization Notes

None in this module.
-/

open Asymptotics Complex Filter MeasureTheory Metric Set Topology
open scoped BigOperators ArithmeticFunction

namespace Papers.arxiv_2209_12845

@[expose] public section

/-! ### 1. Landau's Mellin-Integral Singularity Principle (`main.tex:383`) -/

/-- Polynomial upper bound $(\log t)^m \le K t^{\varepsilon}$ for all $t \ge T_0 \ge 1$. -/
lemma exists_log_pow_le_const_mul_rpow {T₀ ε : ℝ} (hT₀ : 1 ≤ T₀) (hε : 0 < ε) (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, T₀ ≤ t → Real.log t ^ m ≤ K * t ^ ε := by
  obtain ⟨C, hC⟩ := (isLittleO_log_rpow_rpow_atTop (m : ℝ) hε).isBigO.bound
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp hC
  let T₂ : ℝ := max T₀ T₁
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.log t ^ m * t ^ (-ε)) (Set.Icc T₀ T₂) := fun t ht ↦
    (((Real.continuousAt_log (by linarith [ht.1] : 0 < t).ne').pow m).mul
      (Real.continuousAt_rpow_const t (-ε)
        (Or.inl (by linarith [ht.1] : 0 < t).ne'))).continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image hcont
  refine ⟨max 1 (max M₀ C), by positivity, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := by linarith
  by_cases htT : t ≤ T₂
  · calc Real.log t ^ m = (Real.log t ^ m * t ^ (-ε)) * t ^ ε := by
          rw [mul_assoc, ← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      _ ≤ M₀ * t ^ ε := mul_le_mul_of_nonneg_right (hM₀ ⟨t, ⟨ht, htT⟩, rfl⟩) (by positivity)
      _ ≤ max 1 (max M₀ C) * t ^ ε := by gcongr; exact (le_max_left _ _).trans (le_max_right _ _)
  · push Not at htT
    have hb := hT₁ t ((le_max_right T₀ T₁).trans htT.le)
    rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg (by linarith)) m),
      Real.norm_of_nonneg (by positivity)] at hb
    exact hb.trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))

private lemma integrableOn_Ioi_rpow_mul_log_pow {a r : ℝ} (ha : 1 ≤ a) (hr : r < -1) (m : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ r * Real.log t ^ m) (Set.Ioi a) volume := by
  obtain ⟨K, _, hK⟩ := exists_log_pow_le_const_mul_rpow ha (by linarith : 0 < (-r - 1) / 2) m
  refine ((integrableOn_Ioi_rpow_of_lt (by linarith : (r - 1) / 2 < -1)
    (by linarith : 0 < a)).const_mul K).mono'
      (Measurable.aestronglyMeasurable (by measurability)) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with t ht
  have hta : a < t := ht; have ht_pos : 0 < t := by linarith
  rw [Real.norm_of_nonneg
    (mul_nonneg (by positivity) (pow_nonneg (Real.log_nonneg (by linarith)) m))]
  calc t ^ r * Real.log t ^ m ≤ t ^ r * (K * t ^ ((-r - 1) / 2)) :=
        mul_le_mul_of_nonneg_left (hK t hta.le) (by positivity)
    _ = K * t ^ ((r - 1) / 2) := by rw [mul_left_comm, ← Real.rpow_add ht_pos]; congr 2; ring

/-- Strong measurability of differentiated Mellin integrands $H(t) (-\log t)^m t^{-s - 1}$
on $(a, \infty)$ for $a \ge 0$. -/
lemma aestronglyMeasurable_mellin_term {H : ℝ → ℝ} (hmeas : Measurable H)
    {a : ℝ} (ha : 0 ≤ a) (s : ℂ) (m : ℕ) :
    AEStronglyMeasurable
      (fun t : ℝ ↦ (H t : ℂ) * (-Complex.log (t : ℂ)) ^ m * (t : ℂ) ^ (-s - 1))
      (volume.restrict (Set.Ioi a)) := by
  have hcont : ContinuousOn
      (fun t : ℝ ↦ (-Complex.log (t : ℂ)) ^ m * (t : ℂ) ^ (-s - 1)) (Set.Ioi a) := fun t ht ↦ by
    have hslit : (t : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using lt_of_le_of_lt ha ht))
    exact ((((Complex.differentiableAt_log hslit).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).neg).pow m |>.mul
      ((((hasDerivAt_id (t : ℂ)).cpow_const hslit).differentiableAt.continuousAt).comp
        Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  exact ((Complex.measurable_ofReal.comp hmeas).aestronglyMeasurable.mul
    (hcont.aestronglyMeasurable measurableSet_Ioi)).congr
    (Filter.Eventually.of_forall fun _ ↦ (mul_assoc _ _ _).symm)

/-- Pointwise norm identity for differentiated Mellin integrands at $t \ge 1$. -/
lemma norm_mellin_term_of_pos (H : ℝ → ℝ) {t : ℝ} (ht1 : 1 ≤ t) (s : ℂ) (m : ℕ) :
    ‖(H t : ℂ) * (-Complex.log (t : ℂ)) ^ m * (t : ℂ) ^ (-s - 1)‖ =
      |H t| * Real.log t ^ m * t ^ (-s.re - 1) := by
  have ht_pos : 0 < t := by linarith
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_neg,
    ← Complex.ofReal_log ht_pos.le, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg ht1),
    Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, show (-s - 1).re = -s.re - 1 by simp]

private lemma integrableOn_Ioc_abs_mul_rpow {H : ℝ → ℝ} (hmeas : Measurable H)
    (T₀ : ℝ) (hloc : IntegrableOn H (Set.Ioc 1 T₀) volume) (α : ℝ) :
    IntegrableOn (fun t : ℝ ↦ |H t| * t ^ α) (Set.Ioc 1 T₀) volume := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ α) (Set.Ioc 1 T₀) := fun t ht ↦
    (Real.continuousAt_rpow_const t α (Or.inl (by linarith [ht.1]))).continuousWithinAt
  refine (hloc.norm.const_mul (T₀ ^ (|α| + 1))).mono'
    (hmeas.norm.aestronglyMeasurable.mul (hcont.aestronglyMeasurable measurableSet_Ioc)) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with t ht
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith [ht.1]) _)),
    Real.norm_eq_abs]
  have hpow : t ^ α ≤ T₀ ^ (|α| + 1) :=
    (Real.rpow_le_rpow_of_exponent_le ht.1.le (by linarith [le_abs_self α])).trans
      (Real.rpow_le_rpow (by linarith [ht.1]) ht.2 (by positivity))
  nlinarith [abs_nonneg (H t)]

/-- Integrability of differentiated Mellin integrands on $(1, \infty)$ under a power bound
$|H(t)| \le C t^{\sigma_1}$ when $\mathrm{Re}(s) > \sigma_1$. -/
lemma integrableOn_mellin_of_isBigO {H : ℝ → ℝ} (hmeas : Measurable H)
    {σ₁ : ℝ} (hbigO : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → |H t| ≤ C * t ^ σ₁)
    {s : ℂ} (hs : σ₁ < s.re) (m : ℕ) :
    IntegrableOn
      (fun t : ℝ ↦ (H t : ℂ) * (-Complex.log (t : ℂ)) ^ m * (t : ℂ) ^ (-s - 1))
      (Set.Ioi 1) volume := by
  obtain ⟨C, _, hbd⟩ := hbigO
  refine ((integrableOn_Ioi_rpow_mul_log_pow (r := σ₁ - s.re - 1) le_rfl (by linarith) m).const_mul
    C).mono' (aestronglyMeasurable_mellin_term hmeas zero_le_one s m) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with t ht
  have ht1 : 1 ≤ t := le_of_lt ht; rw [norm_mellin_term_of_pos H ht1 s m]
  have hp : t ^ σ₁ * t ^ (-s.re - 1) = t ^ (σ₁ - s.re - 1) := by
    rw [← Real.rpow_add (zero_lt_one.trans ht)]; congr 1; ring
  calc |H t| * Real.log t ^ m * t ^ (-s.re - 1)
      ≤ (C * t ^ σ₁) * Real.log t ^ m * t ^ (-s.re - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hbd t ht1)
          (pow_nonneg (Real.log_nonneg ht1) m)) (by positivity)
    _ = C * (t ^ (σ₁ - s.re - 1) * Real.log t ^ m) := by linear_combination Real.log t ^ m * C * hp

private lemma differentiable_mellin_Ioc {H : ℝ → ℝ} (hmeas : Measurable H)
    {T₀ : ℝ} (hT₀ : 1 ≤ T₀) (hloc : IntegrableOn H (Set.Ioc 1 T₀) volume) :
    Differentiable ℂ
      (fun s : ℂ ↦ ∫ t in Set.Ioc 1 T₀, (H t : ℂ) * (t : ℂ) ^ (-s - 1)) := by
  intro s₀
  let C_b : ℝ := T₀ ^ (|s₀.re| + 2) * Real.log T₀
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable
      (fun t : ℝ ↦ (H t : ℂ) * (t : ℂ) ^ (-s - 1)) (volume.restrict (Set.Ioc 1 T₀)) :=
    Filter.Eventually.of_forall fun s ↦ by
      simpa only [pow_zero, mul_one] using
        (aestronglyMeasurable_mellin_term hmeas zero_le_one s 0).mono_set
          (Set.Ioc_subset_Ioi_self (a := T₀) (b := 1))
  have hF_int : Integrable
      (fun t : ℝ ↦ (H t : ℂ) * (t : ℂ) ^ (-s₀ - 1)) (volume.restrict (Set.Ioc 1 T₀)) := by
    refine (integrableOn_Ioc_abs_mul_rpow hmeas T₀ hloc (|s₀.re| + 2)).mono'
      hF_meas.self_of_nhds ?_
    rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with t ht
    have h1 := norm_mellin_term_of_pos H ht.1.le s₀ 0; simp only [pow_zero, mul_one] at h1; rw [h1]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ht.1.le (by linarith [neg_abs_le s₀.re])) (abs_nonneg _)
  have hF'_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ (H t : ℂ) * (-Complex.log (t : ℂ) * (t : ℂ) ^ (-s₀ - 1)))
      (volume.restrict (Set.Ioc 1 T₀)) := by
    have hm := (aestronglyMeasurable_mellin_term hmeas zero_le_one s₀ 1).mono_set
      (Set.Ioc_subset_Ioi_self (a := T₀) (b := 1))
    simp only [pow_one] at hm; exact hm.congr (Filter.Eventually.of_forall fun _ ↦ by ring)
  have h_bound : ∀ᵐ t ∂(volume.restrict (Set.Ioc 1 T₀)), ∀ s ∈ Metric.ball s₀ 1,
      ‖(H t : ℂ) * (-Complex.log (t : ℂ) * (t : ℂ) ^ (-s - 1))‖ ≤ C_b * |H t| := by
    rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with t ht s hs
    have ht_pos : 0 < t := by linarith [ht.1]
    have hdist_lt : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using hs
    have hre_norm : |s.re - s₀.re| ≤ ‖s - s₀‖ := by simpa using Complex.abs_re_le_norm (s - s₀)
    have hpow : t ^ (-s.re - 1) ≤ T₀ ^ (|s₀.re| + 2) :=
      (Real.rpow_le_rpow_of_exponent_le ht.1.le
        (by linarith [(abs_lt.mp (hre_norm.trans_lt hdist_lt)).1, neg_abs_le s₀.re])).trans
        (Real.rpow_le_rpow ht_pos.le ht.2 (by positivity))
    have hnorm := norm_mellin_term_of_pos H ht.1.le s 1; simp only [pow_one] at hnorm
    rw [show (H t : ℂ) * (-Complex.log (t : ℂ) * (t : ℂ) ^ (-s - 1)) =
      (H t : ℂ) * (-Complex.log (t : ℂ)) * (t : ℂ) ^ (-s - 1) by ring, hnorm]
    have hlog_le : Real.log t ≤ Real.log T₀ := Real.log_le_log ht_pos ht.2
    have hnn_b : 0 ≤ |H t| * Real.log T₀ := mul_nonneg (abs_nonneg _) (Real.log_nonneg hT₀)
    dsimp only [C_b]
    calc |H t| * Real.log t * t ^ (-s.re - 1)
        ≤ |H t| * Real.log T₀ * T₀ ^ (|s₀.re| + 2) := by gcongr
      _ = T₀ ^ (|s₀.re| + 2) * Real.log T₀ * |H t| := by ring
  have h_diff : ∀ᵐ t ∂(volume.restrict (Set.Ioc 1 T₀)), ∀ s ∈ Metric.ball s₀ 1,
      HasDerivAt (fun z : ℂ ↦ (H t : ℂ) * (t : ℂ) ^ (-z - 1))
        ((H t : ℂ) * (-Complex.log (t : ℂ) * (t : ℂ) ^ (-s - 1))) s := by
    rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with t ht s _
    have hne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [ht.1] : 0 < t).ne'
    exact (((hasDerivAt_neg s).sub_const 1).const_cpow (Or.inl hne) |>.const_mul
      (H t : ℂ)).congr_deriv (by ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ zero_lt_one)
    hF_meas hF_int hF'_meas h_bound (hloc.norm.const_mul C_b) h_diff).2.differentiableAt

private lemma hasDerivAt_mellin_Ioi {H : ℝ → ℝ} (hmeas : Measurable H)
    {T₀ : ℝ} (hT₀ : 1 ≤ T₀)
    {u : ℝ} (hint : IntegrableOn (fun t : ℝ ↦ H t * t ^ (-u - 1)) (Set.Ioi T₀) volume)
    (hnonneg : ∀ t : ℝ, T₀ ≤ t → 0 ≤ H t) {s : ℂ} (hs : u < s.re) (m : ℕ) :
    HasDerivAt
      (fun z : ℂ ↦ ∫ t in Set.Ioi T₀,
        (H t : ℂ) * (-Complex.log (t : ℂ)) ^ m * (t : ℂ) ^ (-z - 1))
      (∫ t in Set.Ioi T₀,
        (H t : ℂ) * (-Complex.log (t : ℂ)) ^ (m + 1) * (t : ℂ) ^ (-s - 1))
      s := by
  let δ : ℝ := (s.re - u) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨K, hK_pos, hK⟩ := exists_log_pow_le_const_mul_rpow hT₀ hδ (m + 1)
  have hF_meas : ∀ᶠ z in 𝓝 s, AEStronglyMeasurable
      (fun t : ℝ ↦ (H t : ℂ) * (-Complex.log (t : ℂ)) ^ m * (t : ℂ) ^ (-z - 1))
      (volume.restrict (Set.Ioi T₀)) :=
    Filter.Eventually.of_forall fun z ↦ aestronglyMeasurable_mellin_term hmeas (by linarith) z m
  have hpt_bound : ∀ {t : ℝ} {z : ℂ}, T₀ < t → z ∈ Metric.ball s δ →
      ‖(H t : ℂ) * (-Complex.log (t : ℂ)) ^ (m + 1) * (t : ℂ) ^ (-z - 1)‖ ≤
        (K + 1) * (H t * t ^ (-u - 1)) := by
    intro t z ht hz
    have ht_pos : 0 < t := by linarith
    have ht1 : 1 ≤ t := hT₀.trans ht.le
    have hH_nn : 0 ≤ H t := hnonneg t ht.le
    have hdist_lt : ‖z - s‖ < δ := by simpa [dist_eq_norm] using hz
    have hre_norm : |z.re - s.re| ≤ ‖z - s‖ := by simpa using Complex.abs_re_le_norm (z - s)
    have hre_le : -z.re - 1 ≤ -u - 1 - δ := by
      have h1 : -δ < z.re - s.re := (abs_lt.mp (hre_norm.trans_lt hdist_lt)).1
      dsimp only [δ] at h1 ⊢; linarith
    have hp : t ^ δ * t ^ (-u - 1 - δ) = t ^ (-u - 1) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    rw [norm_mellin_term_of_pos H ht1 z (m + 1), abs_of_nonneg hH_nn]
    calc H t * Real.log t ^ (m + 1) * t ^ (-z.re - 1)
        ≤ H t * (K * t ^ δ) * t ^ (-u - 1 - δ) := by gcongr; exact hK t ht.le
      _ = K * (H t * t ^ (-u - 1)) := by linear_combination K * H t * hp
      _ ≤ (K + 1) * (H t * t ^ (-u - 1)) := by
          nlinarith [mul_nonneg hH_nn (Real.rpow_nonneg ht_pos.le (-u - 1))]
  have hF_int : Integrable
      (fun t : ℝ ↦ (H t : ℂ) * (-Complex.log (t : ℂ)) ^ m * (t : ℂ) ^ (-s - 1))
      (volume.restrict (Set.Ioi T₀)) := by
    refine (hint.const_mul (K + 1)).mono' hF_meas.self_of_nhds ?_
    rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with t ht
    have htT₀ : T₀ < t := ht
    have ht_pos : 0 < t := by linarith
    have ht1 : 1 ≤ t := hT₀.trans htT₀.le
    have hH_nn : 0 ≤ H t := hnonneg t htT₀.le
    have hlog_le : Real.log t ^ m ≤ (K + 1) * t ^ δ := by
      rcases le_total (Real.log t) 1 with hl | hl
      · have hpow1 : Real.log t ^ m ≤ 1 := pow_le_one₀ (n := m) (Real.log_nonneg ht1) hl
        nlinarith [hpow1, Real.one_le_rpow ht1 hδ.le, show (0 : ℝ) < K + 1 by positivity]
      · calc Real.log t ^ m ≤ Real.log t ^ (m + 1) := pow_le_pow_right₀ hl (Nat.le_succ m)
          _ ≤ K * t ^ δ := hK t htT₀.le
          _ ≤ (K + 1) * t ^ δ := by nlinarith [Real.rpow_nonneg ht_pos.le δ]
    have hre_le : -s.re - 1 ≤ -u - 1 - δ := by dsimp only [δ]; linarith
    have hp : t ^ δ * t ^ (-u - 1 - δ) = t ^ (-u - 1) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    rw [norm_mellin_term_of_pos H ht1 s m, abs_of_nonneg hH_nn]
    calc H t * Real.log t ^ m * t ^ (-s.re - 1)
        ≤ H t * ((K + 1) * t ^ δ) * t ^ (-u - 1 - δ) := by gcongr
      _ = (K + 1) * (H t * t ^ (-u - 1)) := by linear_combination (K + 1) * H t * hp
  have h_bound : ∀ᵐ t ∂(volume.restrict (Set.Ioi T₀)), ∀ z ∈ Metric.ball s δ,
      ‖(H t : ℂ) * (-Complex.log (t : ℂ)) ^ (m + 1) * (t : ℂ) ^ (-z - 1)‖ ≤
        (K + 1) * (H t * t ^ (-u - 1)) := by
    rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with t ht z hz using hpt_bound ht hz
  have h_diff : ∀ᵐ t ∂(volume.restrict (Set.Ioi T₀)), ∀ z ∈ Metric.ball s δ,
      HasDerivAt (fun w : ℂ ↦ (H t : ℂ) * (-Complex.log (t : ℂ)) ^ m * (t : ℂ) ^ (-w - 1))
        ((H t : ℂ) * (-Complex.log (t : ℂ)) ^ (m + 1) * (t : ℂ) ^ (-z - 1)) z := by
    rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with t ht z _
    have htT₀ : T₀ < t := ht; have ht_pos : 0 < t := by linarith
    have hne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    refine (((hasDerivAt_neg z).sub_const 1).const_cpow (Or.inl hne) |>.const_mul
      ((H t : ℂ) * (-Complex.log (t : ℂ)) ^ m)).congr_deriv ?_
    rw [pow_succ]; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s hδ)
    hF_meas hF_int (aestronglyMeasurable_mellin_term hmeas (by linarith) s (m + 1))
    h_bound (hint.const_mul (K + 1)) h_diff).2

private lemma iteratedDeriv_mellin_Ioi {H : ℝ → ℝ} (hmeas : Measurable H)
    {T₀ : ℝ} (hT₀ : 1 ≤ T₀)
    {u : ℝ} (hint : IntegrableOn (fun t : ℝ ↦ H t * t ^ (-u - 1)) (Set.Ioi T₀) volume)
    (hnonneg : ∀ t : ℝ, T₀ ≤ t → 0 ≤ H t) (m : ℕ) :
    ∀ {s : ℂ}, u < s.re →
      iteratedDeriv m
        (fun z : ℂ ↦ ∫ t in Set.Ioi T₀, (H t : ℂ) * (t : ℂ) ^ (-z - 1)) s =
      ∫ t in Set.Ioi T₀, (H t : ℂ) * (-Complex.log (t : ℂ)) ^ m * (t : ℂ) ^ (-s - 1) := by
  induction m with
  | zero => intro s _; simp
  | succ m ih =>
    intro s hs; rw [iteratedDeriv_succ]
    have hopen : IsOpen {z : ℂ | u < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hev : iteratedDeriv m (fun z : ℂ ↦ ∫ t in Set.Ioi T₀, (H t : ℂ) * (t : ℂ) ^ (-z - 1))
        =ᶠ[𝓝 s] fun z : ℂ ↦ ∫ t in Set.Ioi T₀,
          (H t : ℂ) * (-Complex.log (t : ℂ)) ^ m * (t : ℂ) ^ (-z - 1) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hs) fun _ hz ↦ ih hz
    rw [hev.deriv_eq]; exact (hasDerivAt_mellin_Ioi hmeas hT₀ hint hnonneg hs m).deriv

private lemma landau_taylor_step {H : ℝ → ℝ} (hmeas : Measurable H)
    {T₀ r' u y : ℝ} (hT₀ : 1 ≤ T₀) (hr' : 0 < r') (hy0 : 0 ≤ y) (hyr : y < r')
    (hH_nn : ∀ t : ℝ, T₀ ≤ t → 0 ≤ H t)
    {R₀ : ℂ → ℂ} (hR₀_ball : DifferentiableOn ℂ R₀ (Metric.ball ((u : ℝ) : ℂ) r'))
    (hint_u : IntegrableOn (fun t : ℝ ↦ H t * t ^ (-(u - r' / 2) - 1)) (Set.Ioi T₀) volume)
    (heq_half : Set.EqOn R₀
      (fun z : ℂ ↦ ∫ t in Set.Ioi T₀, (H t : ℂ) * (t : ℂ) ^ (-z - 1))
      (Metric.ball ((u : ℝ) : ℂ) (r' / 2))) :
    IntegrableOn (fun t : ℝ ↦ H t * t ^ (-(u - y) - 1)) (Set.Ioi T₀) volume := by
  let u₀ : ℝ := u - r' / 2; let x : ℝ := u - y
  have hx_ball : ((x : ℝ) : ℂ) ∈ Metric.ball ((u : ℝ) : ℂ) r' := by
    rw [Metric.mem_ball, Complex.isometry_ofReal.dist_eq, Real.dist_eq,
      show x - u = -y by dsimp only [x]; ring, abs_neg, abs_of_nonneg hy0]; exact hyr
  have htaylor := Complex.hasSum_taylorSeries_on_ball hR₀_ball hx_ball
  have h_term : ∀ k : ℕ,
      (Nat.factorial k : ℂ)⁻¹ • (((x : ℝ) : ℂ) - ((u : ℝ) : ℂ)) ^ k •
        iteratedDeriv k R₀ ((u : ℝ) : ℂ) =
      ((y ^ k / (Nat.factorial k : ℝ) *
        ∫ t in Set.Ioi T₀, H t * Real.log t ^ k * t ^ (-u - 1) : ℝ) : ℂ) := by
    intro k
    have hre_u : u₀ < ((u : ℝ) : ℂ).re := by change u - r' / 2 < u; linarith
    rw [heq_half.iteratedDeriv_of_isOpen Metric.isOpen_ball k
        (Metric.mem_ball_self (half_pos hr')),
      iteratedDeriv_mellin_Ioi hmeas hT₀ hint_u hH_nn k hre_u]
    have hsub : ((x : ℝ) : ℂ) - ((u : ℝ) : ℂ) = -((y : ℝ) : ℂ) := by
      exact_mod_cast (show x - u = -y by dsimp only [x]; ring)
    have hint_real : (∫ t in Set.Ioi T₀,
        (H t : ℂ) * (-Complex.log (t : ℂ)) ^ k * (t : ℂ) ^ (-((u : ℝ) : ℂ) - 1)) =
        (-1 : ℂ) ^ k * ((∫ t in Set.Ioi T₀, H t * Real.log t ^ k * t ^ (-u - 1) : ℝ) : ℂ) := by
      rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ ?_), integral_const_mul]
      · congr 1; exact integral_ofReal (μ := volume.restrict (Set.Ioi T₀))
      · have ht_pos : 0 < t := by linarith [show T₀ < t from ht]
        have hexp : (-((u : ℝ) : ℂ) - 1) = (((-u - 1 : ℝ)) : ℂ) := by push_cast; ring
        rw [← Complex.ofReal_log ht_pos.le, hexp, ← Complex.ofReal_cpow ht_pos.le]
        push_cast
        norm_num
        ring
    rw [hint_real, hsub, smul_eq_mul, smul_eq_mul, neg_pow]
    have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← pow_add, Even.neg_one_pow ⟨k, rfl⟩]
    calc (Nat.factorial k : ℂ)⁻¹ * (((-1 : ℂ) ^ k * ((y : ℝ) : ℂ) ^ k) *
          ((-1 : ℂ) ^ k * ((∫ t in Set.Ioi T₀, H t * Real.log t ^ k * t ^ (-u - 1) : ℝ) : ℂ)))
        = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * (((y : ℝ) : ℂ) ^ k * (Nat.factorial k : ℂ)⁻¹ *
            ((∫ t in Set.Ioi T₀, H t * Real.log t ^ k * t ^ (-u - 1) : ℝ) : ℂ)) := by ring
      _ = ((y ^ k / (Nat.factorial k : ℝ) *
            ∫ t in Set.Ioi T₀, H t * Real.log t ^ k * t ^ (-u - 1) : ℝ) : ℂ) := by
          rw [hsign, one_mul, div_eq_mul_inv]; push_cast; ring
  have hsummable_k : Summable (fun k : ℕ ↦
      y ^ k / (Nat.factorial k : ℝ) *
        ∫ t in Set.Ioi T₀, H t * Real.log t ^ k * t ^ (-u - 1)) :=
    Complex.summable_ofReal.mp (htaylor.congr_fun fun k ↦ (h_term k).symm).summable
  let μ : Measure ℝ := volume.restrict (Set.Ioi T₀)
  let f_term : ℕ → ℝ → ℝ := fun k t ↦
    y ^ k / (Nat.factorial k : ℝ) * (H t * Real.log t ^ k * t ^ (-u - 1))
  have hf_meas : ∀ k : ℕ, Measurable (f_term k) := fun k ↦ by dsimp only [f_term]; measurability
  have hf_nn : ∀ k : ℕ, ∀ᵐ t ∂μ, 0 ≤ f_term k t := fun k ↦ by
    rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with t ht
    have htT₀ : T₀ < t := ht; have ht_pos : 0 < t := by linarith
    dsimp only [f_term]
    exact mul_nonneg (by positivity)
      (mul_nonneg
        (mul_nonneg (hH_nn t htT₀.le) (pow_nonneg (Real.log_nonneg (hT₀.trans htT₀.le)) k))
        (Real.rpow_nonneg ht_pos.le _))
  have hf_int : ∀ k : ℕ, Integrable (f_term k) μ := by
    intro k; obtain ⟨K₁, _, hK₁⟩ := exists_log_pow_le_const_mul_rpow hT₀ (half_pos hr') k
    refine (hint_u.const_mul (y ^ k / (Nat.factorial k : ℝ) * K₁)).mono'
      (hf_meas k).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with t ht
    have htT₀ : T₀ < t := ht; have ht_pos : 0 < t := by linarith
    have hH_t := hH_nn t htT₀.le
    dsimp only [f_term]
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (mul_nonneg
      (mul_nonneg hH_t (pow_nonneg (Real.log_nonneg (hT₀.trans htT₀.le)) k))
      (Real.rpow_nonneg ht_pos.le _)))]
    have hu_eq : t ^ (-u - 1) * t ^ (r' / 2) = t ^ (-u₀ - 1) := by
      rw [← Real.rpow_add ht_pos]; dsimp only [u₀]; congr 1; ring
    calc y ^ k / (Nat.factorial k : ℝ) * (H t * Real.log t ^ k * t ^ (-u - 1))
        ≤ y ^ k / (Nat.factorial k : ℝ) * (H t * (K₁ * t ^ (r' / 2)) * t ^ (-u - 1)) := by
          gcongr; exact hK₁ t htT₀.le
      _ = (y ^ k / (Nat.factorial k : ℝ) * K₁) * (H t * t ^ (-u₀ - 1)) := by
          rw [← hu_eq]; ring
  have htonelli : ∫⁻ t, (∑' k : ℕ, ENNReal.ofReal (f_term k t)) ∂μ < ⊤ := by
    rw [lintegral_tsum fun k ↦ (hf_meas k).ennreal_ofReal.aemeasurable]
    have hlint_eq : ∀ k : ℕ, ∫⁻ t, ENNReal.ofReal (f_term k t) ∂μ =
        ENNReal.ofReal (y ^ k / (Nat.factorial k : ℝ) *
          ∫ t in Set.Ioi T₀, H t * Real.log t ^ k * t ^ (-u - 1)) := fun k ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hf_int k) (hf_nn k), integral_const_mul]
    simp_rw [hlint_eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by
        have hnn : 0 ≤ ∫ t in Set.Ioi T₀, H t * Real.log t ^ k * t ^ (-u - 1) := by
          refine setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
          have htT₀ : T₀ < t := ht; have ht_pos : 0 < t := by linarith
          exact mul_nonneg
            (mul_nonneg (hH_nn t htT₀.le) (pow_nonneg (Real.log_nonneg (hT₀.trans htT₀.le)) k))
            (Real.rpow_nonneg ht_pos.le _)
        positivity) hsummable_k]
    exact ENNReal.ofReal_lt_top
  have h_ae_sum : ∀ᵐ t ∂μ,
      ENNReal.ofReal (H t * t ^ (-x - 1)) ≤ ∑' k : ℕ, ENNReal.ofReal (f_term k t) := by
    rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with t ht
    have htT₀ : T₀ < t := ht; have ht_pos : 0 < t := by linarith
    have hexp : HasSum (fun k : ℕ ↦ (y * Real.log t) ^ k / (Nat.factorial k : ℝ))
        (Real.exp (y * Real.log t)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
    have hsum_t : HasSum (fun k : ℕ ↦ f_term k t) (H t * t ^ (-x - 1)) := by
      have heq_val : Real.exp (y * Real.log t) * (H t * t ^ (-u - 1)) = H t * t ^ (-x - 1) := by
        calc Real.exp (y * Real.log t) * (H t * t ^ (-u - 1))
            = H t * (Real.exp (y * Real.log t) * Real.exp (Real.log t * (-u - 1))) := by
              rw [Real.rpow_def_of_pos ht_pos]; ring
          _ = H t * Real.exp (Real.log t * (-x - 1)) := by
              rw [← Real.exp_add]; congr 2; dsimp only [x]; ring
          _ = H t * t ^ (-x - 1) := by rw [← Real.rpow_def_of_pos ht_pos]
      rw [← heq_val]
      exact (hexp.mul_right (H t * t ^ (-u - 1))).congr_fun fun k ↦ by
        dsimp only [f_term]; rw [mul_pow]; ring
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by
        dsimp only [f_term]
        exact mul_nonneg (by positivity) (mul_nonneg
          (mul_nonneg (hH_nn t htT₀.le) (pow_nonneg (Real.log_nonneg (hT₀.trans htT₀.le)) k))
          (Real.rpow_nonneg ht_pos.le _)))
      hsum_t.summable, hsum_t.tsum_eq]
  have h_nn_x : ∀ᵐ t ∂μ, 0 ≤ H t * t ^ (-x - 1) := by
    rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with t ht
    have htT₀ : T₀ < t := ht; have ht_pos : 0 < t := by linarith
    exact mul_nonneg (hH_nn t htT₀.le) (Real.rpow_nonneg ht_pos.le _)
  have hcont_x : ContinuousOn (fun t : ℝ ↦ t ^ (-x - 1)) (Set.Ioi T₀) := fun t ht ↦
    (Real.continuousAt_rpow_const t (-x - 1)
      (Or.inl (by linarith [show T₀ < t from ht] : 0 < t).ne')).continuousWithinAt
  exact ⟨hmeas.aestronglyMeasurable.mul (hcont_x.aestronglyMeasurable measurableSet_Ioi),
    (hasFiniteIntegral_iff_ofReal h_nn_x).mpr ((lintegral_mono_ae h_ae_sum).trans_lt htonelli)⟩

/-- **Landau's Mellin-integral oscillation theorem** (`main.tex:383`): let
$H : \mathbb{R} \to \mathbb{R}$ be measurable and locally integrable on $[1, \infty)$ with
$|H(t)| \le C t^{\sigma_1}$ for $t \ge 1$ ($\sigma_0 < \sigma_1$). Suppose
$R : \mathbb{C} \to \mathbb{C}$ is differentiable on an open set $V \subseteq \mathbb{C}$
containing $\{(x : \mathbb{C}) \mid \sigma_0 < x\}$ and agrees with
$\int_1^\infty H(t) t^{-s - 1}\,dt$ near $\sigma_1 + 1$. If $H(t) \ge 0$ for all sufficiently large
$t$, then $t \mapsto H(t) t^{-\sigma - 1}$ is integrable on $(1, \infty)$ for every
$\sigma > \sigma_0$, and $s \mapsto \int_1^\infty H(t) t^{-s - 1}\,dt$ is differentiable on
$\{s \in \mathbb{C} \mid \sigma_0 < \mathrm{Re}(s)\}$. -/
theorem landau_mellin_continuation
    {H : ℝ → ℝ} (hmeas : Measurable H)
    (hloc : ∀ b : ℝ, 1 ≤ b → IntegrableOn H (Set.Ioc 1 b) volume)
    {σ₀ σ₁ : ℝ} (_hσ : σ₀ < σ₁)
    (hbigO : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → |H t| ≤ C * t ^ σ₁)
    {V : Set ℂ} (hVopen : IsOpen V)
    (hVray : ∀ x : ℝ, σ₀ < x → ((x : ℝ) : ℂ) ∈ V)
    {R : ℂ → ℂ} (hRdiff : DifferentiableOn ℂ R V)
    (hReq : ∀ᶠ s in 𝓝 (((σ₁ + 1 : ℝ) : ℂ)),
      R s = ∫ t in Set.Ioi (1 : ℝ), (H t : ℂ) * (t : ℂ) ^ (-s - 1))
    (hnonneg : ∀ᶠ t in atTop, 0 ≤ H t) :
    (∀ σ : ℝ, σ₀ < σ → IntegrableOn (fun t : ℝ ↦ H t * t ^ (-σ - 1)) (Set.Ioi 1) volume) ∧
      DifferentiableOn ℂ
        (fun s : ℂ ↦ ∫ t in Set.Ioi (1 : ℝ), (H t : ℂ) * (t : ℂ) ^ (-s - 1))
        {s : ℂ | σ₀ < s.re} := by
  obtain ⟨T₀', hT₀'⟩ := Filter.eventually_atTop.mp hnonneg
  let T₀ : ℝ := max 1 T₀'
  have hT₀ : 1 ≤ T₀ := le_max_left 1 T₀'
  have hH_nn : ∀ t : ℝ, T₀ ≤ t → 0 ≤ H t := fun t ht ↦ hT₀' t ((le_max_right 1 T₀').trans ht)
  let I₀ : ℂ → ℂ := fun s ↦ ∫ t in Set.Ioc 1 T₀, (H t : ℂ) * (t : ℂ) ^ (-s - 1)
  let M_tail : ℂ → ℂ := fun s ↦ ∫ t in Set.Ioi T₀, (H t : ℂ) * (t : ℂ) ^ (-s - 1)
  let R₀ : ℂ → ℂ := fun s ↦ R s - I₀ s
  have hI₀_diff : Differentiable ℂ I₀ := differentiable_mellin_Ioc hmeas hT₀ (hloc T₀ hT₀)
  have hR₀_diff : DifferentiableOn ℂ R₀ V := hRdiff.sub hI₀_diff.differentiableOn
  have hsplit_int : ∀ s : ℂ,
      IntegrableOn (fun t : ℝ ↦ (H t : ℂ) * (t : ℂ) ^ (-s - 1)) (Set.Ioi 1) volume →
      (∫ t in Set.Ioi (1 : ℝ), (H t : ℂ) * (t : ℂ) ^ (-s - 1)) = I₀ s + M_tail s := fun s hint ↦ by
    have hunion : Set.Ioc 1 T₀ ∪ Set.Ioi T₀ = Set.Ioi 1 := Set.Ioc_union_Ioi_eq_Ioi hT₀
    rw [← hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set (hunion ▸ Set.subset_union_left))
      (hint.mono_set (hunion ▸ Set.subset_union_right))]
  have h_tail_of_bigO : ∀ {u : ℝ}, σ₁ < u →
      IntegrableOn (fun t : ℝ ↦ H t * t ^ (-u - 1)) (Set.Ioi T₀) volume := fun {u} hu ↦ by
    obtain ⟨C, _, hbd⟩ := hbigO
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : σ₁ - u - 1 < -1)
      (by linarith : 0 < T₀)).const_mul C).mono'
      (Measurable.aestronglyMeasurable (by measurability)) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with t ht
    have htT₀ : T₀ < t := ht; have ht_pos : 0 < t := by linarith
    rw [Real.norm_of_nonneg (mul_nonneg (hH_nn t htT₀.le) (Real.rpow_nonneg ht_pos.le _))]
    calc H t * t ^ (-u - 1) ≤ |H t| * t ^ (-u - 1) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg ht_pos.le _)
      _ ≤ (C * t ^ σ₁) * t ^ (-u - 1) :=
          mul_le_mul_of_nonneg_right (hbd t (hT₀.trans htT₀.le)) (Real.rpow_nonneg ht_pos.le _)
      _ = C * t ^ (σ₁ - u - 1) := by rw [mul_assoc, ← Real.rpow_add ht_pos]; congr 2; ring
  have hM_tail_diff : ∀ {u : ℝ},
      IntegrableOn (fun t : ℝ ↦ H t * t ^ (-u - 1)) (Set.Ioi T₀) volume →
      ∀ {z : ℂ}, u < z.re → DifferentiableAt ℂ M_tail z := fun {u} hint_u {z} hz ↦
    ((hasDerivAt_mellin_Ioi hmeas hT₀ hint_u hH_nn hz 0).differentiableAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦
        setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp)
  have hstep_int : ∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun t : ℝ ↦ H t * t ^ (-σ - 1)) (Set.Ioi T₀) volume := by
    intro σ hσ₀; let c : ℝ := σ₁ + 1
    by_cases hσc : c ≤ σ
    · exact h_tail_of_bigO (by dsimp only [c] at hσc; linarith)
    · push Not at hσc
      obtain ⟨r, hr_pos, hr_thick⟩ :=
        (isCompact_Icc.image Complex.continuous_ofReal).exists_thickening_subset_open hVopen
          (by rintro _ ⟨x, hx, rfl⟩; exact hVray x (lt_of_lt_of_le hσ₀ hx.1) :
            Complex.ofReal '' Set.Icc σ c ⊆ V)
      let r' : ℝ := min r 1; have hr'_pos : 0 < r' := lt_min hr_pos zero_lt_one
      have hball_sub : ∀ x ∈ Set.Icc σ c, Metric.ball ((x : ℝ) : ℂ) r' ⊆ V := fun x hx s hs ↦
        hr_thick (Metric.mem_thickening_iff.mpr ⟨(x : ℂ), ⟨x, hx, rfl⟩,
          by simpa [dist_comm] using Metric.ball_subset_ball (min_le_left r 1) hs⟩)
      let N : ℕ := ⌊2 * (c - σ) / r'⌋₊ + 1
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      let h : ℝ := (c - σ) / (N : ℝ); have hh_pos : 0 < h := div_pos (by linarith) hN_pos
      have hh_lt : h < r' / 2 := by
        dsimp only [h]; rw [div_lt_iff₀ hN_pos]
        have h1 : 2 * (c - σ) / r' < (N : ℝ) := by
          dsimp only [N]; push_cast; exact Nat.lt_floor_add_one _
        linarith [(div_lt_iff₀ hr'_pos).mp h1]
      let x_seq : ℕ → ℝ := fun j ↦ c - (j : ℝ) * h
      have hx_mem : ∀ j ≤ N, x_seq j ∈ Set.Icc σ c := fun j hj ↦ by
        dsimp only [x_seq]; refine ⟨?_, by linarith [show 0 ≤ (j : ℝ) * h by positivity]⟩
        have hjN : (j : ℝ) * h ≤ (N : ℝ) * h :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hh_pos.le
        have hNh : (N : ℝ) * h = c - σ := mul_div_cancel₀ _ hN_pos.ne'; linarith
      have h_ball_eq : ∀ {u w : ℝ}, u ∈ Set.Icc σ c →
          IntegrableOn (fun t : ℝ ↦ H t * t ^ (-(u - r' / 2) - 1)) (Set.Ioi T₀) volume →
          ((w : ℝ) : ℂ) ∈ Metric.ball ((u : ℝ) : ℂ) (r' / 2) →
          R₀ =ᶠ[𝓝 ((w : ℝ) : ℂ)] M_tail →
          Set.EqOn R₀ M_tail (Metric.ball ((u : ℝ) : ℂ) (r' / 2)) := by
        intro u w hu hint_u hw_mem hev
        have hM_an : AnalyticOnNhd ℂ M_tail (Metric.ball ((u : ℝ) : ℂ) (r' / 2)) := by
          refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) Metric.isOpen_ball
          have hdist_lt : ‖z - ((u : ℝ) : ℂ)‖ < r' / 2 := by simpa [dist_eq_norm] using hz
          have hre_norm : |z.re - u| ≤ ‖z - ((u : ℝ) : ℂ)‖ := by
            simpa using Complex.abs_re_le_norm (z - ((u : ℝ) : ℂ))
          exact (hM_tail_diff hint_u
            (by linarith [(abs_lt.mp (hre_norm.trans_lt hdist_lt)).1])).differentiableWithinAt
        have hR₀_an : AnalyticOnNhd ℂ R₀ (Metric.ball ((u : ℝ) : ℂ) (r' / 2)) :=
          (hR₀_diff.mono ((Metric.ball_subset_ball (by linarith)).trans
            (hball_sub u hu))).analyticOnNhd Metric.isOpen_ball
        exact hR₀_an.eqOn_of_preconnected_of_frequently_eq hM_an
          (convex_ball _ _).isPreconnected hw_mem (hev.filter_mono nhdsWithin_le_nhds).frequently
      have hind : ∀ j ≤ N,
          IntegrableOn (fun t : ℝ ↦ H t * t ^ (-(x_seq j - r' / 2) - 1)) (Set.Ioi T₀) volume ∧
          Set.EqOn R₀ M_tail (Metric.ball ((x_seq j : ℝ) : ℂ) (r' / 2)) := by
        intro j; induction j with
        | zero =>
          intro _; have hx0 : x_seq 0 = c := by dsimp only [x_seq]; simp
          have hint0 : IntegrableOn (fun t : ℝ ↦ H t * t ^ (-(x_seq 0 - r' / 2) - 1))
              (Set.Ioi T₀) volume := by
            rw [hx0]; exact h_tail_of_bigO (by dsimp only [c]; linarith [min_le_right r 1])
          have hev0 : R₀ =ᶠ[𝓝 ((x_seq 0 : ℝ) : ℂ)] M_tail := by
            have hopen : IsOpen {z : ℂ | σ₁ < z.re} :=
              isOpen_lt continuous_const Complex.continuous_re
            rw [hx0]; dsimp only [c]
            filter_upwards [hReq, hopen.mem_nhds (by simp : σ₁ < (((σ₁ + 1 : ℝ) : ℂ)).re)] with
              z hz hz_re
            have hint_z : IntegrableOn (fun t : ℝ ↦ (H t : ℂ) * (t : ℂ) ^ (-z - 1))
                (Set.Ioi 1) volume := by
              simpa using integrableOn_mellin_of_isBigO hmeas hbigO hz_re 0
            dsimp only [R₀]; rw [hz, hsplit_int z hint_z]; ring
          exact ⟨hint0, h_ball_eq (hx_mem 0 (Nat.zero_le N)) hint0
            (Metric.mem_ball_self (half_pos hr'_pos)) hev0⟩
        | succ j ih =>
          intro hj1; obtain ⟨hint_j, heq_j⟩ := ih (Nat.le_of_succ_le hj1)
          have h_step_eq : x_seq j - (h + r' / 2) = x_seq (j + 1) - r' / 2 := by
            dsimp only [x_seq]; push_cast; ring
          have hint_j1 : IntegrableOn
              (fun t : ℝ ↦ H t * t ^ (-(x_seq (j + 1) - r' / 2) - 1)) (Set.Ioi T₀) volume := by
            rw [← h_step_eq]
            exact landau_taylor_step hmeas hT₀ hr'_pos (by linarith) (by linarith) hH_nn
              (hR₀_diff.mono (hball_sub (x_seq j) (hx_mem j (Nat.le_of_succ_le hj1))))
              hint_j heq_j
          have hxj_mem_ball :
              ((x_seq j : ℝ) : ℂ) ∈ Metric.ball ((x_seq (j + 1) : ℝ) : ℂ) (r' / 2) := by
            rw [Metric.mem_ball, Complex.isometry_ofReal.dist_eq, Real.dist_eq,
              show x_seq j - x_seq (j + 1) = h by dsimp only [x_seq]; push_cast; ring,
              abs_of_pos hh_pos]
            exact hh_lt
          exact ⟨hint_j1, h_ball_eq (hx_mem (j + 1) hj1) hint_j1 hxj_mem_ball
            (Filter.eventuallyEq_of_mem
              (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hr'_pos))) heq_j)⟩
      obtain ⟨hint_N, _⟩ := hind N le_rfl
      have hxN : x_seq N = σ := by dsimp only [x_seq, h]; rw [mul_div_cancel₀ _ hN_pos.ne']; ring
      rw [hxN] at hint_N
      refine hint_N.mono' (Measurable.aestronglyMeasurable (by measurability)) ?_
      rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with t ht
      have htT₀ : T₀ < t := ht; have ht_pos : 0 < t := by linarith
      have hH_nn_t : 0 ≤ H t := hH_nn t htT₀.le
      rw [Real.norm_of_nonneg (mul_nonneg hH_nn_t (Real.rpow_nonneg ht_pos.le _))]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (hT₀.trans htT₀.le) (by linarith)) hH_nn_t
  have hint_all : ∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun t : ℝ ↦ H t * t ^ (-σ - 1)) (Set.Ioi 1) volume := fun σ hσ₀ ↦ by
    have h1 : IntegrableOn (fun t : ℝ ↦ H t * t ^ (-σ - 1)) (Set.Ioc 1 T₀) volume := by
      refine (integrableOn_Ioc_abs_mul_rpow hmeas T₀ (hloc T₀ hT₀) (-σ - 1)).mono'
        (Measurable.aestronglyMeasurable (by measurability)) ?_
      rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith [ht.1]) _)]
    rw [← Set.Ioc_union_Ioi_eq_Ioi hT₀]; exact h1.union (hstep_int σ hσ₀)
  refine ⟨hint_all, fun s hs ↦ ?_⟩
  let u : ℝ := (σ₀ + s.re) / 2
  have hu_gt : σ₀ < u := by dsimp only [u]; linarith [show σ₀ < s.re from hs]
  have hu_lt : u < s.re := by dsimp only [u]; linarith [show σ₀ < s.re from hs]
  have h_split_fn : (fun z : ℂ ↦ ∫ t in Set.Ioi (1 : ℝ), (H t : ℂ) * (t : ℂ) ^ (-z - 1)) =ᶠ[𝓝 s]
      fun z : ℂ ↦ I₀ z + M_tail z := by
    have hopen : IsOpen {z : ℂ | u < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hu_lt] with z hz
    have hint_z : IntegrableOn (fun t : ℝ ↦ (H t : ℂ) * (t : ℂ) ^ (-z - 1)) (Set.Ioi 1) volume := by
      have hdom : IntegrableOn (fun t : ℝ ↦ |H t| * t ^ (-u - 1)) (Set.Ioi 1) volume := by
        rw [← Set.Ioc_union_Ioi_eq_Ioi hT₀]
        exact (integrableOn_Ioc_abs_mul_rpow hmeas T₀ (hloc T₀ hT₀) (-u - 1)).union
          ((hstep_int u hu_gt).congr_fun
            (fun t ht ↦ by rw [abs_of_nonneg (hH_nn t ht.le)]) measurableSet_Ioi)
      refine hdom.mono' (by simpa only [pow_zero, mul_one] using
        aestronglyMeasurable_mellin_term hmeas zero_le_one z 0) ?_
      rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with t ht
      have h1 := norm_mellin_term_of_pos H (le_of_lt ht) z 0; simp only [pow_zero, mul_one] at h1
      have hz_re : u < z.re := hz
      rw [h1]; exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) (by linarith)) (abs_nonneg _)
    exact hsplit_int z hint_z
  exact ((hM_tail_diff (hstep_int u hu_gt) hu_lt).add (hI₀_diff s) |>.congr_of_eventuallyEq
    (h_split_fn.trans (Filter.Eventually.of_forall fun _ ↦ add_comm _ _))).differentiableWithinAt

/-! ### 2. Mellin Transform Identities (`main.tex:362–373`) -/

/-- Prime-power Dirichlet series $\log \zeta(w) = \sum_{n \ge 2} \frac{\Lambda(n)}{\log n} n^{-w}$
for $\mathrm{Re}(w) > 1$, abbreviated from the canonical `Complex.logRiemannZeta`. -/
noncomputable abbrev logZetaSeries (w : ℂ) : ℂ := Complex.logRiemannZeta w

/-- Definitional unfolding of `logZetaSeries`. -/
lemma logZetaSeries_def (w : ℂ) :
    logZetaSeries w = LSeries (fun n : ℕ ↦ ((Λ n / Real.log n : ℝ) : ℂ)) w := by
  dsimp only [logZetaSeries]
  rw [Complex.logRiemannZeta_def]
  congr 1 with n
  exact (Complex.ofReal_div _ _).symm

/-- For $\mathrm{Re}(w) > 1$, $\exp(\mathrm{logZetaSeries}(w)) = \zeta(w)$. -/
theorem exp_logZetaSeries {w : ℂ} (hw : 1 < w.re) :
    Complex.exp (logZetaSeries w) = riemannZeta w :=
  Complex.exp_logRiemannZeta hw

/-- For $\mathrm{Re}(w) > 1$, $\mathrm{logZetaSeries}$ is differentiable with derivative
$\zeta'(w) / \zeta(w) = \mathrm{logDeriv}\ \zeta(w)$. -/
theorem hasDerivAt_logZetaSeries {w : ℂ} (hw : 1 < w.re) :
    HasDerivAt logZetaSeries (logDeriv riemannZeta w) w := by
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableAt ℂ logZetaSeries w :=
    (Complex.differentiableOn_logRiemannZeta w hw).differentiableAt (hopen.mem_nhds hw)
  have hev : (fun z : ℂ ↦ Complex.exp (logZetaSeries z)) =ᶠ[𝓝 w] riemannZeta :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds hw) fun z hz ↦ exp_logZetaSeries hz
  have hd_exp := (Complex.hasDerivAt_exp (logZetaSeries w)).comp w hdiff.hasDerivAt
  have hw1 : w ≠ 1 := fun h ↦ by rw [h, one_re] at hw; linarith
  have h_eq := (hd_exp.congr_of_eventuallyEq hev.symm).unique
    (differentiableAt_riemannZeta hw1).hasDerivAt
  rw [exp_logZetaSeries hw] at h_eq
  have hζ_ne : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re hw.le
  have hderiv_eq : deriv logZetaSeries w = logDeriv riemannZeta w := by
    rw [logDeriv_apply, eq_div_iff hζ_ne, mul_comm]; exact h_eq
  exact hderiv_eq ▸ hdiff.hasDerivAt

private lemma integrableOn_Ioi_indicator_cpow (c : ℝ) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn ((Set.Ici c).indicator (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1))) (Set.Ioi 1) volume :=
  (integrableOn_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one).indicator measurableSet_Ici

private lemma setIntegral_Ioi_indicator_cpow {c : ℝ} (hc1 : 1 ≤ c) {s : ℂ} (hs : 0 < s.re) :
    (∫ t in Set.Ioi (1 : ℝ),
      (Set.Ici c).indicator (fun u : ℝ ↦ (u : ℂ) ^ (-s - 1)) t) =
      (c : ℂ) ^ (-s) / s := by
  have hae : Set.Ioi (1 : ℝ) ∩ Set.Ici c =ᵐ[volume] Set.Ioi c := by
    rcases eq_or_lt_of_le hc1 with rfl | hgt
    · rw [Set.inter_eq_left.mpr Set.Ioi_subset_Ici_self]
    · rw [Set.inter_eq_right.mpr (Set.Ici_subset_Ioi.mpr hgt)]; exact Ioi_ae_eq_Ici.symm
  rw [setIntegral_indicator measurableSet_Ici, setIntegral_congr_set hae,
    integral_Ioi_cpow_of_lt (by simp; linarith) (by linarith : 0 < c), show -s - 1 + 1 = -s by ring]
  have hs_ne : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hs; linarith
  field_simp [hs_ne]

private lemma mellin_sum_indicator {a b : ℕ → ℝ} (ha0 : a 0 = 0) (ha1 : a 1 = 0)
    (ha_nn : ∀ n : ℕ, 0 ≤ a n) (hb_ge1 : ∀ n : ℕ, 2 ≤ n → 1 ≤ b n)
    (hb_tendsto : Tendsto b atTop atTop) {s : ℂ} (hs : 0 < s.re)
    (hsum : Summable (fun n : ℕ ↦ a n * (b n) ^ (-s.re))) :
    (∫ t in Set.Ioi (1 : ℝ),
      ((∑' n : ℕ, if b n ≤ t then a n else 0 : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) =
      (∑' n : ℕ, (a n : ℂ) * (b n : ℂ) ^ (-s)) / s := by
  let g : ℕ → ℝ → ℂ := fun n t ↦
    ((Set.Ici (b n)).indicator (fun _ ↦ (a n : ℂ)) t) * (t : ℂ) ^ (-s - 1)
  have hg_eq : ∀ n t, g n t = (a n : ℂ) *
      ((Set.Ici (b n)).indicator (fun u : ℝ ↦ (u : ℂ) ^ (-s - 1)) t) := fun n t ↦ by
    dsimp only [g, Set.indicator]; split_ifs <;> ring
  have hg_meas : ∀ n : ℕ, AEStronglyMeasurable (g n) (volume.restrict (Set.Ioi 1)) := fun n ↦
    ((integrableOn_Ioi_indicator_cpow (b n) hs).const_mul (a n : ℂ)).aestronglyMeasurable.congr
      (Filter.Eventually.of_forall fun t ↦ (hg_eq n t).symm)
  have hg_int_eq : ∀ n : ℕ, ∫ t in Set.Ioi (1 : ℝ), g n t = (a n : ℂ) * (b n : ℂ) ^ (-s) / s := by
    intro n; rcases lt_or_ge n 2 with hn2 | hn2
    · interval_cases n <;> simp [hg_eq, ha0, ha1]
    · simp_rw [hg_eq n]
      rw [integral_const_mul, setIntegral_Ioi_indicator_cpow (hb_ge1 n hn2) hs, mul_div_assoc]
  have hlint_lt : (∑' n : ℕ, ∫⁻ t in Set.Ioi (1 : ℝ), ‖g n t‖ₑ) < ⊤ := by
    have hterm : ∀ n : ℕ, ∫⁻ t in Set.Ioi (1 : ℝ), ‖g n t‖ₑ =
        ENNReal.ofReal (a n * (b n) ^ (-s.re) / s.re) := by
      intro n; rcases lt_or_ge n 2 with hn2 | hn2
      · interval_cases n <;> simp [hg_eq, ha0, ha1]
      · have hb1 := hb_ge1 n hn2
        have hint_r : IntegrableOn
            ((Set.Ici (b n)).indicator (fun u : ℝ ↦ a n * u ^ (-s.re - 1))) (Set.Ioi 1) volume :=
          ((integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) zero_lt_one).const_mul
            (a n)).indicator measurableSet_Ici
        have hae : Set.Ioi (1 : ℝ) ∩ Set.Ici (b n) =ᵐ[volume] Set.Ioi (b n) := by
          rcases eq_or_lt_of_le hb1 with h1 | hgt
          · rw [← h1, Set.inter_eq_left.mpr Set.Ioi_subset_Ici_self]
          · rw [Set.inter_eq_right.mpr (Set.Ici_subset_Ioi.mpr hgt)]; exact Ioi_ae_eq_Ici.symm
        have hval : (∫ t in Set.Ioi (1 : ℝ),
            (Set.Ici (b n)).indicator (fun u : ℝ ↦ a n * u ^ (-s.re - 1)) t) =
            a n * (b n) ^ (-s.re) / s.re := by
          rw [setIntegral_indicator measurableSet_Ici, setIntegral_congr_set hae,
            integral_const_mul,
            integral_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) (by linarith),
            show -s.re - 1 + 1 = -s.re by ring]; field_simp [hs.ne']
        rw [← hval, ofReal_integral_eq_lintegral_ofReal hint_r
          (Filter.Eventually.of_forall fun t ↦ Set.indicator_nonneg
            (fun u (hu : b n ≤ u) ↦
              mul_nonneg (ha_nn n) (Real.rpow_nonneg (by linarith) _)) t)]
        refine lintegral_congr_ae ?_
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]; filter_upwards with t ht
        rw [hg_eq n t, ← ofReal_norm, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (ha_nn n), ENNReal.ofReal_mul (ha_nn n)]
        dsimp only [Set.indicator]; split_ifs
        · rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht),
            show (-s - 1).re = -s.re - 1 by simp, ← ENNReal.ofReal_mul (ha_nn n)]
        · simp
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by
        rcases lt_or_ge n 2 with hn2 | hn2
        · interval_cases n <;> simp [ha0, ha1]
        · exact div_nonneg
            (mul_nonneg (ha_nn n) (Real.rpow_nonneg (by linarith [hb_ge1 n hn2]) _)) hs.le)
      (hsum.div_const s.re)]
    exact ENNReal.ofReal_lt_top
  have htsum_pt : ∀ t : ℝ, 1 < t →
      ((∑' n : ℕ, if b n ≤ t then a n else 0 : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) =
        ∑' n : ℕ, g n t := by
    intro t _
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hb_tendsto.eventually_gt_atTop t)
    have hfin : Summable (fun n : ℕ ↦ if b n ≤ t then a n else 0) :=
      summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ by
        simp only [Finset.mem_range, not_lt] at hn; simp [not_le.mpr (hN n hn)]
    rw [Complex.ofReal_tsum, ← tsum_mul_right]; refine tsum_congr fun n ↦ ?_
    by_cases hbt : b n ≤ t <;> simp [g, Set.indicator, hbt]
  rw [setIntegral_congr_fun measurableSet_Ioi htsum_pt,
    MeasureTheory.integral_tsum hg_meas hlint_lt.ne]
  simp_rw [hg_int_eq, tsum_div_const]

private lemma mellin_primePowerCountingPow_comp {k c : ℝ} (hk : 0 ≤ k) (hc : 0 < c)
    {s : ℂ} (hs : (k + 1) / c < s.re) :
    (∫ t in Set.Ioi (1 : ℝ),
      (primePowerCountingPow k (t ^ (1 / c)) : ℂ) * (t : ℂ) ^ (-s - 1)) =
      logZetaSeries ((c : ℂ) * s - (k : ℂ)) / s := by
  have hs_pos : 0 < s.re := lt_trans (by positivity) hs
  let a : ℕ → ℝ := fun n ↦ Λ n * (n : ℝ) ^ k / Real.log n
  let b : ℕ → ℝ := fun n ↦ (n : ℝ) ^ c
  have ha0 : a 0 = 0 := by simp [a]
  have ha1 : a 1 = 0 := by simp [a]
  have ha_nn : ∀ n : ℕ, 0 ≤ a n := fun n ↦ by
    rcases lt_or_ge n 2 with hn2 | hn2
    · interval_cases n <;> simp [a]
    · exact div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
        (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).le
  have hsum : Summable (fun n : ℕ ↦ a n * (b n) ^ (-s.re)) := by
    have hgt1 : 1 < c * s.re - k := by
      rw [lt_sub_iff_add_lt]; have := (div_lt_iff₀ hc).mp hs; linarith
    refine (Real.summable_nat_rpow_inv.mpr hgt1).of_nonneg_of_le
      (fun n ↦ mul_nonneg (ha_nn n) (by positivity)) fun n ↦ ?_
    rcases lt_or_ge n 2 with hn2 | hn2
    · interval_cases n
      · simpa [a] using Real.rpow_nonneg le_rfl _
      · simp [a]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hbpow : (b n) ^ (-s.re) = (n : ℝ) ^ (-(c * s.re)) := by
        dsimp only [b]; rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
      rw [hbpow]
      calc a n * (n : ℝ) ^ (-(c * s.re))
          = (Λ n / Real.log n) * (n : ℝ) ^ k * (n : ℝ) ^ (-(c * s.re)) := by dsimp only [a]; ring
        _ ≤ 1 * (n : ℝ) ^ k * (n : ℝ) ^ (-(c * s.re)) := by
            gcongr; exact (div_le_one hlog).mpr ArithmeticFunction.vonMangoldt_le_log
        _ = ((n : ℝ) ^ (c * s.re - k))⁻¹ := by
            rw [one_mul, ← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]; congr 2; ring
  have h_eq_fn : ∀ t ∈ Set.Ioi (1 : ℝ),
      (primePowerCountingPow k (t ^ (1 / c)) : ℂ) * (t : ℂ) ^ (-s - 1) =
      ((∑' n : ℕ, if b n ≤ t then a n else 0 : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) := by
    intro t ht; have ht_pos : 0 < t := zero_lt_one.trans ht; congr 2
    have hsum_eq : (∑' n : ℕ, if b n ≤ t then a n else 0) =
        ∑ n ∈ Finset.Icc 2 ⌊t ^ (1 / c)⌋₊, a n := by
      rw [tsum_eq_sum]
      · refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hfl : (n : ℝ) ≤ t ^ (1 / c) :=
          (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hn).2
        have hle : b n ≤ t := by
          dsimp only [b]
          calc (n : ℝ) ^ c ≤ (t ^ (1 / c)) ^ c :=
                Real.rpow_le_rpow (Nat.cast_nonneg n) hfl hc.le
            _ = t ^ ((1 / c) * c) := by rw [← Real.rpow_mul ht_pos.le]
            _ = t := by rw [one_div_mul_cancel hc.ne', Real.rpow_one]
        simp [hle]
      · intro n hn; simp only [Finset.mem_Icc, not_and, not_le] at hn
        rcases lt_or_ge n 2 with hn2 | hn2
        · interval_cases n <;> simp [a]
        · have hgt : t < b n := by
            dsimp only [b]
            have hfl : t ^ (1 / c) < (n : ℝ) := (Nat.floor_lt (by positivity)).mp (hn hn2)
            calc t = t ^ ((1 / c) * c) := by rw [one_div_mul_cancel hc.ne', Real.rpow_one]
              _ = (t ^ (1 / c)) ^ c := by rw [Real.rpow_mul ht_pos.le]
              _ < (n : ℝ) ^ c := Real.rpow_lt_rpow (by positivity) hfl hc
          simp [not_le.mpr hgt]
    rw [primePowerCountingPow_def, hsum_eq]
  rw [setIntegral_congr_fun measurableSet_Ioi h_eq_fn,
    mellin_sum_indicator ha0 ha1 ha_nn
      (fun n hn ↦ Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) hc.le)
      ((tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop) hs_pos hsum]
  congr 1; rw [logZetaSeries_def]; unfold LSeries; refine tsum_congr fun n ↦ ?_
  rcases lt_or_ge n 2 with hn2 | hn2
  · interval_cases n <;> simp [a, LSeries.term]
  · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    simp only [LSeries.term_of_ne_zero (show n ≠ 0 by omega), a]; push_cast
    rw [Complex.ofReal_cpow hn_pos.le, ← Complex.cpow_mul_ofReal_nonneg hn_pos.le c (-s),
      Complex.ofReal_natCast, div_mul_eq_mul_div, mul_assoc (Λ n : ℂ), ← Complex.cpow_add _ _ hn0,
      show (k : ℂ) + (c : ℂ) * (-s) = -((c : ℂ) * s - (k : ℂ)) by ring,
      Complex.cpow_neg, div_eq_mul_inv, div_eq_mul_inv]
    ring

/-- **Mellin transform of $\Pi_k(t)$** (`main.tex:368–370`): for $k \ge 0$ and
$\mathrm{Re}(s) > k + 1$,
$$\int_1^\infty \Pi_k(t) t^{-s - 1}\,dt = \frac{\mathrm{logZetaSeries}(s - k)}{s}.$$ -/
theorem mellin_primePowerCountingPow {k : ℝ} (hk : 0 ≤ k) {s : ℂ} (hs : k + 1 < s.re) :
    (∫ t in Set.Ioi (1 : ℝ), (primePowerCountingPow k t : ℂ) * (t : ℂ) ^ (-s - 1)) =
      logZetaSeries (s - (k : ℂ)) / s := by
  simpa using mellin_primePowerCountingPow_comp hk zero_lt_one (by simpa using hs)

/-- **Mellin transform of $\Pi_0(t^{k+1})$** (`main.tex:370–372`): for $k > 0$ and
$\mathrm{Re}(s) > k + 1$,
$$\int_1^\infty \Pi_0(t^{k+1}) t^{-s - 1}\,dt =
  \frac{\mathrm{logZetaSeries}(s / (k + 1))}{s}.$$ -/
theorem mellin_primePowerCountingPow_rpow {k : ℝ} (hk : 0 < k) {s : ℂ} (hs : k + 1 < s.re) :
    (∫ t in Set.Ioi (1 : ℝ),
      (primePowerCountingPow 0 (t ^ (k + 1)) : ℂ) * (t : ℂ) ^ (-s - 1)) =
      logZetaSeries (s / ((k + 1 : ℝ) : ℂ)) / s := by
  have hk1 : 0 < k + 1 := by linarith
  have h := mellin_primePowerCountingPow_comp le_rfl (c := 1 / (k + 1)) (by positivity)
    (by rw [one_div, zero_add, div_inv_eq_mul, one_mul]; linarith)
  simpa [one_div, div_eq_inv_mul] using h

/-- Trivial power bound $|\Pi_k(t)| \le t^{k+1}$ for $k \ge 0$ and $t \ge 1$. -/
lemma abs_primePowerCountingPow_le_rpow {k : ℝ} (hk : 0 ≤ k) {t : ℝ} (ht : 1 ≤ t) :
    |primePowerCountingPow k t| ≤ t ^ (k + 1) := by
  rw [abs_of_nonneg (primePowerCountingPow_nonneg k t)]
  rcases lt_or_ge t 2 with ht2 | ht2
  · rw [primePowerCountingPow_of_lt_two ht2]; positivity
  · have ht_pos : 0 < t := by linarith
    calc primePowerCountingPow k t
        ≤ ∑ n ∈ Finset.Icc 2 ⌊t⌋₊, (n : ℝ) ^ k := by
          rw [primePowerCountingPow_def]; refine Finset.sum_le_sum fun n hn ↦ ?_
          have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos
            (by exact_mod_cast (show 1 < n by have := (Finset.mem_Icc.mp hn).1; omega))
          rw [div_le_iff₀ hlogn]
          calc Λ n * (n : ℝ) ^ k ≤ Real.log (n : ℝ) * (n : ℝ) ^ k := by
                gcongr; exact ArithmeticFunction.vonMangoldt_le_log
            _ = (n : ℝ) ^ k * Real.log (n : ℝ) := mul_comm _ _
      _ ≤ (⌊t⌋₊ : ℝ) * t ^ k := by
          calc ∑ n ∈ Finset.Icc 2 ⌊t⌋₊, (n : ℝ) ^ k
              ≤ ∑ _ ∈ Finset.Icc 2 ⌊t⌋₊, t ^ k := Finset.sum_le_sum fun n hn ↦
                Real.rpow_le_rpow (Nat.cast_nonneg n)
                  ((Nat.le_floor_iff ht_pos.le).mp (Finset.mem_Icc.mp hn).2) hk
            _ = ((Finset.Icc 2 ⌊t⌋₊).card : ℝ) * t ^ k := by simp
            _ ≤ (⌊t⌋₊ : ℝ) * t ^ k := by
                gcongr; exact_mod_cast (by simp : (Finset.Icc 2 ⌊t⌋₊).card ≤ ⌊t⌋₊)
      _ ≤ t * t ^ k := by gcongr; exact Nat.floor_le ht_pos.le
      _ = t ^ (k + 1) := by rw [Real.rpow_add ht_pos, Real.rpow_one]; ring

/-- **Mellin transform of $\Pi_k(t) - \Pi_0(t^{k+1})$** (`main.tex:368–370`): for $k > 0$ and
$\mathrm{Re}(s) > k + 1$,
$$\int_1^\infty (\Pi_k(t) - \Pi_0(t^{k+1})) t^{-s - 1}\,dt =
  \frac{\mathrm{logZetaSeries}(s - k) - \mathrm{logZetaSeries}(s / (k + 1))}{s}.$$ -/
theorem mellin_primePowerCountingPow_sub {k : ℝ} (hk : 0 < k) {s : ℂ} (hs : k + 1 < s.re) :
    (∫ t in Set.Ioi (1 : ℝ),
      ((primePowerCountingPow k t - primePowerCountingPow 0 (t ^ (k + 1)) : ℝ) : ℂ) *
        (t : ℂ) ^ (-s - 1)) =
      (logZetaSeries (s - (k : ℂ)) - logZetaSeries (s / ((k + 1 : ℝ) : ℂ))) / s := by
  have hk1 : 0 < k + 1 := by linarith
  have hbig1 : ∃ C > 0, ∀ t : ℝ, 1 ≤ t → |primePowerCountingPow k t| ≤ C * t ^ (k + 1) :=
    ⟨1, zero_lt_one, fun t ht ↦ by simpa using abs_primePowerCountingPow_le_rpow hk.le ht⟩
  have hbig2 : ∃ C > 0, ∀ t : ℝ, 1 ≤ t →
      |primePowerCountingPow 0 (t ^ (k + 1))| ≤ C * t ^ (k + 1) :=
    ⟨1, zero_lt_one, fun t ht ↦ by
      simpa using abs_primePowerCountingPow_le_rpow le_rfl (Real.one_le_rpow ht hk1.le)⟩
  have hm1 : Measurable (primePowerCountingPow k) := (primePowerCountingPow_mono_right k).measurable
  have hm2 : Measurable (fun t : ℝ ↦ primePowerCountingPow 0 (t ^ (k + 1))) :=
    (primePowerCountingPow_mono_right 0).measurable.comp (Measurable.pow_const measurable_id _)
  have hint1 : IntegrableOn (fun t : ℝ ↦ (primePowerCountingPow k t : ℂ) * (t : ℂ) ^ (-s - 1))
      (Set.Ioi 1) volume := by simpa using integrableOn_mellin_of_isBigO hm1 hbig1 hs 0
  have hint2 : IntegrableOn
      (fun t : ℝ ↦ (primePowerCountingPow 0 (t ^ (k + 1)) : ℂ) * (t : ℂ) ^ (-s - 1))
      (Set.Ioi 1) volume := by simpa using integrableOn_mellin_of_isBigO hm2 hbig2 hs 0
  have hcongr : (∫ t in Set.Ioi (1 : ℝ),
      ((primePowerCountingPow k t - primePowerCountingPow 0 (t ^ (k + 1)) : ℝ) : ℂ) *
        (t : ℂ) ^ (-s - 1)) =
      ∫ t in Set.Ioi (1 : ℝ),
        ((primePowerCountingPow k t : ℂ) * (t : ℂ) ^ (-s - 1) -
          (primePowerCountingPow 0 (t ^ (k + 1)) : ℂ) * (t : ℂ) ^ (-s - 1)) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by push_cast; ring
  rw [hcongr, integral_sub hint1 hint2, mellin_primePowerCountingPow hk.le hs,
    mellin_primePowerCountingPow_rpow hk hs, sub_div]

/-- Fubini integration-by-parts identity for Mellin transforms of cumulative integrals
$\int_a^t g(u)\,du$ on $(a, \infty)$ for $a \ge 1$. -/
lemma fubini_mellin_integral_Ioc {a : ℝ} (ha : 1 ≤ a) {g : ℝ → ℝ} (hmeas : Measurable g)
    {C_g σ₁ : ℝ} (_hC_g : 0 < C_g) (hσ₁ : 0 ≤ σ₁)
    (hbd : ∀ u : ℝ, a ≤ u → |g u| ≤ C_g * u ^ σ₁)
    {s : ℂ} (hs : σ₁ < s.re) :
    (∫ t in Set.Ioi a, ((∫ u in Set.Ioc a t, g u : ℝ) : ℂ) * (t : ℂ) ^ (-s - 2)) =
      (∫ u in Set.Ioi a, (g u : ℂ) * (u : ℂ) ^ (-s - 1)) / (s + 1) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi a)
  let F : ℝ × ℝ → ℂ := fun p ↦
    (Set.Ioi p.1).indicator (fun t : ℝ ↦ (g p.1 : ℂ) * (t : ℂ) ^ (-s - 2)) p.2
  have ha_pos : 0 < a := by linarith
  have hs1 : 0 < (s + 1).re := by simp; linarith
  have hs1_ne : s + 1 ≠ 0 := fun h ↦ by rw [h, zero_re] at hs1; linarith
  have hF_meas : AEStronglyMeasurable F (μ.prod μ) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
      (isOpen_lt continuous_fst continuous_snd).measurableSet
    have hm_base : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ (g p.1 : ℂ) * (p.2 : ℂ) ^ (-s - 2)) (μ.prod μ) := by
      have hcont2 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (-s - 2)) (Set.Ioi a) := fun t ht ↦ by
        have hslit : (t : ℂ) ∈ Complex.slitPlane :=
          Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using ha_pos.trans ht))
        exact (((hasDerivAt_id (t : ℂ)).cpow_const hslit).differentiableAt.continuousAt.comp
          Complex.continuous_ofReal.continuousAt).continuousWithinAt
      exact (Complex.measurable_ofReal.comp (hmeas.comp measurable_fst)).aestronglyMeasurable.mul
        ((hcont2.aestronglyMeasurable measurableSet_Ioi).comp_snd (μ := μ))
    refine (hm_base.indicator hset).congr (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [F, Set.indicator, Set.mem_Ioi, Set.mem_ofPred_eq]; rfl
  have hF_int : Integrable F (μ.prod μ) := by
    rw [integrable_prod_iff hF_meas]
    refine ⟨?_, ?_⟩
    · rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with u _
      exact ((integrableOn_Ioi_cpow_of_lt (a := -s - 2) (by simp; linarith) ha_pos).const_mul
        (g u : ℂ)).indicator measurableSet_Ioi
    · refine ((integrableOn_Ioi_rpow_of_lt (by linarith : σ₁ - s.re - 1 < -1) ha_pos).const_mul
        (C_g / (s.re + 1))).mono' (hF_meas.norm.integral_prod_right') ?_
      rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with u hu
      have hua : a ≤ u := le_of_lt hu; have hu_pos : 0 < u := ha_pos.trans hu
      have hsub : Set.Ioi a ∩ Set.Ioi u = Set.Ioi u :=
        Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hua)
      have hint_u : (∫ t in Set.Ioi a, ‖F (u, t)‖) = |g u| * (u ^ (-s.re - 1) / (s.re + 1)) := by
        have hcongr_norm : (∫ t in Set.Ioi a, ‖F (u, t)‖) =
            ∫ t in Set.Ioi a, (Set.Ioi u).indicator (fun t : ℝ ↦ |g u| * t ^ (-s.re - 2)) t := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
          by_cases htu : u < t
          · simp [F, Set.indicator, htu, Complex.norm_cpow_eq_rpow_re_of_pos (ha_pos.trans ht)]
          · simp [F, Set.indicator, htu]
        rw [hcongr_norm, setIntegral_indicator measurableSet_Ioi, hsub, integral_const_mul,
          integral_Ioi_rpow_of_lt (by linarith : -s.re - 2 < -1) hu_pos,
          show -s.re - 2 + 1 = -s.re - 1 by ring]
        field_simp [(by linarith : s.re + 1 ≠ 0), (by linarith : -s.re - 1 ≠ 0)]; ring
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hint_u]
      have hp : u ^ σ₁ * u ^ (-s.re - 1) = u ^ (σ₁ - s.re - 1) := by
        rw [← Real.rpow_add hu_pos]; congr 1; ring
      calc |g u| * (u ^ (-s.re - 1) / (s.re + 1))
          ≤ (C_g * u ^ σ₁) * (u ^ (-s.re - 1) / (s.re + 1)) :=
            mul_le_mul_of_nonneg_right (hbd u hua)
              (div_nonneg (Real.rpow_nonneg hu_pos.le _) (by linarith))
        _ = (C_g / (s.re + 1)) * u ^ (σ₁ - s.re - 1) := by
            linear_combination (C_g / (s.re + 1)) * hp
  have hswap := MeasureTheory.integral_integral_swap (f := fun u t ↦ F (u, t)) hF_int
  have hlhs : (∫ u, ∫ t, F (u, t) ∂μ ∂μ) =
      (∫ u in Set.Ioi a, (g u : ℂ) * (u : ℂ) ^ (-s - 1)) / (s + 1) := by
    rw [← integral_div]; refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hsub : Set.Ioi a ∩ Set.Ioi u = Set.Ioi u :=
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (le_of_lt hu))
    have hs1_neg_ne : -s - 1 ≠ 0 := fun h ↦ hs1_ne (by linear_combination -h)
    dsimp only [F, μ]; rw [setIntegral_indicator measurableSet_Ioi, hsub, integral_const_mul,
      integral_Ioi_cpow_of_lt (a := -s - 2) (by simp; linarith) (ha_pos.trans hu),
      show -s - 2 + 1 = -s - 1 by ring]; field_simp [hs1_ne, hs1_neg_ne]; ring
  have hrhs : (∫ t, ∫ u, F (u, t) ∂μ ∂μ) =
      ∫ t in Set.Ioi a, ((∫ u in Set.Ioc a t, g u : ℝ) : ℂ) * (t : ℂ) ^ (-s - 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hcongr_u : (∫ u in Set.Ioi a, F (u, t)) =
        ∫ u in Set.Ioi a, (Set.Iic t).indicator (fun u : ℝ ↦ (g u : ℂ)) u * (t : ℂ) ^ (-s - 2) := by
      have hne_ae : ∀ᵐ u ∂volume, u ≠ t := ae_iff.mpr (by simp)
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards [hne_ae] with u hne
      dsimp only [F, Set.indicator, Set.mem_Ioi, Set.mem_Iic]
      by_cases hut : u < t
      · simp [hut, hut.le]
      · have hnotle : ¬ u ≤ t := fun hle ↦ hut (lt_of_le_of_ne hle hne)
        simp [hut, hnotle]
    dsimp only [μ]; rw [hcongr_u, integral_mul_const, setIntegral_indicator measurableSet_Iic,
      show Set.Ioi a ∩ Set.Iic t = Set.Ioc a t from rfl]
    congr 1; exact integral_ofReal (f := g)
  rw [← hrhs, ← hswap, hlhs]

/-- **Mellin transform of $F(t) = \int_1^t (\Pi_k(u) - \Pi_0(u^{k+1}))\,du$** (`main.tex:368–370`):
for $k > 0$ and $\mathrm{Re}(s) > k + 1$,
$$\int_1^\infty \left(\int_1^t (\Pi_k(u) - \Pi_0(u^{k+1}))\,du\right) t^{-s - 2}\,dt =
  \frac{\mathrm{logZetaSeries}(s - k) - \mathrm{logZetaSeries}(s / (k + 1))}{s(s + 1)}.$$ -/
theorem mellin_integral_primePowerCountingPow_sub {k : ℝ} (hk : 0 < k) {s : ℂ} (hs : k + 1 < s.re) :
    (∫ t in Set.Ioi (1 : ℝ),
      ((∫ u in (1 : ℝ)..t,
        (primePowerCountingPow k u - primePowerCountingPow 0 (u ^ (k + 1))) : ℝ) : ℂ) *
        (t : ℂ) ^ (-s - 2)) =
      (logZetaSeries (s - (k : ℂ)) - logZetaSeries (s / ((k + 1 : ℝ) : ℂ))) / (s * (s + 1)) := by
  have hk1 : 0 < k + 1 := by linarith
  let g : ℝ → ℝ := fun u ↦ primePowerCountingPow k u - primePowerCountingPow 0 (u ^ (k + 1))
  have hm : Measurable g :=
    (primePowerCountingPow_mono_right k).measurable.sub
      ((primePowerCountingPow_mono_right 0).measurable.comp (Measurable.pow_const measurable_id _))
  have hbd : ∀ u : ℝ, 1 ≤ u → |g u| ≤ 2 * u ^ (k + 1) := fun u hu ↦
    (abs_sub _ _).trans (by
      have := abs_primePowerCountingPow_le_rpow hk.le hu
      have := abs_primePowerCountingPow_le_rpow le_rfl (Real.one_le_rpow hu hk1.le)
      simp at *; linarith)
  have hcongr :
      (∫ t in Set.Ioi (1 : ℝ), ((∫ u in (1 : ℝ)..t, g u : ℝ) : ℂ) * (t : ℂ) ^ (-s - 2)) =
      ∫ t in Set.Ioi (1 : ℝ), ((∫ u in Set.Ioc 1 t, g u : ℝ) : ℂ) * (t : ℂ) ^ (-s - 2) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [intervalIntegral.integral_of_le (le_of_lt ht)]
  rw [hcongr, fubini_mellin_integral_Ioc le_rfl hm two_pos hk1.le hbd hs,
    mellin_primePowerCountingPow_sub hk hs, div_div]

end

end Papers.arxiv_2209_12845
