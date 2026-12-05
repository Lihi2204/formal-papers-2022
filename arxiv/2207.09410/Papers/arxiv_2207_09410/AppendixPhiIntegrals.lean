module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Cohen Antonir, Asaf Shapira, "An
   Elementary Proof of a Theorem of Hardy and Ramanujan", arXiv:2207.09410,
   https://arxiv.org/abs/2207.09410, DOI: https://doi.org/10.1007/s11139-023-00808-z. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Papers.arxiv_2207_09410.Basic

import PaperLib.NumberTheory.PrimeCounting.NthPrimeAsymptotic
import PaperLib.NumberTheory.SelbergDelange.PrimePowerSums
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Prime Number Theorem Bridges and Appendix B Integral Asymptotics (`arXiv:2207.09410`)

Prime Number Theorem asymptotic recalls from
`PaperLib.NumberTheory.SelbergDelange.PrimePowerSums` and
`PaperLib.NumberTheory.PrimeCounting.NthPrimeAsymptotic` for $\vartheta(x) \sim x$,
$\pi(\lfloor x \rfloor) \sim x / \log x$, $p_k \sim k \log k$, and $\log \ell_k \sim k \log k$,
together with the Appendix B Laplace-type integral asymptotics
$$\int_1^{\infty} e^{-\delta x \log x}\,dx \sim \frac{\delta^{-1}}{\log(1/\delta)}
  \quad\text{and}\quad
  \int_1^{\infty} (x \log x) e^{-\delta x \log x}\,dx \sim \frac{\delta^{-2}}{\log(1/\delta)}
  \qquad (\delta \to 0^+)$$
for Asaf Cohen Antonir and Asaf Shapira, *An Elementary Proof of a Theorem of Hardy and Ramanujan*
(`main.tex`, Appendix B `\label{sec:phi}`).

## Main declarations

* `chebyshev_theta_isEquivalent_id`, `primeCounting_floor_isEquivalent_div_log`,
  `nth_prime_isEquivalent_mul_log`, `log_firstPrimesProd_isEquivalent_mul_log`:
  recalls of `ArithmeticFunction.theta_isEquivalent_id`,
  `ArithmeticFunction.primeCounting_floor_isEquivalent_div_log`,
  `Nat.nth_prime_isEquivalent_mul_log`, and `Nat.log_primorialProd_isEquivalent_mul_log` from
  `PaperLib.NumberTheory.SelbergDelange.PrimePowerSums` and
  `PaperLib.NumberTheory.PrimeCounting.NthPrimeAsymptotic`.
* `integrableOn_exp_neg_mul_log`, `integrableOn_mul_log_exp_neg_mul_log`:
  integrability on $(1, \infty)$ for $\delta > 0$.
* `integral_exp_neg_mul_log_isEquivalent`, `integral_mul_log_exp_neg_mul_log_isEquivalent`:
  the Appendix B integral asymptotics as $\delta \to 0^+$.

## Source correspondence

* Appendix B `\label{sec:phi}` (lines 606–609, 613, 619–630): PNT equivalence remarks and the
  change-of-variables integral estimate $z = \delta x \log x$ on $[a_0, \infty)$ split at
  $1 / \log^2(1/\delta)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_09410

open Real Filter MeasureTheory Set
open scoped Asymptotics Topology

/-! ### 1. Prime Number Theorem bridges and $\log \ell_k \sim k \log k$ -/

/-- Chebyshev's first prime-counting function satisfies $\vartheta(x) \sim x$ as $x \to \infty$
(recalled from `ArithmeticFunction.theta_isEquivalent_id`). -/
theorem chebyshev_theta_isEquivalent_id :
    Chebyshev.theta ~[Filter.atTop] (fun x : ℝ ↦ x) :=
  ArithmeticFunction.theta_isEquivalent_id

/-- The rational prime-counting function satisfies $\pi(\lfloor x \rfloor) \sim x / \log x$ as
$x \to \infty$ (recalled from `ArithmeticFunction.primeCounting_floor_isEquivalent_div_log`). -/
theorem primeCounting_floor_isEquivalent_div_log :
    (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[Filter.atTop]
      (fun x : ℝ ↦ x / Real.log x) :=
  ArithmeticFunction.primeCounting_floor_isEquivalent_div_log

/-- The $k$-th prime satisfies $p_k \sim k \log k$ as $k \to \infty$
(recalled from `PaperLib.Nat.nth_prime_isEquivalent_mul_log`). -/
theorem nth_prime_isEquivalent_mul_log :
    (fun k : ℕ ↦ (Nat.nth Nat.Prime (k - 1) : ℝ)) ~[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ) * Real.log (k : ℝ)) :=
  PaperLib.Nat.nth_prime_isEquivalent_mul_log

/-- The logarithm of the $k$-th primorial satisfies $\log \ell_k \sim k \log k$ as $k \to \infty$
(recalled from `PaperLib.Nat.log_primorialProd_isEquivalent_mul_log`). -/
theorem log_firstPrimesProd_isEquivalent_mul_log :
    (fun k : ℕ ↦ Real.log (firstPrimesProd k : ℝ)) ~[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ) * Real.log (k : ℝ)) :=
  PaperLib.Nat.log_primorialProd_isEquivalent_mul_log

/-! ### 2. Rescaled Laplace-type integrals and change-of-variables asymptotics -/

private lemma tendsto_inv_log_one_div_nhdsGT :
    Filter.Tendsto (fun δ : ℝ ↦ Real.log (1 / δ)) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
  Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.congr fun δ ↦ (one_div δ).symm)

private lemma tendsto_mul_log_one_div_nhdsGT :
    Filter.Tendsto (fun δ : ℝ ↦ Real.log (1 / δ) * δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hlog : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), Real.log (1 / δ) * δ = -(Real.log δ * δ) := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    rw [one_div, Real.log_inv]; ring
  rw [Filter.tendsto_congr' hlog]
  simpa using (tendsto_log_mul_rpow_nhdsGT_zero one_pos).neg

private lemma tendsto_mul_log_sq_one_div_nhdsGT :
    Filter.Tendsto (fun δ : ℝ ↦ δ * Real.log (1 / δ) ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hcomp : Filter.Tendsto (fun δ : ℝ ↦ 1 / δ) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.congr fun δ ↦ (one_div δ).symm
  have hlog_rpow := (isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ))
    (by norm_num)).tendsto_div_nhds_zero.comp hcomp
  have hsq := hlog_rpow.pow 2
  rw [zero_pow (by norm_num)] at hsq
  refine hsq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  have hpos : 0 < 1 / δ := by positivity
  dsimp only [Function.comp_def]
  rw [div_pow, ← Real.rpow_natCast ((1 / δ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hpos.le]
  norm_num; ring

private lemma tendsto_inv_div_log_atTop :
    Filter.Tendsto (fun δ : ℝ ↦ δ⁻¹ / Real.log (1 / δ)) (nhdsWithin 0 (Set.Ioi 0))
      Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
    tendsto_inv_log_one_div_nhdsGT.eventually_gt_atTop 0,
    tendsto_mul_log_one_div_nhdsGT.eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / max b 1))]
    with δ ⟨hδ_pos, _⟩ hlog hmul
  have hb1 : 0 < max b 1 := by positivity
  have h1 : δ * Real.log (1 / δ) < 1 / max b 1 := by simpa [mul_comm] using hmul
  have h2 : max b 1 ≤ 1 / (δ * Real.log (1 / δ)) := by
    rw [le_div_iff₀ (mul_pos hδ_pos hlog)]
    have := (lt_div_iff₀ hb1).mp h1
    linarith
  have h3 : 1 / (δ * Real.log (1 / δ)) = δ⁻¹ / Real.log (1 / δ) := by
    have hδne : δ ≠ 0 := hδ_pos.ne'
    have hLne : Real.log (1 / δ) ≠ 0 := hlog.ne'
    field_simp
  exact (le_max_left b 1).trans (h2.trans_eq h3)

private lemma z_pow_mul_exp_neg_le_one {n : ℕ} (hn : n ≤ 1) {z : ℝ} (hz : 0 ≤ z) :
    z ^ n * Real.exp (-z) ≤ 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · simp only [pow_zero, one_mul, Real.exp_le_one_iff, Left.neg_nonpos_iff]; exact hz
  · have h := Real.add_one_le_exp z
    rw [pow_one, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos z)]
    linarith

private lemma integrableOn_pow_exp_neg_Ioi (n : ℕ) (hn : n ≤ 1) (a : ℝ) (_ha : 0 ≤ a) :
    MeasureTheory.IntegrableOn (fun z : ℝ ↦ z ^ n * Real.exp (-z)) (Set.Ioi a) := by
  have hcont : ContinuousOn (fun z : ℝ ↦ z ^ n * Real.exp (-z)) (Set.Ici a) :=
    ((continuous_pow n).mul continuous_neg.rexp).continuousOn
  have hbigO : (fun z : ℝ ↦ z ^ n * Real.exp (-z)) =O[Filter.atTop]
      (fun z : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * z)) := by
    have hbound : ∀ᶠ z in Filter.atTop,
        ‖z ^ n * Real.exp (-z)‖ ≤ (2 : ℝ) * ‖Real.exp (-(1 / 2 : ℝ) * z)‖ := by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with z hz
      have hhalf := z_pow_mul_exp_neg_le_one hn (by positivity : 0 ≤ (1 / 2 : ℝ) * z)
      have hsplit : Real.exp (-z) = Real.exp (-(1 / 2 : ℝ) * z) * Real.exp (-(1 / 2 : ℝ) * z) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hsplit]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
      · simp only [pow_zero, one_mul, neg_mul] at hhalf ⊢
        calc
          Real.exp (-(1 / 2 * z)) * Real.exp (-(1 / 2 * z))
              ≤ 1 * Real.exp (-(1 / 2 * z)) :=
                mul_le_mul_of_nonneg_right hhalf (Real.exp_pos _).le
          _ ≤ 2 * Real.exp (-(1 / 2 * z)) := by linarith [Real.exp_pos (-(1 / 2 * z))]
      · simp only [pow_one, neg_mul] at hhalf ⊢
        calc
          z * (Real.exp (-(1 / 2 * z)) * Real.exp (-(1 / 2 * z)))
              = 2 * (((1 / 2 : ℝ) * z * Real.exp (-(1 / 2 * z))) *
                  Real.exp (-(1 / 2 * z))) := by ring
          _ ≤ 2 * (1 * Real.exp (-(1 / 2 * z))) := by gcongr
          _ = 2 * Real.exp (-(1 / 2 * z)) := by ring
    exact Asymptotics.IsBigO.of_bound _ hbound
  exact integrable_of_isBigO_exp_neg (by norm_num) hcont hbigO

private lemma integral_pow_exp_neg_Ioi (n : ℕ) (hn : n ≤ 1) (a : ℝ) (ha : 0 ≤ a) :
    (∫ z in Set.Ioi a, z ^ n * Real.exp (-z)) = ((n : ℝ) * a + 1) * Real.exp (-a) := by
  have hint := integrableOn_pow_exp_neg_Ioi n hn a ha
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, zero_add] at hint ⊢
    have htend : Filter.Tendsto (fun z : ℝ ↦ -Real.exp (-z)) Filter.atTop (nhds 0) := by
      have h : Filter.Tendsto (fun z : ℝ ↦ Real.exp (-z)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      simpa using h.neg
    have hFTC := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      (a := a) (f := fun z : ℝ ↦ -Real.exp (-z)) (f' := fun z : ℝ ↦ Real.exp (-z))
      (fun z _ ↦ by
        refine ((hasDerivAt_id z).neg.exp.neg).congr_deriv ?_
        simp)
      hint htend
    rw [zero_sub, neg_neg] at hFTC
    exact hFTC
  · simp only [pow_one, Nat.cast_one, one_mul] at hint ⊢
    have htend : Filter.Tendsto (fun z : ℝ ↦ -(z + 1) * Real.exp (-z)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun x : ℝ ↦ (-1 : ℝ) * (x ^ (1 : ℝ) * Real.exp (-1 * x)))
          Filter.atTop (nhds ((-1 : ℝ) * 0)) :=
        tendsto_const_nhds.mul (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 one_pos)
      have h2 : Filter.Tendsto (fun x : ℝ ↦ (-1 : ℝ) * Real.exp (-1 * x))
          Filter.atTop (nhds ((-1 : ℝ) * 0)) :=
        tendsto_const_nhds.mul
          (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num)))
      have hsum := h1.add h2
      simp only [mul_zero, add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x _
      rw [Real.rpow_one, show (-1 : ℝ) * x = -x by ring]
      ring
    have hFTC := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      (a := a) (f := fun z : ℝ ↦ -(z + 1) * Real.exp (-z)) (f' := fun z : ℝ ↦ z * Real.exp (-z))
      (fun z _ ↦ by
        have ha' : HasDerivAt (fun t : ℝ ↦ -(t + 1)) (-1) z := ((hasDerivAt_id z).add_const 1).neg
        have hb' : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-z)) z := by
          simpa using (hasDerivAt_id z).neg.exp
        refine (ha'.mul hb').congr_deriv ?_; ring)
      hint htend
    rw [zero_sub, neg_mul, neg_neg] at hFTC
    exact hFTC

private lemma integrableOn_z_pow_exp_div_log {n : ℕ} (hn : n ≤ 1) {b δ : ℝ} (hb : 2 ≤ b)
    (hδ : 0 < δ) :
    MeasureTheory.IntegrableOn
      (fun z : ℝ ↦ z ^ n * Real.exp (-z) / Real.log (z / δ)) (Set.Ioi (δ * b)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hmeas : AEStronglyMeasurable
      (fun z : ℝ ↦ z ^ n * Real.exp (-z) / Real.log (z / δ))
      (volume.restrict (Set.Ioi (δ * b))) := by
    exact ((((measurable_id.pow_const n).mul measurable_id.neg.exp).div
      (Real.measurable_log.comp (measurable_id.div_const δ)))).aestronglyMeasurable
  refine ((integrableOn_pow_exp_neg_Ioi n hn (δ * b) (by positivity)).const_mul
    (1 / Real.log 2)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  have hz_pos : 0 < z := lt_trans (by positivity) hz
  have hz_ge : 2 ≤ z / δ := by rw [le_div_iff₀ hδ]; linarith [hz.out, show δ * 2 ≤ δ * b by gcongr]
  have hlogz : Real.log 2 ≤ Real.log (z / δ) := Real.log_le_log zero_lt_two hz_ge
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) (hlog2.le.trans hlogz)),
    div_eq_mul_inv, mul_comm (z ^ n * Real.exp (-z)), ← one_div (Real.log (z / δ))]
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hlog2 hlogz) (by positivity)

private lemma rescaled_z_integral_isEquivalent {n : ℕ} (hn : n ≤ 1) {b : ℝ} (hb : 2 ≤ b) :
    (fun δ : ℝ ↦ ∫ z in Set.Ioi (δ * b), z ^ n * Real.exp (-z) / Real.log (z / δ))
      ~[nhdsWithin 0 (Set.Ioi 0)] (fun δ : ℝ ↦ 1 / Real.log (1 / δ)) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hlog_atTop := tendsto_inv_log_one_div_nhdsGT
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hloglog : Filter.Tendsto (fun δ : ℝ ↦ Real.log (Real.log (1 / δ)) / Real.log (1 / δ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog_atTop
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hub_aux : Filter.Tendsto
        (fun δ : ℝ ↦ (1 / Real.log 2) / Real.log (1 / δ) +
          (2 * Real.log (Real.log (1 / δ))) / Real.log (1 / δ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have ha : Filter.Tendsto (fun δ : ℝ ↦ (1 / Real.log 2) / Real.log (1 / δ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_inv_atTop_zero.comp hlog_atTop).const_mul (1 / Real.log 2)
      have hb' : Filter.Tendsto (fun δ : ℝ ↦ (2 * Real.log (Real.log (1 / δ))) / Real.log (1 / δ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa [mul_div_assoc] using hloglog.const_mul 2
      simpa using ha.add hb'
    have hlow_aux : Filter.Tendsto
        (fun δ : ℝ ↦ (((n : ℝ) * (δ * b) + 1) * Real.exp (-(δ * b)) -
            ((n : ℝ) * Real.log (1 / δ) + 1) * Real.exp (-(Real.log (1 / δ)))) /
            (1 + Real.log (Real.log (1 / δ)) / Real.log (1 / δ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have ha : Filter.Tendsto (fun δ : ℝ ↦ ((n : ℝ) * (δ * b) + 1) * Real.exp (-(δ * b)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have hc : Continuous (fun δ : ℝ ↦ ((n : ℝ) * (δ * b) + 1) * Real.exp (-(δ * b))) := by
          fun_prop
        have ht : Filter.Tendsto (fun δ : ℝ ↦ ((n : ℝ) * (δ * b) + 1) * Real.exp (-(δ * b)))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (((n : ℝ) * (0 * b) + 1) * Real.exp (-(0 * b)))) :=
          hc.continuousWithinAt.tendsto
        simpa using ht
      have htail : Filter.Tendsto
          (fun t : ℝ ↦ ((n : ℝ) * t + 1) * Real.exp (-t)) Filter.atTop (nhds 0) := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
        · have h0 : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t)) Filter.atTop (nhds 0) :=
            Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
          simpa using h0
        · have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 one_pos
          have h2 : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t)) Filter.atTop (nhds 0) :=
            Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
          have hsum := h1.add h2
          rw [add_zero] at hsum
          refine hsum.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t _
          rw [Real.rpow_one]; ring_nf
      have hsub := ha.sub (htail.comp hlog_atTop)
      rw [sub_zero] at hsub
      have hden : Filter.Tendsto (fun δ : ℝ ↦ 1 + Real.log (Real.log (1 / δ)) / Real.log (1 / δ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 + 0)) := tendsto_const_nhds.add hloglog
      have hdiv := hsub.div hden (by norm_num)
      rwa [add_zero, div_one] at hdiv
    let η : ℝ := min (ε / 2) (1 / 2)
    have hη_pos : 0 < η := lt_min (half_pos hε) (by norm_num)
    have hη_lt1 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hη_leε : η ≤ ε / 2 := min_le_left _ _
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
      tendsto_mul_log_sq_one_div_nhdsGT.eventually
        (gt_mem_nhds (div_pos one_pos (by linarith : 0 < b))),
      tendsto_mul_log_sq_one_div_nhdsGT.eventually (gt_mem_nhds one_pos),
      hlog_atTop.eventually_gt_atTop (max 2 b),
      tendsto_mul_log_one_div_nhdsGT.eventually
        (gt_mem_nhds (div_pos one_pos (by linarith : 0 < b))),
      hub_aux.eventually (gt_mem_nhds (show 0 < η / (1 + η) by positivity)),
      hlow_aux.eventually (Ici_mem_nhds (by linarith : 1 - η < 1))]
      with δ ⟨hδ_pos, _⟩ ht_b ht_one hlog_gt hm_b herr_lt hratio_ge
    have hlog_ge2 : (2 : ℝ) < Real.log (1 / δ) := lt_of_le_of_lt (le_max_left 2 b) hlog_gt
    have hlog_pos : 0 < Real.log (1 / δ) := by linarith
    have hprod_pos : 0 < δ * Real.log (1 / δ) ^ 2 := by positivity
    have hlog_gt1 : 1 < 1 / (δ * Real.log (1 / δ) ^ 2) := one_lt_one_div hprod_pos ht_one
    let c : ℝ := 1 / Real.log (1 / δ) ^ 2
    have hc_gt : δ * b < c := by
      dsimp [c]
      have h1 : δ * Real.log (1 / δ) ^ 2 * b < 1 := (lt_div_iff₀ (by linarith : 0 < b)).mp ht_b
      rw [lt_div_iff₀ (sq_pos_of_pos hlog_pos)]
      linarith
    have hint_full := integrableOn_z_pow_exp_div_log hn hb hδ_pos
    have hint_low : MeasureTheory.IntegrableOn
        (fun z : ℝ ↦ z ^ n * Real.exp (-z) / Real.log (z / δ)) (Set.Ioc (δ * b) c) :=
      hint_full.mono_set (fun _ hz ↦ hz.1)
    have hint_high := hint_full.mono_set (Set.Ioi_subset_Ioi hc_gt.le)
    have hsplit :
        (∫ z in Set.Ioi (δ * b), z ^ n * Real.exp (-z) / Real.log (z / δ)) =
          (∫ z in Set.Ioc (δ * b) c, z ^ n * Real.exp (-z) / Real.log (z / δ)) +
          (∫ z in Set.Ioi c, z ^ n * Real.exp (-z) / Real.log (z / δ)) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi hc_gt.le]
      exact MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        hint_low hint_high
    have hpiece1 :
        (∫ z in Set.Ioc (δ * b) c, z ^ n * Real.exp (-z) / Real.log (z / δ)) ≤
          1 / (Real.log 2 * Real.log (1 / δ) ^ 2) := by
      have hconst_int : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ 1 / Real.log 2)
          (Set.Ioc (δ * b) c) := integrableOn_const measure_Ioc_lt_top.ne
      have hmono :
          (∫ z in Set.Ioc (δ * b) c, z ^ n * Real.exp (-z) / Real.log (z / δ)) ≤
            ∫ _ in Set.Ioc (δ * b) c, (1 / Real.log 2 : ℝ) := by
        refine MeasureTheory.setIntegral_mono_on hint_low hconst_int measurableSet_Ioc fun z hz ↦ ?_
        have hz_pos : 0 ≤ z := by linarith [hz.1, show 0 ≤ δ * b by positivity]
        have hz_ge : 2 ≤ z / δ := by
          rw [le_div_iff₀ hδ_pos]; linarith [hz.1, show δ * 2 ≤ δ * b by gcongr]
        exact div_le_div₀ zero_le_one (z_pow_mul_exp_neg_le_one hn hz_pos) hlog2
          (Real.log_le_log zero_lt_two hz_ge)
      refine hmono.trans ?_
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hc_gt.le]
      have hlen : c - δ * b ≤ 1 / Real.log (1 / δ) ^ 2 := by
        dsimp [c]; linarith [show 0 ≤ δ * b by positivity]
      calc
        (c - δ * b) * (1 / Real.log 2)
            ≤ (1 / Real.log (1 / δ) ^ 2) * (1 / Real.log 2) :=
              mul_le_mul_of_nonneg_right hlen (by positivity)
        _ = 1 / (Real.log 2 * Real.log (1 / δ) ^ 2) := by ring
    have hlog_den_pos : 0 < Real.log (1 / (δ * Real.log (1 / δ) ^ 2)) := Real.log_pos hlog_gt1
    have hpiece2 :
        (∫ z in Set.Ioi c, z ^ n * Real.exp (-z) / Real.log (z / δ)) ≤
          1 / Real.log (1 / (δ * Real.log (1 / δ) ^ 2)) := by
      have hbound_int := (integrableOn_pow_exp_neg_Ioi n hn c (by positivity)).const_mul
        (1 / Real.log (1 / (δ * Real.log (1 / δ) ^ 2)))
      have hmono :
          (∫ z in Set.Ioi c, z ^ n * Real.exp (-z) / Real.log (z / δ)) ≤
            ∫ z in Set.Ioi c,
              (1 / Real.log (1 / (δ * Real.log (1 / δ) ^ 2))) * (z ^ n * Real.exp (-z)) := by
        refine MeasureTheory.setIntegral_mono_on hint_high hbound_int measurableSet_Ioi
          fun z hz ↦ ?_
        have harg_ge : 1 / (δ * Real.log (1 / δ) ^ 2) ≤ z / δ := by
          have hc_eq : c / δ = 1 / (δ * Real.log (1 / δ) ^ 2) := by dsimp [c]; field_simp
          rw [← hc_eq]
          exact div_le_div_of_nonneg_right (le_of_lt hz) hδ_pos.le
        have hlog_ge : Real.log (1 / (δ * Real.log (1 / δ) ^ 2)) ≤ Real.log (z / δ) :=
          Real.log_le_log (by positivity) harg_ge
        have hz_nonneg : 0 ≤ z ^ n * Real.exp (-z) := by
          have : 0 ≤ z := by linarith [show 0 ≤ c by positivity, show c < z from hz]
          positivity
        rw [div_eq_mul_inv, mul_comm (z ^ n * Real.exp (-z)), ← one_div (Real.log (z / δ))]
        exact mul_le_mul_of_nonneg_right
          (one_div_le_one_div_of_le hlog_den_pos hlog_ge) hz_nonneg
      refine hmono.trans ?_
      rw [MeasureTheory.integral_const_mul, integral_pow_exp_neg_Ioi n hn c (by positivity)]
      have hc_exp : ((n : ℝ) * c + 1) * Real.exp (-c) ≤ 1 := by
        have hnc : (n : ℝ) * c ≤ c := by
          have hnc_le : (n : ℝ) ≤ 1 := by exact_mod_cast hn
          exact mul_le_of_le_one_left (by positivity) hnc_le
        have hce : (c + 1) * Real.exp (-c) ≤ 1 := by
          have h := Real.add_one_le_exp c
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos c)]
          linarith
        exact (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans hce
      calc
        (1 / Real.log (1 / (δ * Real.log (1 / δ) ^ 2))) * (((n : ℝ) * c + 1) * Real.exp (-c))
            ≤ (1 / Real.log (1 / (δ * Real.log (1 / δ) ^ 2))) * 1 :=
              mul_le_mul_of_nonneg_left hc_exp (by positivity)
        _ = 1 / Real.log (1 / (δ * Real.log (1 / δ) ^ 2)) := mul_one _
    have hden_log_eq :
        Real.log (1 / (δ * Real.log (1 / δ) ^ 2)) =
          Real.log (1 / δ) - 2 * Real.log (Real.log (1 / δ)) := by
      have hinv_pos : 0 < 1 / δ := by positivity
      rw [show 1 / (δ * Real.log (1 / δ) ^ 2) = (1 / δ) / Real.log (1 / δ) ^ 2 by ring,
        Real.log_div hinv_pos.ne' (pow_ne_zero 2 hlog_pos.ne'), Real.log_pow]
      norm_num
    have hub_final :
        (∫ z in Set.Ioi (δ * b), z ^ n * Real.exp (-z) / Real.log (z / δ)) ≤
          (1 + η) / Real.log (1 / δ) := by
      have hden_pos : 0 < Real.log (1 / δ) - 2 * Real.log (Real.log (1 / δ)) := by
        linarith [hden_log_eq, hlog_den_pos]
      set a := (1 / Real.log 2) / Real.log (1 / δ)
      set b' := (2 * Real.log (Real.log (1 / δ))) / Real.log (1 / δ)
      have ha_nn : 0 ≤ a := by positivity
      have hb_nn : 0 ≤ b' :=
        div_nonneg (mul_nonneg zero_le_two (Real.log_nonneg (by linarith))) hlog_pos.le
      have h1mb' : 0 < 1 - b' := by
        rw [sub_pos, div_lt_one hlog_pos]
        dsimp [b'] at *
        linarith
      have h1mab : 0 < 1 - (a + b') := by
        have hlt : η / (1 + η) < 1 := by rw [div_lt_one (by positivity)]; linarith
        linarith [herr_lt]
      have hprod_le : (1 - (a + b')) * (1 - b') ≤ 1 := by nlinarith
      have h_ineq1 : a + 1 / (1 - b') ≤ 1 / (1 - (a + b')) := by
        have hdiff : 1 / (1 - (a + b')) - 1 / (1 - b') = a / ((1 - (a + b')) * (1 - b')) := by
          have h1' : 1 - (a + b') ≠ 0 := h1mab.ne'
          have h2' : 1 - b' ≠ 0 := h1mb'.ne'
          field_simp; ring
        have hdiv_ge : a ≤ a / ((1 - (a + b')) * (1 - b')) := by
          rw [le_div_iff₀ (mul_pos h1mab h1mb')]
          exact mul_le_of_le_one_right ha_nn hprod_le
        linarith
      have h_ineq2 : 1 / (1 - (a + b')) ≤ 1 + η := by
        have h1mη : 1 - η / (1 + η) = 1 / (1 + η) := by
          have : 1 + η ≠ 0 := by positivity
          field_simp; ring
        calc
          1 / (1 - (a + b')) ≤ 1 / (1 - η / (1 + η)) :=
            one_div_le_one_div_of_le (by rw [h1mη]; positivity) (by linarith [herr_lt])
          _ = 1 + η := by rw [h1mη, one_div_one_div]
      have hdivL := div_le_div_of_nonneg_right (h_ineq1.trans h_ineq2) hlog_pos.le
      have hLHS_eq :
          (a + 1 / (1 - b')) / Real.log (1 / δ) =
            1 / (Real.log 2 * Real.log (1 / δ) ^ 2) +
              1 / Real.log (1 / (δ * Real.log (1 / δ) ^ 2)) := by
        rw [hden_log_eq]
        dsimp [a, b']
        have hL_ne : Real.log (1 / δ) ≠ 0 := hlog_pos.ne'
        have hd_ne : Real.log (1 / δ) - 2 * Real.log (Real.log (1 / δ)) ≠ 0 := hden_pos.ne'
        have h1m_ne : 1 - 2 * Real.log (Real.log (1 / δ)) / Real.log (1 / δ) ≠ 0 := by
          intro h; apply hd_ne
          have := congrArg (· * Real.log (1 / δ)) h
          field_simp at this; linarith
        field_simp
      linarith [hsplit, hpiece1, hpiece2, hdivL, hLHS_eq]
    have hcut_lt : δ * b < Real.log (1 / δ) := by
      have h1 : Real.log (1 / δ) * δ < 1 / b := hm_b
      have h2 : δ * Real.log (1 / δ) * b < 1 := by
        have := (lt_div_iff₀ (by linarith : 0 < b)).mp h1
        linarith
      have hlog1 : 1 < Real.log (1 / δ) := by linarith
      nlinarith [mul_pos hδ_pos (by linarith : 0 < b)]
    have hlb_final :
        (1 - η) / Real.log (1 / δ) ≤
          ∫ z in Set.Ioi (δ * b), z ^ n * Real.exp (-z) / Real.log (z / δ) := by
      have hint_piece : MeasureTheory.IntegrableOn
          (fun z : ℝ ↦ z ^ n * Real.exp (-z) / Real.log (z / δ))
          (Set.Ioc (δ * b) (Real.log (1 / δ))) :=
        hint_full.mono_set (fun _ hz ↦ hz.1)
      have hint_ge_piece :
          (∫ z in Set.Ioc (δ * b) (Real.log (1 / δ)), z ^ n * Real.exp (-z) / Real.log (z / δ)) ≤
            ∫ z in Set.Ioi (δ * b), z ^ n * Real.exp (-z) / Real.log (z / δ) := by
        refine MeasureTheory.setIntegral_mono_set hint_full ?_
          Set.Ioc_subset_Ioi_self.eventuallySubset
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
        have hz_pos : 0 ≤ z := by linarith [hz.out, show 0 ≤ δ * b by positivity]
        have harg : 2 ≤ z / δ := by
          rw [le_div_iff₀ hδ_pos]; linarith [hz.out, show δ * 2 ≤ δ * b by gcongr]
        have hlogz : 0 ≤ Real.log (z / δ) := Real.log_nonneg (by linarith)
        positivity
      have hze_int : MeasureTheory.IntegrableOn (fun z : ℝ ↦ z ^ n * Real.exp (-z))
          (Set.Ioc (δ * b) (Real.log (1 / δ))) :=
        (integrableOn_pow_exp_neg_Ioi n hn (δ * b) (by positivity)).mono_set (fun _ hz ↦ hz.1)
      have hlow_piece :
          (∫ z in Set.Ioc (δ * b) (Real.log (1 / δ)),
              (1 / Real.log (Real.log (1 / δ) / δ)) * (z ^ n * Real.exp (-z))) ≤
            ∫ z in Set.Ioc (δ * b) (Real.log (1 / δ)),
              z ^ n * Real.exp (-z) / Real.log (z / δ) := by
        refine MeasureTheory.setIntegral_mono_on (hze_int.const_mul _) hint_piece
          measurableSet_Ioc fun z hz ↦ ?_
        have hz_pos : 0 ≤ z := by linarith [hz.1, show 0 ≤ δ * b by positivity]
        have hz_arg_pos : 0 < z / δ :=
          div_pos (by linarith [hz.1, show 0 < δ * b by positivity]) hδ_pos
        have harg_gt_one : 1 < z / δ := by
          rw [one_lt_div hδ_pos]; linarith [hz.1, show δ < δ * b by nlinarith]
        have hlogz_pos : 0 < Real.log (z / δ) := Real.log_pos harg_gt_one
        have hz_le : z / δ ≤ Real.log (1 / δ) / δ := div_le_div_of_nonneg_right hz.2 hδ_pos.le
        rw [div_eq_mul_inv (z ^ n * Real.exp (-z)), mul_comm (z ^ n * Real.exp (-z)),
          ← one_div (Real.log (z / δ))]
        exact mul_le_mul_of_nonneg_right
          (one_div_le_one_div_of_le hlogz_pos (Real.log_le_log hz_arg_pos hz_le)) (by positivity)
      have hIoc_val :
          (∫ z in Set.Ioc (δ * b) (Real.log (1 / δ)), z ^ n * Real.exp (-z)) =
            ((n : ℝ) * (δ * b) + 1) * Real.exp (-(δ * b)) -
              ((n : ℝ) * Real.log (1 / δ) + 1) * Real.exp (-(Real.log (1 / δ))) := by
        have h1 := integrableOn_pow_exp_neg_Ioi n hn (δ * b) (by positivity)
        have h2 := integrableOn_pow_exp_neg_Ioi n hn (Real.log (1 / δ)) hlog_pos.le
        have hsp : (∫ z in Set.Ioi (δ * b), z ^ n * Real.exp (-z)) =
            (∫ z in Set.Ioc (δ * b) (Real.log (1 / δ)), z ^ n * Real.exp (-z)) +
              ∫ z in Set.Ioi (Real.log (1 / δ)), z ^ n * Real.exp (-z) := by
          rw [← Set.Ioc_union_Ioi_eq_Ioi hcut_lt.le]
          exact MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
            (h1.mono_set (fun _ hz ↦ hz.1)) h2
        rw [integral_pow_exp_neg_Ioi n hn (δ * b) (by positivity),
          integral_pow_exp_neg_Ioi n hn (Real.log (1 / δ)) hlog_pos.le] at hsp
        linarith
      have hden_eq :
          Real.log (Real.log (1 / δ) / δ) =
            Real.log (1 / δ) * (1 + Real.log (Real.log (1 / δ)) / Real.log (1 / δ)) := by
        rw [show Real.log (1 / δ) / δ = Real.log (1 / δ) * (1 / δ) by ring,
          Real.log_mul hlog_pos.ne' (by positivity), add_comm]
        have hL_ne : Real.log (1 / δ) ≠ 0 := hlog_pos.ne'
        field_simp
      have hstep_eq :
          (1 / (Real.log (1 / δ) * (1 + Real.log (Real.log (1 / δ)) / Real.log (1 / δ)))) *
            (((n : ℝ) * (δ * b) + 1) * Real.exp (-(δ * b)) -
              ((n : ℝ) * Real.log (1 / δ) + 1) * Real.exp (-(Real.log (1 / δ)))) =
            ((((n : ℝ) * (δ * b) + 1) * Real.exp (-(δ * b)) -
                ((n : ℝ) * Real.log (1 / δ) + 1) * Real.exp (-(Real.log (1 / δ)))) /
                (1 + Real.log (Real.log (1 / δ)) / Real.log (1 / δ))) /
              Real.log (1 / δ) := by
        have hL_ne : Real.log (1 / δ) ≠ 0 := hlog_pos.ne'
        have hpos1 : 0 < 1 + Real.log (Real.log (1 / δ)) / Real.log (1 / δ) := by
          have : 0 ≤ Real.log (Real.log (1 / δ)) / Real.log (1 / δ) :=
            div_nonneg (Real.log_nonneg (by linarith)) hlog_pos.le
          linarith
        have hpos1_ne : 1 + Real.log (Real.log (1 / δ)) / Real.log (1 / δ) ≠ 0 := hpos1.ne'
        field_simp
      rw [MeasureTheory.integral_const_mul, hIoc_val, hden_eq] at hlow_piece
      have hfinal : (1 - η) / Real.log (1 / δ) ≤
          (1 / (Real.log (1 / δ) * (1 + Real.log (Real.log (1 / δ)) / Real.log (1 / δ)))) *
            (((n : ℝ) * (δ * b) + 1) * Real.exp (-(δ * b)) -
              ((n : ℝ) * Real.log (1 / δ) + 1) * Real.exp (-(Real.log (1 / δ)))) := by
        rw [hstep_eq]
        exact div_le_div_of_nonneg_right hratio_ge hlog_pos.le
      exact hfinal.trans (hlow_piece.trans hint_ge_piece)
    have hdist : dist (((fun δ : ℝ ↦ ∫ z in Set.Ioi (δ * b),
          z ^ n * Real.exp (-z) / Real.log (z / δ)) /
          (fun δ : ℝ ↦ 1 / Real.log (1 / δ))) δ) 1 < ε := by
      rw [Real.dist_eq, Pi.div_apply]
      have hL_ne : Real.log (1 / δ) ≠ 0 := hlog_pos.ne'
      set I := ∫ z in Set.Ioi (δ * b), z ^ n * Real.exp (-z) / Real.log (z / δ)
      rw [show I / (1 / Real.log (1 / δ)) - 1 = (I - 1 / Real.log (1 / δ)) * Real.log (1 / δ) by
        field_simp]
      have hI_abs : |I - 1 / Real.log (1 / δ)| ≤ η / Real.log (1 / δ) := by
        rw [abs_le]
        constructor <;> linarith [show (1 - η) / Real.log (1 / δ) =
          1 / Real.log (1 / δ) - η / Real.log (1 / δ) by ring,
          show (1 + η) / Real.log (1 / δ) =
          1 / Real.log (1 / δ) + η / Real.log (1 / δ) by ring]
      rw [abs_mul, abs_of_pos hlog_pos]
      calc
        |I - 1 / Real.log (1 / δ)| * Real.log (1 / δ)
            ≤ (η / Real.log (1 / δ)) * Real.log (1 / δ) :=
              mul_le_mul_of_nonneg_right hI_abs hlog_pos.le
        _ = η := div_mul_cancel₀ η hL_ne
        _ ≤ ε / 2 := hη_leε
        _ < ε := half_lt_self hε
    exact hdist
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
      tendsto_inv_log_one_div_nhdsGT.eventually_gt_atTop 0] with δ _ hlog
    exact (div_pos one_pos hlog).ne'

private lemma integrableOn_pow_x_log_x_exp_neg (n : ℕ) (hn : n ≤ 1) {a : ℝ} (ha : 1 ≤ a)
    {δ : ℝ} (hδ : 0 < δ) :
    MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ (x * Real.log x) ^ n * Real.exp (-δ * x * Real.log x)) (Set.Ioi a) := by
  have hint1 : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ (x * Real.log x) ^ n * Real.exp (-δ * x * Real.log x))
      (Set.Ioc 1 (Real.exp 1)) := by
    have hlog_c : ContinuousOn Real.log (Set.Icc (1 : ℝ) (Real.exp 1)) :=
      Real.continuousOn_log.mono fun x hx ↦ (lt_of_lt_of_le zero_lt_one hx.1).ne'
    have hcont : ContinuousOn
        (fun x : ℝ ↦ (x * Real.log x) ^ n * Real.exp (-δ * x * Real.log x))
        (Set.Icc (1 : ℝ) (Real.exp 1)) :=
      ((continuousOn_id.mul hlog_c).pow n).mul
        ((continuousOn_const.mul continuousOn_id).mul hlog_c).rexp
    exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hint2 : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ (x * Real.log x) ^ n * Real.exp (-δ * x * Real.log x))
      (Set.Ioi (Real.exp 1)) := by
    have hmeas : AEStronglyMeasurable
        (fun x : ℝ ↦ (x * Real.log x) ^ n * Real.exp (-δ * x * Real.log x))
        (volume.restrict (Set.Ioi (Real.exp 1))) := by
      exact (((measurable_id.mul Real.measurable_log).pow_const n).mul
        ((measurable_const.mul measurable_id).mul Real.measurable_log).exp).aestronglyMeasurable
    refine ((exp_neg_integrableOn_Ioi (Real.exp 1) (half_pos hδ)).const_mul
      ((2 / δ) ^ n)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_gt : Real.exp 1 < x := hx
    have hlogx : 1 ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx_gt.le
    have hx0 : 0 < x := lt_trans (Real.exp_pos 1) hx_gt
    set u : ℝ := x * Real.log x
    have hu_ge : x ≤ u := le_mul_of_one_le_right hx0.le hlogx
    have hu0 : 0 ≤ u := hx0.le.trans hu_ge
    have hhalf := z_pow_mul_exp_neg_le_one hn (by positivity : 0 ≤ (δ / 2) * u)
    have hexp_split : Real.exp (-δ * x * Real.log x) =
        Real.exp (-((δ / 2) * u)) * Real.exp (-((δ / 2) * u)) := by
      rw [← Real.exp_add]; congr 1; dsimp [u]; ring
    have hexp_x : Real.exp (-((δ / 2) * u)) ≤ Real.exp (-(δ / 2) * x) :=
      Real.exp_le_exp.mpr (by nlinarith [hu_ge])
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hexp_split]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · simp only [pow_zero, one_mul] at hhalf ⊢
      calc
        Real.exp (-((δ / 2) * u)) * Real.exp (-((δ / 2) * u))
            ≤ 1 * Real.exp (-((δ / 2) * u)) :=
              mul_le_mul_of_nonneg_right hhalf (Real.exp_pos _).le
        _ ≤ 1 * Real.exp (-(δ / 2) * x) := by linarith [hexp_x]
        _ = Real.exp (-(δ / 2) * x) := one_mul _
    · simp only [pow_one] at hhalf ⊢
      calc
        u * (Real.exp (-((δ / 2) * u)) * Real.exp (-((δ / 2) * u)))
            = (2 / δ) * (((δ / 2) * u * Real.exp (-((δ / 2) * u))) *
                Real.exp (-((δ / 2) * u))) := by
              have hδne : δ ≠ 0 := hδ.ne'; field_simp
        _ ≤ (2 / δ) * (1 * Real.exp (-((δ / 2) * u))) := by gcongr
        _ = (2 / δ) * Real.exp (-((δ / 2) * u)) := by ring
        _ ≤ (2 / δ) * Real.exp (-(δ / 2) * x) := by gcongr
  have hunion : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ (x * Real.log x) ^ n * Real.exp (-δ * x * Real.log x)) (Set.Ioi 1) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (Real.one_le_exp zero_le_one)]
    exact hint1.union hint2
  exact hunion.mono_set (Set.Ioi_subset_Ioi ha)

/-- Integrability of $x \mapsto e^{-\delta x \log x}$ on $(1, \infty)$ for every $\delta > 0$. -/
theorem integrableOn_exp_neg_mul_log {δ : ℝ} (hδ : 0 < δ) :
    MeasureTheory.IntegrableOn (fun x : ℝ ↦ Real.exp (-δ * x * Real.log x)) (Set.Ioi (1 : ℝ)) := by
  simpa only [pow_zero, one_mul] using integrableOn_pow_x_log_x_exp_neg 0 (Nat.zero_le 1) le_rfl hδ

/-- Integrability of $x \mapsto (x \log x) e^{-\delta x \log x}$ on $(1, \infty)$ for every
$\delta > 0$. -/
theorem integrableOn_mul_log_exp_neg_mul_log {δ : ℝ} (hδ : 0 < δ) :
    MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ x * Real.log x * Real.exp (-δ * x * Real.log x)) (Set.Ioi (1 : ℝ)) := by
  simpa only [pow_one] using integrableOn_pow_x_log_x_exp_neg 1 le_rfl le_rfl hδ

private lemma exists_log_x_bounds_of_eta {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    ∃ a₀ : ℝ, max 4 (Real.exp 1) ≤ a₀ ∧
      ∀ x : ℝ, a₀ ≤ x →
        (1 - η) * Real.log (x * Real.log x) ≤ Real.log x + 1 ∧
          Real.log x + 1 ≤ (1 + η) * Real.log (x * Real.log x) := by
  have hloglog : Filter.Tendsto (fun x : ℝ ↦ Real.log (Real.log x) / Real.log x)
      Filter.atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  have hev1 : ∀ᶠ x : ℝ in Filter.atTop, Real.log (Real.log x) / Real.log x < η / (1 - η) :=
    hloglog.eventually (gt_mem_nhds (div_pos hη (sub_pos.mpr hη1)))
  have hev2 : ∀ᶠ x : ℝ in Filter.atTop, 1 / η < Real.log x :=
    Real.tendsto_log_atTop.eventually_gt_atTop (1 / η)
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.mp (hev1.and hev2)
  refine ⟨max A (max 4 (Real.exp 1)), le_max_right _ _, fun x hx ↦ ?_⟩
  have hxA : A ≤ x := (le_max_left _ _).trans hx
  have hxe : Real.exp 1 ≤ x := (le_max_right 4 _).trans ((le_max_right _ _).trans hx)
  have hlogx_ge1 : 1 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxe
  have hlogx_pos : 0 < Real.log x := by linarith
  have hloglog_nn : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlogx_ge1
  have ⟨hb1, hb2⟩ := hA x hxA
  have hlog_mul_eq : Real.log (x * Real.log x) = Real.log x + Real.log (Real.log x) :=
    Real.log_mul (by linarith [Real.exp_pos 1]) hlogx_pos.ne'
  refine ⟨?_, ?_⟩
  · have hstep : Real.log (Real.log x) ≤ (η / (1 - η)) * Real.log x :=
      ((div_lt_iff₀ hlogx_pos).mp hb1).le
    have hmul : (1 - η) * Real.log (Real.log x) ≤ η * Real.log x := by
      have := mul_le_mul_of_nonneg_left hstep (sub_pos.mpr hη1).le
      have hne : 1 - η ≠ 0 := (sub_pos.mpr hη1).ne'
      field_simp at this ⊢
      linarith
    rw [hlog_mul_eq]
    linarith
  · have h1 : 1 ≤ η * Real.log x := by linarith [(div_lt_iff₀ hη).mp hb2]
    have h2 : η * Real.log x ≤ η * Real.log (x * Real.log x) := by
      rw [hlog_mul_eq]
      exact mul_le_mul_of_nonneg_left (by linarith) hη.le
    have h3 : Real.log x ≤ Real.log (x * Real.log x) := by
      rw [hlog_mul_eq]; linarith
    linarith

private lemma integral_pow_x_log_x_exp_neg_isEquivalent (n : ℕ) (hn : n ≤ 1) :
    (fun δ : ℝ ↦ ∫ x in Set.Ioi (1 : ℝ),
        (x * Real.log x) ^ n * Real.exp (-δ * x * Real.log x))
      ~[nhdsWithin 0 (Set.Ioi 0)]
      (fun δ : ℝ ↦ δ ^ (-((n + 1 : ℕ) : ℝ)) / Real.log (1 / δ)) := by
  have hbase :
      (fun δ : ℝ ↦ ∫ x in Set.Ioi (1 : ℝ),
          (x * Real.log x) ^ n * Real.exp (-δ * x * Real.log x))
        ~[nhdsWithin 0 (Set.Ioi 0)]
        (fun δ : ℝ ↦ 1 / (δ ^ (n + 1) * Real.log (1 / δ))) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one]
    · rw [Metric.tendsto_nhds]
      intro ε hε
      let η : ℝ := min (ε / 8) (1 / 4)
      have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
      have hη_le_quarter : η ≤ 1 / 4 := min_le_right _ _
      have hη_le_eps : η ≤ ε / 8 := min_le_left _ _
      have hη_lt : η < 1 := lt_of_le_of_lt hη_le_quarter (by norm_num)
      obtain ⟨a₀, ha₀_ge, ha₀_bds⟩ := exists_log_x_bounds_of_eta hη_pos hη_lt
      have ha₀_4 : 4 ≤ a₀ := (le_max_left 4 _).trans ha₀_ge
      have ha₀_e : Real.exp 1 ≤ a₀ := (le_max_right 4 _).trans ha₀_ge
      have hlog_a0 : 1 ≤ Real.log a₀ := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) ha₀_e
      let b : ℝ := a₀ * Real.log a₀
      have hb_ge4 : 4 ≤ b := by dsimp [b]; nlinarith
      have hb_half : 2 ≤ b / 2 := by linarith
      have hres := rescaled_z_integral_isEquivalent hn (by linarith : 2 ≤ b)
      have hres_one : Filter.Tendsto
          (fun δ : ℝ ↦ (∫ z in Set.Ioi (δ * b),
              z ^ n * Real.exp (-z) / Real.log (z / δ)) * Real.log (1 / δ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have hne : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), (1 / Real.log (1 / δ)) ≠ 0 := by
          filter_upwards [tendsto_inv_log_one_div_nhdsGT.eventually_gt_atTop 0] with δ hlog
          exact (div_pos one_pos hlog).ne'
        have ht := (Asymptotics.isEquivalent_iff_tendsto_one hne).mp hres
        refine ht.congr' ?_
        filter_upwards [tendsto_inv_log_one_div_nhdsGT.eventually_gt_atTop 0] with δ hlog
        have hL : Real.log (1 / δ) ≠ 0 := hlog.ne'
        simp only [Pi.div_apply]
        field_simp
      let K_head : ℝ := (a₀ - 1) * b ^ n
      have hhead_tend : Filter.Tendsto
          (fun δ : ℝ ↦ K_head * (δ ^ (n + 1) * Real.log (1 / δ)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hpow_tend : Filter.Tendsto (fun δ : ℝ ↦ δ ^ n)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 ^ n)) := by
          have hc : Continuous (fun δ : ℝ ↦ δ ^ n) := continuous_pow n
          exact hc.continuousWithinAt.tendsto
        have hmul_tend : Filter.Tendsto (fun δ : ℝ ↦ δ ^ n * (Real.log (1 / δ) * δ))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 ^ n * 0)) :=
          hpow_tend.mul tendsto_mul_log_one_div_nhdsGT
        rw [mul_zero] at hmul_tend
        simpa [K_head, pow_succ, mul_comm, mul_assoc, mul_left_comm] using
          hmul_tend.const_mul K_head
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
        tendsto_inv_log_one_div_nhdsGT.eventually_gt_atTop 0,
        hres_one.eventually (Metric.ball_mem_nhds 1 hη_pos),
        hhead_tend.eventually (gt_mem_nhds hη_pos)]
        with δ ⟨hδ_pos, _⟩ hlog_pos hres_ball hhead_lt
      have hIoi_split :
          (∫ x in Set.Ioi (1 : ℝ), (x * Real.log x) ^ n * Real.exp (-δ * x * Real.log x)) =
            (∫ x in Set.Ioc (1 : ℝ) a₀, (x * Real.log x) ^ n * Real.exp (-δ * x * Real.log x)) +
            (∫ x in Set.Ioi a₀, (x * Real.log x) ^ n * Real.exp (-δ * x * Real.log x)) := by
        have h1a : 1 ≤ a₀ := by linarith
        have hfull := integrableOn_pow_x_log_x_exp_neg n hn le_rfl hδ_pos
        rw [← Set.Ioc_union_Ioi_eq_Ioi h1a]
        exact MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hfull.mono_set Set.Ioc_subset_Ioi_self) (hfull.mono_set (Set.Ioi_subset_Ioi h1a))
      have hhead_bds :
          0 ≤ ∫ x in Set.Ioc (1 : ℝ) a₀, (x * Real.log x) ^ n * Real.exp (-δ * x * Real.log x) ∧
          (∫ x in Set.Ioc (1 : ℝ) a₀, (x * Real.log x) ^ n * Real.exp (-δ * x * Real.log x)) ≤
            K_head := by
        have hfull := integrableOn_pow_x_log_x_exp_neg n hn le_rfl hδ_pos
        have hint_head : MeasureTheory.IntegrableOn
            (fun x : ℝ ↦ (x * Real.log x) ^ n * Real.exp (-δ * x * Real.log x))
            (Set.Ioc 1 a₀) := hfull.mono_set Set.Ioc_subset_Ioi_self
        refine ⟨MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun x hx ↦ ?_, ?_⟩
        · have : 0 ≤ Real.log x := Real.log_nonneg hx.1.le
          have : 0 ≤ x := by linarith [hx.1]
          positivity
        · have hconst : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ b ^ n) (Set.Ioc 1 a₀) :=
            integrableOn_const measure_Ioc_lt_top.ne
          have hle := MeasureTheory.setIntegral_mono_on hint_head hconst measurableSet_Ioc
            fun x hx ↦ ?_
          · refine hle.trans ?_
            rw [MeasureTheory.setIntegral_const, smul_eq_mul,
              Real.volume_real_Ioc_of_le (by linarith : 1 ≤ a₀)]
          · have hx_pos : 0 < x := lt_trans zero_lt_one hx.1
            have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx.1.le
            have hexp_le : Real.exp (-δ * x * Real.log x) ≤ 1 := by
              rw [Real.exp_le_one_iff, neg_mul, neg_mul, neg_nonpos]
              exact mul_nonneg (mul_nonneg hδ_pos.le hx_pos.le) hlog_nn
            have hu_le : x * Real.log x ≤ b :=
              mul_le_mul hx.2 (Real.log_le_log hx_pos hx.2) hlog_nn (by linarith)
            have hpow_le : (x * Real.log x) ^ n ≤ b ^ n :=
              pow_le_pow_left₀ (by positivity) hu_le n
            nlinarith [Real.exp_pos (-δ * x * Real.log x),
              pow_nonneg (by positivity : 0 ≤ x * Real.log x) n]
      let f : ℝ → ℝ := fun x ↦ δ * x * Real.log x
      let f' : ℝ → ℝ := fun x ↦ δ * (Real.log x + 1)
      let g : ℝ → ℝ := fun z ↦ z ^ n * Real.exp (-z) / Real.log (z / δ)
      have hlog_a0_c : ContinuousOn Real.log (Set.Ici a₀) :=
        Real.continuousOn_log.mono fun x (hx : a₀ ≤ x) ↦ ne_of_gt (by linarith [ha₀_4])
      have hf_cont : ContinuousOn f (Set.Ici a₀) :=
        (continuousOn_const.mul continuousOn_id).mul hlog_a0_c
      have hf_deriv : ∀ x ∈ Set.Ioi a₀, HasDerivAt f (f' x) x := fun x hx ↦ by
        have hx0 : 0 < x := by linarith [hx.out]
        have hd : HasDerivAt (fun t : ℝ ↦ δ * t * Real.log t)
            ((δ * 1) * Real.log x + (δ * x) * x⁻¹) x :=
          ((hasDerivAt_id x).const_mul δ).mul (Real.hasDerivAt_log hx0.ne')
        refine hd.congr_deriv ?_
        have hne : x ≠ 0 := hx0.ne'
        dsimp [f']
        rw [mul_one, mul_assoc δ x x⁻¹, mul_inv_cancel₀ hne, mul_one]
        ring
      have hf_smono : StrictMonoOn f (Set.Ici a₀) := by
        refine strictMonoOn_of_deriv_pos (convex_Ici a₀) hf_cont fun x hx ↦ ?_
        rw [interior_Ici] at hx
        rw [(hf_deriv x hx).deriv]
        have hlogx : 1 ≤ Real.log x :=
          hlog_a0.trans (Real.log_le_log (by linarith) (le_of_lt hx))
        dsimp [f']
        nlinarith
      have hf_tend : Filter.Tendsto f Filter.atTop Filter.atTop := by
        have h1 : Filter.Tendsto (fun x : ℝ ↦ δ * x) Filter.atTop Filter.atTop :=
          tendsto_id.const_mul_atTop hδ_pos
        have hmul := h1.atTop_mul_atTop₀ Real.tendsto_log_atTop
        exact hmul.congr fun x ↦ by dsimp [f]
      have himage_Ici : f '' Set.Ici a₀ = Set.Ici (δ * b) := by
        ext z
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hfa : f a₀ = δ * b := by dsimp [f, b]; ring
          change δ * b ≤ f x
          rw [← hfa]
          exact hf_smono.monotoneOn (le_rfl : a₀ ∈ Set.Ici a₀) hx hx
        · intro hz
          have hfa : f a₀ = δ * b := by dsimp [f, b]; ring
          rw [← hfa] at hz
          exact intermediate_value_Ici hf_cont hf_tend hz
      have himage_Ioi : f '' Set.Ioi a₀ = Set.Ioi (δ * b) := by
        ext z
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hfa : f a₀ = δ * b := by dsimp [f, b]; ring
          rw [← hfa]
          exact hf_smono (le_rfl : a₀ ∈ Set.Ici a₀) (le_of_lt hx) hx
        · intro (hz : δ * b < z)
          have hz_mem : z ∈ f '' Set.Ici a₀ := by
            rw [himage_Ici]; exact hz.le
          obtain ⟨x, hx_mem, hfx⟩ := hz_mem
          rcases eq_or_lt_of_le hx_mem with rfl | hx_gt
          · have hfa : f a₀ = δ * b := by dsimp [f, b]; ring
            linarith
          · exact ⟨x, hx_gt, hfx⟩
      have hg_cont : ContinuousOn g (f '' Set.Ioi a₀) := by
        rw [himage_Ioi]
        refine ContinuousOn.div ((continuousOn_pow n).mul continuousOn_id.neg.rexp) ?_ ?_
        · exact Real.continuousOn_log.comp (continuousOn_id.div_const δ) fun z hz ↦ by
            have hz0 : 0 < z := lt_trans (by positivity) hz
            exact (div_pos hz0 hδ_pos).ne'
        · intro z hz
          have hzg : 4 ≤ z / δ := by
            rw [le_div_iff₀ hδ_pos]; linarith [hz.out, show δ * 4 ≤ δ * b by gcongr]
          exact (Real.log_pos (by linarith)).ne'
      have hg1 : MeasureTheory.IntegrableOn g (f '' Set.Ici a₀) := by
        rw [himage_Ici]
        have hsub : Set.Ici (δ * b) ⊆ Set.Ioi (δ * (b / 2)) := fun z hz ↦ by
          have : δ * (b / 2) < δ * b := by nlinarith
          exact lt_of_lt_of_le this hz
        exact (integrableOn_z_pow_exp_div_log hn hb_half hδ_pos).mono_set hsub
      have hcomp_eq : ∀ x ∈ Set.Ioi a₀,
          (g ∘ f) x * f' x =
            δ ^ (n + 1) * ((Real.log x + 1) / Real.log (x * Real.log x)) *
              ((x * Real.log x) ^ n * Real.exp (-δ * x * Real.log x)) := by
        intro x hx
        have hxa : a₀ ≤ x := le_of_lt hx
        have hlogx : 1 ≤ Real.log x := hlog_a0.trans (Real.log_le_log (by linarith) hxa)
        have hxu : 4 ≤ x * Real.log x := by nlinarith
        have hlog_u_ne : Real.log (x * Real.log x) ≠ 0 := (Real.log_pos (by linarith)).ne'
        have hδ_ne : δ ≠ 0 := hδ_pos.ne'
        dsimp [Function.comp_def, g, f, f']
        rw [show δ * x * Real.log x / δ = x * Real.log x by field_simp, mul_pow,
          show -(δ * x * Real.log x) = -δ * x * Real.log x by ring]
        rw [pow_succ']
        field_simp
        ring
      have hg2 : MeasureTheory.IntegrableOn (fun x ↦ (g ∘ f) x * f' x) (Set.Ici a₀) := by
        rw [integrableOn_Ici_iff_integrableOn_Ioi]
        have hbase_int := (integrableOn_pow_x_log_x_exp_neg n hn
          (by linarith : 1 ≤ a₀) hδ_pos).const_mul (δ ^ (n + 1) * (1 + η))
        have hmeas : AEStronglyMeasurable (fun x ↦ (g ∘ f) x * f' x)
            (volume.restrict (Set.Ioi a₀)) := by
          have hf_meas : Measurable f :=
            (measurable_const.mul measurable_id).mul Real.measurable_log
          have hg_meas : Measurable g :=
            (((measurable_id.pow_const n).mul measurable_id.neg.exp).div
              (Real.measurable_log.comp (measurable_id.div_const δ)))
          have hf'_meas : Measurable f' := measurable_const.mul (Real.measurable_log.add_const 1)
          exact ((hg_meas.comp hf_meas).mul hf'_meas).aestronglyMeasurable
        refine hbase_int.mono' hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hxa : a₀ ≤ x := le_of_lt hx
        have hlogx : 1 ≤ Real.log x := hlog_a0.trans (Real.log_le_log (by linarith) hxa)
        have hxu : 4 ≤ x * Real.log x := by nlinarith
        have hlog_u_pos : 0 < Real.log (x * Real.log x) := Real.log_pos (by linarith)
        have hratio_le : (Real.log x + 1) / Real.log (x * Real.log x) ≤ 1 + η :=
          (div_le_iff₀ hlog_u_pos).mpr (ha₀_bds x hxa).2
        have hratio_nn : 0 ≤ (Real.log x + 1) / Real.log (x * Real.log x) :=
          div_nonneg (by linarith) hlog_u_pos.le
        have hterm_nn : 0 ≤ (x * Real.log x) ^ n * Real.exp (-δ * x * Real.log x) := by positivity
        rw [hcomp_eq x hx, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hratio_le (pow_nonneg hδ_pos.le _)) hterm_nn
      have hcov := MeasureTheory.integral_comp_mul_deriv_Ioi hf_cont hf_tend
        (fun x hx ↦ (hf_deriv x hx).hasDerivWithinAt) hg_cont hg1 hg2
      have hfa_eq : f a₀ = δ * b := by dsimp [f, b]; ring
      rw [hfa_eq] at hcov
      have hint_a0_full := integrableOn_pow_x_log_x_exp_neg n hn (by linarith : 1 ≤ a₀) hδ_pos
      have hg2_oi : MeasureTheory.IntegrableOn (fun x ↦ (g ∘ f) x * f' x) (Set.Ioi a₀) :=
        hg2.mono_set Set.Ioi_subset_Ici_self
      have htail_le :
          (∫ x in Set.Ioi a₀, (x * Real.log x) ^ n * Real.exp (-δ * x * Real.log x)) ≤
            (∫ z in Set.Ioi (δ * b), g z) / ((1 - η) * δ ^ (n + 1)) := by
        rw [← hcov, ← MeasureTheory.integral_div]
        refine MeasureTheory.setIntegral_mono_on hint_a0_full
          (hg2_oi.div_const ((1 - η) * δ ^ (n + 1))) measurableSet_Ioi fun x hx ↦ ?_
        have hxa : a₀ ≤ x := le_of_lt hx
        have hlogx : 1 ≤ Real.log x := hlog_a0.trans (Real.log_le_log (by linarith) hxa)
        have hxu : 4 ≤ x * Real.log x := by nlinarith
        have hlog_u_pos : 0 < Real.log (x * Real.log x) := Real.log_pos (by linarith)
        have h1mη_pos : 0 < 1 - η := sub_pos.mpr hη_lt
        rw [hcomp_eq x hx, le_div_iff₀ (mul_pos h1mη_pos (pow_pos hδ_pos (n + 1)))]
        have hbnd := (ha₀_bds x hxa).1
        have hpos_pow_term :
            0 ≤ δ ^ (n + 1) * ((x * Real.log x) ^ n * Real.exp (-δ * x * Real.log x)) := by
          positivity
        have hmul := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hbnd hlog_u_pos.le) hpos_pow_term
        have hlog_u_ne : Real.log (x * Real.log x) ≠ 0 := hlog_u_pos.ne'
        calc
          (x * Real.log x) ^ n * Real.exp (-δ * x * Real.log x) * ((1 - η) * δ ^ (n + 1))
              = (1 - η) *
                  (δ ^ (n + 1) * ((x * Real.log x) ^ n * Real.exp (-δ * x * Real.log x))) := by
                ring
          _ = ((1 - η) * Real.log (x * Real.log x) / Real.log (x * Real.log x)) *
                (δ ^ (n + 1) * ((x * Real.log x) ^ n * Real.exp (-δ * x * Real.log x))) := by
                field_simp
          _ ≤ ((Real.log x + 1) / Real.log (x * Real.log x)) *
                (δ ^ (n + 1) * ((x * Real.log x) ^ n * Real.exp (-δ * x * Real.log x))) := hmul
          _ = δ ^ (n + 1) * ((Real.log x + 1) / Real.log (x * Real.log x)) *
                ((x * Real.log x) ^ n * Real.exp (-δ * x * Real.log x)) := by ring
      have htail_ge :
          (∫ z in Set.Ioi (δ * b), g z) / ((1 + η) * δ ^ (n + 1)) ≤
            ∫ x in Set.Ioi a₀, (x * Real.log x) ^ n * Real.exp (-δ * x * Real.log x) := by
        rw [← hcov, ← MeasureTheory.integral_div]
        refine MeasureTheory.setIntegral_mono_on (hg2_oi.div_const ((1 + η) * δ ^ (n + 1)))
          hint_a0_full measurableSet_Ioi fun x hx ↦ ?_
        have hxa : a₀ ≤ x := le_of_lt hx
        have hlogx : 1 ≤ Real.log x := hlog_a0.trans (Real.log_le_log (by linarith) hxa)
        have hxu : 4 ≤ x * Real.log x := by nlinarith
        have hlog_u_pos : 0 < Real.log (x * Real.log x) := Real.log_pos (by linarith)
        rw [hcomp_eq x hx, div_le_iff₀ (mul_pos (by linarith : 0 < 1 + η) (pow_pos hδ_pos (n + 1)))]
        have hbnd := (ha₀_bds x hxa).2
        have hpos_pow_term :
            0 ≤ δ ^ (n + 1) * ((x * Real.log x) ^ n * Real.exp (-δ * x * Real.log x)) := by
          positivity
        have hmul := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hbnd hlog_u_pos.le) hpos_pow_term
        have hlog_u_ne : Real.log (x * Real.log x) ≠ 0 := hlog_u_pos.ne'
        calc
          δ ^ (n + 1) * ((Real.log x + 1) / Real.log (x * Real.log x)) *
              ((x * Real.log x) ^ n * Real.exp (-δ * x * Real.log x))
              = ((Real.log x + 1) / Real.log (x * Real.log x)) *
                  (δ ^ (n + 1) * ((x * Real.log x) ^ n * Real.exp (-δ * x * Real.log x))) := by ring
          _ ≤ ((1 + η) * Real.log (x * Real.log x) / Real.log (x * Real.log x)) *
                (δ ^ (n + 1) * ((x * Real.log x) ^ n * Real.exp (-δ * x * Real.log x))) := hmul
          _ = (x * Real.log x) ^ n * Real.exp (-δ * x * Real.log x) * ((1 + η) * δ ^ (n + 1)) := by
                rw [mul_div_cancel_right₀ _ hlog_u_ne]; ring
      set J := ∫ x in Set.Ioi (1 : ℝ), (x * Real.log x) ^ n * Real.exp (-δ * x * Real.log x)
      set R := (∫ z in Set.Ioi (δ * b), g z) * Real.log (1 / δ)
      have hR_bds : 1 - η ≤ R ∧ R ≤ 1 + η := by
        rw [Real.dist_eq, abs_lt] at hres_ball
        exact ⟨by linarith only [hres_ball.1], by linarith only [hres_ball.2]⟩
      have hden_pos : 0 < δ ^ (n + 1) * Real.log (1 / δ) := by positivity
      have hratio_eq : J / (1 / (δ ^ (n + 1) * Real.log (1 / δ))) =
          J * (δ ^ (n + 1) * Real.log (1 / δ)) := by
        rw [one_div, div_inv_eq_mul]
      have hJ_mul_eq :
          (∫ z in Set.Ioi (δ * b), g z) / ((1 - η) * δ ^ (n + 1)) *
              (δ ^ (n + 1) * Real.log (1 / δ)) = R / (1 - η) := by
        have hδne : δ ^ (n + 1) ≠ 0 := (pow_pos hδ_pos _).ne'
        dsimp [R]; field_simp
      have hJ_mul_eq2 :
          (∫ z in Set.Ioi (δ * b), g z) / ((1 + η) * δ ^ (n + 1)) *
              (δ ^ (n + 1) * Real.log (1 / δ)) = R / (1 + η) := by
        have hδne : δ ^ (n + 1) ≠ 0 := (pow_pos hδ_pos _).ne'
        dsimp [R]; field_simp
      have hK_mul : K_head * (δ ^ (n + 1) * Real.log (1 / δ)) ≤ η := hhead_lt.le
      have hupp : J * (δ ^ (n + 1) * Real.log (1 / δ)) ≤ 1 + 4 * η := by
        have h1 : J ≤ K_head + (∫ z in Set.Ioi (δ * b), g z) / ((1 - η) * δ ^ (n + 1)) := by
          dsimp [J]; linarith only [hIoi_split, hhead_bds.2, htail_le]
        have h2 := mul_le_mul_of_nonneg_right h1 hden_pos.le
        rw [add_mul, hJ_mul_eq] at h2
        have hR_div : R / (1 - η) ≤ (1 + η) / (1 - η) :=
          div_le_div_of_nonneg_right hR_bds.2 (sub_pos.mpr hη_lt).le
        have h_alg : (1 + η) / (1 - η) ≤ 1 + 3 * η := by
          rw [div_le_iff₀ (sub_pos.mpr hη_lt)]
          nlinarith only [hη_le_quarter, hη_pos]
        linarith only [h2, hR_div, h_alg, hK_mul]
      have hlow : 1 - 4 * η ≤ J * (δ ^ (n + 1) * Real.log (1 / δ)) := by
        have h1 : (∫ z in Set.Ioi (δ * b), g z) / ((1 + η) * δ ^ (n + 1)) ≤ J := by
          dsimp [J]; linarith only [hIoi_split, hhead_bds.1, htail_ge]
        have h2 := mul_le_mul_of_nonneg_right h1 hden_pos.le
        rw [hJ_mul_eq2] at h2
        have hR_div : (1 - η) / (1 + η) ≤ R / (1 + η) :=
          div_le_div_of_nonneg_right hR_bds.1 (by linarith only [hη_pos])
        have h_alg : 1 - 4 * η ≤ (1 - η) / (1 + η) := by
          rw [le_div_iff₀ (by linarith only [hη_pos])]
          nlinarith only [hη_pos, hη_le_quarter]
        linarith only [h2, hR_div, h_alg]
      have h4η : 4 * η < ε := by linarith only [hη_le_eps, hε]
      rw [Real.dist_eq, Pi.div_apply, hratio_eq, abs_lt]
      constructor <;> linarith only [hupp, hlow, h4η]
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
        tendsto_inv_log_one_div_nhdsGT.eventually_gt_atTop 0] with δ ⟨hδ_pos, _⟩ hlog
      exact (div_pos one_pos (mul_pos (pow_pos hδ_pos _) hlog)).ne'
  refine hbase.congr_right ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  rw [Real.rpow_neg hδ.le, Real.rpow_natCast]
  ring

/-- Laplace-type integral asymptotic for $e^{-\delta x \log x}$ as $\delta \to 0^+$:
$$\int_1^{\infty} e^{-\delta x \log x}\,dx \sim \frac{\delta^{-1}}{\log(1/\delta)}
  \qquad (\delta \to 0^+).$$ -/
theorem integral_exp_neg_mul_log_isEquivalent :
    (fun δ : ℝ ↦ ∫ x in Set.Ioi (1 : ℝ), Real.exp (-δ * x * Real.log x))
      ~[nhdsWithin 0 (Set.Ioi 0)] (fun δ : ℝ ↦ δ⁻¹ / Real.log (1 / δ)) := by
  have h := integral_pow_x_log_x_exp_neg_isEquivalent 0 (Nat.zero_le 1)
  refine (h.congr_left ?_).congr_right ?_
  · filter_upwards with δ
    simp only [pow_zero, one_mul]
  · filter_upwards [self_mem_nhdsWithin] with δ _
    simp only [zero_add, Nat.cast_one, Real.rpow_neg_one]

/-- Laplace-type integral asymptotic for $(x \log x) e^{-\delta x \log x}$ as $\delta \to 0^+$:
$$\int_1^{\infty} (x \log x) e^{-\delta x \log x}\,dx \sim \frac{\delta^{-2}}{\log(1/\delta)}
  \qquad (\delta \to 0^+).$$ -/
theorem integral_mul_log_exp_neg_mul_log_isEquivalent :
    (fun δ : ℝ ↦ ∫ x in Set.Ioi (1 : ℝ), x * Real.log x * Real.exp (-δ * x * Real.log x))
      ~[nhdsWithin 0 (Set.Ioi 0)] (fun δ : ℝ ↦ δ ^ (-2 : ℝ) / Real.log (1 / δ)) := by
  have h := integral_pow_x_log_x_exp_neg_isEquivalent 1 le_rfl
  refine (h.congr_left ?_).congr_right ?_
  · filter_upwards with δ
    simp only [pow_one]
  · filter_upwards with δ
    norm_num

end Papers.arxiv_2207_09410
