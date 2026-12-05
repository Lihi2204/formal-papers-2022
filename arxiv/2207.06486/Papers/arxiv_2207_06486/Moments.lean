module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Lang, Hamilton Wan, Nancy Xu,
   "Distributions of hook lengths divisible by two or three", arXiv:2207.06486,
   https://arxiv.org/abs/2207.06486, DOI: https://doi.org/10.1016/j.jnt.2022.11.016. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2207_06486.DistributionLimit

import PaperLib.Combinatorics.Partition.ColoredAsymptotic
import PaperLib.Combinatorics.Partition.SaddlePoint
import PaperLib.NumberTheory.QSeries.EtaAsymptotics
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Bounds

/-!
# Moment Convergence and Discrete Mean/Variance Asymptotics for Theorem 1.5(a)

This module proves the uniform exponential-moment bound for $\widetilde{Y}_t(n)$, convergence of
its mean and variance, and the discrete mean and variance asymptotics for $\hat{Y}_t(n)$ in
Theorem 1.5(a) of Lang–Wan–Xu (`arXiv:2207.06486v2`) for all integers $t \ge 2$ under standard
Lean axioms.

## Source correspondence

Source file: `hooklengthdistributionsv2.tex`
(`arXiv:2207.06486v2`), `\label{intro_thm:convergence_in_distribution}` (lines 375–388):
`tendsto_hookDivMean_sub_approxMean_div_sqrt`, `hookDivMean_isEquivalent_approxMean`,
`hookDivVar_isEquivalent_approxVar`, `intro_thm_convergence_in_distribution_a`.
-/

public section

namespace Papers.arxiv_2207_06486

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

/-! ### Cauchy integral for `‖x‖ ≤ 1` and q-Pochhammer / saddle-radius bounds -/

/-- Cauchy contour integral representation for `Polynomial.eval x (hookDivPoly ℂ t n)` at
radius $e^{-\rho}$ with $\rho > 0$ and $\lVert x \rVert \le 1$. -/
theorem eval_hookDivPoly_eq_integral_of_norm_le_one {t : ℕ} (ht : 1 ≤ t) (n : ℕ) {ρ : ℝ}
    (hρ : 0 < ρ) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    Polynomial.eval x (Nat.Partition.hookDivPoly ℂ t n) =
      (1 / (2 * (Real.pi : ℂ))) * ∫ u in -Real.pi..Real.pi,
        Complex.exp ((n : ℂ) * ((ρ : ℂ) + Complex.I * (u : ℂ))) *
          hookDivGenFun t x (Complex.exp (-((ρ : ℂ) + Complex.I * (u : ℂ)))) := by
  let z : ℝ → ℂ := fun τ ↦ (ρ : ℂ) + Complex.I * (τ : ℂ)
  let g : ℝ → ℂ := fun τ ↦ Complex.exp ((n : ℂ) * z τ) * hookDivGenFun t x (Complex.exp (-z τ))
  have hq (τ : ℝ) : ‖Complex.exp (-z τ)‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]; simp [z, hρ]
  have hxq (τ : ℝ) : ‖x * (Complex.exp (-z τ)) ^ t‖ < 1 := by
    rw [norm_mul, norm_pow]; exact (mul_le_of_le_one_left (by positivity) hx).trans_lt
      (pow_lt_one₀ (norm_nonneg _) (hq τ) (by omega))
  let μ : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
  let F : ℕ → ℝ → ℂ := fun m τ ↦
    Polynomial.eval x (Nat.Partition.hookDivPoly ℂ t m) * (Complex.exp (-z τ)) ^ m *
      Complex.exp ((n : ℂ) * z τ)
  have hF_sum : Summable (fun m : ℕ ↦ ∫ τ, ‖F m τ‖ ∂μ) := by
    refine ((Combinatorics.summable_real_weightedPartitionCount_mul_pow
      Combinatorics.hasPolyWeightGrowth_const_one (q := Real.exp (-ρ))
        (by rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; linarith)).mul_left
      (2 * Real.pi * Real.exp ((n : ℝ) * ρ))).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun m ↦ ?_
    have hle_card : ‖Polynomial.eval x (Nat.Partition.hookDivPoly ℂ t m)‖ ≤
        (Fintype.card m.Partition : ℝ) := by
      rw [Nat.Partition.eval_hookDivPoly]; refine (norm_sum_le _ _).trans ?_
      simpa only [norm_pow] using
        (Finset.sum_le_sum fun _ _ ↦ pow_le_one₀ (norm_nonneg x) hx).trans_eq (by simp)
    have hFn (τ : ℝ) : ‖F m τ‖ = Real.exp ((n : ℝ) * ρ) *
        (‖Polynomial.eval x (Nat.Partition.hookDivPoly ℂ t m)‖ * Real.exp (-ρ) ^ m) := by
      dsimp [F, z]; rw [norm_mul, norm_mul, norm_pow, Complex.norm_exp, Complex.norm_exp,
        show (-((ρ : ℂ) + Complex.I * (τ : ℂ))).re = -ρ by simp,
        show ((n : ℂ) * ((ρ : ℂ) + Complex.I * (τ : ℂ))).re = (n : ℝ) * ρ by
          rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]; simp]; ring
    simp_rw [hFn]; rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ,
      Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith [Real.pi_pos]),
      Combinatorics.weightedPartitionCount_const_one,
      show Real.pi - -Real.pi = 2 * Real.pi by ring]
    calc _ ≤ (2 * Real.pi * Real.exp ((n : ℝ) * ρ)) *
          ((Fintype.card m.Partition : ℝ) * Real.exp (-ρ) ^ m) := by
          rw [mul_assoc (2 * Real.pi)]; gcongr
      _ = _ := by ring
  have htsum_int := MeasureTheory.integral_tsum_of_summable_integral_norm
    (fun m ↦ (by fun_prop : Continuous (F m)).integrableOn_Ioc) hF_sum
  have hint_cexp (k : ℤ) : (∫ τ in -Real.pi..Real.pi, Complex.exp (Complex.I * k * τ)) =
      if k = 0 then 2 * (Real.pi : ℂ) else 0 := by
    by_cases hk : k = 0; · subst hk; simp [sub_neg_eq_add, two_mul]
    simp only [hk, ↓reduceIte]
    have hc : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ ↦
          Complex.exp (Complex.I * (k : ℂ) * y) / (Complex.I * (k : ℂ))) (fun τ _ ↦ by
        simpa [mul_div_cancel_right₀ _ hc] using ((Complex.ofRealCLM.hasDerivAt
          (x := τ)).const_mul (Complex.I * (k : ℂ))).cexp.div_const (Complex.I * (k : ℂ)))
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      show Complex.I * k * (Real.pi : ℂ) = Complex.I * k * ((-Real.pi : ℝ) : ℂ) +
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self]
  have hterm (m : ℕ) : (∫ τ, F m τ ∂μ) = if m = n then
      2 * (Real.pi : ℂ) * Polynomial.eval x (Nat.Partition.hookDivPoly ℂ t n) else 0 := by
    rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    simp_rw [show ∀ τ : ℝ, F m τ = (Polynomial.eval x (Nat.Partition.hookDivPoly ℂ t m) *
        Complex.exp (((n : ℂ) - m) * ρ)) * Complex.exp (Complex.I * ((n - m : ℤ) : ℂ) * τ) from
      fun τ ↦ by dsimp [F, z]; rw [← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add,
        mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring,
      intervalIntegral.integral_const_mul, hint_cexp]
    by_cases hmn : m = n
    · subst hmn; simp only [↓reduceIte, sub_self, zero_mul, Complex.exp_zero, mul_one]; ring
    · have hnm : (n : ℤ) - (m : ℤ) ≠ 0 := by omega
      simp only [hmn, hnm, ↓reduceIte, mul_zero]
  have hint_g : (∫ τ in -Real.pi..Real.pi, g τ) =
      2 * (Real.pi : ℂ) * Polynomial.eval x (Nat.Partition.hookDivPoly ℂ t n) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    simp_rw [show ∀ τ : ℝ, g τ = ∑' m : ℕ, F m τ from fun τ ↦ by
      dsimp [g, F]; rw [hookDivGenFun_eq_tsum_eval_hookDivPoly ht (hq τ) (hxq τ),
        ← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring]
    rw [← htsum_int, tsum_eq_single n (fun m hmn ↦ by rw [hterm m]; simp [hmn]), hterm n]; simp
  change _ = (1 / (2 * (Real.pi : ℂ))) * ∫ τ in -Real.pi..Real.pi, g τ
  rw [hint_g]; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

private lemma norm_inv_one_sub_mul_cexp_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (φ : ℝ) :
    ‖(1 - (r : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)))⁻¹‖ ≤
      (1 - r)⁻¹ * Real.exp (-r * (1 - Real.cos φ) / 8) := by
  have hcos_lo := Real.neg_one_le_cos φ; have hcos_hi := Real.cos_le_one φ
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1; let x := 2 * r * (1 - Real.cos φ)
  have hx0 : 0 ≤ x := by dsimp [x]; nlinarith
  have hx4 : x ≤ 4 := by dsimp [x]; nlinarith
  have hexp : Real.exp (x / 8) ≤ 1 + x := by
    have h1 : 1 - x / 8 ≤ Real.exp (-x / 8) := by linarith [Real.add_one_le_exp (-x / 8)]
    have h2 := mul_le_mul_of_nonneg_right ((by nlinarith : 1 ≤ (1 + x) * (1 - x / 8)).trans
      (mul_le_mul_of_nonneg_left h1 (by positivity))) (Real.exp_nonneg (x / 8))
    rwa [one_mul, mul_assoc, ← Real.exp_add, show -x / 8 + x / 8 = 0 by ring, Real.exp_zero,
      mul_one] at h2
  have hsq_norm : ‖1 - (r : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))‖ ^ 2 =
      r ^ 2 - 2 * r * Real.cos φ + 1 := by
    rw [show 1 - (r : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) =
        1 - (r : ℂ) * Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) by push_cast; ring_nf,
      Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      Real.cos_neg, Complex.sub_im, Complex.one_im, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq φ
  have hw_ge : (1 - r) * Real.exp (r * (1 - Real.cos φ) / 8) ≤
      ‖1 - (r : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))‖ := by
    have hsq_ge : ((1 - r) * Real.exp (r * (1 - Real.cos φ) / 8)) ^ 2 ≤
        ‖1 - (r : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))‖ ^ 2 := by
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add,
        show r * (1 - Real.cos φ) / 8 + r * (1 - Real.cos φ) / 8 = x / 8 by dsimp [x]; ring,
        hsq_norm]
      exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans
        (by nlinarith [mul_le_of_le_one_left hx0 (by nlinarith : (1 - r) ^ 2 ≤ 1)])
    nlinarith [norm_nonneg (1 - (r : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))),
      (by positivity : 0 < (1 - r) * Real.exp (r * (1 - Real.cos φ) / 8))]
  rw [norm_inv]; exact (inv_anti₀ (by positivity) hw_ge).trans_eq <| by
    rw [mul_inv, ← Real.exp_neg]; congr 2; ring

private lemma qPochhammerInf_real_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < TauCeti.qPochhammerInf r r := by
  have hr_norm : ‖r‖ < 1 := by simpa [Real.norm_of_nonneg hr0] using hr1
  exact lt_of_le_of_ne (ge_of_tendsto (TauCeti.tendsto_qPochhammer hr_norm r)
    (Eventually.of_forall fun m ↦ (TauCeti.qPochhammer_pos hr1 hr0 hr1.le m).le))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hr_norm hr_norm).symm

private lemma norm_inv_qPochhammerInf_cexp_le {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) (K : ℕ)
    (hKρ : (K : ℝ) * ρ ≤ 1) :
    ‖(TauCeti.qPochhammerInf (Complex.exp (-((ρ : ℂ) + Complex.I * (θ : ℂ))))
        (Complex.exp (-((ρ : ℂ) + Complex.I * (θ : ℂ)))))⁻¹‖ ≤
      (TauCeti.qPochhammerInf (Real.exp (-ρ)) (Real.exp (-ρ)))⁻¹ *
        Real.exp (-Real.exp (-1) / 8 * ∑ j ∈ Finset.Icc 1 K, (1 - Real.cos ((j : ℝ) * θ))) := by
  let q : ℂ := Complex.exp (-((ρ : ℂ) + Complex.I * (θ : ℂ))); let qR : ℝ := Real.exp (-ρ)
  have hqR0 : 0 < qR := Real.exp_pos _
  have hqR1 : qR < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hqR_norm : ‖qR‖ < 1 := by simpa [Real.norm_of_nonneg hqR0.le] using hqR1
  have hq_norm : ‖q‖ < 1 := by
    rwa [show ‖q‖ = qR by dsimp [q, qR]; rw [Complex.norm_exp]; congr 1; simp]
  let fC : ℕ → ℂ := fun k ↦ (1 - q ^ (k + 1))⁻¹; let fR : ℕ → ℝ := fun k ↦ (1 - qR ^ (k + 1))⁻¹
  have hfR0 (k : ℕ) : 0 ≤ fR k := inv_nonneg.mpr (sub_nonneg.mpr (pow_le_one₀ hqR0.le hqR1.le))
  have hfac (k : ℕ) : ‖fC k‖ ≤ fR k *
      Real.exp (-qR ^ (k + 1) * (1 - Real.cos (((k + 1 : ℕ) : ℝ) * θ)) / 8) := by
    dsimp [fC, fR]; rw [show q ^ (k + 1) = ((qR ^ (k + 1) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((((k + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ)) by
      dsimp [q, qR]; rw [← Complex.exp_nat_mul, ← Real.exp_nat_mul, Complex.ofReal_exp,
        ← Complex.exp_add]; congr 1; push_cast; ring]
    exact norm_inv_one_sub_mul_cexp_le (pow_pos hqR0 _)
      (pow_lt_one₀ hqR0.le hqR1 (Nat.succ_ne_zero k)) _
  have hpR : Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, fR k) atTop
      (𝓝 (TauCeti.qPochhammerInf qR qR)⁻¹) :=
    ((TauCeti.tendsto_qPochhammer hqR_norm qR).inv₀
      (qPochhammerInf_real_pos hqR0.le hqR1).ne').congr fun N ↦ by
        simp [fR, TauCeti.qPochhammer_def, Finset.prod_inv_distrib, pow_succ']
  refine le_of_tendsto_of_tendsto (((continuous_norm.tendsto _).comp ((hasProd_one_sub_pow_succ
    hq_norm).inv₀ (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_norm
      hq_norm)).tendsto_prod_nat).congr fun N ↦ norm_prod _ fC) (hpR.mul_const _) ?_
  filter_upwards [eventually_ge_atTop K] with N hNK
  have hsum_Icc (M : ℕ) : ∑ k ∈ Finset.range M, (1 - Real.cos (((k + 1 : ℕ) : ℝ) * θ)) =
      ∑ j ∈ Finset.Icc 1 M, (1 - Real.cos ((j : ℝ) * θ)) := by
    induction M with | zero => simp | succ M ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (Nat.succ_pos M)]
  have hprod1 : ∏ k ∈ Finset.range K, ‖fC k‖ ≤ (∏ k ∈ Finset.range K, fR k) *
      Real.exp (-Real.exp (-1) / 8 * ∑ j ∈ Finset.Icc 1 K, (1 - Real.cos ((j : ℝ) * θ))) := by
    calc ∏ k ∈ Finset.range K, ‖fC k‖ ≤ ∏ k ∈ Finset.range K,
          (fR k * Real.exp (-Real.exp (-1) / 8 * (1 - Real.cos (((k + 1 : ℕ) : ℝ) * θ)))) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k hk ↦ ?_
          have hkr : ((k + 1 : ℕ) : ℝ) ≤ K := by
            exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
          have hqR_ge : Real.exp (-1) ≤ qR ^ (k + 1) := by
            dsimp [qR]; rw [← Real.exp_nat_mul, Real.exp_le_exp]
            linarith [(mul_le_mul_of_nonneg_right hkr hρ.le).trans hKρ]
          have hc := sub_nonneg.mpr (Real.cos_le_one (((k + 1 : ℕ) : ℝ) * θ))
          exact (hfac k).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (hfR0 k))
      _ = _ := by rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, hsum_Icc K]
  have hprod2 :
      ∏ i ∈ Finset.range (N - K), ‖fC (K + i)‖ ≤ ∏ i ∈ Finset.range (N - K), fR (K + i) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ (hfac (K + i)).trans
      (mul_le_of_le_one_right (hfR0 _) (Real.exp_le_one_iff.mpr (by
        have := sub_nonneg.mpr (Real.cos_le_one (((K + i + 1 : ℕ) : ℝ) * θ))
        nlinarith [pow_nonneg hqR0.le (K + i + 1)])))
  rw [← Nat.add_sub_of_le hNK, Finset.prod_range_add, Finset.prod_range_add]
  exact (mul_le_mul hprod1 hprod2 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    (mul_nonneg (Finset.prod_nonneg fun k _ ↦ hfR0 k) (Real.exp_nonneg _))).trans_eq (by ring)

private lemma exists_inv_qPochhammerInf_sqrt_bound :
    ∃ C > 0, ∃ δ > 0, ∀ {y : ℝ}, 0 < y → y < δ →
      (TauCeti.qPochhammerInf (Real.exp (-y)) (Real.exp (-y)))⁻¹ ≤
        C * Real.sqrt y * Real.exp (Real.pi ^ 2 / (6 * y)) := by
  obtain ⟨C, _, hC⟩ := QSeries.isEquivalent_inv_qPochhammerInf_exp_neg.isBigO.exists_pos
  obtain ⟨δ, hδ, hbd⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hC.bound)
  refine ⟨C / Real.sqrt (2 * Real.pi), by positivity, δ, hδ, fun {y} hy0 hyδ ↦ ?_⟩
  have hqp :=
    (qPochhammerInf_real_pos (Real.exp_nonneg (-y)) (Real.exp_lt_one_iff.mpr (by linarith))).le
  have h1 := hbd (by simpa [Real.dist_eq, abs_of_pos hy0] using hyδ) hy0
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hqp), Real.norm_of_nonneg (by positivity),
    Real.sqrt_div hy0.le] at h1; exact h1.trans_eq (by ring)

private lemma exists_qPochhammerInf_inv_sqrt_bound :
    ∃ C > 0, ∃ δ > 0, ∀ {y : ℝ}, 0 < y → y < δ →
      TauCeti.qPochhammerInf (Real.exp (-y)) (Real.exp (-y)) ≤
        C * (Real.sqrt y)⁻¹ * Real.exp (-Real.pi ^ 2 / (6 * y)) := by
  obtain ⟨C, _, hC⟩ := QSeries.isEquivalent_inv_qPochhammerInf_exp_neg.symm.isBigO.exists_pos
  obtain ⟨δ, hδ, hbd⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hC.bound)
  refine ⟨C * Real.sqrt (2 * Real.pi), by positivity, δ, hδ, fun {y} hy0 hyδ ↦ ?_⟩
  have hqp :=
    qPochhammerInf_real_pos (Real.exp_nonneg (-y)) (Real.exp_lt_one_iff.mpr (by linarith))
  have h1 := hbd (by simpa [Real.dist_eq, abs_of_pos hy0] using hyδ) hy0
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (inv_nonneg.mpr hqp.le),
    Real.sqrt_div hy0.le] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 hqp.le
  rw [mul_assoc C, inv_mul_cancel₀ hqp.ne', mul_one] at h2
  exact ((le_div_iff₀' (by positivity : 0 < Real.sqrt y / Real.sqrt (2 * Real.pi) *
    Real.exp (Real.pi ^ 2 / (6 * y)))).mpr h2).trans_eq
    (by rw [neg_div, Real.exp_neg, div_eq_mul_inv, mul_inv, inv_div]; ring)

private lemma exists_stolz_qPoch_bound {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ C > 0, ∃ δ > 0, ∀ {w : ℂ}, 0 < w.re → |w.im| ≤ Δ * w.re → ‖w‖ < δ →
      ‖TauCeti.qPochhammerInf (Complex.exp (-w)) (Complex.exp (-w))‖ ≤
        C * (Real.sqrt ‖w / (2 * (Real.pi : ℂ))‖)⁻¹ * Real.exp (-(Real.pi ^ 2 / 6) * w⁻¹.re) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    (QSeries.isEquivalent_qPochhammerInf_cexp_neg_stolz hΔ).isBigO.exists_pos
  obtain ⟨δ, hδ, hbd⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hC.bound)
  refine ⟨C, hC_pos, δ, hδ, fun {w} hw_re hw_stolz hw_δ ↦ ?_⟩
  have h1 := hbd (by rwa [dist_zero_right]) ⟨hw_re, hw_stolz⟩
  rw [norm_inv, norm_mul, mul_inv, show ‖(w / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2)‖ =
      Real.sqrt ‖w / (2 * (Real.pi : ℂ))‖ by
    simpa [Real.sqrt_eq_rpow] using Complex.norm_cpow_of_imp
      (z := w / (2 * (Real.pi : ℂ))) (w := (1 : ℂ) / 2) (fun _ h ↦ by norm_num at h),
    Complex.norm_exp, ← Real.exp_neg, show (Real.pi : ℂ) ^ 2 / (6 * w) =
      ((Real.pi ^ 2 / 6 : ℝ) : ℂ) * w⁻¹ by push_cast; ring, Complex.re_ofReal_mul] at h1
  exact h1.trans_eq (by ring)

private lemma tendsto_saddleRadius : Tendsto saddleRadius atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ((tendsto_const_nhds.div_atTop
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop
      (by norm_num)))).congr fun n ↦ (congr_fun saddleRadius_def n).symm)
    (eventually_atTop.mpr ⟨1, fun _ hn ↦ saddleRadius_pos hn⟩)

private lemma saddleRadius_eq_mul_rpow {n : ℕ} (hn : 1 ≤ n) :
    saddleRadius n = (Real.pi / Real.sqrt 6) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [saddleRadius_def]; dsimp only; rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6),
    Real.sqrt_eq_rpow (n : ℝ), div_eq_mul_inv, mul_inv, ← Real.rpow_neg hn0.le]; ring

private lemma one_div_saddleRadius_eq {n : ℕ} (hn : 1 ≤ n) :
    1 / saddleRadius n = (Real.sqrt 6 / Real.pi) * (n : ℝ) ^ (1 / 2 : ℝ) := by
  rw [saddleRadius_eq_mul_rpow hn, one_div, mul_inv, inv_div,
    ← Real.rpow_neg (Nat.cast_nonneg n), neg_neg]

private lemma n_mul_saddleRadius_add_pi_sq_div {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * saddleRadius n + Real.pi ^ 2 / (6 * saddleRadius n) =
      Real.pi * Real.sqrt (2 * (n : ℝ) / 3) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hρ_pos := saddleRadius_pos hn
  have hsq := pi_sq_div_six_saddleRadius_sq hn; rw [div_eq_iff (by positivity)] at hsq
  have h_eq : (n : ℝ) * saddleRadius n = Real.pi ^ 2 / (6 * saddleRadius n) :=
    (eq_div_iff (by positivity)).mpr (by linarith)
  have h2 : 2 * ((n : ℝ) * saddleRadius n) = Real.pi * Real.sqrt (2 * (n : ℝ) / 3) := by
    refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp ?_
    rw [mul_pow, mul_pow, mul_pow, saddleRadius_sq hn, Real.sq_sqrt (by positivity)]
    field_simp [hn0.ne']; ring
  linarith

private lemma rpow_mul_exp_neg_rpow_le {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (A : ℝ) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
      (n : ℝ) ^ A * Real.exp (-c * (n : ℝ) ^ δ) ≤ C * (n : ℝ) ^ (-1 : ℝ) := by
  let M : ℕ := Nat.ceil ((A + 1) / δ)
  refine ⟨(M.factorial : ℝ) / c ^ M, by positivity, fun {n} hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hM : A + 1 ≤ (M : ℝ) * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil ((A + 1) / δ))
  refine (mul_le_mul_of_nonneg_left (rpow_neg_le_of_exp_bound hc hn0 M) (by positivity)).trans ?_
  rw [mul_left_comm, ← Real.rpow_add hn0, show A + -(M : ℝ) * δ = A - (M : ℝ) * δ by ring]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
    (by positivity)

/-! ### Shifted saddle radius, Case 1 / Case 0 bound, and near-root Case 2 bound -/

private noncomputable def shiftedRadius (t n : ℕ) : ℝ :=
  saddleRadius n - (Real.pi / (4 * Real.sqrt 6)) / ((t : ℝ) * Real.sqrt (n : ℝ))

private lemma shiftedRadius_bounds {t n : ℕ} (ht : 2 ≤ t) (hn : 1 ≤ n) :
    (7 / 8 : ℝ) * saddleRadius n ≤ shiftedRadius t n ∧ shiftedRadius t n < saddleRadius n := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have ht0 : (0 : ℝ) < t := by positivity
  have hρ := saddleRadius_pos hn; have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have heq : shiftedRadius t n = (1 - 1 / (4 * (t : ℝ))) * saddleRadius n := by
    rw [shiftedRadius, saddleRadius_eq_mul_rpow hn, Real.rpow_neg hn0.le, ← Real.sqrt_eq_rpow]
    field_simp [Real.pi_pos.ne', ht0.ne', (by positivity : Real.sqrt 6 ≠ 0),
      (by positivity : Real.sqrt (n : ℝ) ≠ 0)]
  rw [heq]; refine ⟨mul_le_mul_of_nonneg_right ?_ hρ.le, mul_lt_of_lt_one_left hρ ?_⟩
  · linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8)
      (by linarith : 8 ≤ 4 * (t : ℝ))]
  · linarith [show 0 < 1 / (4 * (t : ℝ)) by positivity]

private lemma hookDivGenFun_zero_real_bound {t : ℕ} (ht : 2 ≤ t) :
    ∃ C₀ > 0, ∀ᶠ n : ℕ in atTop,
      (TauCeti.qPochhammerInf (Real.exp (-shiftedRadius t n))
        (Real.exp (-shiftedRadius t n)))⁻¹ *
        (TauCeti.qPochhammerInf (Real.exp (-((t : ℝ) * shiftedRadius t n)))
          (Real.exp (-((t : ℝ) * shiftedRadius t n)))) ^ t ≤
        C₀ * (saddleRadius n) ^ ((1 - (t : ℝ)) / 2) := by
  obtain ⟨C₁, _, δ₁, hδ₁, hC₁⟩ := exists_inv_qPochhammerInf_sqrt_bound
  obtain ⟨C₂, _, δ₂, hδ₂, hC₂⟩ := exists_qPochhammerInf_inv_sqrt_bound
  have ht0 : (0 : ℝ) < t := by positivity
  have h1t : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
  let C₀ : ℝ := C₁ * C₂ ^ t * (t : ℝ) ^ (-((t : ℝ) / 2)) * (7 / 8 : ℝ) ^ ((1 - (t : ℝ)) / 2)
  refine ⟨C₀, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    ((tendsto_saddleRadius.mono_right nhdsWithin_le_nhds).const_mul (t : ℝ)).eventually
      (gt_mem_nhds (by rw [mul_zero]; exact lt_min hδ₁ hδ₂))] with n hn hδ
  obtain ⟨hlo, hhi⟩ := shiftedRadius_bounds ht hn; have hρ_pos := saddleRadius_pos hn
  have hr_pos : 0 < shiftedRadius t n := lt_of_lt_of_le (by positivity) hlo
  have htr_pos : 0 < (t : ℝ) * shiftedRadius t n := by positivity
  have hqp := qPochhammerInf_real_pos (Real.exp_nonneg _)
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr htr_pos))
  have h1 := hC₁ hr_pos (hhi.trans ((le_mul_of_one_le_left hρ_pos.le h1t).trans_lt
    (lt_of_lt_of_le hδ (min_le_left _ _))))
  have h2 := pow_le_pow_left₀ hqp.le (hC₂ htr_pos
    ((mul_lt_mul_of_pos_left hhi ht0).trans (lt_of_lt_of_le hδ (min_le_right _ _)))) t
  rw [mul_pow, mul_pow, ← Real.exp_nat_mul,
    show (t : ℝ) * (-Real.pi ^ 2 / (6 * ((t : ℝ) * shiftedRadius t n))) =
      -(Real.pi ^ 2 / (6 * shiftedRadius t n)) by field_simp [ht0.ne']] at h2
  have hpow_r : Real.sqrt (shiftedRadius t n) *
      ((Real.sqrt ((t : ℝ) * shiftedRadius t n))⁻¹) ^ t =
      (t : ℝ) ^ (-((t : ℝ) / 2)) * (shiftedRadius t n) ^ ((1 - (t : ℝ)) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.mul_rpow ht0.le hr_pos.le, mul_inv,
      ← Real.rpow_neg hr_pos.le, ← Real.rpow_neg ht0.le, mul_pow,
      ← Real.rpow_mul_natCast hr_pos.le, ← Real.rpow_mul_natCast ht0.le,
      mul_left_comm (shiftedRadius t n ^ (1 / 2 : ℝ)), ← Real.rpow_add hr_pos]
    exact congrArg₂ (· * ·) (congrArg _ (by ring)) (congrArg _ (by ring))
  have hshift : (shiftedRadius t n) ^ ((1 - (t : ℝ)) / 2) ≤
      (7 / 8 : ℝ) ^ ((1 - (t : ℝ)) / 2) * (saddleRadius n) ^ ((1 - (t : ℝ)) / 2) := by
    rw [← Real.mul_rpow (by positivity) hρ_pos.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hlo (by linarith)
  refine ((mul_le_mul h1 h2 (pow_nonneg hqp.le _) (by positivity)).trans_eq (by
    calc _ = (C₁ * C₂ ^ t) * (Real.sqrt (shiftedRadius t n) *
          ((Real.sqrt ((t : ℝ) * shiftedRadius t n))⁻¹) ^ t) *
          (Real.exp (Real.pi ^ 2 / (6 * shiftedRadius t n)) *
            Real.exp (-(Real.pi ^ 2 / (6 * shiftedRadius t n)))) := by ring
      _ = C₁ * C₂ ^ t * (t : ℝ) ^ (-((t : ℝ) / 2)) *
          (shiftedRadius t n) ^ ((1 - (t : ℝ)) / 2) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, hpow_r]; ring)).trans ?_
  dsimp only [C₀]; rw [mul_assoc _ ((7 / 8 : ℝ) ^ _)]
  exact mul_le_mul_of_nonneg_left hshift (by positivity)

private lemma inv_qPochhammerInf_qt_pow_le {t n : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ n) {C₃ δ₃ : ℝ}
    (hC₃ : ∀ {y : ℝ}, 0 < y → y < δ₃ →
      (TauCeti.qPochhammerInf (Real.exp (-y)) (Real.exp (-y)))⁻¹ ≤
        C₃ * Real.sqrt y * Real.exp (Real.pi ^ 2 / (6 * y)))
    (htρ : (t : ℝ) * saddleRadius n < δ₃) (φ : ℝ) (K : ℕ)
    (hKρ : (K : ℝ) * ((t : ℝ) * saddleRadius n) ≤ 1) :
    let q_t : ℂ :=
      Complex.exp (-((((t : ℝ) * saddleRadius n : ℝ) : ℂ) + Complex.I * (φ : ℂ)))
    ‖(TauCeti.qPochhammerInf q_t q_t)⁻¹‖ ^ t ≤
      C₃ ^ t * ((t : ℝ) * saddleRadius n) ^ ((t : ℝ) / 2) *
        Real.exp (Real.pi ^ 2 / (6 * saddleRadius n)) *
        Real.exp (-(t : ℝ) * (Real.exp (-1) / 8) *
          ∑ k ∈ Finset.Icc 1 K, (1 - Real.cos ((k : ℝ) * φ))) := by
  have ht0 : (0 : ℝ) < t := by positivity
  have hρ_pos := saddleRadius_pos hn
  have htρ_pos : 0 < (t : ℝ) * saddleRadius n := by positivity
  refine (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_inv_qPochhammerInf_cexp_le htρ_pos φ K hKρ).trans
      (mul_le_mul_of_nonneg_right (hC₃ htρ_pos htρ) (Real.exp_nonneg _))) t).trans_eq ?_
  rw [mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast htρ_pos.le, show (1 / 2 : ℝ) * (t : ℝ) = (t : ℝ) / 2 by ring,
    show (t : ℝ) * (Real.pi ^ 2 / (6 * ((t : ℝ) * saddleRadius n))) =
      Real.pi ^ 2 / (6 * saddleRadius n) by field_simp [ht0.ne']]
  congr 1; congr 1; ring

private lemma abs_sub_round_two_pi_le (t : ℕ) (u : ℝ) :
    |(t : ℝ) * u - 2 * Real.pi * (round ((t : ℝ) * u / (2 * Real.pi)) : ℝ)| ≤ Real.pi := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [show (t : ℝ) * u - 2 * Real.pi * (round ((t : ℝ) * u / (2 * Real.pi)) : ℝ) = (2 * Real.pi) *
      ((t : ℝ) * u / (2 * Real.pi) - (round ((t : ℝ) * u / (2 * Real.pi)) : ℝ)) by
    field_simp [h2pi.ne'], abs_mul, abs_of_pos h2pi]
  exact (mul_le_mul_of_nonneg_left (abs_sub_round _) h2pi.le).trans_eq (by ring)

private lemma norm_integrand_case1_or_zero_le {t : ℕ} (ht : 2 ≤ t) :
    ∃ C₁ C₂ c₄ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < c₄ ∧
      ∀ᶠ n : ℕ in atTop, ∀ u : ℝ,
        let j := round ((t : ℝ) * u / (2 * Real.pi))
        let φ := (t : ℝ) * u - 2 * Real.pi * (j : ℝ)
        let q : ℂ := Complex.exp (-((shiftedRadius t n : ℂ) + Complex.I * (u : ℂ)))
        let q_t : ℂ := Complex.exp (-((((t : ℝ) * saddleRadius n : ℝ) : ℂ) + Complex.I * (φ : ℂ)))
        (majorCutoff n ≤ |φ| → Real.exp ((n : ℝ) * saddleRadius n) * ‖hookDivGenFun t 0 q‖ *
          ‖(TauCeti.qPochhammerInf q_t q_t)⁻¹‖ ^ t ≤
            C₁ * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) * (n : ℝ) ^ (-1 : ℝ)) ∧
        (j = 0 → |φ| < majorCutoff n →
          Real.exp ((n : ℝ) * saddleRadius n) * ‖hookDivGenFun t 0 q‖ *
              ‖(TauCeti.qPochhammerInf q_t q_t)⁻¹‖ ^ t ≤
            C₂ * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) *
              (n : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-c₄ * (n : ℝ) ^ (3 / 2 : ℝ) * u ^ 2)) := by
  have ht0 : (0 : ℝ) < t := by positivity
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := Nat.Partition.exists_pos_le_sum_one_sub_cos
  obtain ⟨C₀, _, hC₀⟩ := hookDivGenFun_zero_real_bound ht
  obtain ⟨C₃, _, δ₃, hδ₃_pos, hC₃⟩ := exists_inv_qPochhammerInf_sqrt_bound
  let κ : ℝ := Real.sqrt 6 / (2 * Real.pi * (t : ℝ)); let c_min : ℝ := min (κ ^ 3) κ
  let δ : ℝ := (t : ℝ) * (Real.exp (-1) / 8) * c₀ * c_min
  let c₄ : ℝ := (t : ℝ) * (Real.exp (-1) / 8) * c₀ * κ ^ 3 * (t : ℝ) ^ 2
  have hκ_pos : 0 < κ := by positivity
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨C_exp, _, hC_exp⟩ := rpow_mul_exp_neg_rpow_le hδ_pos (by norm_num : (0 : ℝ) < 1 / 14) 0
  let C_base : ℝ := C₀ * C₃ ^ t * (t : ℝ) ^ ((t : ℝ) / 2) * Real.sqrt (Real.pi / Real.sqrt 6)
  refine ⟨C_base * C_exp, C_base, c₄, by positivity, by positivity, by positivity, ?_⟩
  have hρ_small : ∀ᶠ n : ℕ in atTop,
      (t : ℝ) * saddleRadius n < min δ₃ (1 / 2) ∧
        (6 / (Real.pi ^ 2 * (t : ℝ) ^ 2)) * (n : ℝ) ^ (-(3 / 7 : ℝ)) ≤ 1 :=
    (((tendsto_saddleRadius.mono_right nhdsWithin_le_nhds).const_mul (t : ℝ)).eventually
      (gt_mem_nhds (by rw [mul_zero]; exact lt_min hδ₃_pos (by norm_num)))).and
      ((((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 7)).comp
          tendsto_natCast_atTop_atTop).const_mul (6 / (Real.pi ^ 2 * (t : ℝ) ^ 2))).eventually
        (Iic_mem_nhds (by rw [mul_zero]; exact zero_lt_one)))
  filter_upwards [eventually_ge_atTop 1, hC₀, hρ_small] with n hn _ ⟨hδ₃, hKφ⟩ u j φ q q_t
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hρ_pos := saddleRadius_pos hn; have htρ_pos : 0 < (t : ℝ) * saddleRadius n := by positivity
  have hr_pos : 0 < shiftedRadius t n :=
    lt_of_lt_of_le (by positivity) (shiftedRadius_bounds ht hn).1
  have hq_norm : ‖q‖ = Real.exp (-shiftedRadius t n) := by dsimp [q]; rw [Complex.norm_exp]; simp
  have hq : ‖q‖ < 1 := by rw [hq_norm, Real.exp_lt_one_iff]; linarith
  have hgf0 : ‖hookDivGenFun t 0 q‖ ≤ C₀ * (saddleRadius n) ^ ((1 - (t : ℝ)) / 2) :=
    (norm_hookDivGenFun_zero_le (by omega : 1 ≤ t) hq).trans (by
      rwa [show ‖q‖ ^ t = Real.exp (-((t : ℝ) * shiftedRadius t n)) by
        rw [hq_norm, ← Real.exp_nat_mul]; congr 1; ring, hq_norm])
  let K : ℕ := Nat.floor (1 / ((t : ℝ) * saddleRadius n))
  have htρ_half : (t : ℝ) * saddleRadius n < 1 / 2 := lt_of_lt_of_le hδ₃ (min_le_right _ _)
  have h2_le : (2 : ℝ) ≤ 1 / ((t : ℝ) * saddleRadius n) := (le_div_iff₀ htρ_pos).mpr (by linarith)
  have hK1 : 1 ≤ K := Nat.le_floor (by simp only [Nat.cast_one]; linarith)
  have hK_le : (K : ℝ) ≤ 1 / ((t : ℝ) * saddleRadius n) := Nat.floor_le (by positivity)
  have hKρ_le : (K : ℝ) * ((t : ℝ) * saddleRadius n) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hK_le htρ_pos.le).trans_eq (one_div_mul_cancel htρ_pos.ne')
  have hK_ge : κ * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (K : ℝ) := by
    have heq : (1 / ((t : ℝ) * saddleRadius n)) / 2 = κ * (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [div_mul_eq_div_mul_one_div, one_div_saddleRadius_eq hn]; dsimp [κ]; ring
    linarith [Nat.sub_one_lt_floor (1 / ((t : ℝ) * saddleRadius n)), h2_le]
  have hK3 : κ ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ) ≤ (K : ℝ) ^ 3 := by
    have hp := pow_le_pow_left₀ (by positivity) hK_ge 3
    rwa [mul_pow, ← Real.rpow_mul_natCast hn0.le,
      show (1 / 2 : ℝ) * (3 : ℕ) = (3 / 2 : ℝ) by norm_num] at hp
  have hsad_pow : (saddleRadius n) ^ ((1 - (t : ℝ)) / 2) * (saddleRadius n) ^ ((t : ℝ) / 2) =
      Real.sqrt (Real.pi / Real.sqrt 6) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_add hρ_pos, show (1 - (t : ℝ)) / 2 + (t : ℝ) / 2 = 1 / 2 by ring,
      saddleRadius_eq_mul_rpow hn, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hn0.le, ← Real.sqrt_eq_rpow (Real.pi / Real.sqrt 6)]; norm_num
  let E : ℝ := Real.exp (-(t : ℝ) * (Real.exp (-1) / 8) *
    ∑ k ∈ Finset.Icc 1 K, (1 - Real.cos ((k : ℝ) * φ)))
  have hpref : Real.exp ((n : ℝ) * saddleRadius n) * ‖hookDivGenFun t 0 q‖ *
      ‖(TauCeti.qPochhammerInf q_t q_t)⁻¹‖ ^ t ≤
      C_base * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) * (n : ℝ) ^ (-(1 / 4 : ℝ)) * E := by
    have hqt := inv_qPochhammerInf_qt_pow_le (by omega : 1 ≤ t) hn hC₃
      (lt_of_lt_of_le hδ₃ (min_le_left _ _)) φ K hKρ_le
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hgf0 (Real.exp_nonneg _)) hqt
      (pow_nonneg (norm_nonneg _) _) (by positivity)).trans_eq ?_
    rw [Real.mul_rpow ht0.le hρ_pos.le, show Real.exp ((n : ℝ) * saddleRadius n) *
        (C₀ * saddleRadius n ^ ((1 - (t : ℝ)) / 2)) * (C₃ ^ t * ((t : ℝ) ^ ((t : ℝ) / 2) *
        saddleRadius n ^ ((t : ℝ) / 2)) * Real.exp (Real.pi ^ 2 / (6 * saddleRadius n)) * E) =
        (C₀ * C₃ ^ t * (t : ℝ) ^ ((t : ℝ) / 2)) * (saddleRadius n ^ ((1 - (t : ℝ)) / 2) *
        saddleRadius n ^ ((t : ℝ) / 2)) * (Real.exp ((n : ℝ) * saddleRadius n) *
        Real.exp (Real.pi ^ 2 / (6 * saddleRadius n))) * E by ring,
      hsad_pow, ← Real.exp_add, n_mul_saddleRadius_add_pi_sq_div hn]
    dsimp only [C_base]; ring
  have hφ_hi : |φ| ≤ Real.pi := abs_sub_round_two_pi_le t u
  have hcut_sq : majorCutoff n ^ 2 = (n : ℝ) ^ (-(10 / 7 : ℝ)) := by
    rw [majorCutoff_def, sq, ← Real.rpow_add hn0]; norm_num
  constructor
  · intro hφ_lo
    have hmin_ge : c_min * (n : ℝ) ^ (1 / 14 : ℝ) ≤ min ((K : ℝ) ^ 3 * φ ^ 2) (K : ℝ) := by
      refine le_min ?_ ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
        ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
          hκ_pos.le).trans hK_ge))
      have hφ_sq : (n : ℝ) ^ (-(10 / 7 : ℝ)) ≤ φ ^ 2 := by
        rw [← sq_abs φ, ← hcut_sq]; exact pow_le_pow_left₀ (majorCutoff_pos hn).le hφ_lo 2
      exact (le_of_eq (by rw [mul_assoc, ← Real.rpow_add hn0,
        show (3 / 2 : ℝ) + -(10 / 7 : ℝ) = 1 / 14 by norm_num])).trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
          (by positivity)).trans (mul_le_mul hK3 hφ_sq (by positivity) (by positivity)))
    have hcos := (mul_le_mul_of_nonneg_left hmin_ge hc₀_pos.le).trans (hc₀ K hK1 φ hφ_hi)
    have hexp_le : E ≤ C_exp * (n : ℝ) ^ (-1 : ℝ) := by
      refine (Real.exp_le_exp.mpr ?_).trans (by simpa [Real.rpow_zero] using hC_exp hn)
      have := mul_le_mul_of_nonneg_left hcos (by positivity : 0 ≤ (t : ℝ) * (Real.exp (-1) / 8))
      dsimp only [δ]; linarith
    exact (hpref.trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)) (by positivity))
      hexp_le (Real.exp_nonneg _) (by positivity))).trans_eq (by ring)
  · intro hj0 hφ_lt
    have hφ_eq : φ = (t : ℝ) * u := by dsimp [φ]; rw [hj0]; simp
    have hK2φ2 : (K : ℝ) ^ 2 * φ ^ 2 ≤ 1 := by
      have hK2 : (K : ℝ) ^ 2 ≤ (6 / (Real.pi ^ 2 * (t : ℝ) ^ 2)) * (n : ℝ) :=
        (pow_le_pow_left₀ (by positivity) hK_le 2).trans_eq (by
          rw [div_pow, one_pow, mul_pow, saddleRadius_sq hn]; field_simp [Real.pi_pos.ne', ht0.ne'])
      have hφ2 : φ ^ 2 ≤ (n : ℝ) ^ (-(10 / 7 : ℝ)) := by
        rw [← sq_abs φ, ← hcut_sq]; exact pow_le_pow_left₀ (abs_nonneg _) hφ_lt.le 2
      exact ((mul_le_mul hK2 hφ2 (sq_nonneg _) (by positivity)).trans_eq (by
        rw [mul_assoc, ← Real.rpow_one_add' hn0.le (by norm_num : (1 : ℝ) + -(10 / 7) ≠ 0)]
        norm_num)).trans hKφ
    have hcos := hc₀ K hK1 φ hφ_hi
    rw [min_eq_left (by nlinarith [show (0 : ℝ) ≤ K by positivity]), hφ_eq] at hcos
    have hlow : c₀ * (κ ^ 3 * (t : ℝ) ^ 2 * (n : ℝ) ^ (3 / 2 : ℝ) * u ^ 2) ≤
        ∑ k ∈ Finset.Icc 1 K, (1 - Real.cos ((k : ℝ) * φ)) := by
      rw [hφ_eq]; exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hK3 (sq_nonneg _)) hc₀_pos.le).trans hcos)
    have hexp_le : E ≤ Real.exp (-c₄ * (n : ℝ) ^ (3 / 2 : ℝ) * u ^ 2) := by
      rw [Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ (t : ℝ) * (Real.exp (-1) / 8))
      dsimp only [c₄]; linarith
    exact hpref.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))

private lemma cexp_root_pow (z₀ : ℂ) {t m : ℕ} (ht : t ≠ 0) (j k_int r_int : ℤ)
    (hmj : (m : ℤ) * j = (t : ℤ) * k_int + r_int) :
    (Complex.exp (-z₀) *
        Complex.exp (-Complex.I * ((2 * Real.pi * (j : ℝ) / (t : ℝ) : ℝ) : ℂ))) ^ m =
      Complex.exp (-((m : ℂ) * z₀)) *
        Complex.exp (-Complex.I * ((2 * Real.pi * (r_int : ℝ) / (t : ℝ) : ℝ) : ℂ)) := by
  have htC : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ht
  have hmjC : (m : ℂ) * (j : ℂ) = (t : ℂ) * (k_int : ℂ) + (r_int : ℂ) := by exact_mod_cast hmj
  rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  refine congrArg₂ (· * ·) (by congr 1; ring) ?_
  rw [show (m : ℂ) * (-Complex.I * ((2 * Real.pi * (j : ℝ) / (t : ℝ) : ℝ) : ℂ)) =
      -Complex.I * ((2 * Real.pi * (r_int : ℝ) / (t : ℝ) : ℝ) : ℂ) +
        ((-k_int : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
    push_cast; rw [show (m : ℂ) * (-Complex.I * (2 * (Real.pi : ℂ) * (j : ℂ) / (t : ℂ))) =
      -Complex.I * (2 * (Real.pi : ℂ) * ((m : ℂ) * (j : ℂ)) / (t : ℂ)) by ring, hmjC]
    field_simp [htC]; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma cos_pair_sum_ge {t n K : ℕ} (ht : 2 ≤ t) (hn : 1 ≤ n) {j : ℤ} (hj0 : j ≠ 0)
    (hjt : j.natAbs < t) {u φ : ℝ} (hφ : φ = (t : ℝ) * u - 2 * Real.pi * (j : ℝ))
    (hφ_lt : |φ| < majorCutoff n) (hK_le : (K : ℝ) ≤ 1 / ((7 / 8 : ℝ) * saddleRadius n))
    (hcut_rat : majorCutoff n ≤ (7 / 4 : ℝ) * saddleRadius n) :
    ((K / 2 : ℕ) : ℝ) * (1 - Real.cos (Real.pi / (t : ℝ))) ≤
      ∑ k ∈ Finset.Icc 1 K, (1 - Real.cos ((k : ℝ) * u)) := by
  have ht0 : (0 : ℝ) < t := by positivity
  have hρ_pos := saddleRadius_pos hn
  have hpi_t0 : 0 ≤ Real.pi / (t : ℝ) := div_nonneg Real.pi_pos.le ht0.le
  have hpi_t_le : Real.pi / (t : ℝ) ≤ Real.pi :=
    div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ t))
  have hnot_dvd : ¬ (t : ℤ) ∣ j := fun hd ↦
    absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hj0) (Int.natCast_dvd.mp hd)) (not_le.mpr hjt)
  have hcut_pi_t : majorCutoff n ≤ (7 / 8 : ℝ) * Real.pi * saddleRadius n :=
    hcut_rat.trans ((mul_le_mul_of_nonneg_right
      (by linarith [Real.two_le_pi] : (7 / 4 : ℝ) ≤ (7 / 8 : ℝ) * Real.pi) hρ_pos.le).trans_eq
      (by ring))
  have hpair_single : ∀ k ∈ Finset.Icc 1 K, ¬ (t : ℤ) ∣ (k : ℤ) * j →
      1 - Real.cos (Real.pi / (t : ℝ)) ≤ 1 - Real.cos ((k : ℝ) * u) := fun k hk hnd ↦ by
    have hk_le : (k : ℝ) ≤ 1 / ((7 / 8 : ℝ) * saddleRadius n) :=
      (by exact_mod_cast (Finset.mem_Icc.mp hk).2 : (k : ℝ) ≤ (K : ℝ)).trans hK_le
    have hkθ : |(k : ℝ) * (φ / (t : ℝ))| ≤ Real.pi / (t : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity), abs_div, abs_of_pos ht0]
      exact (mul_le_mul hk_le ((div_le_div_of_nonneg_right hφ_lt.le ht0.le).trans
        (div_le_div_of_nonneg_right hcut_pi_t ht0.le)) (by positivity) (by positivity)).trans_eq
        (by field_simp [hρ_pos.ne', ht0.ne'])
    let a : ℤ := (k : ℤ) * j; let q_int := a / (t : ℤ); let r_int := a % (t : ℤ)
    have hr_ne : r_int ≠ 0 := fun h ↦ hnd (Int.dvd_of_emod_eq_zero h)
    have hr0 := Int.emod_nonneg a (by positivity : (t : ℤ) ≠ 0)
    have hr_lt := Int.emod_lt_of_pos a (by positivity : (0 : ℤ) < t)
    have hr1 : (1 : ℝ) ≤ (r_int : ℝ) := by exact_mod_cast (by omega : 1 ≤ r_int)
    have hrt1 : (r_int : ℝ) ≤ (t : ℝ) - 1 := by exact_mod_cast (by omega : r_int ≤ t - 1)
    let ψ : ℝ := 2 * Real.pi * (r_int : ℝ) / (t : ℝ) + (k : ℝ) * (φ / (t : ℝ))
    have h2pi_t : 2 * Real.pi / (t : ℝ) = 2 * (Real.pi / (t : ℝ)) := by ring
    have hψ_lo : Real.pi / (t : ℝ) ≤ ψ := by
      have h1 : 2 * Real.pi / (t : ℝ) ≤ 2 * Real.pi * (r_int : ℝ) / (t : ℝ) :=
        div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) ht0.le
      dsimp [ψ]; linarith [(abs_le.mp hkθ).1, h2pi_t]
    have hψ_hi : ψ ≤ 2 * Real.pi - Real.pi / (t : ℝ) := by
      have h1 : 2 * Real.pi * (r_int : ℝ) / (t : ℝ) ≤ 2 * Real.pi - 2 * Real.pi / (t : ℝ) :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrt1 (by positivity))
          ht0.le).trans_eq (by field_simp [ht0.ne'])
      dsimp [ψ]; linarith [(abs_le.mp hkθ).2, h2pi_t]
    have hku : (k : ℝ) * u = ψ + (q_int : ℝ) * (2 * Real.pi) := by
      have ha_eq : (k : ℝ) * (j : ℝ) = (t : ℝ) * (q_int : ℝ) + (r_int : ℝ) := by
        exact_mod_cast (Int.mul_ediv_add_emod a (t : ℤ)).symm
      rw [show u = (2 * Real.pi * (j : ℝ) + φ) / (t : ℝ) by rw [hφ]; field_simp [ht0.ne']; ring]
      dsimp [ψ]; rw [show 2 * Real.pi * (r_int : ℝ) / (t : ℝ) + (k : ℝ) * (φ / (t : ℝ)) +
          (q_int : ℝ) * (2 * Real.pi) = 2 * Real.pi * ((t : ℝ) * (q_int : ℝ) + (r_int : ℝ)) /
          (t : ℝ) + (k : ℝ) * (φ / (t : ℝ)) by field_simp [ht0.ne']; ring, ← ha_eq]; ring
    rw [hku, Real.cos_add_int_mul_two_pi]
    have hcos_le : Real.cos ψ ≤ Real.cos (Real.pi / (t : ℝ)) := by
      rcases le_or_gt ψ Real.pi with hψ | hψ
      · exact Real.strictAntiOn_cos.antitoneOn ⟨hpi_t0, hpi_t_le⟩ ⟨by linarith, hψ⟩ hψ_lo
      · simpa [Real.cos_two_pi_sub] using Real.strictAntiOn_cos.antitoneOn ⟨hpi_t0, hpi_t_le⟩
          ⟨by linarith, by linarith⟩ (by linarith : Real.pi / (t : ℝ) ≤ 2 * Real.pi - ψ)
    linarith
  have hsum_Icc_two_mul : ∀ M : ℕ, ∑ k ∈ Finset.Icc 1 (2 * M), (1 - Real.cos ((k : ℝ) * u)) =
      ∑ m ∈ Finset.range M, ((1 - Real.cos (((2 * m + 1 : ℕ) : ℝ) * u)) +
        (1 - Real.cos (((2 * m + 2 : ℕ) : ℝ) * u))) := fun M ↦ by
    induction M with | zero => simp | succ M ih =>
      rw [show 2 * (M + 1) = (2 * M + 1) + 1 by ring, Finset.sum_Icc_succ_top (by omega),
        Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]; ring
  have hsub : ∑ k ∈ Finset.Icc 1 (2 * (K / 2)), (1 - Real.cos ((k : ℝ) * u)) ≤
      ∑ k ∈ Finset.Icc 1 K, (1 - Real.cos ((k : ℝ) * u)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
      fun _ _ _ ↦ sub_nonneg.mpr (Real.cos_le_one _)
  rw [hsum_Icc_two_mul] at hsub
  have hpair : ∑ m ∈ Finset.range (K / 2), (1 - Real.cos (Real.pi / (t : ℝ))) ≤
      ∑ m ∈ Finset.range (K / 2), ((1 - Real.cos (((2 * m + 1 : ℕ) : ℝ) * u)) +
        (1 - Real.cos (((2 * m + 2 : ℕ) : ℝ) * u))) := Finset.sum_le_sum fun m hm ↦ by
    have hm_lt := Finset.mem_range.mp hm
    by_cases h1 : (t : ℤ) ∣ ((2 * m + 1 : ℕ) : ℤ) * j
    · have h2 : ¬ (t : ℤ) ∣ ((2 * m + 2 : ℕ) : ℤ) * j := fun h2 ↦ hnot_dvd (by
        have hs := Int.dvd_sub h2 h1; rw [← sub_mul, show (((2 * m + 2 : ℕ) : ℤ) -
          ((2 * m + 1 : ℕ) : ℤ)) = 1 by push_cast; ring, one_mul] at hs; exact hs)
      linarith [hpair_single _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h2,
        sub_nonneg.mpr (Real.cos_le_one (((2 * m + 1 : ℕ) : ℝ) * u))]
    · linarith [hpair_single _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h1,
        sub_nonneg.mpr (Real.cos_le_one (((2 * m + 2 : ℕ) : ℝ) * u))]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hpair; exact hpair.trans hsub

private lemma stolz_qt_pow_le {t n : ℕ} (ht : 2 ≤ t) (hn : 1 ≤ n) {C₂ δ₂ : ℝ} (hC₂_pos : 0 < C₂)
    (hC₂_bd : ∀ {w : ℂ}, 0 < w.re → |w.im| ≤ 1 * w.re → ‖w‖ < δ₂ →
      ‖TauCeti.qPochhammerInf (Complex.exp (-w)) (Complex.exp (-w))‖ ≤
        C₂ * (Real.sqrt ‖w / (2 * (Real.pi : ℂ))‖)⁻¹ * Real.exp (-(Real.pi ^ 2 / 6) * w⁻¹.re))
    {z₀ : ℂ} (hz₀_re : z₀.re = shiftedRadius t n) (hz₀_stolz : |z₀.im| ≤ 1 * z₀.re)
    (htz_ball : ‖(t : ℂ) * z₀‖ < δ₂) :
    ‖TauCeti.qPochhammerInf (Complex.exp (-((t : ℂ) * z₀)))
        (Complex.exp (-((t : ℂ) * z₀)))‖ ^ t ≤
      C₂ ^ t * (16 * Real.sqrt 6 / 7) ^ ((t : ℝ) / 2) * (n : ℝ) ^ ((t : ℝ) / 4) *
        Real.exp (-(Real.pi ^ 2 / 6 * ((z₀)⁻¹).re)) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have ht0 : (0 : ℝ) < t := by positivity
  have h1t : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  have hr_lo := (shiftedRadius_bounds ht hn).1
  have hr_pos : 0 < shiftedRadius t n :=
    lt_of_lt_of_le (mul_pos (by norm_num) (saddleRadius_pos hn)) hr_lo
  have htz_re : 0 < ((t : ℂ) * z₀).re := by
    rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, hz₀_re]; positivity
  have htz_stolz : |((t : ℂ) * z₀).im| ≤ 1 * ((t : ℂ) * z₀).re := by
    rw [← Complex.ofReal_natCast, Complex.im_ofReal_mul, Complex.re_ofReal_mul, one_mul, abs_mul,
      abs_of_pos ht0]
    exact mul_le_mul_of_nonneg_left (by simpa [one_mul] using hz₀_stolz) ht0.le
  have hnorm_ge : (16 * Real.sqrt 6 * Real.sqrt (n : ℝ) / 7)⁻¹ ≤
      ‖(t : ℂ) * z₀ / (2 * (Real.pi : ℂ))‖ := by
    have hre_eq : ((t : ℂ) * z₀ / (2 * (Real.pi : ℂ))).re =
        (t : ℝ) * shiftedRadius t n / (2 * Real.pi) := by
      rw [show (t : ℂ) * z₀ / (2 * (Real.pi : ℂ)) =
          (((t : ℝ) / (2 * Real.pi) : ℝ) : ℂ) * z₀ by push_cast; ring,
        Complex.re_ofReal_mul, hz₀_re]; ring
    have h1 : (16 * Real.sqrt 6 * Real.sqrt (n : ℝ) / 7)⁻¹ =
        (7 / 8 : ℝ) * saddleRadius n / (2 * Real.pi) := by
      rw [saddleRadius_eq_mul_rpow hn, Real.rpow_neg hn0.le, ← Real.sqrt_eq_rpow]
      field_simp [Real.pi_pos.ne', (by positivity : Real.sqrt 6 ≠ 0),
        (by positivity : Real.sqrt (n : ℝ) ≠ 0)]; ring
    exact (h1 ▸ div_le_div_of_nonneg_right (hr_lo.trans (le_mul_of_one_le_left hr_pos.le h1t))
      (by positivity)).trans (hre_eq ▸ Complex.re_le_norm _)
  have hinv_sqrt : (Real.sqrt ‖(t : ℂ) * z₀ / (2 * (Real.pi : ℂ))‖)⁻¹ ≤
      Real.sqrt (16 * Real.sqrt 6 / 7) * (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.sqrt_inv]; refine (Real.sqrt_le_sqrt
      ((inv_anti₀ (by positivity) hnorm_ge).trans_eq (inv_inv _))).trans_eq ?_
    rw [show 16 * Real.sqrt 6 * Real.sqrt (n : ℝ) / 7 = (16 * Real.sqrt 6 / 7) * Real.sqrt (n : ℝ)
        by ring, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (Real.sqrt (n : ℝ)),
      Real.sqrt_eq_rpow (n : ℝ), ← Real.rpow_mul hn0.le,
      show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
  have htz_bd := hC₂_bd htz_re htz_stolz htz_ball
  rw [mul_inv, show (t : ℂ)⁻¹ = (((t : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul] at htz_bd
  have htz_bd' : ‖TauCeti.qPochhammerInf (Complex.exp (-((t : ℂ) * z₀)))
      (Complex.exp (-((t : ℂ) * z₀)))‖ ≤ C₂ * Real.sqrt (16 * Real.sqrt 6 / 7) *
        (n : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-((Real.pi ^ 2 / (6 * (t : ℝ))) * ((z₀)⁻¹).re)) :=
    htz_bd.trans (by
      rw [show -(Real.pi ^ 2 / 6) * ((t : ℝ)⁻¹ * z₀⁻¹.re) =
        -((Real.pi ^ 2 / (6 * (t : ℝ))) * z₀⁻¹.re) by ring, mul_assoc C₂]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv_sqrt (Real.exp_nonneg _))
        hC₂_pos.le).trans_eq (by ring))
  refine (pow_le_pow_left₀ (norm_nonneg _) htz_bd' t).trans_eq ?_
  rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_natCast (Real.sqrt (16 * Real.sqrt 6 / 7)) t,
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), ← Real.rpow_mul_natCast hn0.le,
    ← Real.exp_nat_mul, show (1 / 2 : ℝ) * (t : ℝ) = (t : ℝ) / 2 by ring,
    show (1 / 4 : ℝ) * (t : ℝ) = (t : ℝ) / 4 by ring,
    show (t : ℝ) * -((Real.pi ^ 2 / (6 * (t : ℝ))) * ((z₀)⁻¹).re) =
      -(Real.pi ^ 2 / 6 * ((z₀)⁻¹).re) by field_simp [ht0.ne']]

private lemma case2_inv_diff_le {t n : ℕ} (ht : 2 ≤ t) (hn : 1 ≤ n) {φ : ℝ}
    (hφ_lt : |φ| < majorCutoff n) :
    let z₀ : ℂ := (shiftedRadius t n : ℂ) + Complex.I * ((φ / (t : ℝ) : ℝ) : ℂ)
    Real.pi ^ 2 / (6 * shiftedRadius t n) - Real.pi ^ 2 / 6 * ((z₀)⁻¹).re ≤
      ((Real.pi ^ 2 / 6) * ((1 / (t : ℝ)) ^ 2 / (7 * Real.pi / (8 * Real.sqrt 6)) ^ 3)) *
        (n : ℝ) ^ (1 / 14 : ℝ) := by
  intro z₀
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have ht0 : (0 : ℝ) < t := by positivity
  have hr_lo := (shiftedRadius_bounds ht hn).1
  have hr_pos : 0 < shiftedRadius t n :=
    lt_of_lt_of_le (mul_pos (by norm_num) (saddleRadius_pos hn)) hr_lo
  let θ₀ : ℝ := φ / (t : ℝ)
  have hdiff_le : 1 / shiftedRadius t n - ((z₀)⁻¹).re ≤ θ₀ ^ 2 / shiftedRadius t n ^ 3 := by
    rw [Complex.inv_re, Complex.normSq_apply, ← sq, ← sq, show z₀.re = shiftedRadius t n by
        dsimp [z₀]; simp, show z₀.im = θ₀ by dsimp [z₀, θ₀]; simp,
      show 1 / shiftedRadius t n - shiftedRadius t n / (shiftedRadius t n ^ 2 + θ₀ ^ 2) =
        θ₀ ^ 2 / (shiftedRadius t n * (shiftedRadius t n ^ 2 + θ₀ ^ 2)) by
        field_simp [hr_pos.ne', (by positivity : shiftedRadius t n ^ 2 + θ₀ ^ 2 ≠ 0)]; ring]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith [sq_nonneg θ₀])
  have hθ_sq : θ₀ ^ 2 ≤ (1 / (t : ℝ)) ^ 2 * (n : ℝ) ^ (-(10 / 7 : ℝ)) := by
    have h1 : |θ₀| ≤ (1 / (t : ℝ)) * (n : ℝ) ^ (-(5 / 7 : ℝ)) := by
      rw [show θ₀ = φ / (t : ℝ) from rfl, abs_div, abs_of_pos ht0]
      exact (div_le_div_of_nonneg_right hφ_lt.le ht0.le).trans_eq (by rw [majorCutoff_def]; ring)
    rw [← sq_abs θ₀]; refine (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq ?_
    rw [mul_pow, ← Real.rpow_mul_natCast hn0.le]; norm_num
  have hr_cube : (7 * Real.pi / (8 * Real.sqrt 6)) ^ 3 * (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      shiftedRadius t n ^ 3 := by
    have hr_n : (7 * Real.pi / (8 * Real.sqrt 6)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        shiftedRadius t n :=
      (le_of_eq (by rw [saddleRadius_eq_mul_rpow hn]; ring)).trans hr_lo
    refine (le_of_eq ?_).trans (pow_le_pow_left₀ (by positivity) hr_n 3)
    rw [mul_pow, ← Real.rpow_mul_natCast hn0.le]; norm_num
  rw [show Real.pi ^ 2 / (6 * shiftedRadius t n) - Real.pi ^ 2 / 6 * ((z₀)⁻¹).re =
      (Real.pi ^ 2 / 6) * (1 / shiftedRadius t n - ((z₀)⁻¹).re) by ring]
  refine ((mul_le_mul_of_nonneg_left hdiff_le (by positivity)).trans
    (mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hθ_sq (by positivity) hr_cube)
      (by positivity))).trans_eq ?_
  rw [show (Real.pi ^ 2 / 6) * ((1 / (t : ℝ)) ^ 2 * (n : ℝ) ^ (-(10 / 7 : ℝ)) /
      ((7 * Real.pi / (8 * Real.sqrt 6)) ^ 3 * (n : ℝ) ^ (-(3 / 2 : ℝ)))) =
      (Real.pi ^ 2 / 6) * ((1 / (t : ℝ)) ^ 2 / (7 * Real.pi / (8 * Real.sqrt 6)) ^ 3) *
      ((n : ℝ) ^ (-(10 / 7 : ℝ)) * ((n : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹) by ring,
    ← Real.rpow_neg hn0.le, neg_neg, ← Real.rpow_add hn0]; norm_num

private lemma case2_K_half_ge {t n : ℕ} (ht : 2 ≤ t) (hn : 1 ≤ n)
    (hr_qtr : shiftedRadius t n ≤ 1 / 4) :
    let K : ℕ := Nat.floor (1 / shiftedRadius t n)
    (Real.sqrt 6 / (4 * Real.pi)) * (n : ℝ) ^ (1 / 2 : ℝ) ≤ ((K / 2 : ℕ) : ℝ) := by
  intro K
  have hr_pos : 0 < shiftedRadius t n :=
    lt_of_lt_of_le (mul_pos (by norm_num) (saddleRadius_pos hn)) (shiftedRadius_bounds ht hn).1
  have hK_div : (K : ℝ) - 1 ≤ 2 * ((K / 2 : ℕ) : ℝ) := by
    have : (K : ℝ) ≤ 2 * ((K / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : K ≤ 2 * (K / 2) + 1)
    linarith
  have h1 : 1 / (4 * saddleRadius n) ≤ 1 / (4 * shiftedRadius t n) :=
    one_div_le_one_div_of_le (by positivity) (by linarith [(shiftedRadius_bounds ht hn).2])
  have h2 : 1 / (4 * shiftedRadius t n) ≤ (1 / shiftedRadius t n - 2) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [(mul_one_div_cancel hr_pos.ne').symm]
  have heq :
      (Real.sqrt 6 / (4 * Real.pi)) * (n : ℝ) ^ (1 / 2 : ℝ) = 1 / (4 * saddleRadius n) := by
    rw [show 1 / (4 * saddleRadius n) = (1 / 4) * (1 / saddleRadius n) by ring,
      one_div_saddleRadius_eq hn]; ring
  exact heq ▸ h1.trans (h2.trans (by linarith [Nat.sub_one_lt_floor (1 / shiftedRadius t n)]))

private lemma norm_integrand_case2_le {t : ℕ} (ht : 2 ≤ t) :
    ∃ C₃ > 0, ∀ᶠ n : ℕ in atTop, ∀ u : ℝ,
      let j := round ((t : ℝ) * u / (2 * Real.pi))
      let φ := (t : ℝ) * u - 2 * Real.pi * (j : ℝ)
      let q : ℂ := Complex.exp (-((shiftedRadius t n : ℂ) + Complex.I * (u : ℂ)))
      let q_t : ℂ := Complex.exp (-((((t : ℝ) * saddleRadius n : ℝ) : ℂ) + Complex.I * (φ : ℂ)))
      j ≠ 0 → |φ| < majorCutoff n → |u| ≤ Real.pi →
      Real.exp ((n : ℝ) * saddleRadius n) * ‖hookDivGenFun t 0 q‖ *
          ‖(TauCeti.qPochhammerInf q_t q_t)⁻¹‖ ^ t ≤
        C₃ * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) * (n : ℝ) ^ (-1 : ℝ) := by
  have ht0 : (0 : ℝ) < t := by positivity
  have h1t : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  obtain ⟨C₁, hC₁_pos, δ₁, hδ₁_pos, hC₁_bd⟩ := exists_inv_qPochhammerInf_sqrt_bound
  obtain ⟨C₂, hC₂_pos, δ₂, hδ₂_pos, hC₂_bd⟩ := exists_stolz_qPoch_bound one_pos
  let c_cos : ℝ := 1 - Real.cos (Real.pi / (t : ℝ))
  have hc_cos_pos : 0 < c_cos := sub_pos.mpr (Real.cos_zero ▸ Real.strictAntiOn_cos
    (Set.left_mem_Icc.mpr Real.pi_pos.le)
    ⟨by positivity, (div_lt_self Real.pi_pos (by exact_mod_cast ht)).le⟩ (by positivity))
  let c_u : ℝ := (Real.exp (-1) / 8) * c_cos * (Real.sqrt 6 / (4 * Real.pi))
  have hcu_pos : 0 < c_u := by positivity
  let C_rem : ℝ := (Real.pi ^ 2 / 6) * ((1 / (t : ℝ)) ^ 2 / (7 * Real.pi / (8 * Real.sqrt 6)) ^ 3)
  let c_stolz : ℝ := (t : ℝ) * Real.sqrt 2
  have hρ0 := tendsto_saddleRadius.mono_right nhdsWithin_le_nhds
  have hcut_lim : Tendsto majorCutoff atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 7)).comp
      tendsto_natCast_atTop_atTop).congr fun n ↦ (congr_fun majorCutoff_def n).symm
  have hrem_lim : Tendsto (fun n : ℕ ↦ C_rem * (n : ℝ) ^ (-(3 / 7 : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 7)).comp
      tendsto_natCast_atTop_atTop).const_mul C_rem
  have hρ_small : ∀ᶠ n : ℕ in atTop,
      c_stolz * saddleRadius n < δ₂ ∧ saddleRadius n ≤ 1 / 4 ∧
        (t : ℝ) * saddleRadius n < min δ₁ 1 ∧ majorCutoff n < 1 ∧
        majorCutoff n / saddleRadius n ≤ 7 / 4 ∧ C_rem * (n : ℝ) ^ (-(3 / 7 : ℝ)) ≤ c_u / 2 :=
    (((hρ0.const_mul c_stolz).eventually (gt_mem_nhds (by simpa using hδ₂_pos))).and
      ((hρ0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
      (((hρ0.const_mul (t : ℝ)).eventually
          (gt_mem_nhds (by simpa using lt_min hδ₁_pos one_pos))).and
      ((hcut_lim.eventually (gt_mem_nhds zero_lt_one)).and
      ((tendsto_majorCutoff_div_saddleRadius.eventually
          (Iic_mem_nhds (by norm_num : (0 : ℝ) < 7 / 4))).and
      (hrem_lim.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < c_u / 2))))))))
  obtain ⟨C_decay, _, hC_decay⟩ :=
    rpow_mul_exp_neg_rpow_le (half_pos hcu_pos) (by norm_num : (0 : ℝ) < 1 / 2) ((t : ℝ) / 4)
  let C_pref : ℝ := C₁ ^ (t + 1) * C₂ ^ t * (16 * Real.sqrt 6 / 7) ^ ((t : ℝ) / 2)
  refine ⟨C_pref * C_decay, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hρ_small] with n hn ⟨hρ_stolz, hρ_qtr, htρ, _,
    hcut_rat, hrem_bd⟩ u j φ q q_t hj0 hφ_lt hu_hi
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hρ_pos := saddleRadius_pos hn
  have htρ_pos : 0 < (t : ℝ) * saddleRadius n := by positivity
  obtain ⟨hr_lo, hr_hi⟩ := shiftedRadius_bounds ht hn
  have hr_pos : 0 < shiftedRadius t n := lt_of_lt_of_le (by positivity) hr_lo
  have hr_δ₁ : shiftedRadius t n < δ₁ := hr_hi.trans
    ((le_mul_of_one_le_left hρ_pos.le h1t).trans_lt (lt_of_lt_of_le htρ (min_le_left _ _)))
  have hq : ‖q‖ < 1 := by
    rw [show ‖q‖ = Real.exp (-shiftedRadius t n) by dsimp [q]; rw [Complex.norm_exp]; simp,
      Real.exp_lt_one_iff]; linarith
  have hjt : j.natAbs < t := by
    have h2pi_j : |(j : ℝ)| * (2 * Real.pi) = |(t : ℝ) * u - φ| := by
      rw [mul_comm, ← abs_of_pos (by positivity : 0 < 2 * Real.pi), ← abs_mul]
      congr 1; dsimp [φ]; ring
    have htri : |(t : ℝ) * u - φ| ≤ (t : ℝ) * |u| + |φ| := by
      simpa [abs_mul, Nat.abs_cast] using abs_sub ((t : ℝ) * u) φ
    have htu_pi := mul_le_mul_of_nonneg_left hu_hi ht0.le
    have hlt : |(j : ℝ)| < (t : ℝ) := lt_of_mul_lt_mul_right
      (by nlinarith [Real.two_le_pi] : |(j : ℝ)| * (2 * Real.pi) < (t : ℝ) * (2 * Real.pi))
      (by positivity)
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hlt; exact_mod_cast hlt
  let θ₀ : ℝ := φ / (t : ℝ); let z₀ : ℂ := (shiftedRadius t n : ℂ) + Complex.I * (θ₀ : ℂ)
  have hz₀_re : z₀.re = shiftedRadius t n := by dsimp [z₀]; simp
  have hz₀_im : z₀.im = θ₀ := by dsimp [z₀, θ₀]; simp
  have hcut_rat' : majorCutoff n ≤ (7 / 4 : ℝ) * saddleRadius n :=
    (div_le_iff₀ hρ_pos).mp hcut_rat
  have hz₀_stolz : |z₀.im| ≤ 1 * z₀.re := by
    rw [hz₀_re, hz₀_im, one_mul]; have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
    exact ((by rw [abs_div, abs_of_pos ht0, div_le_iff₀ ht0]; nlinarith [hφ_lt, hcut_rat'] :
      |φ / (t : ℝ)| ≤ (7 / 8 : ℝ) * saddleRadius n)).trans hr_lo
  have htz_ball : ‖(t : ℂ) * z₀‖ < δ₂ := by
    have hsq : ‖z₀‖ ^ 2 ≤ (Real.sqrt 2 * saddleRadius n) ^ 2 := by
      have him : z₀.im ^ 2 ≤ saddleRadius n ^ 2 := by
        rw [← sq_abs z₀.im]; exact pow_le_pow_left₀ (abs_nonneg _)
          (hz₀_stolz.trans (by rw [one_mul, hz₀_re]; exact hr_hi.le)) 2
      have hre_sq : z₀.re ^ 2 ≤ saddleRadius n ^ 2 := by
        rw [hz₀_re]; exact pow_le_pow_left₀ hr_pos.le hr_hi.le 2
      rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, mul_pow, Real.sq_sqrt (by norm_num)]
      linarith
    rw [norm_mul, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (abs_le_of_sq_le_sq' hsq (by positivity)).2
      ht0.le).trans_lt (by dsimp [c_stolz] at hρ_stolz; rwa [← mul_assoc])
  let K : ℕ := Nat.floor (1 / shiftedRadius t n)
  have hK_le : (K : ℝ) ≤ 1 / ((7 / 8 : ℝ) * saddleRadius n) :=
    (Nat.floor_le (by positivity)).trans (one_div_le_one_div_of_le (by positivity) hr_lo)
  have hKρ_le : (K : ℝ) * shiftedRadius t n ≤ 1 := (mul_le_mul_of_nonneg_right
    (Nat.floor_le (by positivity)) hr_pos.le).trans_eq (one_div_mul_cancel hr_pos.ne')
  have hK_half_ge := case2_K_half_ge ht hn (hr_hi.le.trans hρ_qtr)
  have hsum_cos := cos_pair_sum_ge ht hn hj0 hjt rfl hφ_lt hK_le hcut_rat'
  have hfirst_norm : ‖(TauCeti.qPochhammerInf q q)⁻¹‖ ≤ C₁ *
      Real.exp (Real.pi ^ 2 / (6 * shiftedRadius t n)) *
        Real.exp (-c_u * (n : ℝ) ^ (1 / 2 : ℝ)) := by
    have hreal := (hC₁_bd hr_pos hr_δ₁).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
      hC₁_pos.le (Real.sqrt_le_one.mpr (by linarith))) (Real.exp_nonneg _))
    have hcos_exp : -Real.exp (-1) / 8 * ∑ k ∈ Finset.Icc 1 K, (1 - Real.cos ((k : ℝ) * u)) ≤
        -c_u * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hsum_cos (by positivity : 0 ≤ Real.exp (-1) / 8)
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK_half_ge hc_cos_pos.le)
        (by positivity : 0 ≤ Real.exp (-1) / 8)
      dsimp only [c_u]; linarith
    exact (norm_inv_qPochhammerInf_cexp_le hr_pos u K hKρ_le).trans ((mul_le_mul hreal
      (Real.exp_le_exp.mpr hcos_exp) (Real.exp_nonneg _) (by positivity)).trans_eq (by ring))
  have hqt_eq : q ^ t = Complex.exp (-((t : ℂ) * z₀)) := by
    have htC : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show q = Complex.exp (-z₀) *
          Complex.exp (-Complex.I * ((2 * Real.pi * (j : ℝ) / (t : ℝ) : ℝ) : ℂ)) by
        dsimp [q, z₀, θ₀]; rw [← Complex.exp_add]; congr 1; dsimp [φ]
        push_cast; field_simp [htC]; ring,
      cexp_root_pow z₀ (by omega) j j 0 (by simp), Int.cast_zero, mul_zero, zero_div,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  have hsecond_norm : ‖TauCeti.qPochhammerInf (q ^ t) (q ^ t)‖ ^ t ≤ C₂ ^ t *
      (16 * Real.sqrt 6 / 7) ^ ((t : ℝ) / 2) * (n : ℝ) ^ ((t : ℝ) / 4) *
      Real.exp (-(Real.pi ^ 2 / 6 * ((z₀)⁻¹).re)) :=
    hqt_eq ▸ stolz_qt_pow_le ht hn hC₂_pos hC₂_bd hz₀_re hz₀_stolz htz_ball
  have hexp_diff : Real.pi ^ 2 / (6 * shiftedRadius t n) - Real.pi ^ 2 / 6 * ((z₀)⁻¹).re -
      c_u * (n : ℝ) ^ (1 / 2 : ℝ) ≤ -(c_u / 2) * (n : ℝ) ^ (1 / 2 : ℝ) := by
    have hrem_n := case2_inv_diff_le ht hn hφ_lt
    have hrem_sqrt : C_rem * (n : ℝ) ^ (1 / 14 : ℝ) ≤ (c_u / 2) * (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (1 / 14 : ℝ) = -(3 / 7 : ℝ) + 1 / 2 by norm_num, Real.rpow_add hn0, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hrem_bd (by positivity)
    dsimp only [C_rem] at hrem_sqrt; linarith
  have hthird : ‖(TauCeti.qPochhammerInf q_t q_t)⁻¹‖ ^ t ≤
      C₁ ^ t * Real.exp (Real.pi ^ 2 / (6 * saddleRadius n)) := by
    have h0 := inv_qPochhammerInf_qt_pow_le (by omega : 1 ≤ t) hn hC₁_bd
      (lt_of_lt_of_le htρ (min_le_left _ _)) φ 0 (by simp)
    simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, mul_zero,
      Real.exp_zero, mul_one] at h0
    exact h0.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one htρ_pos.le (lt_of_lt_of_le htρ (min_le_right _ _)).le (by positivity)))
      (Real.exp_nonneg _))
  rw [hookDivGenFun_eq_qPochhammerInf (by omega : 1 ≤ t) hq (by simp), zero_mul,
    TauCeti.qPochhammerInf_zero_left, inv_one, one_pow, mul_one, norm_mul, norm_pow]
  have hgf0_le : ‖(TauCeti.qPochhammerInf q q)⁻¹‖ * ‖TauCeti.qPochhammerInf (q ^ t) (q ^ t)‖ ^ t ≤
      (C₁ * C₂ ^ t * (16 * Real.sqrt 6 / 7) ^ ((t : ℝ) / 2)) *
        (C_decay * (n : ℝ) ^ (-1 : ℝ)) := by
    have hexp_le : Real.exp (Real.pi ^ 2 / (6 * shiftedRadius t n)) *
          Real.exp (-c_u * (n : ℝ) ^ (1 / 2 : ℝ)) * Real.exp (-(Real.pi ^ 2 / 6 * ((z₀)⁻¹).re)) ≤
        Real.exp (-(c_u / 2) * (n : ℝ) ^ (1 / 2 : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]; linarith
    refine (mul_le_mul hfirst_norm hsecond_norm (pow_nonneg (norm_nonneg _) _)
      (by positivity)).trans ?_
    rw [show C₁ * Real.exp (Real.pi ^ 2 / (6 * shiftedRadius t n)) *
        Real.exp (-c_u * (n : ℝ) ^ (1 / 2 : ℝ)) * (C₂ ^ t *
        (16 * Real.sqrt 6 / 7) ^ ((t : ℝ) / 2) * (n : ℝ) ^ ((t : ℝ) / 4) *
        Real.exp (-(Real.pi ^ 2 / 6 * ((z₀)⁻¹).re))) =
        (C₁ * C₂ ^ t * (16 * Real.sqrt 6 / 7) ^ ((t : ℝ) / 2)) * ((n : ℝ) ^ ((t : ℝ) / 4) *
        (Real.exp (Real.pi ^ 2 / (6 * shiftedRadius t n)) *
        Real.exp (-c_u * (n : ℝ) ^ (1 / 2 : ℝ)) *
        Real.exp (-(Real.pi ^ 2 / 6 * ((z₀)⁻¹).re)))) by ring]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans
      (hC_decay hn)) (by positivity)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hgf0_le (Real.exp_nonneg _)) hthird
    (pow_nonneg (norm_nonneg _) _) (by positivity)).trans_eq ?_
  rw [show Real.exp ((n : ℝ) * saddleRadius n) * ((C₁ * C₂ ^ t *
      (16 * Real.sqrt 6 / 7) ^ ((t : ℝ) / 2)) * (C_decay * (n : ℝ) ^ (-1 : ℝ))) *
      (C₁ ^ t * Real.exp (Real.pi ^ 2 / (6 * saddleRadius n))) =
      C₁ ^ (t + 1) * C₂ ^ t * (16 * Real.sqrt 6 / 7) ^ ((t : ℝ) / 2) * C_decay *
      (Real.exp ((n : ℝ) * saddleRadius n) * Real.exp (Real.pi ^ 2 / (6 * saddleRadius n))) *
      (n : ℝ) ^ (-1 : ℝ) by rw [pow_succ']; ring,
    ← Real.exp_add, n_mul_saddleRadius_add_pi_sq_div hn]

/-! ### Uniform exponential-moment bound and convergence of moments -/

private lemma gaussian_interval_integral_le {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    (∫ u in -Real.pi..Real.pi, Real.exp (-c * (n : ℝ) ^ (3 / 2 : ℝ) * u ^ 2)) ≤
      Real.sqrt (Real.pi / c) * (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hset : (∫ u in -Real.pi..Real.pi, Real.exp (-c * (n : ℝ) ^ (3 / 2 : ℝ) * u ^ 2)) ≤
      ∫ u : ℝ, Real.exp (-(c * (n : ℝ) ^ (3 / 2 : ℝ)) * u ^ 2) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    simpa only [neg_mul] using setIntegral_le_integral
      (integrable_exp_neg_mul_sq (by positivity)) (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
  refine hset.trans_eq ?_
  rw [integral_gaussian, show Real.pi / (c * (n : ℝ) ^ (3 / 2 : ℝ)) =
      (Real.pi / c) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_eq_rpow ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹, ← Real.rpow_neg hn0.le, ← Real.rpow_mul hn0.le]
  norm_num

/-- **Uniform exponential-moment upper bound**: for every integer `t ≥ 2`, there exist `ε > 0`
and `C > 0` such that `∫ π, exp (ε * normalizedHookDivRV t n π) ≤ C` for all sufficiently large
`n`. -/
theorem exists_eventually_integral_exp_normalizedHookDivRV_le {t : ℕ} (ht : 2 ≤ t) :
    ∃ ε > 0, ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      (∫ p : n.Partition, Real.exp (ε * normalizedHookDivRV t n p)
        ∂Nat.Partition.uniformMeasure n) ≤ C := by
  let a : ℝ := Real.pi / (4 * Real.sqrt 6); have ht0 : (0 : ℝ) < t := by positivity
  have ht1 : 0 < (t : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < t))
  let ε : ℝ := a * Real.sqrt (3 * ((t : ℝ) - 1)) / ((t : ℝ) * Real.pi)
  obtain ⟨C₁, C₂, c₄, _, _, hc₄_pos, hcase1⟩ := norm_integrand_case1_or_zero_le ht
  obtain ⟨C₃, _, hcase2⟩ := norm_integrand_case2_le ht
  let C_min : ℝ := max C₁ C₃
  let C_total : ℝ :=
    (2 * Real.pi)⁻¹ * (2 * Real.pi * C_min + C₂ * Real.sqrt (Real.pi / c₄)) * (8 * Real.sqrt 3)
  refine ⟨ε, by positivity, C_total, by positivity, ?_⟩
  obtain ⟨β₀, hβ₀_eq, hβ₀_O⟩ := Nat.Partition.exists_relError_card_partition
  have h1_lim : Tendsto (fun n : ℕ ↦ 1 + β₀ n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hβ₀_O.trans_tendsto
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop))
  have hcard_lim : Tendsto (fun n : ℕ ↦ (Fintype.card n.Partition : ℝ) /
      Nat.Partition.hardyRamanujanMainTerm n) atTop (𝓝 1) :=
    h1_lim.congr' (by filter_upwards [eventually_ge_atTop 1] with n hn; rw [hβ₀_eq n hn,
      mul_div_cancel_left₀ _ (Nat.Partition.hardyRamanujanMainTerm_pos hn).ne'])
  filter_upwards [eventually_ge_atTop 1, hcase1, hcase2,
    hcard_lim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn h1 h2 hcard_lo
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsn0 : Real.sqrt (n : ℝ) ≠ 0 := by positivity
  have hdiv_n : (n : ℝ) / Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) :=
    (div_eq_iff hsn0).mpr (Real.mul_self_sqrt hn0.le).symm
  have hr_pos : 0 < shiftedRadius t n :=
    lt_of_lt_of_le (mul_pos (by norm_num) (saddleRadius_pos hn)) (shiftedRadius_bounds ht hn).1
  let x_n : ℝ := Real.exp (-a / Real.sqrt (n : ℝ))
  have hx_norm : ‖((x_n : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Real.sqrt_nonneg _)
  have hint_norm : (∫ p : n.Partition, Real.exp (ε * normalizedHookDivRV t n p)
        ∂Nat.Partition.uniformMeasure n) = Real.exp (a * Real.sqrt (n : ℝ) / (t : ℝ)) *
        ‖Polynomial.eval ((x_n : ℝ) : ℂ) (Nat.Partition.hookDivPoly ℂ t n)‖ /
        (Fintype.card n.Partition : ℝ) := by
    have hcast : ((∫ p : n.Partition, Real.exp (ε * normalizedHookDivRV t n p)
        ∂Nat.Partition.uniformMeasure n : ℝ) : ℂ) =
        Complex.exp ((a * Real.sqrt (n : ℝ) / (t : ℝ) : ℝ) : ℂ) *
          (Polynomial.eval ((x_n : ℝ) : ℂ) (Nat.Partition.hookDivPoly ℂ t n) /
            (Fintype.card n.Partition : ℂ)) := by
      rw [show ((x_n : ℝ) : ℂ) = Complex.exp ((-a / Real.sqrt (n : ℝ) : ℝ) : ℂ) by
          dsimp [x_n]; rw [Complex.ofReal_exp],
        ← integral_cexp_mul_hookDivRV t n ((-a / Real.sqrt (n : ℝ) : ℝ) : ℂ),
        ← integral_const_mul, integral_fintype Integrable.of_finite,
        integral_fintype Integrable.of_finite, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hrv : ε * normalizedHookDivRV t n p =
          a * Real.sqrt (n : ℝ) / (t : ℝ) + (-a / Real.sqrt (n : ℝ)) * hookDivRV t n p := by
        rw [normalizedHookDivRV_eq_div, hookDivRV_apply,
          Real.sqrt_mul (by positivity : 0 ≤ 3 * ((t : ℝ) - 1))]
        dsimp only [ε]; field_simp [Real.pi_pos.ne', ht0.ne', hsn0]
        rw [Real.sq_sqrt hn0.le]; ring
      rw [hrv, Real.exp_add, smul_eq_mul, Complex.real_smul]; push_cast; ring
    have hnorm := congrArg (‖·‖) hcast
    rwa [Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ ↦ Real.exp_nonneg _),
      norm_mul, norm_div, Complex.norm_exp, Complex.ofReal_re, Complex.norm_natCast,
      mul_div_assoc'] at hnorm
  let z : ℝ → ℂ := fun u ↦ (shiftedRadius t n : ℂ) + Complex.I * (u : ℂ)
  let g_bd : ℝ → ℝ := fun u ↦ Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) *
    (C_min * (n : ℝ) ^ (-1 : ℝ) +
      C₂ * (n : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-c₄ * (n : ℝ) ^ (3 / 2 : ℝ) * u ^ 2))
  have hpt : ∀ u ∈ Set.Ioc (-Real.pi) Real.pi,
      ‖Complex.exp ((n : ℂ) * z u) * hookDivGenFun t ((x_n : ℝ) : ℂ) (Complex.exp (-z u))‖ ≤
        Real.exp (-(a * Real.sqrt (n : ℝ) / (t : ℝ))) * g_bd u := fun u hu ↦ by
    have hu_hi : |u| ≤ Real.pi := abs_le.mpr ⟨hu.1.le, hu.2⟩
    let j := round ((t : ℝ) * u / (2 * Real.pi)); let φ := (t : ℝ) * u - 2 * Real.pi * (j : ℝ)
    let q : ℂ := Complex.exp (-z u)
    let q_t : ℂ := Complex.exp (-((((t : ℝ) * saddleRadius n : ℝ) : ℂ) + Complex.I * (φ : ℂ)))
    have hq : ‖q‖ < 1 := by
      rw [show ‖q‖ = Real.exp (-shiftedRadius t n) by dsimp [q, z]; rw [Complex.norm_exp]; simp,
        Real.exp_lt_one_iff]; linarith
    have hxq_eq : ((x_n : ℝ) : ℂ) * q ^ t = q_t := by
      have htC : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsnC : (Real.sqrt (n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsn0
      rw [show ((x_n : ℝ) : ℂ) = Complex.exp ((-a / Real.sqrt (n : ℝ) : ℝ) : ℂ) by
          dsimp [x_n]; rw [Complex.ofReal_exp],
        show q ^ t = Complex.exp (-((t : ℂ) * z u)) by
          dsimp [q]; rw [← Complex.exp_nat_mul]; congr 1; ring, ← Complex.exp_add,
        show ((-a / Real.sqrt (n : ℝ) : ℝ) : ℂ) + -((t : ℂ) * z u) =
          -((((t : ℝ) * saddleRadius n : ℝ) : ℂ) + Complex.I * (φ : ℂ)) +
            ((-j : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
          dsimp [z, φ, shiftedRadius, a]; push_cast; field_simp [htC, hsnC]; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hgf_eq : hookDivGenFun t ((x_n : ℝ) : ℂ) q =
        hookDivGenFun t 0 q * ((TauCeti.qPochhammerInf q_t q_t)⁻¹) ^ t := by
      have hxq : ‖((x_n : ℝ) : ℂ) * q ^ t‖ < 1 := by
        rw [hxq_eq]; dsimp [q_t]; rw [Complex.norm_exp, Real.exp_lt_one_iff]
        simp [mul_pos ht0 (saddleRadius_pos hn)]
      rw [hookDivGenFun_eq_qPochhammerInf (by omega : 1 ≤ t) hq hxq,
        hookDivGenFun_eq_qPochhammerInf (by omega : 1 ≤ t) hq (by simp), zero_mul,
        TauCeti.qPochhammerInf_zero_left, inv_one, one_pow, mul_one, hxq_eq]
    have hexp_n : Real.exp (a * Real.sqrt (n : ℝ) / (t : ℝ)) *
        ‖Complex.exp ((n : ℂ) * z u)‖ = Real.exp ((n : ℝ) * saddleRadius n) := by
      rw [Complex.norm_exp, show ((n : ℂ) * z u).re = (n : ℝ) * shiftedRadius t n by
          dsimp [z]; rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]; simp,
        ← Real.exp_add, ← hdiv_n]; congr 1
      dsimp only [shiftedRadius, a]; field_simp [ht0.ne', hsn0]; ring
    have hmin_case {C : ℝ} (hC : C ≤ C_min) :
        C * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) * (n : ℝ) ^ (-1 : ℝ) ≤ g_bd u := by
      dsimp only [g_bd]; rw [mul_add]
      exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Real.exp_nonneg _))
        (by positivity)).trans_eq (by ring)).trans (le_add_of_nonneg_right (by positivity))
    rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀' (Real.exp_pos _), norm_mul, ← mul_assoc,
      hexp_n, hgf_eq, norm_mul, norm_pow, ← mul_assoc]
    by_cases hφ_case : majorCutoff n ≤ |φ|
    · exact ((h1 u).1 hφ_case).trans (hmin_case (le_max_left _ _))
    · push Not at hφ_case; by_cases hj0 : j = 0
      · refine ((h1 u).2 hj0 hφ_case).trans ?_; dsimp only [g_bd]; rw [mul_add]
        exact (le_add_of_nonneg_left (by positivity)).trans_eq' (by ring)
      · exact (h2 u hj0 hφ_case hu_hi).trans (hmin_case (le_max_right _ _))
  have hint_norm_le : Real.exp (a * Real.sqrt (n : ℝ) / (t : ℝ)) *
      ‖Polynomial.eval ((x_n : ℝ) : ℂ) (Nat.Partition.hookDivPoly ℂ t n)‖ ≤
      (2 * Real.pi)⁻¹ * ∫ u in -Real.pi..Real.pi, g_bd u := by
    rw [eval_hookDivPoly_eq_integral_of_norm_le_one (by omega : 1 ≤ t) n hr_pos hx_norm, norm_mul,
      show ‖1 / (2 * (Real.pi : ℂ))‖ = (2 * Real.pi)⁻¹ by
        rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, one_div]]
    have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le (by linarith [Real.pi_pos])
      (ae_of_all volume hpt)
      (by dsimp [g_bd]; exact (by fun_prop : Continuous _).intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul] at hnorm_int
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_int (by positivity))
      (Real.exp_nonneg _)).trans_eq (by
      rw [mul_left_comm _ (2 * Real.pi)⁻¹, ← mul_assoc (Real.exp _), ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, one_mul])
  have hgbd_int : (∫ u in -Real.pi..Real.pi, g_bd u) ≤
      (2 * Real.pi * C_min + C₂ * Real.sqrt (Real.pi / c₄)) *
        Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) * (n : ℝ) ^ (-1 : ℝ) := by
    dsimp only [g_bd]; rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        intervalIntegrable_const ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, show Real.pi - -Real.pi = 2 * Real.pi by ring,
      intervalIntegral.integral_const_mul]
    have hmul_gauss : C₂ * (n : ℝ) ^ (-(1 / 4 : ℝ)) *
        (∫ u in -Real.pi..Real.pi, Real.exp (-c₄ * (n : ℝ) ^ (3 / 2 : ℝ) * u ^ 2)) ≤
        C₂ * Real.sqrt (Real.pi / c₄) * (n : ℝ) ^ (-1 : ℝ) :=
      (mul_le_mul_of_nonneg_left (gaussian_interval_integral_le hc₄_pos hn)
        (by positivity)).trans_eq (by
        rw [← mul_assoc (C₂ * _), mul_right_comm C₂ ((n : ℝ) ^ _), mul_assoc (C₂ * Real.sqrt _),
          ← Real.rpow_add hn0, show -(1 / 4 : ℝ) + -(3 / 4) = -1 by norm_num])
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hmul_gauss) (Real.exp_nonneg _)).trans_eq
      (by ring)
  have hcard_ge :
      (1 / 2 : ℝ) * Nat.Partition.hardyRamanujanMainTerm n ≤ (Fintype.card n.Partition : ℝ) := by
    linarith [(lt_div_iff₀ (Nat.Partition.hardyRamanujanMainTerm_pos hn)).mp hcard_lo]
  have hcard_pos : (0 : ℝ) < (Fintype.card n.Partition : ℝ) :=
    (mul_pos (by norm_num) (Nat.Partition.hardyRamanujanMainTerm_pos hn)).trans_le hcard_ge
  have hratio : Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) * (n : ℝ) ^ (-1 : ℝ) /
      (Fintype.card n.Partition : ℝ) ≤ 8 * Real.sqrt 3 := by
    rw [div_le_iff₀ hcard_pos]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hcard_ge (by positivity))
    rw [Nat.Partition.hardyRamanujanMainTerm_def, Real.rpow_neg_one]
    field_simp [hn0.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']; norm_num
  rw [hint_norm]
  exact ((div_le_div_of_nonneg_right (hint_norm_le.trans (mul_le_mul_of_nonneg_left hgbd_int
    (by positivity))) hcard_pos.le).trans_eq (by ring)).trans
    ((mul_le_mul_of_nonneg_left hratio (by positivity)).trans_eq rfl)

/-! ### Moment convergence and discrete mean/variance asymptotics (Theorem 1.5(a)) -/

private lemma normalizedHookDivRV_nonneg (t n : ℕ) (p : n.Partition) :
    0 ≤ normalizedHookDivRV t n p := by
  rw [normalizedHookDivRV_eq_div]; exact div_nonneg (mul_nonneg (sub_nonneg.mpr
    (by exact_mod_cast p.mul_hookDivCount_le t)) Real.pi_pos.le) (Real.sqrt_nonneg _)

private lemma exists_eventually_integral_pow_normalizedHookDivRV_le {t : ℕ} (ht : 2 ≤ t) (p : ℕ) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      (∫ q : n.Partition, normalizedHookDivRV t n q ^ p ∂Nat.Partition.uniformMeasure n) ≤ C := by
  obtain ⟨ε, hε_pos, C₀, _, hbd⟩ := exists_eventually_integral_exp_normalizedHookDivRV_le ht
  refine ⟨((p.factorial : ℝ) / ε ^ p) * C₀, by positivity, ?_⟩
  filter_upwards [hbd] with n hn
  have hpt (q : n.Partition) : normalizedHookDivRV t n q ^ p ≤
      ((p.factorial : ℝ) / ε ^ p) * Real.exp (ε * normalizedHookDivRV t n q) := by
    have hpow := Real.pow_div_factorial_le_exp (ε * normalizedHookDivRV t n q)
      (mul_nonneg hε_pos.le (normalizedHookDivRV_nonneg t n q)) p
    rw [mul_pow, div_le_iff₀ (by positivity)] at hpow
    rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos hε_pos p)]
    nlinarith [Real.exp_pos (ε * normalizedHookDivRV t n q)]
  exact ((integral_mono Integrable.of_finite Integrable.of_finite hpt).trans_eq
    (integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left hn (by positivity))

private lemma tendsto_integral_pow_normalizedHookDivRV {t : ℕ} (ht : 2 ≤ t) (p : ℕ) :
    Tendsto (fun n : ℕ ↦
        ∫ q : n.Partition, normalizedHookDivRV t n q ^ p ∂Nat.Partition.uniformMeasure n)
      atTop (𝓝 (∫ x : ℝ, x ^ p ∂limitingGammaMeasure t)) := by
  have := isProbabilityMeasure_limitingGammaMeasure ht
  have ha := gammaShape_pos ht; have hr := gammaRate_pos ht
  have htend_bcf := (MeasureTheory.tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n ↦ (measurable_normalizedHookDivRV t n).aemeasurable)
    measurable_id.aemeasurable).mp (tendstoInDistribution_normalizedHookDivRV ht)
  obtain ⟨C, hC_pos, hC_ev⟩ := exists_eventually_integral_pow_normalizedHookDivRV_le ht (p + 1)
  have hint_g :=
    limitingGammaMeasure_apply t ▸ TauCeti.Probability.integrable_pow_gammaMeasure ha hr p
  have hint_g1 :=
    limitingGammaMeasure_apply t ▸ TauCeti.Probability.integrable_pow_gammaMeasure ha hr (p + 1)
  let I₁ : ℝ := ∫ x : ℝ, x ^ (p + 1) ∂limitingGammaMeasure t
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg_of_ae (limitingGammaMeasure_apply t ▸
    (TauCeti.Probability.ae_pos_gammaMeasure _ _).mono fun _ hx ↦ pow_nonneg hx.le _)
  rw [Metric.tendsto_atTop]; intro δ hδ
  let M : ℝ := max 1 (3 * (C + I₁) / δ)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hδM : 3 * (C + I₁) ≤ δ * M := (div_le_iff₀' hδ).mp (le_max_right _ _)
  let g := BoundedContinuousFunction.ofNormedAddCommGroup (fun y : ℝ ↦ min (max y 0 ^ p) (M ^ p))
    (by fun_prop) (M ^ p) fun x ↦ by
      rw [Real.norm_of_nonneg (le_min (pow_nonneg (le_max_right _ _) _) (pow_nonneg hM_pos.le _))]
      exact min_le_right _ _
  have hg_err {x : ℝ} (hx : 0 ≤ x) : |x ^ p - g x| ≤ x ^ (p + 1) / M := by
    rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup, max_eq_left hx]
    rcases le_or_gt x M with hxM | hxM
    · rw [min_eq_left (pow_le_pow_left₀ hx hxM p), sub_self, abs_zero]
      exact div_nonneg (pow_nonneg hx _) hM_pos.le
    · have hpow : M ^ p ≤ x ^ p := pow_le_pow_left₀ hM_pos.le hxM.le p
      rw [min_eq_right hpow, abs_of_nonneg (sub_nonneg.mpr hpow), le_div_iff₀ hM_pos, pow_succ]
      exact (mul_le_mul_of_nonneg_right (sub_le_self _ (pow_nonneg hM_pos.le p)) hM_pos.le).trans
        (mul_le_mul_of_nonneg_left hxM.le (pow_nonneg hx p))
  have hg_gamma : |∫ x : ℝ, g x ∂limitingGammaMeasure t -
      ∫ x : ℝ, x ^ p ∂limitingGammaMeasure t| ≤ I₁ / M := by
    rw [abs_sub_comm, ← integral_sub hint_g (g.integrable _), ← Real.norm_eq_abs]
    have h_ae : ∀ᵐ x ∂limitingGammaMeasure t, ‖x ^ p - g x‖ ≤ x ^ (p + 1) / M :=
      limitingGammaMeasure_apply t ▸ (TauCeti.Probability.ae_pos_gammaMeasure _ _).mono
        fun _ hx ↦ hg_err hx.le
    exact (norm_integral_le_integral_norm _).trans ((integral_mono_ae
      (hint_g.sub (g.integrable _)).norm (hint_g1.div_const M) h_ae).trans_eq (integral_div _ _))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (htend_bcf g) (δ / 3) (by positivity)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hC_ev
  refine ⟨max N N₁, fun n hn ↦ ?_⟩
  have hgn := hN n ((le_max_left _ _).trans hn); rw [Real.dist_eq] at hgn
  have hyn : |∫ q : n.Partition, normalizedHookDivRV t n q ^ p ∂Nat.Partition.uniformMeasure n -
      ∫ q : n.Partition, g (normalizedHookDivRV t n q) ∂Nat.Partition.uniformMeasure n| ≤
      C / M := by
    rw [← integral_sub Integrable.of_finite Integrable.of_finite, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (((integral_mono
      (μ := Nat.Partition.uniformMeasure n) Integrable.of_finite Integrable.of_finite
      fun q ↦ hg_err (normalizedHookDivRV_nonneg t n q)).trans_eq (integral_div _ _)).trans
      (div_le_div_of_nonneg_right (hN₁ n ((le_max_right _ _).trans hn)) hM_pos.le))
  have hCM : C / M ≤ δ / 3 := (div_le_div_iff₀ hM_pos (by norm_num)).mpr (by nlinarith)
  have hGM : I₁ / M ≤ δ / 3 := (div_le_div_iff₀ hM_pos (by norm_num)).mpr (by nlinarith)
  rw [Real.dist_eq]
  exact ((abs_sub_le _ _ _).trans_lt (add_lt_add_of_le_of_lt hyn ((abs_sub_le _ _ _).trans_lt
    (add_lt_add_of_lt_of_le hgn hg_gamma)))).trans_le (by linarith)

/-- Convergence of the discrete mean $\mathbb{E}[\widetilde{Y}_t(n)]$ to
`gammaRate t = √((t - 1) / 2)` for every integer `t ≥ 2`. -/
theorem tendsto_integral_normalizedHookDivRV {t : ℕ} (ht : 2 ≤ t) :
    Tendsto (fun n : ℕ ↦
        ∫ p : n.Partition, normalizedHookDivRV t n p ∂Nat.Partition.uniformMeasure n)
      atTop (𝓝 (gammaRate t)) := by
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hid : (∫ x : ℝ, x ∂limitingGammaMeasure t) = gammaRate t := by
    rw [limitingGammaMeasure_apply,
      TauCeti.Probability.integral_id_gammaMeasure (gammaShape_pos ht) (gammaRate_pos ht),
      gammaShape_apply, gammaRate_apply]
    nth_rw 1 [← Real.mul_self_sqrt (by linarith : 0 ≤ ((t : ℝ) - 1) / 2)]
    rw [mul_div_cancel_right₀ _ (gammaRate_apply t ▸ (gammaRate_pos ht).ne')]
  simpa only [pow_one, hid] using tendsto_integral_pow_normalizedHookDivRV ht 1

/-- Convergence of the discrete variance $\mathrm{Var}(\widetilde{Y}_t(n))$ to `1` for every
integer `t ≥ 2`. -/
theorem tendsto_variance_normalizedHookDivRV {t : ℕ} (ht : 2 ≤ t) :
    Tendsto (fun n : ℕ ↦
        ProbabilityTheory.variance (normalizedHookDivRV t n) (Nat.Partition.uniformMeasure n))
      atTop (𝓝 1) := by
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hsq : (∫ x : ℝ, x ^ 2 ∂limitingGammaMeasure t) = gammaRate t ^ 2 + 1 := by
    rw [limitingGammaMeasure_apply,
      TauCeti.Probability.integral_sq_gammaMeasure (gammaShape_pos ht) (gammaRate_pos ht),
      gammaShape_apply, gammaRate_apply, Real.sq_sqrt (by linarith)]
    field_simp [(by linarith : ((t : ℝ) - 1) / 2 ≠ 0), (by linarith : (t : ℝ) - 1 ≠ 0)]
  have hlim2 := tendsto_integral_pow_normalizedHookDivRV ht 2; rw [hsq] at hlim2
  have hsub : Tendsto (fun n : ℕ ↦
      (∫ p : n.Partition, normalizedHookDivRV t n p ^ 2 ∂Nat.Partition.uniformMeasure n) -
        (∫ p : n.Partition, normalizedHookDivRV t n p ∂Nat.Partition.uniformMeasure n) ^ 2)
      atTop (𝓝 1) := by
    simpa [add_sub_cancel_left] using hlim2.sub ((tendsto_integral_normalizedHookDivRV ht).pow 2)
  exact hsub.congr fun n ↦ (ProbabilityTheory.variance_eq_sub MemLp.of_discrete).symm

/-- Exact subleading mean convergence: `(hookDivMean t n - approxMean t n) / √n → 0` as
`n → ∞`, verifying both the leading `n / t` term and subleading `-(t - 1)√(6n) / (2πt)`
coefficient of Theorem 1.5(a). -/
theorem tendsto_hookDivMean_sub_approxMean_div_sqrt {t : ℕ} (ht : 2 ≤ t) :
    Tendsto (fun n : ℕ ↦ (hookDivMean t n - approxMean t n) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  let c : ℝ := Real.sqrt (3 * ((t : ℝ) - 1)) / (Real.pi * (t : ℝ))
  have hlim : Tendsto (fun n : ℕ ↦ c * (gammaRate t -
      ∫ p : n.Partition, normalizedHookDivRV t n p ∂Nat.Partition.uniformMeasure n))
      atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := gammaRate t)).sub
      (tendsto_integral_normalizedHookDivRV ht)).const_mul c
  refine hlim.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmean : hookDivMean t n = (n : ℝ) / (t : ℝ) - approxStd t n *
      ∫ p : n.Partition, normalizedHookDivRV t n p ∂Nat.Partition.uniformMeasure n := by
    rw [hookDivMean_apply, show (fun p : n.Partition ↦ hookDivRV t n p) =
        fun p : n.Partition ↦ (n : ℝ) / (t : ℝ) - approxStd t n * normalizedHookDivRV t n p from
      funext (hookDivRV_eq_sub_approxStd_mul ht hn),
      integral_sub (integrable_const _) Integrable.of_finite, integral_const, probReal_univ,
      one_smul, integral_const_mul]
  have hσ : approxStd t n / Real.sqrt (n : ℝ) = c := by
    rw [approxStd_apply, Real.sqrt_mul (by linarith : 0 ≤ 3 * ((t : ℝ) - 1))]
    dsimp [c]; field_simp [(Real.sqrt_pos.mpr hn0).ne', Real.pi_pos.ne', ht2]
  rw [hmean, approxMean_eq_sub_approxStd_mul_gammaRate ht n, show ((n : ℝ) / (t : ℝ) -
      approxStd t n *
        ∫ p : n.Partition, normalizedHookDivRV t n p ∂Nat.Partition.uniformMeasure n) -
      ((n : ℝ) / (t : ℝ) - approxStd t n * gammaRate t) = approxStd t n * (gammaRate t -
      ∫ p : n.Partition, normalizedHookDivRV t n p ∂Nat.Partition.uniformMeasure n) by ring,
    mul_div_right_comm, hσ]

/-- Asymptotic equivalence `hookDivMean t ~[atTop] approxMean t` for every integer `t ≥ 2`. -/
theorem hookDivMean_isEquivalent_approxMean {t : ℕ} (ht : 2 ≤ t) :
    hookDivMean t ~[atTop] approxMean t := by
  have ht0 : (0 : ℝ) < t := by positivity
  have hsqrt_div : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).congr'
      (by filter_upwards [eventually_ge_atTop 1] with n hn
          have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          dsimp only [Function.comp_def]; symm
          field_simp [(Real.sqrt_pos.mpr hn0).ne']; rw [Real.sq_sqrt hn0.le])
  have hμ_1 : Tendsto (fun n : ℕ ↦ (t : ℝ)⁻¹ - (((t : ℝ) - 1) * Real.sqrt 6 /
      (2 * Real.pi * (t : ℝ))) * (Real.sqrt (n : ℝ) / (n : ℝ))) atTop (𝓝 ((t : ℝ)⁻¹)) := by
    simpa using tendsto_const_nhds.sub (hsqrt_div.const_mul _)
  have hμ_div : Tendsto (fun n : ℕ ↦ approxMean t n / (n : ℝ)) atTop (𝓝 ((t : ℝ)⁻¹)) := by
    refine hμ_1.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [approxMean_apply, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
    field_simp [Real.pi_pos.ne', ht0.ne', hn0.ne']
  have hμ_ev : ∀ᶠ n : ℕ in atTop, approxMean t n ≠ 0 := by
    filter_upwards [hμ_div.eventually (lt_mem_nhds (inv_pos.mpr ht0))] with n hμ_pos h0
    rw [h0, zero_div] at hμ_pos; linarith [inv_pos.mpr ht0]
  have hdiff_div : Tendsto (fun n : ℕ ↦ (hookDivMean t n - approxMean t n) / approxMean t n)
      atTop (𝓝 0) := by
    have h1 := ((tendsto_hookDivMean_sub_approxMean_div_sqrt ht).mul hsqrt_div).div hμ_div
      (inv_ne_zero ht0.ne')
    rw [zero_mul, zero_div] at h1
    refine h1.congr' ?_; filter_upwards [eventually_ge_atTop 1, hμ_ev] with n hn hμ_ne
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp only [Pi.div_apply, Pi.mul_apply]
    field_simp [hn0.ne', (Real.sqrt_pos.mpr hn0).ne', hμ_ne]
  have hsum : Tendsto (fun n : ℕ ↦ 1 + (hookDivMean t n - approxMean t n) / approxMean t n)
      atTop (𝓝 1) := by simpa using tendsto_const_nhds.add hdiff_div
  refine Asymptotics.isEquivalent_of_tendsto_one (hsum.congr' ?_)
  filter_upwards [hμ_ev] with n hμ_ne
  change 1 + (hookDivMean t n - approxMean t n) / approxMean t n =
    hookDivMean t n / approxMean t n
  field_simp [hμ_ne]; ring

/-- Asymptotic equivalence `hookDivVar t ~[atTop] approxVar t` for every integer `t ≥ 2`. -/
theorem hookDivVar_isEquivalent_approxVar {t : ℕ} (ht : 2 ≤ t) :
    hookDivVar t ~[atTop] approxVar t := by
  refine Asymptotics.isEquivalent_of_tendsto_one
    ((tendsto_variance_normalizedHookDivRV ht).congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht1 : 0 < (t : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < t))
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hvar_pos : 0 < approxVar t n := by rw [approxVar_apply]; positivity
  have hvar_eq : hookDivVar t n = approxVar t n *
      ProbabilityTheory.variance (normalizedHookDivRV t n) (Nat.Partition.uniformMeasure n) := by
    rw [hookDivVar_apply, show hookDivRV t n =
        fun p : n.Partition ↦ (n : ℝ) / (t : ℝ) - approxStd t n * normalizedHookDivRV t n p from
      funext (hookDivRV_eq_sub_approxStd_mul ht hn), ProbabilityTheory.variance_const_sub
        ((measurable_normalizedHookDivRV t n).const_mul (approxStd t n)).aestronglyMeasurable,
      ProbabilityTheory.variance_const_mul, sq_approxStd (by omega : 1 ≤ t) n]
  change ProbabilityTheory.variance (normalizedHookDivRV t n) (Nat.Partition.uniformMeasure n) =
    hookDivVar t n / approxVar t n
  rw [hvar_eq, mul_div_cancel_left₀ _ hvar_pos.ne']

/-- **Theorem 1.5(a) (full statement)**: for every integer `t ≥ 2`, `normalizedHookDivRV t n`
converges in distribution to `limitingGammaMeasure t`, `hookDivMean t` and `hookDivVar t` are
asymptotically equivalent to `approxMean t` and `approxVar t` (including exact subleading mean
convergence `(hookDivMean t n - approxMean t n) / √n → 0`), and for `t ≥ 3` the shifted mode
of `limitingGammaPDF t` equals `approxModeFormula t n`. -/
theorem intro_thm_convergence_in_distribution_a {t : ℕ} (ht : 2 ≤ t) :
    @TendstoInDistribution _ _ _ _ _ _ _ _ _
      (normalizedHookDivRV t) atTop id (fun n ↦ Nat.Partition.uniformMeasure n) _
      (limitingGammaMeasure t) (isProbabilityMeasure_limitingGammaMeasure ht) ∧
      hookDivMean t ~[atTop] approxMean t ∧
      Tendsto (fun n : ℕ ↦ (hookDivMean t n - approxMean t n) / Real.sqrt (n : ℝ))
        atTop (𝓝 0) ∧
      hookDivVar t ~[atTop] approxVar t ∧
      (3 ≤ t → ∀ n : ℕ,
        (∀ x : ℝ, limitingGammaPDF t x ≤
            limitingGammaPDF t ((gammaShape t - 1) * gammaScale t)) ∧
          (n : ℝ) / (t : ℝ) - approxStd t n * ((gammaShape t - 1) * gammaScale t) =
            approxModeFormula t n) :=
  ⟨tendstoInDistribution_normalizedHookDivRV ht, hookDivMean_isEquivalent_approxMean ht,
    tendsto_hookDivMean_sub_approxMean_div_sqrt ht, hookDivVar_isEquivalent_approxVar ht,
    fun ht3 n ↦ limitingGamma_mode_and_shifted_mode ht3 n⟩

end Papers.arxiv_2207_06486
