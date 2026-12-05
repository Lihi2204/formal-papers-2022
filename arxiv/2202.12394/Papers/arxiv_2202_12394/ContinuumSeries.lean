module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitri Martila, Stefan Groote, "Evaluation
   of the Gauss integral", arXiv:2202.12394 (v1), https://arxiv.org/abs/2202.12394, DOI:
   https://doi.org/10.3390/stats5020032. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12394.Defs
import Papers.arxiv_2202_12394.Convergence
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Continuum Taylor Series and Secant Moments (`gauss.tex` Appendix A, Eqs. (35)–(36))

Formalizes the secant moment identities, hypergeometric representation, continuum Taylor series
representation, and truncation error bounds in Appendix A of Dmitri Martila and Stefan Groote,
*Evaluation of the Gauss integral*, `arXiv:2202.12394v1`, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2202_12394

open Filter MeasureTheory ProbabilityTheory Polynomial Real Set
open scoped Real NNReal Topology

private lemma pi_div_four_nonneg : (0 : ℝ) ≤ π / 4 := by
  positivity

private lemma cos_pos_Icc {φ : ℝ} (hφ : φ ∈ Icc (0 : ℝ) (π / 4)) : 0 < cos φ :=
  cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, pi_pos], by linarith [hφ.2, pi_pos]⟩

private lemma cos_ne_zero_uIcc {φ : ℝ} (hφ : φ ∈ uIcc (0 : ℝ) (π / 4)) : cos φ ≠ 0 := by
  rw [uIcc_of_le pi_div_four_nonneg] at hφ
  exact (cos_pos_Icc hφ).ne'

private lemma int_inv_cos_pow (m : ℕ) :
    IntervalIntegrable (fun φ ↦ (cos φ ^ m)⁻¹) volume 0 (π / 4) :=
  ContinuousOn.intervalIntegrable
    (ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop))
      fun _ hφ ↦ pow_ne_zero m (cos_ne_zero_uIcc hφ))

private lemma int_exp_cos (t : ℝ) :
    IntervalIntegrable (fun φ ↦ exp (-t ^ 2 / (2 * cos φ ^ 2))) volume 0 (π / 4) :=
  ContinuousOn.intervalIntegrable
    (ContinuousOn.rexp
      (ContinuousOn.div continuousOn_const (Continuous.continuousOn (by fun_prop))
        fun _ hφ ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (cos_ne_zero_uIcc hφ))))

private lemma one_add_tan_sq {φ : ℝ} (hcos : cos φ ≠ 0) :
    1 + tan φ ^ 2 = (cos φ ^ 2)⁻¹ := by
  rw [tan_eq_sin_div_cos, div_pow]
  have hcs := cos_sq_add_sin_sq φ
  have hcos2 : cos φ ^ 2 ≠ 0 := pow_ne_zero 2 hcos
  field_simp [hcos2]
  linarith

private lemma sum_Icc_one_eq_sum_range (N : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 1 N, f n) = ∑ k ∈ Finset.range N, f (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

private lemma int_tan_even (k : ℕ) :
    (∫ φ in (0 : ℝ)..(π / 4), tan φ ^ (2 * k) * (cos φ ^ 2)⁻¹) =
      1 / ((2 * k + 1 : ℕ) : ℝ) := by
  have h2k1 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hderiv :
      ∀ φ ∈ uIcc (0 : ℝ) (π / 4),
        HasDerivAt (fun ψ : ℝ ↦ tan ψ ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))
          (tan φ ^ (2 * k) * (cos φ ^ 2)⁻¹) φ := fun φ hφ ↦ by
    have htan : HasDerivAt tan (cos φ ^ 2)⁻¹ φ := by
      simpa [inv_pow] using hasDerivAt_tan (cos_ne_zero_uIcc hφ)
    refine ((htan.pow (2 * k + 1)).div_const ((2 * k + 1 : ℕ) : ℝ)).congr_deriv ?_
    rw [Nat.add_sub_cancel, mul_assoc, mul_div_cancel_left₀ _ h2k1]
  have hint := ContinuousOn.intervalIntegrable (μ := volume)
    (ContinuousOn.mul
      (ContinuousOn.pow (continuousOn_tan.mono fun _ hφ ↦ cos_ne_zero_uIcc hφ) (2 * k))
      (ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop))
        fun _ hφ ↦ pow_ne_zero 2 (cos_ne_zero_uIcc hφ)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [tan_pi_div_four]

/-- Eq. (36) (`gauss.tex` l. 460): $c_n = \sum_{k=0}^{n-1}\frac{1}{2k+1}\binom{n-1}{k}$. -/
theorem secantMoment_eq_secantMomentSum {n : ℕ} (hn : 1 ≤ n) :
    secantMoment n = secantMomentSum n := by
  rw [secantMoment_def, secantMomentSum_def]
  have hcongr :
      (∫ φ in (0 : ℝ)..(π / 4), ((cos φ) ^ (2 * n))⁻¹) =
        ∫ φ in (0 : ℝ)..(π / 4),
          ∑ k ∈ Finset.range n,
            ((Nat.choose (n - 1) k : ℕ) : ℝ) * (tan φ ^ (2 * k) * (cos φ ^ 2)⁻¹) := by
    refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
    have hcos := cos_ne_zero_uIcc hφ
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    have hpow : ((cos φ) ^ (2 * n))⁻¹ = (tan φ ^ 2 + 1) ^ (n - 1) * (cos φ ^ 2)⁻¹ := by
      calc ((cos φ) ^ (2 * n))⁻¹
          = ((cos φ ^ 2)⁻¹) ^ n := by rw [pow_mul, inv_pow]
        _ = ((cos φ ^ 2)⁻¹) ^ (n - 1) * (cos φ ^ 2)⁻¹ := by conv_lhs => rw [hn_eq, pow_succ]
        _ = (tan φ ^ 2 + 1) ^ (n - 1) * (cos φ ^ 2)⁻¹ := by rw [add_comm, one_add_tan_sq hcos]
    rw [hpow, add_pow, Nat.sub_add_cancel hn, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, ← pow_mul]
    ring
  rw [hcongr, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, int_tan_even, mul_comm]
  · intro k _
    exact (ContinuousOn.intervalIntegrable
      (ContinuousOn.mul
        (ContinuousOn.pow (continuousOn_tan.mono fun _ hφ ↦ cos_ne_zero_uIcc hφ) _)
        (ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop))
          fun _ hφ ↦ pow_ne_zero 2 (cos_ne_zero_uIcc hφ)))).const_mul _

/-- Base secant moment $c_1 = \int_0^{\pi/4} \frac{d\phi}{\cos^2\phi} = \tan(\pi/4) = 1$. -/
@[simp]
theorem secantMoment_one : secantMoment 1 = 1 := by
  rw [secantMoment_eq_secantMomentSum le_rfl, secantMomentSum_def]
  simp

private lemma poch_three_halves (k : ℕ) :
    (ascPochhammer ℝ k).eval (3 / 2 : ℝ) =
      ((2 * k + 1 : ℕ) : ℝ) * (ascPochhammer ℝ k).eval (1 / 2 : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
    push_cast
    ring

private lemma poch_ratio (k : ℕ) :
    (ascPochhammer ℝ k).eval (1 / 2 : ℝ) * ((ascPochhammer ℝ k).eval (3 / 2 : ℝ))⁻¹ =
      1 / ((2 * k + 1 : ℕ) : ℝ) := by
  have hpos := (ascPochhammer_pos k (1 / 2 : ℝ) (by norm_num)).ne'
  have h2k1 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [poch_three_halves]
  field_simp [hpos, h2k1]

/-- Second equality of Eq. (36) (`gauss.tex` line 461): binomial sum equals ${}_2F_1$. -/
theorem secantMomentSum_eq_ordinaryHypergeometric {n : ℕ} (hn : 1 ≤ n) :
    secantMomentSum n = ₂F₁ (1 / 2 : ℝ) (1 - (n : ℝ)) (3 / 2 : ℝ) (-1 : ℝ) := by
  rw [secantMomentSum_def, ordinaryHypergeometric_eq_tsum]
  have hsub : (1 : ℝ) - n = -((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn, Nat.cast_one]
    ring
  have hterm :
      ∀ k : ℕ,
        (((k.factorial : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (1 / 2 : ℝ) *
            (ascPochhammer ℝ k).eval (1 - (n : ℝ)) *
            ((ascPochhammer ℝ k).eval (3 / 2 : ℝ))⁻¹) • (-1 : ℝ) ^ k) =
          (1 / ((2 * k + 1 : ℕ) : ℝ)) * ((Nat.choose (n - 1) k : ℕ) : ℝ) := fun k ↦ by
    have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← mul_pow]
      norm_num
    calc (((k.factorial : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (1 / 2 : ℝ) *
          (ascPochhammer ℝ k).eval (1 - (n : ℝ)) *
          ((ascPochhammer ℝ k).eval (3 / 2 : ℝ))⁻¹) • (-1 : ℝ) ^ k)
        = ((ascPochhammer ℝ k).eval (1 / 2 : ℝ) * ((ascPochhammer ℝ k).eval (3 / 2 : ℝ))⁻¹) *
            ((descPochhammer ℝ k).eval ((n - 1 : ℕ) : ℝ) / (k.factorial : ℝ)) *
            ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) := by
          rw [smul_eq_mul, hsub, ascPochhammer_eval_neg_eq_descPochhammer]
          ring
      _ = (1 / ((2 * k + 1 : ℕ) : ℝ)) * ((Nat.choose (n - 1) k : ℕ) : ℝ) := by
          rw [hsign, mul_one, poch_ratio k, ← Nat.cast_choose_eq_descPochhammer_div ℝ (n - 1) k]
  simp_rw [hterm]
  refine (tsum_eq_sum fun k hk ↦ ?_).symm
  rw [Finset.mem_range, not_lt] at hk
  rw [Nat.choose_eq_zero_of_lt (by omega : n - 1 < k), Nat.cast_zero, mul_zero]

/-- Combined Eq. (36) (`gauss.tex` lines 460–461):
$c_n = {}_2F_1(1/2, 1-n; 3/2; -1)$. -/
theorem secantMoment_eq_ordinaryHypergeometric {n : ℕ} (hn : 1 ≤ n) :
    secantMoment n = ₂F₁ (1 / 2 : ℝ) (1 - (n : ℝ)) (3 / 2 : ℝ) (-1 : ℝ) := by
  rw [secantMoment_eq_secantMomentSum hn, secantMomentSum_eq_ordinaryHypergeometric hn]

/-- Integral representation of `seriesApproxSq N t` via `Real.expNegTaylorPoly (N + 1)`. -/
theorem seriesApproxSq_eq_one_sub_four_div_pi_mul_integral_expNegTaylorPoly (N : ℕ) (t : ℝ) :
    seriesApproxSq N t =
      1 - (4 / Real.pi) *
        ∫ φ in (0 : ℝ)..(Real.pi / 4),
          Real.expNegTaylorPoly (N + 1) (t ^ 2 / (2 * Real.cos φ ^ 2)) := by
  have hpoly :
      ∀ φ : ℝ,
        expNegTaylorPoly (N + 1) (t ^ 2 / (2 * cos φ ^ 2)) =
          1 - ∑ n ∈ Finset.Icc 1 N,
            ((-1 : ℝ) ^ (n - 1) / (n.factorial : ℝ)) * (t ^ 2 / 2) ^ n *
              ((cos φ) ^ (2 * n))⁻¹ := fun φ ↦ by
    rw [expNegTaylorPoly_def, Finset.sum_range_succ', pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, sum_Icc_one_eq_sum_range, sub_eq_add_neg,
      add_comm _ (1 : ℝ), ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.add_sub_cancel,
      show -(t ^ 2 / (2 * cos φ ^ 2)) = (-1 : ℝ) * (t ^ 2 / 2) * (cos φ ^ 2)⁻¹ by ring,
      mul_pow, mul_pow, pow_succ (-1 : ℝ) k, ← inv_pow, ← pow_mul]
    ring
  have hint_term :
      ∀ n ∈ Finset.Icc 1 N,
        IntervalIntegrable
          (fun φ ↦
            ((-1 : ℝ) ^ (n - 1) / (n.factorial : ℝ)) * (t ^ 2 / 2) ^ n *
              ((cos φ) ^ (2 * n))⁻¹)
          volume 0 (π / 4) := fun n _ ↦ (int_inv_cos_pow (2 * n)).const_mul _
  have hint_sum :
      IntervalIntegrable
        (fun φ ↦
          ∑ n ∈ Finset.Icc 1 N,
            ((-1 : ℝ) ^ (n - 1) / (n.factorial : ℝ)) * (t ^ 2 / 2) ^ n *
              ((cos φ) ^ (2 * n))⁻¹)
        volume 0 (π / 4) := by
    convert IntervalIntegrable.sum (ε := ℝ) (Finset.Icc 1 N) hint_term with φ
    simp
  simp_rw [hpoly]
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint_sum,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    intervalIntegral.integral_finsetSum hint_term]
  simp_rw [intervalIntegral.integral_const_mul, ← secantMoment_def]
  rw [seriesApproxSq_def, mul_sub, show (4 / π) * (π / 4) = 1 by field_simp [pi_pos.ne'],
    sub_sub_cancel]

private lemma abs_exp_sub_taylor_pair_le (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    |exp (-u) - expNegTaylorPoly m u| ≤ u ^ m / (m.factorial : ℝ) ∧
      |exp (-u) - expNegTaylorPoly (m + 1) u| ≤ u ^ m / (m.factorial : ℝ) := by
  have h1 := neg_one_pow_mul_exp_neg_sub_expNegTaylorPoly_nonneg m hu
  have h2 := neg_one_pow_mul_exp_neg_sub_expNegTaylorPoly_nonneg (m + 1) hu
  have hpow : (-1 : ℝ) ^ m * (-u) ^ m = u ^ m := by
    rw [← mul_pow]
    ring_nf
  have hsum :
      (-1 : ℝ) ^ m * (exp (-u) - expNegTaylorPoly m u) +
        (-1 : ℝ) ^ (m + 1) * (exp (-u) - expNegTaylorPoly (m + 1) u) =
        u ^ m / (m.factorial : ℝ) := by
    rw [expNegTaylorPoly_succ, pow_succ]
    linear_combination (1 / (m.factorial : ℝ)) * hpow
  have habs1 :
      |exp (-u) - expNegTaylorPoly m u| = (-1 : ℝ) ^ m * (exp (-u) - expNegTaylorPoly m u) := by
    rw [← abs_of_nonneg h1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have habs2 :
      |exp (-u) - expNegTaylorPoly (m + 1) u| =
        (-1 : ℝ) ^ (m + 1) * (exp (-u) - expNegTaylorPoly (m + 1) u) := by
    rw [← abs_of_nonneg h2, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [habs1, habs2]
  exact ⟨by linarith, by linarith⟩

private lemma abs_gaussProb_sq_sub_seriesApproxSq_le_secant (N m : ℕ)
    (hbound :
      ∀ u : ℝ, 0 ≤ u → |exp (-u) - expNegTaylorPoly (N + 1) u| ≤ u ^ m / (m.factorial : ℝ))
    (t : ℝ) :
    |gaussProb t ^ 2 - seriesApproxSq N t| ≤
      (4 / Real.pi) * ((t ^ 2 / 2) ^ m / (m.factorial : ℝ)) * secantMoment m := by
  rw [gaussProb_sq_eq_one_sub_four_div_pi_mul_integral,
    seriesApproxSq_eq_one_sub_four_div_pi_mul_integral_expNegTaylorPoly]
  have hint_exp := int_exp_cos t
  have hint_poly :
      IntervalIntegrable
        (fun φ ↦ expNegTaylorPoly (N + 1) (t ^ 2 / (2 * cos φ ^ 2))) volume 0 (π / 4) :=
    ContinuousOn.intervalIntegrable
      ((continuous_expNegTaylorPoly (N + 1)).comp_continuousOn
        (ContinuousOn.div continuousOn_const (Continuous.continuousOn (by fun_prop))
          fun _ hφ ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (cos_ne_zero_uIcc hφ))))
  have hsub :
      (1 - (4 / π) * ∫ φ in (0 : ℝ)..(π / 4), exp (-t ^ 2 / (2 * cos φ ^ 2))) -
          (1 - (4 / π) *
            ∫ φ in (0 : ℝ)..(π / 4), expNegTaylorPoly (N + 1) (t ^ 2 / (2 * cos φ ^ 2))) =
        -(4 / π) *
          ∫ φ in (0 : ℝ)..(π / 4),
            (exp (-t ^ 2 / (2 * cos φ ^ 2)) -
              expNegTaylorPoly (N + 1) (t ^ 2 / (2 * cos φ ^ 2))) := by
    rw [intervalIntegral.integral_sub hint_exp hint_poly]
    ring
  rw [hsub, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 4 / π), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hnorm :=
    intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun φ ↦
        exp (-t ^ 2 / (2 * cos φ ^ 2)) - expNegTaylorPoly (N + 1) (t ^ 2 / (2 * cos φ ^ 2)))
      pi_div_four_nonneg
  simp only [norm_eq_abs] at hnorm
  refine le_trans hnorm ?_
  rw [secantMoment_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on pi_div_four_nonneg ((hint_exp.sub hint_poly).norm)
    ((int_inv_cos_pow (2 * m)).const_mul _) fun φ hφ ↦ ?_
  have hcos_pos := cos_pos_Icc hφ
  have hu : 0 ≤ t ^ 2 / (2 * cos φ ^ 2) := by positivity
  rw [show -t ^ 2 / (2 * cos φ ^ 2) = -(t ^ 2 / (2 * cos φ ^ 2)) by ring]
  have hpow :
      (t ^ 2 / (2 * cos φ ^ 2)) ^ m / (m.factorial : ℝ) =
        ((t ^ 2 / 2) ^ m / (m.factorial : ℝ)) * ((cos φ) ^ (2 * m))⁻¹ := by
    rw [show t ^ 2 / (2 * cos φ ^ 2) = (t ^ 2 / 2) * (cos φ ^ 2)⁻¹ by ring, mul_pow,
      ← inv_pow, ← pow_mul]
    ring
  exact hpow ▸ hbound _ hu

/-- Exact secant-moment remainder bound for degree-$N$ Taylor series (`gauss.tex`
l. 452–462). -/
theorem abs_gaussProb_sq_sub_seriesApproxSq_le (N : ℕ) (t : ℝ) :
    |gaussProb t ^ 2 - seriesApproxSq N t| ≤
      (4 / Real.pi) * ((t ^ 2 / 2) ^ (N + 1) / ((N + 1).factorial : ℝ)) *
        secantMoment (N + 1) :=
  abs_gaussProb_sq_sub_seriesApproxSq_le_secant N (N + 1)
    (fun _ hu ↦ (abs_exp_sub_taylor_pair_le (N + 1) hu).1) t

private lemma secant_le_two_pow (N : ℕ) : secantMoment (N + 1) ≤ (2 : ℝ) ^ N := by
  rw [secantMoment_eq_secantMomentSum (Nat.le_add_left 1 N), secantMomentSum_def,
    Nat.add_sub_cancel]
  have hsum : (∑ k ∈ Finset.range (N + 1), ((Nat.choose N k : ℕ) : ℝ)) = (2 : ℝ) ^ N := by
    exact_mod_cast Nat.sum_range_choose N
  rw [← hsum]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_left (Nat.cast_nonneg _) ?_
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : 1 ≤ 2 * k + 1))

/-- Unconditional factorial bound $|P^2(t) - S_N(t)| \le \frac{t^{2(N+1)}}{(N+1)!}$. -/
theorem abs_gaussProb_sq_sub_seriesApproxSq_le_pow_div_factorial (N : ℕ) (t : ℝ) :
    |gaussProb t ^ 2 - seriesApproxSq N t| ≤ (t ^ 2) ^ (N + 1) / ((N + 1).factorial : ℝ) := by
  refine le_trans (abs_gaussProb_sq_sub_seriesApproxSq_le N t) ?_
  have hsec := secant_le_two_pow N
  have hpi : (4 / π) * (1 / 2 : ℝ) ^ (N + 1) * (2 : ℝ) ^ N ≤ 1 := by
    have hpow : (1 / 2 : ℝ) ^ (N + 1) * (2 : ℝ) ^ N = (1 / 2 : ℝ) := by
      rw [pow_succ', mul_assoc, ← mul_pow]
      norm_num
    rw [mul_assoc, hpow, show (4 / π) * (1 / 2 : ℝ) = 2 / π by ring, div_le_one pi_pos]
    linarith [pi_gt_three]
  have hdiv : (t ^ 2 / 2) ^ (N + 1) = (t ^ 2) ^ (N + 1) * (1 / 2 : ℝ) ^ (N + 1) := by
    rw [div_eq_mul_one_div, mul_pow]
  calc (4 / π) * ((t ^ 2 / 2) ^ (N + 1) / ((N + 1).factorial : ℝ)) * secantMoment (N + 1)
      ≤ (4 / π) * ((t ^ 2 / 2) ^ (N + 1) / ((N + 1).factorial : ℝ)) * (2 : ℝ) ^ N :=
        mul_le_mul_of_nonneg_left hsec (by positivity)
    _ = ((t ^ 2) ^ (N + 1) / ((N + 1).factorial : ℝ)) *
          ((4 / π) * (1 / 2 : ℝ) ^ (N + 1) * (2 : ℝ) ^ N) := by
        rw [hdiv]
        ring
    _ ≤ (t ^ 2) ^ (N + 1) / ((N + 1).factorial : ℝ) :=
        mul_le_of_le_one_right (by positivity) hpi

private lemma four_mul_le_two_pow (N : ℕ) : 4 * (N : ℝ) ≤ (2 : ℝ) ^ (N + 1) := by
  have hnat : 2 * N ≤ 2 ^ N := by
    induction N with
    | zero => simp
    | succ k ih =>
      rcases k with _ | k
      · simp
      · have : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (by omega) 2
        linarith [show 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) by ring]
  have hreal : (2 : ℝ) * (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast hnat
  rw [pow_succ']
  linarith

private lemma secant_lt_div (N : ℕ) :
    secantMoment (N + 1) < (3 / 4 : ℝ) * (2 : ℝ) ^ (N + 1) / ((N + 1 : ℕ) : ℝ) := by
  rw [secantMoment_eq_secantMomentSum (Nat.le_add_left 1 N), secantMomentSum_def,
    Nat.add_sub_cancel]
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hterm :
      ∀ k ∈ Finset.range (N + 1),
        (1 / ((2 * k + 1 : ℕ) : ℝ)) * ((Nat.choose N k : ℕ) : ℝ) ≤
          (if k = 0 then (1 / 3 : ℝ) else 0) +
            (2 / (3 * ((N + 1 : ℕ) : ℝ))) * ((Nat.choose (N + 1) (k + 1) : ℕ) : ℝ) := by
    intro k _
    rcases k with _ | k
    · simp
      field_simp [hN1_pos.ne']
      norm_num
    · simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
      have hchoose :
          ((N + 1 : ℕ) : ℝ) * ((Nat.choose N (k + 1) : ℕ) : ℝ) =
            ((Nat.choose (N + 1) (k + 2) : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq N (k + 1)
      have hk_ineq : 3 * ((k + 2 : ℕ) : ℝ) ≤ 2 * ((2 * (k + 1) + 1 : ℕ) : ℝ) := by
        norm_cast
        omega
      have hcn : (0 : ℝ) ≤ ((Nat.choose (N + 1) (k + 2) : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hchoose, hk_ineq, hcn]
  have hsum_le := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
  have hbinom :
      (∑ k ∈ Finset.range (N + 1), ((Nat.choose (N + 1) (k + 1) : ℕ) : ℝ)) =
        (2 : ℝ) ^ (N + 1) - 1 := by
    have hfull :
        (∑ j ∈ Finset.range (N + 2), ((Nat.choose (N + 1) j : ℕ) : ℝ)) =
          (2 : ℝ) ^ (N + 1) := by
      exact_mod_cast Nat.sum_range_choose (N + 1)
    rw [Finset.sum_range_succ'] at hfull
    simp only [Nat.choose_zero_right, Nat.cast_one] at hfull
    linarith
  simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.add_pos_right _ zero_lt_one, ↓reduceIte,
    hbinom] at hsum_le
  refine lt_of_le_of_lt hsum_le ?_
  rw [lt_div_iff₀ hN1_pos,
    show ((1 / 3 : ℝ) + (2 / (3 * ((N + 1 : ℕ) : ℝ))) * ((2 : ℝ) ^ (N + 1) - 1)) *
        ((N + 1 : ℕ) : ℝ) =
      (1 / 3 : ℝ) * ((N + 1 : ℕ) : ℝ) + (2 / 3 : ℝ) * ((2 : ℝ) ^ (N + 1) - 1) by
        field_simp [hN1_pos.ne']]
  have hpow := four_mul_le_two_pow N
  push_cast
  linarith

/-- Truncation bound Eq. (35) (`gauss.tex` l. 455):
$|P^2(t) - S_N(t)| < \frac{t^{2N}}{N!\,N}$. -/
theorem abs_gaussProb_sq_sub_seriesApproxSq_lt {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht0 : t ≠ 0) :
    |gaussProb t ^ 2 - seriesApproxSq N t| < (t ^ 2) ^ N / ((N.factorial : ℝ) * (N : ℝ)) := by
  obtain ⟨M, hM⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [Nat.succ_eq_add_one] at hM
  subst hM
  have ht2_pos := sq_pos_of_ne_zero ht0
  have hcoeff :
      (4 / π) * (1 / 2 : ℝ) ^ (M + 1) * secantMoment (M + 1) < 1 / ((M + 1 : ℕ) : ℝ) := by
    have hsec := secant_lt_div M
    have h3pi : 3 / π < 1 := (div_lt_one pi_pos).mpr pi_gt_three
    have hpow : (1 / 2 : ℝ) ^ (M + 1) * (2 : ℝ) ^ (M + 1) = 1 := by
      rw [← mul_pow]
      norm_num
    calc (4 / π) * (1 / 2 : ℝ) ^ (M + 1) * secantMoment (M + 1)
        < (4 / π) * (1 / 2 : ℝ) ^ (M + 1) *
            ((3 / 4 : ℝ) * (2 : ℝ) ^ (M + 1) / ((M + 1 : ℕ) : ℝ)) :=
          mul_lt_mul_of_pos_left hsec (by positivity)
      _ = (3 / π) * (1 / ((M + 1 : ℕ) : ℝ)) := by
          rw [show (4 / π) * (1 / 2 : ℝ) ^ (M + 1) *
              ((3 / 4 : ℝ) * (2 : ℝ) ^ (M + 1) / ((M + 1 : ℕ) : ℝ)) =
            (3 / π) * ((1 / 2 : ℝ) ^ (M + 1) * (2 : ℝ) ^ (M + 1)) *
              (1 / ((M + 1 : ℕ) : ℝ)) by ring, hpow, mul_one]
      _ < 1 / ((M + 1 : ℕ) : ℝ) := mul_lt_of_lt_one_left (by positivity) h3pi
  have hle := abs_gaussProb_sq_sub_seriesApproxSq_le_secant (M + 1) (M + 1)
    (fun _ hu ↦ (abs_exp_sub_taylor_pair_le (M + 1) hu).2) t
  have hdiv : (t ^ 2 / 2) ^ (M + 1) = (t ^ 2) ^ (M + 1) * (1 / 2 : ℝ) ^ (M + 1) := by
    rw [div_eq_mul_one_div, mul_pow]
  refine lt_of_le_of_lt hle ?_
  rw [show (4 / π) * ((t ^ 2 / 2) ^ (M + 1) / ((M + 1).factorial : ℝ)) * secantMoment (M + 1) =
      ((t ^ 2) ^ (M + 1) / ((M + 1).factorial : ℝ)) *
        ((4 / π) * (1 / 2 : ℝ) ^ (M + 1) * secantMoment (M + 1)) by
      rw [hdiv]
      ring]
  refine (mul_lt_mul_of_pos_left hcoeff (by positivity)).trans_eq ?_
  ring

/-- For every $t \in \mathbb{R}$, `seriesApproxSq N t` converges to $P^2(t)$ as
$N \to \infty$. -/
theorem tendsto_seriesApproxSq_atTop (t : ℝ) :
    Filter.Tendsto (fun N ↦ seriesApproxSq N t) Filter.atTop (nhds (gaussProb t ^ 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim :=
    (FloorSemiring.tendsto_pow_div_factorial_atTop (t ^ 2)).comp (tendsto_add_atTop_nat 1)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hlim
  rw [norm_eq_abs, abs_sub_comm]
  exact abs_gaussProb_sq_sub_seriesApproxSq_le_pow_div_factorial N t

end Papers.arxiv_2202_12394
