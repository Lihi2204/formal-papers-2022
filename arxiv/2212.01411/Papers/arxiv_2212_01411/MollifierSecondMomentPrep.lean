module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Asher Roberts, "The Multivariate Rate of Convergence for Selberg's Central Limit Theorem",
arXiv:2212.01411 (Ann. Appl. Probab., 2024), https://arxiv.org/abs/2212.01411
(DOI: https://doi.org/10.1214/23-aap2042). Original paper copyright (c) 2024 Asher Roberts,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2212_01411.Defs

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Dyadic First Moment for the Mollifier Second Moment

This module proves the dyadic first-moment evaluation required for Lemma 2 of Asher Roberts
(`arXiv:2212.01411`):

- Uniform estimate `∫ u in A..(2 * A), ζ(σ₀ + i u) M(σ₀ + i u) du = A + O(T^{1/2 + 100/K'})`
  for `T / 2 ≤ A ≤ 2 * T`.
- Basic support bounds `one_le_of_mem_mollifierSupport`, `one_mem_mollifierSupport`, and
  `sum_mollifierSupport_rpow_neg_le`.

## Main declarations

- `SelbergCLT.one_le_of_mem_mollifierSupport`
- `SelbergCLT.one_mem_mollifierSupport`
- `SelbergCLT.sum_mollifierSupport_rpow_neg_le`
- `SelbergCLT.eventually_norm_integral_riemannZeta_mul_mollifier_sub_self_le`

## Source correspondence

- Proof of Lemma 2, dyadic first-moment bound before equation
  `\eqref{eq:zetaMsquared}`.

## Formalization Notes

None.
-/

public section

open Complex Filter Finset MeasureTheory Real Set
open scoped BigOperators Topology

namespace Papers.arxiv_2212_01411

namespace SelbergCLT

noncomputable section

/-! ### Section 1: Elementary power sum and mollifier-support bounds -/

private lemma tendsto_log_log_atTop :
    Tendsto (fun T : ℝ ↦ Real.log (Real.log T)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

private lemma sum_Icc_rpow_neg_half_le (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * (M : ℝ) ^ (1 / 2 : ℝ) := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.2 hM
  have hsplit : ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (-(1 / 2 : ℝ)) =
      1 + ∑ m ∈ Finset.Icc 2 M, (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hun : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hun, Finset.sum_insert (by simp)]; simp
  have hle_int : ∀ m ∈ Finset.Icc 2 M,
      (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ∫ x in ((m : ℝ) - 1)..(m : ℝ), x ^ (-(1 / 2 : ℝ)) := by
    intro m hm
    have hm2 : 2 ≤ m := (Finset.mem_Icc.1 hm).1
    have hm1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      linarith
    have hm_le : (m : ℝ) - 1 ≤ (m : ℝ) := by linarith
    have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) volume ((m : ℝ) - 1) m :=
      ContinuousOn.intervalIntegrable fun x hx ↦ by
        rw [Set.uIcc_of_le hm_le] at hx
        exact (Real.continuousAt_rpow_const x _ (Or.inl (by linarith [hx.1]))).continuousWithinAt
    calc (m : ℝ) ^ (-(1 / 2 : ℝ))
        = ∫ _ in ((m : ℝ) - 1)..(m : ℝ), (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ x in ((m : ℝ) - 1)..(m : ℝ), x ^ (-(1 / 2 : ℝ)) :=
            intervalIntegral.integral_mono_on hm_le intervalIntegrable_const hint fun x hx ↦
              Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hx.2 (by norm_num)
  have hsum_int : ∀ N : ℕ, 1 ≤ N →
      ∑ m ∈ Finset.Icc 2 N, ∫ x in ((m : ℝ) - 1)..(m : ℝ), x ^ (-(1 / 2 : ℝ)) =
        ∫ x in (1 : ℝ)..(N : ℝ), x ^ (-(1 / 2 : ℝ)) := by
    intro N hN
    induction N with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk0
        have hun : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hun, Finset.sum_insert (by simp), ih hk1]
        have hI1 : IntervalIntegrable (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) volume (1 : ℝ) k :=
          ContinuousOn.intervalIntegrable fun x hx ↦ by
            rw [Set.uIcc_of_le (by exact_mod_cast hk1)] at hx
            exact (Real.continuousAt_rpow_const x _
              (Or.inl (by linarith [hx.1]))).continuousWithinAt
        have hI2 : IntervalIntegrable (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) volume (k : ℝ) (k + 1) :=
          ContinuousOn.intervalIntegrable fun x hx ↦ by
            rw [Set.uIcc_of_le (by linarith : (k : ℝ) ≤ k + 1)] at hx
            have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk1
            exact (Real.continuousAt_rpow_const x _
              (Or.inl (by linarith [hx.1]))).continuousWithinAt
        rw [Nat.cast_succ, add_comm (∫ x in _.._, _), show (k : ℝ) + 1 - 1 = (k : ℝ) by ring]
        exact intervalIntegral.integral_add_adjacent_intervals hI1 hI2
  have hint_eval : ∫ x in (1 : ℝ)..(M : ℝ), x ^ (-(1 / 2 : ℝ)) =
      2 * (M : ℝ) ^ (1 / 2 : ℝ) - 2 := by
    have h0 : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (M : ℝ) :=
      Set.notMem_uIcc_of_lt zero_lt_one (Nat.cast_pos.2 hM1)
    rw [integral_rpow (Or.inr ⟨by norm_num, h0⟩)]; norm_num; ring
  calc ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (-(1 / 2 : ℝ))
      = 1 + ∑ m ∈ Finset.Icc 2 M, (m : ℝ) ^ (-(1 / 2 : ℝ)) := hsplit
    _ ≤ 1 + ∑ m ∈ Finset.Icc 2 M, ∫ x in ((m : ℝ) - 1)..(m : ℝ), x ^ (-(1 / 2 : ℝ)) :=
        add_le_add le_rfl (Finset.sum_le_sum hle_int)
    _ = 1 + ∫ x in (1 : ℝ)..(M : ℝ), x ^ (-(1 / 2 : ℝ)) := by rw [hsum_int M hM1]
    _ = 2 * (M : ℝ) ^ (1 / 2 : ℝ) - 1 := by rw [hint_eval]; ring
    _ ≤ 2 * (M : ℝ) ^ (1 / 2 : ℝ) := by linarith

/-- Every element of `mollifierSupport K' T` is at least `1`. -/
theorem one_le_of_mem_mollifierSupport {K' T : ℝ} {m : ℕ}
    (hm : m ∈ mollifierSupport K' T) : 1 ≤ m := by
  rcases mem_mollifierSupport_iff.1 hm with ⟨a, ha, b, hb, rfl⟩
  exact Nat.one_le_iff_ne_zero.2
    (mul_ne_zero (mem_mollifierSupport1_iff.1 ha).1.ne_zero
      (mem_mollifierSupport2_iff.1 hb).1.ne_zero)

/-- `1` belongs to `mollifierSupport K' T` whenever `log log T ≥ 0` and `log log log T ≥ 0`. -/
theorem one_mem_mollifierSupport {K' T : ℝ}
    (hll : 0 ≤ Real.log (Real.log T)) (hlll : 0 ≤ Real.log (Real.log (Real.log T))) :
    1 ∈ mollifierSupport K' T := by
  refine mem_mollifierSupport_iff.2 ⟨1, ?_, 1, ?_, mul_one 1⟩
  · rw [mem_mollifierSupport1_iff]
    exact ⟨squarefree_one, by simp, by simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 100) hll⟩
  · rw [mem_mollifierSupport2_iff]
    exact ⟨squarefree_one, by simp, by simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 100) hlll⟩

/-- Pointwise `L¹`-type weight bound `∑_{m ∈ mollifierSupport K' T} m^{-σ₀} ≤ 2 T^{100/K'}` for
`σ₀ ≥ 1/2`. -/
theorem sum_mollifierSupport_rpow_neg_le {K' T σ₀ : ℝ} (hK' : 0 < K') (hT : 1 ≤ T)
    (hll : 0 < Real.log (Real.log T)) (hlll : 0 < Real.log (Real.log (Real.log T)))
    (hσ : (1 / 2 : ℝ) ≤ σ₀) :
    ∑ m ∈ mollifierSupport K' T, (m : ℝ) ^ (-σ₀) ≤ 2 * T ^ (100 / K') := by
  have hsub : mollifierSupport K' T ⊆ Finset.Icc 1 ⌊T ^ (200 / K')⌋₊ := fun m hm ↦
    Finset.mem_Icc.2 ⟨one_le_of_mem_mollifierSupport hm,
      Nat.le_floor (le_rpow_of_mem_mollifierSupport hK' hT hll hlll hm)⟩
  calc ∑ m ∈ mollifierSupport K' T, (m : ℝ) ^ (-σ₀)
      ≤ ∑ m ∈ mollifierSupport K' T, (m : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Finset.sum_le_sum fun m hm ↦ Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast one_le_of_mem_mollifierSupport hm) (by linarith)
    _ ≤ ∑ m ∈ Finset.Icc 1 ⌊T ^ (200 / K')⌋₊, (m : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ 2 * (⌊T ^ (200 / K')⌋₊ : ℝ) ^ (1 / 2 : ℝ) := sum_Icc_rpow_neg_half_le _
    _ ≤ 2 * (T ^ (200 / K')) ^ (1 / 2 : ℝ) := by gcongr; exact Nat.floor_le (by positivity)
    _ = 2 * T ^ (100 / K') := by rw [← Real.rpow_mul (zero_le_one.trans hT)]; congr 2; ring

private lemma norm_mollifier_le_of_half_le_re {K' T σ₀ : ℝ} (hK' : 0 < K') (hT : 1 ≤ T)
    (hll : 0 < Real.log (Real.log T)) (hlll : 0 < Real.log (Real.log (Real.log T)))
    (hσ : (1 / 2 : ℝ) ≤ σ₀) (u : ℝ) :
    ‖mollifier K' T ((σ₀ : ℂ) + Complex.I * (u : ℂ))‖ ≤ 2 * T ^ (100 / K') := by
  rw [mollifier_def]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ m ∈ mollifierSupport K' T,
        ‖(ArithmeticFunction.moebius m : ℂ) *
          (m : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (u : ℂ)))‖
      ≤ ∑ m ∈ mollifierSupport K' T, (m : ℝ) ^ (-σ₀) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (one_le_of_mem_mollifierSupport hm)
        rw [norm_mul, Complex.norm_intCast, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hm_pos]
        simp only [neg_re, add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
          sub_self, add_zero]
        have hmu : |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
        simpa [Real.norm_eq_abs] using mul_le_of_le_one_left (Real.rpow_nonneg hm_pos.le _) hmu
    _ ≤ 2 * T ^ (100 / K') := sum_mollifierSupport_rpow_neg_le hK' hT hll hlll hσ

/-! ### Section 2: Dyadic first-moment integral `∫ u in A..(2 * A), ζ(σ₀ + iu) M(σ₀ + iu) du` -/

private lemma norm_integral_cpow_neg_I_mul_le {A c : ℝ} (hc : 1 < c) :
    ‖∫ u in A..(2 * A), (c : ℂ) ^ (-(Complex.I * (u : ℂ)))‖ ≤ 2 / Real.log c := by
  have hc_pos : 0 < c := zero_lt_one.trans hc
  have hlog : 0 < Real.log c := Real.log_pos hc
  have hden_ne : -(Complex.I * (Real.log c : ℂ)) ≠ 0 :=
    neg_ne_zero.2 (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hlog.ne'))
  have hrew : ∀ u : ℝ, (c : ℂ) ^ (-(Complex.I * (u : ℂ))) =
      Complex.exp (-(Complex.I * (Real.log c : ℂ)) * (u : ℂ)) := fun u ↦ by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hc_pos.ne'),
      ← Complex.ofReal_log hc_pos.le]
    congr 1; ring
  have hderiv : ∀ u ∈ Set.uIcc A (2 * A),
      HasDerivAt (fun x : ℝ ↦
          Complex.exp (-(Complex.I * (Real.log c : ℂ)) * (x : ℂ)) /
            (-(Complex.I * (Real.log c : ℂ))))
        ((c : ℂ) ^ (-(Complex.I * (u : ℂ)))) u := fun u _ ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ -(Complex.I * (Real.log c : ℂ)) * (x : ℂ))
        (-(Complex.I * (Real.log c : ℂ))) u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul
        (-(Complex.I * (Real.log c : ℂ)))
    have hce := (hd.cexp).div_const (-(Complex.I * (Real.log c : ℂ)))
    rw [mul_div_cancel_right₀ _ hden_ne] at hce
    simpa only [hrew] using hce
  have hcont : Continuous fun u : ℝ ↦ (c : ℂ) ^ (-(Complex.I * (u : ℂ))) :=
    Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.2 hc_pos.ne'))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hnorm_pt : ∀ x : ℝ,
      ‖Complex.exp (-(Complex.I * (Real.log c : ℂ)) * (x : ℂ)) /
          (-(Complex.I * (Real.log c : ℂ)))‖ = 1 / Real.log c := fun x ↦ by
    have hexp : ‖Complex.exp (-(Complex.I * (Real.log c : ℂ)) * (x : ℂ))‖ = 1 := by
      rw [show -(Complex.I * (Real.log c : ℂ)) * (x : ℂ) =
          ((-(Real.log c * x) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_div, hexp, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hlog.le]
  calc ‖_‖ ≤ ‖Complex.exp _ / _‖ + ‖Complex.exp _ / _‖ := norm_sub_le _ _
    _ = 1 / Real.log c + 1 / Real.log c := by rw [hnorm_pt, hnorm_pt]
    _ = 2 / Real.log c := by ring

private lemma norm_integral_mul_cpow_neg_I_mul_le {A T σ₀ c : ℝ} (hA : 0 ≤ A) (hT : 1 ≤ T)
    (hAT : A ≤ 2 * T) (hσ_nn : 0 ≤ σ₀) (hσ : σ₀ ≤ 1) (hc : 4 ≤ c) :
    ‖∫ u in A..(2 * A),
        ((σ₀ : ℂ) + Complex.I * (u : ℂ)) * (c : ℂ) ^ (-(Complex.I * (u : ℂ)))‖ ≤
      12 * T / Real.log 4 := by
  have hc_pos : 0 < c := by linarith
  have hlog : Real.log 4 ≤ Real.log c := Real.log_le_log (by norm_num) hc
  have hlog_pos : 0 < Real.log c := lt_of_lt_of_le (Real.log_pos (by norm_num)) hlog
  have hden_ne : -(Complex.I * (Real.log c : ℂ)) ≠ 0 :=
    neg_ne_zero.2 (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hlog_pos.ne'))
  let φ : ℝ → ℂ := fun u ↦ (σ₀ : ℂ) + Complex.I * (u : ℂ)
  let ψ : ℝ → ℂ := fun u ↦
    Complex.exp (-(Complex.I * (Real.log c : ℂ)) * (u : ℂ)) / (-(Complex.I * (Real.log c : ℂ)))
  let ψ' : ℝ → ℂ := fun u ↦ (c : ℂ) ^ (-(Complex.I * (u : ℂ)))
  have hrew : ∀ u : ℝ, ψ' u = Complex.exp (-(Complex.I * (Real.log c : ℂ)) * (u : ℂ)) :=
    fun u ↦ by
      dsimp only [ψ']
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hc_pos.ne'),
        ← Complex.ofReal_log hc_pos.le]
      congr 1; ring
  have hdφ : ∀ u : ℝ, HasDerivAt φ Complex.I u := fun u ↦
    (((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul Complex.I).const_add (σ₀ : ℂ)).congr_deriv
      (by simp)
  have hdψ : ∀ u : ℝ, HasDerivAt ψ (ψ' u) u := fun u ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ -(Complex.I * (Real.log c : ℂ)) * (x : ℂ))
        (-(Complex.I * (Real.log c : ℂ))) u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul
        (-(Complex.I * (Real.log c : ℂ)))
    have hce := (hd.cexp).div_const (-(Complex.I * (Real.log c : ℂ)))
    rw [mul_div_cancel_right₀ _ hden_ne] at hce
    simpa only [ψ, hrew] using hce
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (fun u _ ↦ (hdφ u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hdψ u).continuousAt.continuousWithinAt)
    (fun u _ ↦ hdφ u) (fun u _ ↦ hdψ u) intervalIntegrable_const
    ((Continuous.const_cpow (by fun_prop)
      (Or.inl (Complex.ofReal_ne_zero.2 hc_pos.ne'))).intervalIntegrable A (2 * A))
  have hψ_norm : ∀ u : ℝ, ‖ψ u‖ = 1 / Real.log c := fun u ↦ by
    dsimp only [ψ]
    have hexp : ‖Complex.exp (-(Complex.I * (Real.log c : ℂ)) * (u : ℂ))‖ = 1 := by
      rw [show -(Complex.I * (Real.log c : ℂ)) * (u : ℂ) =
          ((-(Real.log c * u) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_div, hexp, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hlog_pos.le]
  have hφ_norm : ∀ u : ℝ, 0 ≤ u → u ≤ 4 * T → ‖φ u‖ ≤ 1 + 4 * T := fun u hu0 hu4 ↦ by
    have h1 : ‖(σ₀ : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hσ_nn]; exact hσ
    have h2 : ‖Complex.I * (u : ℂ)‖ ≤ 4 * T := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hu0]; exact hu4
    exact (norm_add_le _ _).trans (by linarith)
  have hI_bd : ‖∫ u in A..(2 * A), Complex.I * ψ u‖ ≤ 2 * T / Real.log c := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := A) (b := 2 * A)
      (f := fun u ↦ Complex.I * ψ u) (C := 1 / Real.log c) fun u _ ↦ by
        rw [norm_mul, Complex.norm_I, one_mul, hψ_norm]
    rw [show |2 * A - A| = A by rw [show 2 * A - A = A by ring, abs_of_nonneg hA]] at h1
    refine h1.trans ?_
    rw [mul_comm, mul_one_div]
    exact div_le_div_of_nonneg_right hAT hlog_pos.le
  have h_end1 : ‖φ (2 * A) * ψ (2 * A)‖ ≤ (1 + 4 * T) / Real.log c := by
    rw [norm_mul, hψ_norm, mul_one_div]
    exact div_le_div_of_nonneg_right (hφ_norm (2 * A) (by linarith) (by linarith)) hlog_pos.le
  have h_end2 : ‖φ A * ψ A‖ ≤ (1 + 4 * T) / Real.log c := by
    rw [norm_mul, hψ_norm, mul_one_div]
    exact div_le_div_of_nonneg_right (hφ_norm A hA (by linarith)) hlog_pos.le
  have htot : ‖∫ u in A..(2 * A), φ u * ψ' u‖ ≤ (2 + 10 * T) / Real.log c := by
    rw [hibp]
    calc ‖φ (2 * A) * ψ (2 * A) - φ A * ψ A - ∫ x in A..(2 * A), Complex.I * ψ x‖
        ≤ ‖φ (2 * A) * ψ (2 * A)‖ + ‖φ A * ψ A‖ + ‖∫ x in A..(2 * A), Complex.I * ψ x‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ (1 + 4 * T) / Real.log c + (1 + 4 * T) / Real.log c + 2 * T / Real.log c := by
          gcongr
      _ = (2 + 10 * T) / Real.log c := by ring
  exact htot.trans (div_le_div₀ (by positivity) (by linarith) (Real.log_pos (by norm_num)) hlog)

private lemma sawtooth_tail_integrableOn {A T σ₀ : ℝ} {N m : ℕ} (hA : 0 ≤ A) (hT : 4 ≤ T)
    (hAT : A ≤ 2 * T) (hN : 4 ≤ N) (hm : 1 ≤ m) (hσ_lo : (1 / 2 : ℝ) < σ₀) (hσ_hi : σ₀ ≤ 1) :
    let g : ℝ → ℝ → ℂ := fun u v ↦
      ((v - (⌊v⌋₊ : ℝ) : ℝ) : ℂ) *
        (((σ₀ : ℂ) + Complex.I * (u : ℂ)) * (m : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (u : ℂ))) *
          (v : ℂ) ^ (-(((σ₀ : ℂ) + Complex.I * (u : ℂ)) + 1)))
    Integrable (Function.uncurry g)
      ((volume.restrict (Set.Ioc A (2 * A))).prod (volume.restrict (Set.Ioi (N : ℝ)))) := by
  intro g
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  let μ₁ := volume.restrict (Set.Ioc A (2 * A))
  let μ₂ := volume.restrict (Set.Ioi (N : ℝ))
  have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ((p.2 - (⌊p.2⌋₊ : ℝ) : ℝ) : ℂ))
      (μ₁.prod μ₂) :=
    (Complex.continuous_ofReal.measurable.comp
      (measurable_id.sub (measurable_from_top.comp Nat.measurable_floor))).comp measurable_snd
      |>.aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      ((σ₀ : ℂ) + Complex.I * (p.1 : ℂ)) *
        (m : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (p.1 : ℂ)))) (μ₁.prod μ₂) :=
    ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ (σ₀ : ℂ) + Complex.I * (p.1 : ℂ)).mul
      (Continuous.const_cpow (by fun_prop)
        (Or.inl (Complex.ofReal_ne_zero.2 hm_pos.ne')))).measurable.aestronglyMeasurable
  have hm3 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      (p.2 : ℂ) ^ (-(((σ₀ : ℂ) + Complex.I * (p.1 : ℂ)) + 1))) (μ₁.prod μ₂) := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
        (p.2 : ℂ) ^ (-(((σ₀ : ℂ) + Complex.I * (p.1 : ℂ)) + 1)))
        (Set.Ioc A (2 * A) ×ˢ Set.Ioi (N : ℝ)) :=
      ContinuousOn.cpow (Complex.continuous_ofReal.comp continuous_snd).continuousOn
        (by fun_prop) fun p hp ↦
          Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using hNpos.trans hp.2))
    have hmeas := hcont.aestronglyMeasurable (μ := volume.prod volume)
      (measurableSet_Ioc.prod measurableSet_Ioi)
    rwa [← Measure.prod_restrict] at hmeas
  have hmeas : AEStronglyMeasurable (Function.uncurry g) (μ₁.prod μ₂) := hm1.mul (hm2.mul hm3)
  have hdom : Integrable (fun p : ℝ × ℝ ↦ ((1 + 4 * T) * (m : ℝ) ^ (-σ₀)) * p.2 ^ (-(3 / 2 : ℝ)))
      (μ₁.prod μ₂) :=
    (integrable_const _).mul_prod (integrableOn_Ioi_rpow_of_lt (by norm_num) hNpos)
  refine hdom.mono hmeas ?_
  have hset : ∀ᵐ p : ℝ × ℝ ∂(μ₁.prod μ₂), p ∈ Set.Ioc A (2 * A) ×ˢ Set.Ioi (N : ℝ) := by
    change ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Set.Ioc A (2 * A))).prod
      (volume.restrict (Set.Ioi (N : ℝ))), _
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)
  filter_upwards [hset] with p ⟨⟨hp1a, hp1b⟩, hp2⟩
  have hu_nn : 0 ≤ p.1 := hA.trans hp1a.le
  have hv_pos : 0 < p.2 := hNpos.trans hp2
  have hv1 : 1 ≤ p.2 := by
    have : (4 : ℝ) ≤ N := by exact_mod_cast hN
    linarith [show (N : ℝ) < p.2 from hp2]
  have hsaw : ‖((p.2 - (⌊p.2⌋₊ : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [Nat.floor_le hv_pos.le], by linarith [Nat.lt_floor_add_one p.2]⟩
  have hline : ‖(σ₀ : ℂ) + Complex.I * (p.1 : ℂ)‖ ≤ 1 + 4 * T := by
    have h1 : ‖(σ₀ : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; exact hσ_hi
    have h2 : ‖Complex.I * (p.1 : ℂ)‖ ≤ 4 * T := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hu_nn]
      linarith
    exact (norm_add_le _ _).trans (by linarith)
  have hm_pow : ‖(m : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (p.1 : ℂ)))‖ = (m : ℝ) ^ (-σ₀) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm_pos]
    simp only [neg_re, add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
      sub_self, add_zero]
  have hv_pow : ‖(p.2 : ℂ) ^ (-(((σ₀ : ℂ) + Complex.I * (p.1 : ℂ)) + 1))‖ ≤
      p.2 ^ (-(3 / 2 : ℝ)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hv_pos]
    simp only [neg_re, add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
      sub_self, add_zero, one_re]
    exact Real.rpow_le_rpow_of_exponent_le hv1 (by linarith)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ((1 + 4 * T) * (m : ℝ) ^ (-σ₀)) *
    p.2 ^ (-(3 / 2 : ℝ)))]
  change ‖g p.1 p.2‖ ≤ _
  dsimp only [g]; rw [norm_mul, norm_mul, norm_mul, hm_pow]
  calc _ ≤ 1 * ((1 + 4 * T) * (m : ℝ) ^ (-σ₀) * p.2 ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul hsaw (mul_le_mul (mul_le_mul_of_nonneg_right hline (by positivity))
          hv_pow (norm_nonneg _) (by positivity)) (by positivity) zero_le_one
    _ = ((1 + 4 * T) * (m : ℝ) ^ (-σ₀)) * p.2 ^ (-(3 / 2 : ℝ)) := one_mul _

private lemma norm_integral_sawtooth_tail_le {A T σ₀ : ℝ} {N m : ℕ} (hA : 0 ≤ A) (hT : 4 ≤ T)
    (hAT : A ≤ 2 * T) (hN : 4 ≤ N) (hNT : T / 2 ≤ (N : ℝ)) (hm : 1 ≤ m)
    (hσ_lo : (1 / 2 : ℝ) < σ₀) (hσ_hi : σ₀ ≤ 1) :
    IntervalIntegrable (fun u : ℝ ↦
        ((σ₀ : ℂ) + Complex.I * (u : ℂ)) * (m : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (u : ℂ))) *
          ∫ v in Set.Ioi (N : ℝ),
            ((v - (⌊v⌋₊ : ℝ) : ℝ) : ℂ) * (v : ℂ) ^ (-(((σ₀ : ℂ) + Complex.I * (u : ℂ)) + 1)))
      volume A (2 * A) ∧
    ‖∫ u in A..(2 * A),
        ((σ₀ : ℂ) + Complex.I * (u : ℂ)) * (m : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (u : ℂ))) *
          ∫ v in Set.Ioi (N : ℝ),
            ((v - (⌊v⌋₊ : ℝ) : ℝ) : ℂ) * (v : ℂ) ^ (-(((σ₀ : ℂ) + Complex.I * (u : ℂ)) + 1))‖ ≤
      (48 / Real.log 4) * T ^ (1 / 2 : ℝ) * (m : ℝ) ^ (-σ₀) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  let g : ℝ → ℝ → ℂ := fun u v ↦
    ((v - (⌊v⌋₊ : ℝ) : ℝ) : ℂ) *
      (((σ₀ : ℂ) + Complex.I * (u : ℂ)) * (m : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (u : ℂ))) *
        (v : ℂ) ^ (-(((σ₀ : ℂ) + Complex.I * (u : ℂ)) + 1)))
  have hg_int := sawtooth_tail_integrableOn hA hT hAT hN hm hσ_lo hσ_hi
  have hfu : ∀ u : ℝ, ∫ v in Set.Ioi (N : ℝ), g u v =
      ((σ₀ : ℂ) + Complex.I * (u : ℂ)) * (m : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (u : ℂ))) *
        ∫ v in Set.Ioi (N : ℝ),
          ((v - (⌊v⌋₊ : ℝ) : ℝ) : ℂ) * (v : ℂ) ^ (-(((σ₀ : ℂ) + Complex.I * (u : ℂ)) + 1)) :=
    fun u ↦ by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by dsimp only [g]; ring
  have hint_u : IntervalIntegrable (fun u : ℝ ↦
      ((σ₀ : ℂ) + Complex.I * (u : ℂ)) * (m : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (u : ℂ))) *
        ∫ v in Set.Ioi (N : ℝ),
          ((v - (⌊v⌋₊ : ℝ) : ℝ) : ℂ) *
            (v : ℂ) ^ (-(((σ₀ : ℂ) + Complex.I * (u : ℂ)) + 1))) volume A (2 * A) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact (hg_int.integral_prod_left).congr
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u _ ↦ hfu u)
  refine ⟨hint_u, ?_⟩
  have hswap : ∫ u in A..(2 * A),
      ((σ₀ : ℂ) + Complex.I * (u : ℂ)) * (m : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (u : ℂ))) *
        ∫ v in Set.Ioi (N : ℝ),
          ((v - (⌊v⌋₊ : ℝ) : ℝ) : ℂ) *
            (v : ℂ) ^ (-(((σ₀ : ℂ) + Complex.I * (u : ℂ)) + 1)) =
      ∫ v in Set.Ioi (N : ℝ), ∫ u in A..(2 * A), g u v := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    simp_rw [← hfu]
    rw [MeasureTheory.integral_integral_swap hg_int]
    exact setIntegral_congr_fun measurableSet_Ioi fun v _ ↦
      (intervalIntegral.integral_of_le (by linarith)).symm
  rw [hswap]
  have hinner_int : Integrable (fun v : ℝ ↦ ∫ u in A..(2 * A), g u v)
      (volume.restrict (Set.Ioi (N : ℝ))) :=
    (hg_int.integral_prod_right).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun v _ ↦
        (intervalIntegral.integral_of_le (by linarith)).symm)
  have hdom_v : Integrable (fun v : ℝ ↦ ((12 * T / Real.log 4) * (m : ℝ) ^ (-σ₀)) *
      v ^ (-(3 / 2 : ℝ))) (volume.restrict (Set.Ioi (N : ℝ))) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hNpos).const_mul _
  have hinner_bd : ∀ v ∈ Set.Ioi (N : ℝ), ‖∫ u in A..(2 * A), g u v‖ ≤
      ((12 * T / Real.log 4) * (m : ℝ) ^ (-σ₀)) * v ^ (-(3 / 2 : ℝ)) := fun v hv ↦ by
    have hv_pos : 0 < v := hNpos.trans hv
    have hv4 : 4 ≤ v := by
      have : (4 : ℝ) ≤ N := by exact_mod_cast hN
      linarith [show (N : ℝ) < v from hv]
    have hvm4 : 4 ≤ v * (m : ℝ) := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    have heq_u : ∀ u : ℝ, g u v =
        (((v - (⌊v⌋₊ : ℝ) : ℝ) : ℂ) * (((m : ℝ) ^ (-σ₀) : ℝ) : ℂ) *
            (((v ^ (-(σ₀ + 1)) : ℝ) : ℝ) : ℂ)) *
          (((σ₀ : ℂ) + Complex.I * (u : ℂ)) *
            ((v * (m : ℝ) : ℝ) : ℂ) ^ (-(Complex.I * (u : ℂ)))) := fun u ↦ by
      dsimp only [g]
      have hm_cp : (m : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (u : ℂ))) =
          (((m : ℝ) ^ (-σ₀) : ℝ) : ℂ) * (m : ℂ) ^ (-(Complex.I * (u : ℂ))) := by
        rw [show -((σ₀ : ℂ) + Complex.I * (u : ℂ)) =
              ((-σ₀ : ℝ) : ℂ) + (-(Complex.I * (u : ℂ))) by push_cast; ring,
          Complex.cpow_add _ _ (Nat.cast_ne_zero.2 (by omega)),
          ← Complex.ofReal_natCast, Complex.ofReal_cpow hm_pos.le]
      have hv_cp : (v : ℂ) ^ (-(((σ₀ : ℂ) + Complex.I * (u : ℂ)) + 1)) =
          (((v ^ (-(σ₀ + 1)) : ℝ) : ℝ) : ℂ) * (v : ℂ) ^ (-(Complex.I * (u : ℂ))) := by
        rw [show -(((σ₀ : ℂ) + Complex.I * (u : ℂ)) + 1) =
              ((-(σ₀ + 1) : ℝ) : ℂ) + (-(Complex.I * (u : ℂ))) by push_cast; ring,
          Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 hv_pos.ne'),
          Complex.ofReal_cpow hv_pos.le]
      have hvm_cp : ((v * (m : ℝ) : ℝ) : ℂ) ^ (-(Complex.I * (u : ℂ))) =
          (v : ℂ) ^ (-(Complex.I * (u : ℂ))) * (m : ℂ) ^ (-(Complex.I * (u : ℂ))) := by
        simpa [Complex.ofReal_mul, Complex.ofReal_natCast] using
          Complex.mul_cpow_ofReal_nonneg hv_pos.le (Nat.cast_nonneg m) (-(Complex.I * (u : ℂ)))
      rw [hm_cp, hv_cp, hvm_cp]; ring
    simp_rw [heq_u, intervalIntegral.integral_const_mul, norm_mul]
    have hpre : ‖((v - (⌊v⌋₊ : ℝ) : ℝ) : ℂ) * (((m : ℝ) ^ (-σ₀) : ℝ) : ℂ) *
        ((v ^ (-(σ₀ + 1)) : ℝ) : ℂ)‖ ≤ (m : ℝ) ^ (-σ₀) * v ^ (-(3 / 2 : ℝ)) := by
      have hsaw : ‖v - (⌊v⌋₊ : ℝ)‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [Nat.floor_le hv_pos.le], by linarith [Nat.lt_floor_add_one v]⟩
      have hvp : v ^ (-(σ₀ + 1)) ≤ v ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      rw [norm_mul, norm_mul]
      simp_rw [Complex.norm_real]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hm_pos.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg hv_pos.le _)]
      calc ‖v - (⌊v⌋₊ : ℝ)‖ * (m : ℝ) ^ (-σ₀) * v ^ (-(σ₀ + 1))
          ≤ 1 * (m : ℝ) ^ (-σ₀) * v ^ (-(3 / 2 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hsaw (Real.rpow_nonneg hm_pos.le _)) hvp
              (Real.rpow_nonneg hv_pos.le _) (by positivity : 0 ≤ 1 * (m : ℝ) ^ (-σ₀))
        _ = (m : ℝ) ^ (-σ₀) * v ^ (-(3 / 2 : ℝ)) := by rw [one_mul]
    have hosc := norm_integral_mul_cpow_neg_I_mul_le hA (by linarith : 1 ≤ T) hAT
      (by linarith) hσ_hi hvm4
    calc ‖((v - (⌊v⌋₊ : ℝ) : ℝ) : ℂ)‖ * ‖(((m : ℝ) ^ (-σ₀) : ℝ) : ℂ)‖ *
          ‖((v ^ (-(σ₀ + 1)) : ℝ) : ℂ)‖ *
          ‖∫ u in A..(2 * A), ((σ₀ : ℂ) + Complex.I * (u : ℂ)) *
            ((v * (m : ℝ) : ℝ) : ℂ) ^ (-(Complex.I * (u : ℂ)))‖
        = ‖((v - (⌊v⌋₊ : ℝ) : ℝ) : ℂ) * (((m : ℝ) ^ (-σ₀) : ℝ) : ℂ) *
            ((v ^ (-(σ₀ + 1)) : ℝ) : ℂ)‖ *
            ‖∫ u in A..(2 * A), ((σ₀ : ℂ) + Complex.I * (u : ℂ)) *
              ((v * (m : ℝ) : ℝ) : ℂ) ^ (-(Complex.I * (u : ℂ)))‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ ((m : ℝ) ^ (-σ₀) * v ^ (-(3 / 2 : ℝ))) * (12 * T / Real.log 4) :=
          mul_le_mul hpre hosc (norm_nonneg _) (by positivity)
      _ = ((12 * T / Real.log 4) * (m : ℝ) ^ (-σ₀)) * v ^ (-(3 / 2 : ℝ)) := by ring
  have hI_v : ‖∫ v in Set.Ioi (N : ℝ), ∫ u in A..(2 * A), g u v‖ ≤
      ((12 * T / Real.log 4) * (m : ℝ) ^ (-σ₀)) * (2 * (N : ℝ) ^ (-(1 / 2 : ℝ))) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ v in Set.Ioi (N : ℝ), ‖∫ u in A..(2 * A), g u v‖
        ≤ ∫ v in Set.Ioi (N : ℝ),
            ((12 * T / Real.log 4) * (m : ℝ) ^ (-σ₀)) * v ^ (-(3 / 2 : ℝ)) :=
          setIntegral_mono_on hinner_int.norm hdom_v measurableSet_Ioi hinner_bd
      _ = ((12 * T / Real.log 4) * (m : ℝ) ^ (-σ₀)) * ∫ v in Set.Ioi (N : ℝ), v ^ (-(3 / 2 : ℝ)) :=
          integral_const_mul _ _
      _ = ((12 * T / Real.log 4) * (m : ℝ) ^ (-σ₀)) * (2 * (N : ℝ) ^ (-(1 / 2 : ℝ))) := by
          rw [integral_Ioi_rpow_of_lt (by norm_num) hNpos]; congr 1; norm_num; ring
  have hN_pow : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * T ^ (-(1 / 2 : ℝ)) := by
    have h1 : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (T / 2) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hNT (by norm_num)
    have h2 : (T / 2) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (1 / 2 : ℝ) * T ^ (-(1 / 2 : ℝ)) := by
      rw [Real.div_rpow (by linarith) zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul,
        mul_comm]
    have h2_le : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1)
    exact h1.trans (h2.symm ▸ mul_le_mul_of_nonneg_right h2_le (by positivity))
  have hT_pow : T * T ^ (-(1 / 2 : ℝ)) = T ^ (1 / 2 : ℝ) := by
    calc T * T ^ (-(1 / 2 : ℝ)) = T ^ (1 : ℝ) * T ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
      _ = T ^ (1 + -(1 / 2 : ℝ)) := (Real.rpow_add (by linarith : 0 < T) 1 (-(1 / 2 : ℝ))).symm
      _ = T ^ (1 / 2 : ℝ) := by norm_num
  refine hI_v.trans ?_
  calc ((12 * T / Real.log 4) * (m : ℝ) ^ (-σ₀)) * (2 * (N : ℝ) ^ (-(1 / 2 : ℝ)))
      ≤ ((12 * T / Real.log 4) * (m : ℝ) ^ (-σ₀)) * (2 * (2 * T ^ (-(1 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN_pow zero_le_two) (by positivity)
    _ = (48 / Real.log 4) * (T * T ^ (-(1 / 2 : ℝ))) * (m : ℝ) ^ (-σ₀) := by ring
    _ = (48 / Real.log 4) * T ^ (1 / 2 : ℝ) * (m : ℝ) ^ (-σ₀) := by rw [hT_pow]

private lemma dyadic_f1_sub_self_le {K' T σ₀ A : ℝ} {N : ℕ}
    (hK' : 0 < K') (hT4 : 4 ≤ T) (hll : 0 < Real.log (Real.log T))
    (hlll : 0 < Real.log (Real.log (Real.log T))) (hσ_lo : (1 / 2 : ℝ) < σ₀)
    (hN1 : 1 ≤ N) (hNT_hi : (N : ℝ) ≤ T) :
    ‖(∫ u in A..(2 * A),
        (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (u : ℂ)))) *
          mollifier K' T ((σ₀ : ℂ) + Complex.I * (u : ℂ))) - (A : ℂ)‖ ≤
      (8 / Real.log 2) * T ^ (1 / 2 + 100 / K') := by
  have h1S : 1 ∈ mollifierSupport K' T := one_mem_mollifierSupport hll.le hlll.le
  have h1N : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.2 ⟨le_rfl, hN1⟩
  have hpt : ∀ u : ℝ,
      (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (u : ℂ)))) *
          mollifier K' T ((σ₀ : ℂ) + Complex.I * (u : ℂ)) =
        ∑ p ∈ Finset.Icc 1 N ×ˢ mollifierSupport K' T,
          (ArithmeticFunction.moebius p.2 : ℂ) *
            ((((p.1 * p.2 : ℕ) : ℝ) ^ (-σ₀) : ℝ) : ℂ) *
            ((p.1 * p.2 : ℕ) : ℂ) ^ (-(Complex.I * (u : ℂ))) := fun u ↦ by
    rw [mollifier_def, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp1 : 1 ≤ p.1 := (Finset.mem_Icc.1 (Finset.mem_product.1 hp).1).1
    have hp2 : 1 ≤ p.2 := one_le_of_mem_mollifierSupport (Finset.mem_product.1 hp).2
    have hp12_pos : (0 : ℝ) < (p.1 * p.2 : ℕ) := Nat.cast_pos.2 (Nat.mul_pos hp1 hp2)
    have hmul_pow : (p.1 : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (u : ℂ))) *
        (p.2 : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (u : ℂ))) =
        ((p.1 * p.2 : ℕ) : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (u : ℂ))) := by
      simpa [Nat.cast_mul] using (Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg p.1)
        (Nat.cast_nonneg p.2) (-((σ₀ : ℂ) + Complex.I * (u : ℂ)))).symm
    have hsplit_pow : ((p.1 * p.2 : ℕ) : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (u : ℂ))) =
        ((((p.1 * p.2 : ℕ) : ℝ) ^ (-σ₀) : ℝ) : ℂ) *
          ((p.1 * p.2 : ℕ) : ℂ) ^ (-(Complex.I * (u : ℂ))) := by
      rw [show -((σ₀ : ℂ) + Complex.I * (u : ℂ)) =
            ((-σ₀ : ℝ) : ℂ) + (-(Complex.I * (u : ℂ))) by push_cast; ring,
        Complex.cpow_add _ _ (Nat.cast_ne_zero.2 (Nat.mul_pos hp1 hp2).ne'),
        ← Complex.ofReal_natCast, Complex.ofReal_cpow hp12_pos.le]
    calc (p.1 : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (u : ℂ))) *
          ((ArithmeticFunction.moebius p.2 : ℂ) *
            (p.2 : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (u : ℂ))))
        = (ArithmeticFunction.moebius p.2 : ℂ) *
            ((p.1 : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (u : ℂ))) *
              (p.2 : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (u : ℂ)))) := by ring
      _ = _ := by rw [hmul_pow, hsplit_pow, mul_assoc]
  have hterm_int : ∀ p ∈ Finset.Icc 1 N ×ˢ mollifierSupport K' T,
      IntervalIntegrable (fun u : ℝ ↦
        (ArithmeticFunction.moebius p.2 : ℂ) * ((((p.1 * p.2 : ℕ) : ℝ) ^ (-σ₀) : ℝ) : ℂ) *
          ((p.1 * p.2 : ℕ) : ℂ) ^ (-(Complex.I * (u : ℂ)))) volume A (2 * A) := fun p hp ↦ by
    have hp1 : 1 ≤ p.1 := (Finset.mem_Icc.1 (Finset.mem_product.1 hp).1).1
    have hp2 : 1 ≤ p.2 := one_le_of_mem_mollifierSupport (Finset.mem_product.1 hp).2
    exact ((Continuous.const_cpow (by fun_prop)
      (Or.inl (Nat.cast_ne_zero.2 (Nat.mul_pos hp1 hp2).ne'))).const_mul _).intervalIntegrable _ _
  have hf1_eq : (∫ u in A..(2 * A),
        (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (u : ℂ)))) *
          mollifier K' T ((σ₀ : ℂ) + Complex.I * (u : ℂ))) - (A : ℂ) =
      ∑ p ∈ Finset.Icc 1 N ×ˢ mollifierSupport K' T,
        if p = (1, 1) then (0 : ℂ)
        else (ArithmeticFunction.moebius p.2 : ℂ) *
          ((((p.1 * p.2 : ℕ) : ℝ) ^ (-σ₀) : ℝ) : ℂ) *
          ∫ u in A..(2 * A), ((p.1 * p.2 : ℕ) : ℂ) ^ (-(Complex.I * (u : ℂ))) := by
    rw [intervalIntegral.integral_congr fun u _ ↦ hpt u,
      intervalIntegral.integral_finsetSum hterm_int]
    have h11 : (1, 1) ∈ Finset.Icc 1 N ×ˢ mollifierSupport K' T := Finset.mem_product.2 ⟨h1N, h1S⟩
    have hsum11 : (A : ℂ) =
        ∑ p ∈ Finset.Icc 1 N ×ˢ mollifierSupport K' T, if p = (1, 1) then (A : ℂ) else 0 := by
      simp [h11]
    rw [hsum11, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    split_ifs with hp
    · subst hp; simp; ring
    · rw [sub_zero]
  rw [hf1_eq]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ p ∈ Finset.Icc 1 N ×ˢ mollifierSupport K' T,
      ‖if p = (1, 1) then (0 : ℂ)
       else (ArithmeticFunction.moebius p.2 : ℂ) *
         ((((p.1 * p.2 : ℕ) : ℝ) ^ (-σ₀) : ℝ) : ℂ) *
         ∫ u in A..(2 * A), ((p.1 * p.2 : ℕ) : ℂ) ^ (-(Complex.I * (u : ℂ)))‖ ≤
        (2 / Real.log 2) * ((p.1 : ℝ) ^ (-σ₀) * (p.2 : ℝ) ^ (-σ₀)) := fun p hp ↦ by
    split_ifs with h11
    · rw [norm_zero]; positivity
    · have hp1 : 1 ≤ p.1 := (Finset.mem_Icc.1 (Finset.mem_product.1 hp).1).1
      have hp2 : 1 ≤ p.2 := one_le_of_mem_mollifierSupport (Finset.mem_product.1 hp).2
      have hne : p.1 * p.2 ≠ 1 := fun h ↦ h11 (Prod.ext (Nat.eq_one_of_mul_eq_one_right h)
        (Nat.eq_one_of_mul_eq_one_left h))
      have h2le : 2 ≤ p.1 * p.2 := by
        have : 1 ≤ p.1 * p.2 := Nat.mul_pos hp1 hp2
        omega
      have hgt1 : 1 < ((p.1 * p.2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < p.1 * p.2)
      have hge2 : (2 : ℝ) ≤ ((p.1 * p.2 : ℕ) : ℝ) := by exact_mod_cast h2le
      have hosc : ‖∫ u in A..(2 * A), ((p.1 * p.2 : ℕ) : ℂ) ^ (-(Complex.I * (u : ℂ)))‖ ≤
          2 / Real.log 2 :=
        (norm_integral_cpow_neg_I_mul_le (A := A) hgt1).trans
          (div_le_div_of_nonneg_left zero_le_two (Real.log_pos one_lt_two)
            (Real.log_le_log zero_lt_two hge2))
      have hmu : ‖(ArithmeticFunction.moebius p.2 : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := p.2)
      have hpow_mul : ((p.1 * p.2 : ℕ) : ℝ) ^ (-σ₀) = (p.1 : ℝ) ^ (-σ₀) * (p.2 : ℝ) ^ (-σ₀) := by
        rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hpow_mul]
      calc ‖(ArithmeticFunction.moebius p.2 : ℂ)‖ * ((p.1 : ℝ) ^ (-σ₀) * (p.2 : ℝ) ^ (-σ₀)) *
            ‖∫ u in A..(2 * A), _‖
          ≤ (1 * ((p.1 : ℝ) ^ (-σ₀) * (p.2 : ℝ) ^ (-σ₀))) * (2 / Real.log 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hmu (by positivity)) hosc (norm_nonneg _)
              (by positivity)
        _ = (2 / Real.log 2) * ((p.1 : ℝ) ^ (-σ₀) * (p.2 : ℝ) ^ (-σ₀)) := by ring
  have hsum_N : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-σ₀) ≤ 2 * T ^ (1 / 2 : ℝ) :=
    (Finset.sum_le_sum fun n hn ↦ Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (Finset.mem_Icc.1 hn).1) (by linarith)).trans
      ((sum_Icc_rpow_neg_half_le N).trans (by gcongr))
  have hsum_M := sum_mollifierSupport_rpow_neg_le hK' (by linarith) hll hlll hσ_lo.le
  have hT_half_pow : T ^ (1 / 2 : ℝ) * T ^ (100 / K') = T ^ (1 / 2 + 100 / K') :=
    (Real.rpow_add (by linarith : 0 < T) (1 / 2 : ℝ) (100 / K')).symm
  calc ∑ p ∈ Finset.Icc 1 N ×ˢ mollifierSupport K' T, _
      ≤ ∑ p ∈ Finset.Icc 1 N ×ˢ mollifierSupport K' T,
          (2 / Real.log 2) * ((p.1 : ℝ) ^ (-σ₀) * (p.2 : ℝ) ^ (-σ₀)) :=
        Finset.sum_le_sum hterm
    _ = (2 / Real.log 2) *
          ((∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-σ₀)) *
            (∑ m ∈ mollifierSupport K' T, (m : ℝ) ^ (-σ₀))) := by
        rw [← Finset.mul_sum]; congr 1
        rw [Finset.sum_mul_sum]
        exact Finset.sum_product' (Finset.Icc 1 N) (mollifierSupport K' T)
          (fun (n m : ℕ) ↦ (n : ℝ) ^ (-σ₀) * (m : ℝ) ^ (-σ₀))
    _ ≤ (2 / Real.log 2) * ((2 * T ^ (1 / 2 : ℝ)) * (2 * T ^ (100 / K'))) := by gcongr
    _ = (8 / Real.log 2) * T ^ (1 / 2 + 100 / K') := by rw [← hT_half_pow]; ring

private lemma dyadic_f2_le {K' T σ₀ A : ℝ} {N : ℕ}
    (hK' : 0 < K') (hT4 : 4 ≤ T) (hll : 0 < Real.log (Real.log T))
    (hlll : 0 < Real.log (Real.log (Real.log T))) (hσ_lo : (1 / 2 : ℝ) < σ₀) (hσ_hi : σ₀ ≤ 1)
    (hN1 : 1 ≤ N) (hNT_hi : (N : ℝ) ≤ T) (hA_pos : 0 < A) :
    ‖∫ u in A..(2 * A),
        ((N : ℂ) ^ (1 - ((σ₀ : ℂ) + Complex.I * (u : ℂ))) /
            (((σ₀ : ℂ) + Complex.I * (u : ℂ)) - 1)) *
          mollifier K' T ((σ₀ : ℂ) + Complex.I * (u : ℂ))‖ ≤
      2 * T ^ (1 / 2 + 100 / K') := by
  have hT_half_pow : T ^ (1 / 2 : ℝ) * T ^ (100 / K') = T ^ (1 / 2 + 100 / K') :=
    (Real.rpow_add (by linarith : 0 < T) (1 / 2 : ℝ) (100 / K')).symm
  have hpt : ∀ u ∈ Set.Ioc A (2 * A),
      ‖((N : ℂ) ^ (1 - ((σ₀ : ℂ) + Complex.I * (u : ℂ))) /
          (((σ₀ : ℂ) + Complex.I * (u : ℂ)) - 1)) *
        mollifier K' T ((σ₀ : ℂ) + Complex.I * (u : ℂ))‖ ≤
        2 * T ^ (1 / 2 + 100 / K') / A := fun u hu ↦ by
    have huA : A ≤ u := hu.1.le
    have hN_pow : ‖(N : ℂ) ^ (1 - ((σ₀ : ℂ) + Complex.I * (u : ℂ)))‖ ≤ T ^ (1 / 2 : ℝ) := by
      rw [← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.2 hN1)]
      simp only [sub_re, one_re, add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im,
        mul_zero, sub_self, add_zero]
      exact (Real.rpow_le_rpow (Nat.cast_nonneg N) hNT_hi (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    have hden : A ≤ ‖(σ₀ : ℂ) + Complex.I * (u : ℂ) - 1‖ := by
      have him : |((σ₀ : ℂ) + Complex.I * (u : ℂ) - 1).im| ≤
          ‖(σ₀ : ℂ) + Complex.I * (u : ℂ) - 1‖ := Complex.abs_im_le_norm _
      simp only [sub_im, add_im, ofReal_im, mul_im, I_re, mul_zero, I_im, ofReal_re, one_im,
        sub_zero, zero_add, one_mul, abs_of_nonneg (hA_pos.le.trans huA)] at him
      exact huA.trans him
    have hm_bd := norm_mollifier_le_of_half_le_re hK' (by linarith) hll hlll hσ_lo.le u
    rw [norm_mul, norm_div]
    calc (‖(N : ℂ) ^ _‖ / ‖(σ₀ : ℂ) + Complex.I * (u : ℂ) - 1‖) * ‖mollifier K' T _‖
        ≤ (T ^ (1 / 2 : ℝ) / A) * (2 * T ^ (100 / K')) :=
          mul_le_mul (div_le_div₀ (by positivity) hN_pow hA_pos hden) hm_bd
            (norm_nonneg _) (by positivity)
      _ = 2 * T ^ (1 / 2 + 100 / K') / A := by rw [← hT_half_pow]; ring
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := A) (b := 2 * A)
    (C := 2 * T ^ (1 / 2 + 100 / K') / A) fun u hu ↦ by
      rw [Set.uIoc_of_le (by linarith)] at hu; exact hpt u hu
  rw [show |2 * A - A| = A by rw [show 2 * A - A = A by ring, abs_of_nonneg hA_pos.le],
    div_mul_cancel₀ _ hA_pos.ne'] at h1
  exact h1

private lemma dyadic_f3_le {K' T σ₀ A : ℝ} {N : ℕ}
    (hK' : 0 < K') (hT4 : 4 ≤ T) (hll : 0 < Real.log (Real.log T))
    (hlll : 0 < Real.log (Real.log (Real.log T))) (hσ_lo : (1 / 2 : ℝ) < σ₀) (hσ_hi : σ₀ ≤ 1)
    (hN4 : 4 ≤ N) (hNT_lo : T / 2 ≤ (N : ℝ)) (hA_nn : 0 ≤ A) (hAT_hi : A ≤ 2 * T) :
    ‖∫ u in A..(2 * A),
        ∑ m ∈ mollifierSupport K' T, (ArithmeticFunction.moebius m : ℂ) *
          (((σ₀ : ℂ) + Complex.I * (u : ℂ)) * (m : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (u : ℂ))) *
            ∫ v in Set.Ioi (N : ℝ),
              ((v - (⌊v⌋₊ : ℝ) : ℝ) : ℂ) *
                (v : ℂ) ^ (-(((σ₀ : ℂ) + Complex.I * (u : ℂ)) + 1)))‖ ≤
      (96 / Real.log 4) * T ^ (1 / 2 + 100 / K') := by
  have hi_f3_term : ∀ m ∈ mollifierSupport K' T, IntervalIntegrable (fun u : ℝ ↦
      (ArithmeticFunction.moebius m : ℂ) *
        (((σ₀ : ℂ) + Complex.I * (u : ℂ)) * (m : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (u : ℂ))) *
          ∫ v in Set.Ioi (N : ℝ),
            ((v - (⌊v⌋₊ : ℝ) : ℝ) : ℂ) *
              (v : ℂ) ^ (-(((σ₀ : ℂ) + Complex.I * (u : ℂ)) + 1)))) volume A (2 * A) :=
    fun m hm ↦ ((norm_integral_sawtooth_tail_le hA_nn hT4 hAT_hi hN4 hNT_lo
      (one_le_of_mem_mollifierSupport hm) hσ_lo hσ_hi).1).const_mul _
  have hT_half_pow : T ^ (1 / 2 : ℝ) * T ^ (100 / K') = T ^ (1 / 2 + 100 / K') :=
    (Real.rpow_add (by linarith : 0 < T) (1 / 2 : ℝ) (100 / K')).symm
  rw [intervalIntegral.integral_finsetSum hi_f3_term]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ m ∈ mollifierSupport K' T, ‖∫ u in A..(2 * A), _‖
      ≤ ∑ m ∈ mollifierSupport K' T,
          (48 / Real.log 4) * T ^ (1 / 2 : ℝ) * (m : ℝ) ^ (-σ₀) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [intervalIntegral.integral_const_mul, norm_mul]
        have hmu : ‖(ArithmeticFunction.moebius m : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
        have htail := (norm_integral_sawtooth_tail_le hA_nn hT4 hAT_hi hN4 hNT_lo
          (one_le_of_mem_mollifierSupport hm) hσ_lo hσ_hi).2
        exact (mul_le_mul hmu htail (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = (48 / Real.log 4) * T ^ (1 / 2 : ℝ) *
          ∑ m ∈ mollifierSupport K' T, (m : ℝ) ^ (-σ₀) := by rw [← Finset.mul_sum]
    _ ≤ (48 / Real.log 4) * T ^ (1 / 2 : ℝ) * (2 * T ^ (100 / K')) := by
        gcongr; exact sum_mollifierSupport_rpow_neg_le hK' (by linarith) hll hlll hσ_lo.le
    _ = (96 / Real.log 4) * T ^ (1 / 2 + 100 / K') := by rw [← hT_half_pow]; ring

private lemma intervalIntegrable_finsetSum {ι : Type*} {a b : ℝ} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun u ↦ ∑ i ∈ s, f i u) volume a b := by
  have heq : (fun u ↦ ∑ i ∈ s, f i u) = ∑ i ∈ s, f i :=
    funext fun u ↦ (Finset.sum_apply u s f).symm
  rw [heq]
  exact IntervalIntegrable.sum s hf

private lemma intervalIntegral_add_sub_three {a b : ℝ} {g₁ g₂ g₃ : ℝ → ℂ}
    (h₁ : IntervalIntegrable g₁ volume a b) (h₂ : IntervalIntegrable g₂ volume a b)
    (h₃ : IntervalIntegrable g₃ volume a b) :
    ∫ u in a..b, (g₁ u + g₂ u - g₃ u) =
      (∫ u in a..b, g₁ u) + (∫ u in a..b, g₂ u) - ∫ u in a..b, g₃ u :=
  (intervalIntegral.integral_sub (h₁.add h₂) h₃).trans
    (congrArg (· - ∫ u in a..b, g₃ u) (intervalIntegral.integral_add h₁ h₂))

/-- **Dyadic first-moment evaluation for `ζ · M`** (Step 1 of Lemma 2 /
): uniformly for `T / 2 ≤ A ≤ 2 * T`,
`∫_A^{2A} ζ(σ₀ + iu) M(σ₀ + iu) du = A + O(T^{1/2 + 100/K'})`. -/
private lemma dyadic_zeta_mollifier_split {K' T σ₀ A : ℝ} {N : ℕ}
    (hT4 : 4 ≤ T) (hσ_lo : (1 / 2 : ℝ) < σ₀) (hσ_hi : σ₀ ≤ 1)
    (hN4 : 4 ≤ N) (hNT_lo : T / 2 ≤ (N : ℝ)) (hA_pos : 0 < A) (hAT_hi : A ≤ 2 * T) :
    ∫ u in A..(2 * A),
        riemannZeta ((σ₀ : ℂ) + Complex.I * (u : ℂ)) *
          mollifier K' T ((σ₀ : ℂ) + Complex.I * (u : ℂ)) =
      (∫ u in A..(2 * A),
        (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (u : ℂ)))) *
          mollifier K' T ((σ₀ : ℂ) + Complex.I * (u : ℂ))) +
      (∫ u in A..(2 * A),
        ((N : ℂ) ^ (1 - ((σ₀ : ℂ) + Complex.I * (u : ℂ))) /
            (((σ₀ : ℂ) + Complex.I * (u : ℂ)) - 1)) *
          mollifier K' T ((σ₀ : ℂ) + Complex.I * (u : ℂ))) -
      (∫ u in A..(2 * A),
        ∑ m ∈ mollifierSupport K' T, (ArithmeticFunction.moebius m : ℂ) *
          (((σ₀ : ℂ) + Complex.I * (u : ℂ)) * (m : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (u : ℂ))) *
            ∫ v in Set.Ioi (N : ℝ),
              ((v - (⌊v⌋₊ : ℝ) : ℝ) : ℂ) *
                (v : ℂ) ^ (-(((σ₀ : ℂ) + Complex.I * (u : ℂ)) + 1)))) := by
  have hN1 : 1 ≤ N := by omega
  let f1 : ℝ → ℂ := fun u ↦
    (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (u : ℂ)))) *
      mollifier K' T ((σ₀ : ℂ) + Complex.I * (u : ℂ))
  let f2 : ℝ → ℂ := fun u ↦
    ((N : ℂ) ^ (1 - ((σ₀ : ℂ) + Complex.I * (u : ℂ))) /
        (((σ₀ : ℂ) + Complex.I * (u : ℂ)) - 1)) *
      mollifier K' T ((σ₀ : ℂ) + Complex.I * (u : ℂ))
  let f3 : ℝ → ℂ := fun u ↦
    ∑ m ∈ mollifierSupport K' T, (ArithmeticFunction.moebius m : ℂ) *
      (((σ₀ : ℂ) + Complex.I * (u : ℂ)) * (m : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (u : ℂ))) *
        ∫ v in Set.Ioi (N : ℝ),
          ((v - (⌊v⌋₊ : ℝ) : ℝ) : ℂ) *
            (v : ℂ) ^ (-(((σ₀ : ℂ) + Complex.I * (u : ℂ)) + 1)))
  have hsplit : ∀ u ∈ Set.Icc A (2 * A),
      riemannZeta ((σ₀ : ℂ) + Complex.I * (u : ℂ)) *
          mollifier K' T ((σ₀ : ℂ) + Complex.I * (u : ℂ)) =
        f1 u + f2 u - f3 u := fun u hu ↦ by
    have hu_pos : 0 < u := hA_pos.trans_le hu.1
    have hs_re : 0 < ((σ₀ : ℂ) + Complex.I * (u : ℂ)).re := by simp; linarith
    have hs_ne : (σ₀ : ℂ) + Complex.I * (u : ℂ) ≠ 1 := fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    rw [_root_.RiemannZeta.riemannZeta_eq_sum_add_div_sub_mul_integral hN1 hs_re hs_ne,
      sub_mul, add_mul]
    dsimp only [f1, f2, f3]
    congr 1; rw [mollifier_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hc_mol : Continuous (fun u : ℝ ↦ mollifier K' T ((σ₀ : ℂ) + Complex.I * (u : ℂ))) := by
    simp_rw [mollifier_def]
    refine continuous_finsetSum _ fun m hm ↦ continuous_const.mul
      (Continuous.const_cpow (by fun_prop)
        (Or.inl (Nat.cast_ne_zero.2 (by have := one_le_of_mem_mollifierSupport hm; omega))))
  have hc_f1 : Continuous f1 := (continuous_finsetSum _ fun n hn ↦
    Continuous.const_cpow (by fun_prop)
      (Or.inl (Nat.cast_ne_zero.2 (by have := (Finset.mem_Icc.1 hn).1; omega)))).mul hc_mol
  have hc_f2 : ContinuousOn f2 (Set.Icc A (2 * A)) :=
    (ContinuousOn.div (Continuous.const_cpow (by fun_prop)
        (Or.inl (Nat.cast_ne_zero.2 (by omega)))).continuousOn (by fun_prop) fun u hu h ↦ by
      have := congrArg Complex.im h; simp at this; linarith [hu.1]).mul hc_mol.continuousOn
  have hi_f3_term : ∀ m ∈ mollifierSupport K' T, IntervalIntegrable (fun u : ℝ ↦
      (ArithmeticFunction.moebius m : ℂ) *
        (((σ₀ : ℂ) + Complex.I * (u : ℂ)) * (m : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (u : ℂ))) *
          ∫ v in Set.Ioi (N : ℝ),
            ((v - (⌊v⌋₊ : ℝ) : ℝ) : ℂ) *
              (v : ℂ) ^ (-(((σ₀ : ℂ) + Complex.I * (u : ℂ)) + 1)))) volume A (2 * A) :=
    fun m hm ↦ ((norm_integral_sawtooth_tail_le hA_pos.le hT4 hAT_hi hN4 hNT_lo
      (one_le_of_mem_mollifierSupport hm) hσ_lo hσ_hi).1).const_mul _
  have hi_f1 : IntervalIntegrable f1 volume A (2 * A) := hc_f1.intervalIntegrable _ _
  have hi_f2 : IntervalIntegrable f2 volume A (2 * A) :=
    hc_f2.intervalIntegrable_of_Icc (by linarith)
  have hi_f3 : IntervalIntegrable f3 volume A (2 * A) :=
    intervalIntegrable_finsetSum (mollifierSupport K' T) _ hi_f3_term
  have hcongr : ∫ u in A..(2 * A),
        riemannZeta ((σ₀ : ℂ) + Complex.I * (u : ℂ)) *
          mollifier K' T ((σ₀ : ℂ) + Complex.I * (u : ℂ)) =
      ∫ u in A..(2 * A), (f1 u + f2 u - f3 u) :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le (by linarith)] at hu; exact hsplit u hu
  exact hcongr.trans (intervalIntegral_add_sub_three hi_f1 hi_f2 hi_f3)

/-- **Dyadic first-moment evaluation for `ζ · M`** (Step 1 of Lemma 2 /
): uniformly for `T / 2 ≤ A ≤ 2 * T`,
`∫_A^{2A} ζ(σ₀ + iu) M(σ₀ + iu) du = A + O(T^{1/2 + 100/K'})`. -/
theorem eventually_norm_integral_riemannZeta_mul_mollifier_sub_self_le
    {K K' : ℝ} (hK' : 800 < K') (hK : K' < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in atTop, ∀ A : ℝ, T / 2 ≤ A → A ≤ 2 * T →
      ‖(∫ u in A..(2 * A),
          riemannZeta ((sigmaZero K T : ℂ) + Complex.I * (u : ℂ)) *
            mollifier K' T ((sigmaZero K T : ℂ) + Complex.I * (u : ℂ))) - (A : ℂ)‖ ≤
        C * T ^ (1 / 2 + 100 / K') := by
  have hK_pos : 0 < K := by linarith
  have hK'_pos : 0 < K' := by linarith
  refine ⟨8 / Real.log 2 + 2 + 192 / Real.log 4 + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (8 : ℝ), eventually_sigmaZero_mem hK_pos,
    tendsto_log_log_atTop.eventually_gt_atTop 0, eventually_log_log_log_pos] with
    T hT8 ⟨hσ_lo, hσ_hi⟩ hll hlll
  intro A hAT_lo hAT_hi
  set σ₀ : ℝ := sigmaZero K T
  set N : ℕ := ⌊T⌋₊
  have hT4 : 4 ≤ T := by linarith
  have hN4 : 4 ≤ N := Nat.le_floor (show ((4 : ℕ) : ℝ) ≤ T by norm_num; linarith)
  have hN1 : 1 ≤ N := by omega
  have hNT_lo : T / 2 ≤ (N : ℝ) := by have := Nat.lt_floor_add_one T; linarith
  have hNT_hi : (N : ℝ) ≤ T := Nat.floor_le (by linarith)
  have hA_pos : 0 < A := by linarith
  set I1 : ℂ := ∫ u in A..(2 * A),
    (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (u : ℂ)))) *
      mollifier K' T ((σ₀ : ℂ) + Complex.I * (u : ℂ))
  set I2 : ℂ := ∫ u in A..(2 * A),
    ((N : ℂ) ^ (1 - ((σ₀ : ℂ) + Complex.I * (u : ℂ))) /
        (((σ₀ : ℂ) + Complex.I * (u : ℂ)) - 1)) *
      mollifier K' T ((σ₀ : ℂ) + Complex.I * (u : ℂ))
  set I3 : ℂ := ∫ u in A..(2 * A),
    ∑ m ∈ mollifierSupport K' T, (ArithmeticFunction.moebius m : ℂ) *
      (((σ₀ : ℂ) + Complex.I * (u : ℂ)) * (m : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (u : ℂ))) *
        ∫ v in Set.Ioi (N : ℝ),
          ((v - (⌊v⌋₊ : ℝ) : ℝ) : ℂ) *
            (v : ℂ) ^ (-(((σ₀ : ℂ) + Complex.I * (u : ℂ)) + 1)))
  have hint_eq : ∫ u in A..(2 * A),
      riemannZeta ((σ₀ : ℂ) + Complex.I * (u : ℂ)) *
        mollifier K' T ((σ₀ : ℂ) + Complex.I * (u : ℂ)) = I1 + I2 - I3 :=
    dyadic_zeta_mollifier_split (K' := K') hT4 hσ_lo hσ_hi.le hN4 hNT_lo hA_pos hAT_hi
  have hbd_f1 : ‖I1 - (A : ℂ)‖ ≤ (8 / Real.log 2) * T ^ (1 / 2 + 100 / K') :=
    dyadic_f1_sub_self_le (A := A) hK'_pos hT4 hll hlll hσ_lo hN1 hNT_hi
  have hbd_f2 : ‖I2‖ ≤ 2 * T ^ (1 / 2 + 100 / K') :=
    dyadic_f2_le (A := A) hK'_pos hT4 hll hlll hσ_lo hσ_hi.le hN1 hNT_hi hA_pos
  have hbd_f3 : ‖I3‖ ≤ (96 / Real.log 4) * T ^ (1 / 2 + 100 / K') :=
    dyadic_f3_le (A := A) hK'_pos hT4 hll hlll hσ_lo hσ_hi.le hN4 hNT_lo hA_pos.le hAT_hi
  change ‖(∫ u in A..(2 * A),
      riemannZeta ((σ₀ : ℂ) + Complex.I * (u : ℂ)) *
        mollifier K' T ((σ₀ : ℂ) + Complex.I * (u : ℂ))) - (A : ℂ)‖ ≤ _
  rw [hint_eq, show I1 + I2 - I3 - (A : ℂ) = (I1 - (A : ℂ)) + I2 - I3 by ring]
  have htri : ‖(I1 - (A : ℂ)) + I2 - I3‖ ≤ ‖I1 - (A : ℂ)‖ + ‖I2‖ + ‖I3‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hsum_bd : ‖I1 - (A : ℂ)‖ + ‖I2‖ + ‖I3‖ ≤
      (8 / Real.log 2) * T ^ (1 / 2 + 100 / K') + 2 * T ^ (1 / 2 + 100 / K') +
        (96 / Real.log 4) * T ^ (1 / 2 + 100 / K') :=
    add_le_add (add_le_add hbd_f1 hbd_f2) hbd_f3
  have hpow_nn : 0 ≤ T ^ (1 / 2 + 100 / K') := by positivity
  have h96_le : 96 / Real.log 4 ≤ 192 / Real.log 4 :=
    div_le_div_of_nonneg_right (by norm_num) (Real.log_nonneg (by norm_num))
  have hcoeff : 8 / Real.log 2 + 2 + 96 / Real.log 4 ≤
      8 / Real.log 2 + 2 + 192 / Real.log 4 + 1 := by linarith
  calc ‖(I1 - (A : ℂ)) + I2 - I3‖
      ≤ (8 / Real.log 2) * T ^ (1 / 2 + 100 / K') + 2 * T ^ (1 / 2 + 100 / K') +
          (96 / Real.log 4) * T ^ (1 / 2 + 100 / K') := htri.trans hsum_bd
    _ = (8 / Real.log 2 + 2 + 96 / Real.log 4) * T ^ (1 / 2 + 100 / K') := by ring
    _ ≤ (8 / Real.log 2 + 2 + 192 / Real.log 4 + 1) * T ^ (1 / 2 + 100 / K') :=
        mul_le_mul_of_nonneg_right hcoeff hpow_nn

end

end SelbergCLT

end Papers.arxiv_2212_01411
