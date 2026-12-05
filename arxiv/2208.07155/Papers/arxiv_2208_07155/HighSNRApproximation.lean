module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwu Liu, Kyeong Jin Kim, Theodoros A.
   Tsiftsis, Bruno Clerckx, Kyung Sup Kwak, and H. Vincent Poor, "Cognitive Radio-Inspired
   Rate-Splitting Multiple Access for Semi-Grant-Free Transmissions", arXiv:2208.07155 (v1),
   https://arxiv.org/abs/2208.07155. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07155.ExactOutageTheorem

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# High-SNR Polynomial Approximations and Taylor Error Bounds (`arXiv:2208.07155v1`)

This module formalizes the high-SNR (`P_0 = P_s → ∞`) polynomial integral approximations of
Appendix B (`app:Q0`, `app:Qk`, repaired `app:QKm1`, `app:QK`, `app:QKp1`), the repaired Theorem 2
formula `outageProbHighSNRApprox` (`eq:Pout_app`), and uniform `O(P_s^{-(K+1)})` / `O(P_s^{-(K+2)})`
remainder bounds for each outage branch of Hongwu Liu, Kyeong Jin Kim, Theodoros A. Tsiftsis,
Bruno Clerckx, Kyung Sup Kwak, and H. Vincent Poor, *"Cognitive Radio-Inspired Rate-Splitting
Multiple Access for Semi-Grant-Free Transmissions"* (`arXiv:2208.07155v1`).

## Main declarations
* `highSNRApproxIIZero`, `highSNRApproxIIk`, `highSNRApproxIIKSubOne`,
  `highSNRApproxIIKSubOneSource`, `highSNRApproxI`, `highSNRApproxIII`, `outageProbHighSNRApprox` —
  branch-by-branch and total high-SNR outage probability approximations.
* `highSNRApproxIIZero_eq`, `integral_Ioo_poly_caseIIZero`, `integral_Ioo_poly_caseIIk`,
  `integral_Ioo_poly_caseIIKSubOne`, `integral_Ioo_poly_caseI`, `integral_Ioo_poly_caseIII` —
  exact polynomial integral identities of Appendix B.
* `error_bound_caseIIPart`, `error_bound_caseI`, `error_bound_caseIII` — explicit uniform
  high-SNR Taylor remainder bounds for all `P_s ≥ 1`.

## Source correspondence
* `SGF_NOMA_RS_v4.2_-_Arxiv.tex` §III (`eq:Pout_app`) and Appendix B (`apb:Q_0` through
  `app:QKp1`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators

namespace Papers.arxiv_2208_07155

section HighSNRDefinitions

/-- High-SNR approximation (`app:Q0` in Appendix B) for `P_out^{(II, 0)}`. -/
def highSNRApproxIIZero (K : ℕ) (P_s R_hat_0 R_hat_s : ℝ) : ℝ :=
  let ε₀ := epsilon₀ R_hat_0
  let εs := epsilonS R_hat_s
  (phiZero K * ε₀ * (1 + ε₀) ^ K / (P_s ^ (K + 1) * (K : ℝ) * ((K : ℝ) - 1))) *
    ∑ n ∈ Finset.range (K + 1),
      (Nat.choose K n : ℝ) * ((-1 : ℝ) ^ n / ((n : ℝ) + 1)) *
        ((1 + εs) ^ (K + 1) - (1 + εs) ^ (K - n))

/-- High-SNR approximation (`app:Qk` in Appendix B) for `P_out^{(II, k)}` with `1 ≤ k ≤ K - 2`. -/
def highSNRApproxIIk (K k : ℕ) (P_s R_hat_0 R_hat_s : ℝ) : ℝ :=
  let ε₀ := epsilon₀ R_hat_0
  let εs := epsilonS R_hat_s
  (phiK K k * ε₀ * (1 + ε₀) ^ (K - k) * (-1 : ℝ) ^ k / P_s ^ (K + 1)) *
    ∑ m ∈ Finset.range (K - k + 1),
      (Nat.choose (K - k) m : ℝ) * (-1 : ℝ) ^ m * (1 + εs) ^ (K - k - m) *
        ∑ n ∈ Finset.range (k + 1),
          (Nat.choose k n : ℝ) * (-1 : ℝ) ^ n *
            (((1 + εs) ^ (m + n + 1) - 1) / ((m : ℝ) + (n : ℝ) + 1))

/-- Repaired high-SNR approximation (`app:QKm1` in Appendix B) for `P_out^{(II, K - 1)}`,
restoring the `ε_0^2` factor in the second term. -/
def highSNRApproxIIKSubOne (K : ℕ) (P_s R_hat_0 R_hat_s : ℝ) : ℝ :=
  let ε₀ := epsilon₀ R_hat_0
  let εs := epsilonS R_hat_s
  (phiZero K * ε₀ * εs ^ K * (1 + ε₀) * (1 + εs)) /
      (P_s ^ (K + 1) * (K : ℝ) * ((K : ℝ) - 1)) -
    (phiZero K * ε₀ ^ 2 * εs ^ K * (ε₀⁻¹ + 1) * ((K : ℝ) * (1 + εs) + 1)) /
      (P_s ^ (K + 1) * (K : ℝ) * ((K : ℝ) - 1) * ((K : ℝ) + 1))

/-- Un-repaired source expression in `app:QKm1` (line 860) and `eq:Pout_app` (line 492) omitting
the `ε_0^2` factor in the second term. -/
def highSNRApproxIIKSubOneSource (K : ℕ) (P_s R_hat_0 R_hat_s : ℝ) : ℝ :=
  let ε₀ := epsilon₀ R_hat_0
  let εs := epsilonS R_hat_s
  (phiZero K * ε₀ * εs ^ K * (1 + ε₀) * (1 + εs)) /
      (P_s ^ (K + 1) * (K : ℝ) * ((K : ℝ) - 1)) -
    (phiZero K * εs ^ K * (ε₀⁻¹ + 1) * ((K : ℝ) * (1 + εs) + 1)) /
      (P_s ^ (K + 1) * (K : ℝ) * ((K : ℝ) - 1) * ((K : ℝ) + 1))

/-- High-SNR approximation (`app:QK` in Appendix B) for `P_out^{(I)}`. -/
def highSNRApproxI (K : ℕ) (P_s R_hat_0 R_hat_s : ℝ) : ℝ :=
  let ε₀ := epsilon₀ R_hat_0
  let εs := epsilonS R_hat_s
  (ε₀ * εs ^ (K + 1)) / (P_s ^ (K + 1) * ((K : ℝ) + 1)) +
    εs ^ K / P_s ^ K -
    (ε₀ * εs ^ K * (1 + εs)) / P_s ^ (K + 1)

/-- High-SNR approximation (`app:QKp1` in Appendix B) for `P_out^{(III)}`. -/
def highSNRApproxIII (K : ℕ) (P_s R_hat_0 R_hat_s : ℝ) : ℝ :=
  let ε₀ := epsilon₀ R_hat_0
  let εs := epsilonS R_hat_s
  (εs ^ K * ((1 + ε₀) ^ (K + 1) - 1)) / (P_s ^ (K + 1) * ((K : ℝ) + 1)) -
    (εs ^ K * ((ε₀ * ((K : ℝ) + 1) - 1) * (1 + ε₀) ^ (K + 1) + 1)) /
      (P_s ^ (K + 2) * ((K : ℝ) + 2) * ((K : ℝ) + 1))

/-- Repaired high-SNR approximation formula of Theorem 2 (`eq:Pout_app`) for `K ≥ 2`, restoring
the outer summation `∑_{k=1}^{K-2}` on `highSNRApproxIIk` and the `ε_0^2` factor in
`highSNRApproxIIKSubOne`. -/
def outageProbHighSNRApprox (K : ℕ) (P_s R_hat_0 R_hat_s : ℝ) : ℝ :=
  highSNRApproxIIZero K P_s R_hat_0 R_hat_s +
    (∑ k ∈ Finset.Icc 1 (K - 2), highSNRApproxIIk K k P_s R_hat_0 R_hat_s) +
    highSNRApproxIIKSubOne K P_s R_hat_0 R_hat_s +
    highSNRApproxI K P_s R_hat_0 R_hat_s +
    highSNRApproxIII K P_s R_hat_0 R_hat_s

theorem highSNRApproxIIZero_def (K : ℕ) (P_s R_hat_0 R_hat_s : ℝ) :
    highSNRApproxIIZero K P_s R_hat_0 R_hat_s =
      let ε₀ := epsilon₀ R_hat_0
      let εs := epsilonS R_hat_s
      (phiZero K * ε₀ * (1 + ε₀) ^ K / (P_s ^ (K + 1) * (K : ℝ) * ((K : ℝ) - 1))) *
        ∑ n ∈ Finset.range (K + 1),
          (Nat.choose K n : ℝ) * ((-1 : ℝ) ^ n / ((n : ℝ) + 1)) *
            ((1 + εs) ^ (K + 1) - (1 + εs) ^ (K - n)) := (rfl)

theorem highSNRApproxIIk_def (K k : ℕ) (P_s R_hat_0 R_hat_s : ℝ) :
    highSNRApproxIIk K k P_s R_hat_0 R_hat_s =
      let ε₀ := epsilon₀ R_hat_0
      let εs := epsilonS R_hat_s
      (phiK K k * ε₀ * (1 + ε₀) ^ (K - k) * (-1 : ℝ) ^ k / P_s ^ (K + 1)) *
        ∑ m ∈ Finset.range (K - k + 1),
          (Nat.choose (K - k) m : ℝ) * (-1 : ℝ) ^ m * (1 + εs) ^ (K - k - m) *
            ∑ n ∈ Finset.range (k + 1),
              (Nat.choose k n : ℝ) * (-1 : ℝ) ^ n *
                (((1 + εs) ^ (m + n + 1) - 1) / ((m : ℝ) + (n : ℝ) + 1)) := (rfl)

theorem highSNRApproxIIKSubOne_def (K : ℕ) (P_s R_hat_0 R_hat_s : ℝ) :
    highSNRApproxIIKSubOne K P_s R_hat_0 R_hat_s =
      let ε₀ := epsilon₀ R_hat_0
      let εs := epsilonS R_hat_s
      (phiZero K * ε₀ * εs ^ K * (1 + ε₀) * (1 + εs)) /
          (P_s ^ (K + 1) * (K : ℝ) * ((K : ℝ) - 1)) -
        (phiZero K * ε₀ ^ 2 * εs ^ K * (ε₀⁻¹ + 1) * ((K : ℝ) * (1 + εs) + 1)) /
          (P_s ^ (K + 1) * (K : ℝ) * ((K : ℝ) - 1) * ((K : ℝ) + 1)) := (rfl)

theorem highSNRApproxIIKSubOneSource_def (K : ℕ) (P_s R_hat_0 R_hat_s : ℝ) :
    highSNRApproxIIKSubOneSource K P_s R_hat_0 R_hat_s =
      let ε₀ := epsilon₀ R_hat_0
      let εs := epsilonS R_hat_s
      (phiZero K * ε₀ * εs ^ K * (1 + ε₀) * (1 + εs)) /
          (P_s ^ (K + 1) * (K : ℝ) * ((K : ℝ) - 1)) -
        (phiZero K * εs ^ K * (ε₀⁻¹ + 1) * ((K : ℝ) * (1 + εs) + 1)) /
          (P_s ^ (K + 1) * (K : ℝ) * ((K : ℝ) - 1) * ((K : ℝ) + 1)) := (rfl)

theorem highSNRApproxI_def (K : ℕ) (P_s R_hat_0 R_hat_s : ℝ) :
    highSNRApproxI K P_s R_hat_0 R_hat_s =
      let ε₀ := epsilon₀ R_hat_0
      let εs := epsilonS R_hat_s
      (ε₀ * εs ^ (K + 1)) / (P_s ^ (K + 1) * ((K : ℝ) + 1)) +
        εs ^ K / P_s ^ K -
        (ε₀ * εs ^ K * (1 + εs)) / P_s ^ (K + 1) := (rfl)

theorem highSNRApproxIII_def (K : ℕ) (P_s R_hat_0 R_hat_s : ℝ) :
    highSNRApproxIII K P_s R_hat_0 R_hat_s =
      let ε₀ := epsilon₀ R_hat_0
      let εs := epsilonS R_hat_s
      (εs ^ K * ((1 + ε₀) ^ (K + 1) - 1)) / (P_s ^ (K + 1) * ((K : ℝ) + 1)) -
        (εs ^ K * ((ε₀ * ((K : ℝ) + 1) - 1) * (1 + ε₀) ^ (K + 1) + 1)) /
          (P_s ^ (K + 2) * ((K : ℝ) + 2) * ((K : ℝ) + 1)) := (rfl)

theorem outageProbHighSNRApprox_def (K : ℕ) (P_s R_hat_0 R_hat_s : ℝ) :
    outageProbHighSNRApprox K P_s R_hat_0 R_hat_s =
      highSNRApproxIIZero K P_s R_hat_0 R_hat_s +
        (∑ k ∈ Finset.Icc 1 (K - 2), highSNRApproxIIk K k P_s R_hat_0 R_hat_s) +
        highSNRApproxIIKSubOne K P_s R_hat_0 R_hat_s +
        highSNRApproxI K P_s R_hat_0 R_hat_s +
        highSNRApproxIII K P_s R_hat_0 R_hat_s := (rfl)

end HighSNRDefinitions

section AppendixBPolynomialIntegrals

private lemma integral_Ioo_eq_intervalIntegral' {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ x in Set.Ioo a b, f x) = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]

private lemma intervalIntegral_finset_sum_cont {ι : Type*} (s : Finset ι) {a b : ℝ}
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  rcases le_total a b with hab | hba
  · simp_rw [intervalIntegral.integral_of_le hab]
    exact MeasureTheory.integral_finsetSum s (fun i hi ↦
      (hf i hi).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  · simp_rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_of_le hba]
    rw [Finset.sum_neg_distrib]
    congr 1
    exact MeasureTheory.integral_finsetSum s (fun i hi ↦
      (hf i hi).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)

/-- Exact closed form for `highSNRApproxIIZero` (`app:Q0`):
`highSNRApproxIIZero K P_s R_hat_0 R_hat_s = ε₀ (1 + ε₀)^K ε_s^{K+1} / (P_s^{K+1} (K + 1))`. -/
theorem highSNRApproxIIZero_eq {K : ℕ} (hK : 2 ≤ K) {P_s R_hat_0 R_hat_s : ℝ}
    (hPs : 0 < P_s) (hR₀ : 0 < R_hat_0) (hRs : 0 < R_hat_s) :
    highSNRApproxIIZero K P_s R_hat_0 R_hat_s =
      (epsilon₀ R_hat_0 * (1 + epsilon₀ R_hat_0) ^ K * epsilonS R_hat_s ^ (K + 1)) /
        (P_s ^ (K + 1) * ((K : ℝ) + 1)) := by
  let ε₀ := epsilon₀ R_hat_0
  let εs := epsilonS R_hat_s
  have hε₀ : 0 < ε₀ := epsilon₀_pos hR₀
  have hεs : 0 < εs := epsilonS_pos hRs
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK1 : ((K : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hint_eval :
      (∫ x in (1 : ℝ)..(1 + εs), (1 + εs - x) ^ K) = εs ^ (K + 1) / ((K : ℝ) + 1) := by
    have hcomp := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ K) (1 + εs)
      (a := 1) (b := 1 + εs)
    simp only [sub_self, add_sub_cancel_left] at hcomp
    rw [hcomp, integral_pow]
    simp
  have hint_binom :
      (∫ x in (1 : ℝ)..(1 + εs), (1 + εs - x) ^ K) =
        ∑ n ∈ Finset.range (K + 1),
          (Nat.choose K n : ℝ) * ((-1 : ℝ) ^ n / ((n : ℝ) + 1)) *
            ((1 + εs) ^ (K + 1) - (1 + εs) ^ (K - n)) := by
    have hpw : ∀ x : ℝ, (1 + εs - x) ^ K =
        ∑ n ∈ Finset.range (K + 1),
          ((Nat.choose K n : ℝ) * (-1 : ℝ) ^ n * (1 + εs) ^ (K - n)) * x ^ n := by
      intro x
      have h := add_pow (-x) (1 + εs) K
      rw [show (-x) + (1 + εs) = 1 + εs - x by ring] at h
      rw [h]
      refine Finset.sum_congr rfl (fun n _ ↦ ?_)
      rw [neg_eq_neg_one_mul, mul_pow]
      ring
    simp_rw [hpw]
    rw [intervalIntegral_finset_sum_cont _ _ (fun n _ ↦ by fun_prop)]
    refine Finset.sum_congr rfl (fun n hn ↦ ?_)
    have hn_le : n ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [intervalIntegral.integral_const_mul, integral_pow, one_pow]
    have hpow_split : (1 + εs) ^ (K - n) * (1 + εs) ^ (n + 1) = (1 + εs) ^ (K + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hn1]
    calc
      (Nat.choose K n : ℝ) * (1 + εs) ^ (K - n) * ((1 + εs) ^ (n + 1) - 1) =
          (Nat.choose K n : ℝ) *
            ((1 + εs) ^ (K - n) * (1 + εs) ^ (n + 1) - (1 + εs) ^ (K - n)) := by ring
      _ = (Nat.choose K n : ℝ) * ((1 + εs) ^ (K + 1) - (1 + εs) ^ (K - n)) := by
          rw [hpow_split]
  have hsum_eq :
      (∑ n ∈ Finset.range (K + 1),
        (Nat.choose K n : ℝ) * ((-1 : ℝ) ^ n / ((n : ℝ) + 1)) *
          ((1 + εs) ^ (K + 1) - (1 + εs) ^ (K - n))) =
        εs ^ (K + 1) / ((K : ℝ) + 1) := by
    rw [← hint_binom, hint_eval]
  simp only [highSNRApproxIIZero]
  change (phiZero K * ε₀ * (1 + ε₀) ^ K / (P_s ^ (K + 1) * (K : ℝ) * ((K : ℝ) - 1))) *
      (∑ n ∈ Finset.range (K + 1),
        (Nat.choose K n : ℝ) * ((-1 : ℝ) ^ n / ((n : ℝ) + 1)) *
          ((1 + εs) ^ (K + 1) - (1 + εs) ^ (K - n))) =
    (ε₀ * (1 + ε₀) ^ K * εs ^ (K + 1)) / (P_s ^ (K + 1) * ((K : ℝ) + 1))
  rw [hsum_eq, phiZero_eq hK]
  have hPs_ne : P_s ^ (K + 1) ≠ 0 := pow_ne_zero _ hPs.ne'
  field_simp [hK0, hK1, hPs_ne, hK1_pos.ne']

private lemma integral_Ioo_eta₀_eq_intervalIntegral {P_s R_hat_0 R_hat_s : ℝ}
    (hPs : 0 < P_s) (hR₀ : 0 < R_hat_0) (hRs : 0 < R_hat_s) (f : ℝ → ℝ) :
    (∫ x in Set.Ioo (eta₀ P_s R_hat_0) (eta₀ P_s R_hat_0 * (1 + epsilonS R_hat_s)), f x) =
      ∫ x in eta₀ P_s R_hat_0..eta₀ P_s R_hat_0 * (1 + epsilonS R_hat_s), f x := by
  have ha : 0 < eta₀ P_s R_hat_0 := eta₀_pos hPs hR₀
  have hεs : 0 < epsilonS R_hat_s := epsilonS_pos hRs
  exact integral_Ioo_eq_intervalIntegral'
    (le_mul_of_one_le_right ha.le (by linarith : 1 ≤ 1 + epsilonS R_hat_s)) f

private lemma intervalIntegral_inv_eps0_sub_inv_Ps_pow {P_s R_hat_0 R_hat_s : ℝ}
    (hPs : 0 < P_s) (hR₀ : 0 < R_hat_0) (m : ℕ) :
    (∫ x in eta₀ P_s R_hat_0..eta₀ P_s R_hat_0 * (1 + epsilonS R_hat_s),
      ((epsilon₀ R_hat_0)⁻¹ * x - P_s⁻¹) ^ m) =
      epsilon₀ R_hat_0 * ((epsilonS R_hat_s / P_s) ^ (m + 1) / ((m : ℝ) + 1)) := by
  have hε₀ : 0 < epsilon₀ R_hat_0 := epsilon₀_pos hR₀
  have hinv_ne : (epsilon₀ R_hat_0)⁻¹ ≠ 0 := inv_ne_zero hε₀.ne'
  have hcomp := intervalIntegral.integral_comp_mul_sub (fun u : ℝ ↦ u ^ m)
    (a := eta₀ P_s R_hat_0) (b := eta₀ P_s R_hat_0 * (1 + epsilonS R_hat_s)) hinv_ne P_s⁻¹
  have hleft : (epsilon₀ R_hat_0)⁻¹ * eta₀ P_s R_hat_0 - P_s⁻¹ = 0 := by
    simp only [eta₀_def]
    field_simp [hPs.ne', hε₀.ne']
    ring
  have hright :
      (epsilon₀ R_hat_0)⁻¹ * (eta₀ P_s R_hat_0 * (1 + epsilonS R_hat_s)) - P_s⁻¹ =
        epsilonS R_hat_s / P_s := by
    simp only [eta₀_def]
    field_simp [hPs.ne', hε₀.ne']
    ring
  rw [hleft, hright, integral_pow] at hcomp
  simp only [zero_pow (by omega : m + 1 ≠ 0), sub_zero, inv_inv, smul_eq_mul] at hcomp
  exact hcomp

/-- Exact polynomial integral identity (`app:Q0` in Appendix B). -/
theorem integral_Ioo_poly_caseIIZero {K : ℕ} (hK : 2 ≤ K) {P_s R_hat_0 R_hat_s : ℝ}
    (hPs : 0 < P_s) (hR₀ : 0 < R_hat_0) (hRs : 0 < R_hat_s) :
    (phiZero K / ((K : ℝ) * ((K : ℝ) - 1))) *
      (∫ x in Set.Ioo (eta₀ P_s R_hat_0) (eta₀ P_s R_hat_0 * (1 + epsilonS R_hat_s)),
        ((1 + epsilon₀ R_hat_0) * (1 + epsilonS R_hat_s) / P_s -
          ((epsilon₀ R_hat_0)⁻¹ + 1) * x) ^ K) =
      highSNRApproxIIZero K P_s R_hat_0 R_hat_s := by
  rw [integral_Ioo_eta₀_eq_intervalIntegral hPs hR₀ hRs]
  let ε₀ := epsilon₀ R_hat_0
  let εs := epsilonS R_hat_s
  let a := eta₀ P_s R_hat_0
  let b := eta₀ P_s R_hat_0 * (1 + εs)
  have hε₀ : 0 < ε₀ := epsilon₀_pos hR₀
  have hc_ne : ε₀⁻¹ + 1 ≠ 0 := by positivity
  have hcomp := intervalIntegral.integral_comp_sub_mul (fun u : ℝ ↦ u ^ K)
    hc_ne ((1 + ε₀) * (1 + εs) / P_s) (a := a) (b := b)
  have hleft : (1 + ε₀) * (1 + εs) / P_s - (ε₀⁻¹ + 1) * a = (1 + ε₀) * εs / P_s := by
    simp only [a, eta₀_def]
    field_simp [hPs.ne', hε₀.ne']
    ring
  have hright : (1 + ε₀) * (1 + εs) / P_s - (ε₀⁻¹ + 1) * b = 0 := by
    simp only [b, eta₀_def]
    field_simp [hPs.ne', hε₀.ne']
    ring
  rw [hleft, hright, integral_pow] at hcomp
  simp only [zero_pow (by omega : K + 1 ≠ 0), sub_zero, smul_eq_mul] at hcomp
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK1 : ((K : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hPs_ne : P_s ^ (K + 1) ≠ 0 := pow_ne_zero _ hPs.ne'
  rw [hcomp, highSNRApproxIIZero_eq hK hPs hR₀ hRs, phiZero_eq hK, div_pow]
  have hc_eq : ε₀⁻¹ + 1 = (1 + ε₀) / ε₀ := by
    field_simp [hε₀.ne']
  rw [hc_eq]
  have h1ε₀_0' : 1 + epsilon₀ R_hat_0 ≠ 0 := by positivity
  simp only [ε₀, εs]
  rw [mul_pow, pow_succ (1 + epsilon₀ R_hat_0) K]
  field_simp [hK0, hK1, hPs_ne, hK1_pos.ne', hε₀.ne', h1ε₀_0']

/-- Exact polynomial integral identity (`app:Qk` in Appendix B) for any `k ≤ K`. -/
theorem integral_Ioo_poly_caseIIk {K k : ℕ} (hk : k ≤ K) {P_s R_hat_0 R_hat_s : ℝ}
    (hPs : 0 < P_s) (hR₀ : 0 < R_hat_0) (hRs : 0 < R_hat_s) :
    phiK K k *
      (∫ x in Set.Ioo (eta₀ P_s R_hat_0) (eta₀ P_s R_hat_0 * (1 + epsilonS R_hat_s)),
        ((1 + epsilon₀ R_hat_0) * (1 + epsilonS R_hat_s) / P_s -
          ((epsilon₀ R_hat_0)⁻¹ + 1) * x) ^ (K - k) *
        ((epsilon₀ R_hat_0)⁻¹ * x - P_s⁻¹) ^ k) =
      highSNRApproxIIk K k P_s R_hat_0 R_hat_s := by
  rw [integral_Ioo_eta₀_eq_intervalIntegral hPs hR₀ hRs]
  let ε₀ := epsilon₀ R_hat_0
  let εs := epsilonS R_hat_s
  let a := eta₀ P_s R_hat_0
  let b := eta₀ P_s R_hat_0 * (1 + εs)
  have hε₀ : 0 < ε₀ := epsilon₀_pos hR₀
  have hεs : 0 < εs := epsilonS_pos hRs
  have ha : 0 < a := eta₀_pos hPs hR₀
  have hab : a ≤ b := le_mul_of_one_le_right ha.le (by linarith)
  have hpw : ∀ x : ℝ,
      ((1 + ε₀) * (1 + εs) / P_s - (ε₀⁻¹ + 1) * x) ^ (K - k) * (ε₀⁻¹ * x - P_s⁻¹) ^ k =
      ∑ m ∈ Finset.range (K - k + 1),
        ∑ n ∈ Finset.range (k + 1),
          ((Nat.choose (K - k) m : ℝ) * (-1 : ℝ) ^ m *
            ((1 + ε₀) * (1 + εs) / P_s) ^ (K - k - m) * (ε₀⁻¹ + 1) ^ m *
            (Nat.choose k n : ℝ) * (-1 : ℝ) ^ (k - n) *
            (ε₀⁻¹) ^ n * (P_s⁻¹) ^ (k - n)) * x ^ (m + n) := by
    intro x
    have h1 : ((1 + ε₀) * (1 + εs) / P_s - (ε₀⁻¹ + 1) * x) ^ (K - k) =
        ∑ m ∈ Finset.range (K - k + 1),
          (Nat.choose (K - k) m : ℝ) * (-1 : ℝ) ^ m *
            ((1 + ε₀) * (1 + εs) / P_s) ^ (K - k - m) * (ε₀⁻¹ + 1) ^ m * x ^ m := by
      have h := add_pow (-((ε₀⁻¹ + 1) * x)) ((1 + ε₀) * (1 + εs) / P_s) (K - k)
      rw [show -((ε₀⁻¹ + 1) * x) + (1 + ε₀) * (1 + εs) / P_s =
        (1 + ε₀) * (1 + εs) / P_s - (ε₀⁻¹ + 1) * x by ring] at h
      rw [h]
      refine Finset.sum_congr rfl (fun m _ ↦ ?_)
      rw [neg_eq_neg_one_mul, mul_pow, mul_pow]
      ring
    have h2 : (ε₀⁻¹ * x - P_s⁻¹) ^ k =
        ∑ n ∈ Finset.range (k + 1),
          (Nat.choose k n : ℝ) * (-1 : ℝ) ^ (k - n) *
            (ε₀⁻¹) ^ n * (P_s⁻¹) ^ (k - n) * x ^ n := by
      have h := add_pow (ε₀⁻¹ * x) (-P_s⁻¹) k
      rw [show ε₀⁻¹ * x + -P_s⁻¹ = ε₀⁻¹ * x - P_s⁻¹ by ring] at h
      rw [h]
      refine Finset.sum_congr rfl (fun n _ ↦ ?_)
      rw [neg_eq_neg_one_mul, mul_pow, mul_pow]
      ring
    rw [h1, h2, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun m _ ↦ ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ ↦ ?_)
    rw [pow_add]
    ring
  rw [intervalIntegral.integral_congr (fun x _ ↦ hpw x)]
  rw [intervalIntegral_finset_sum_cont _ _ (fun m _ ↦ by fun_prop)]
  simp only [highSNRApproxIIk]
  change phiK K k *
      (∑ m ∈ Finset.range (K - k + 1),
        ∫ x in a..b,
          ∑ n ∈ Finset.range (k + 1),
            ((Nat.choose (K - k) m : ℝ) * (-1 : ℝ) ^ m *
              ((1 + ε₀) * (1 + εs) / P_s) ^ (K - k - m) * (ε₀⁻¹ + 1) ^ m *
              (Nat.choose k n : ℝ) * (-1 : ℝ) ^ (k - n) *
              (ε₀⁻¹) ^ n * (P_s⁻¹) ^ (k - n)) * x ^ (m + n)) =
    (phiK K k * ε₀ * (1 + ε₀) ^ (K - k) * (-1 : ℝ) ^ k / P_s ^ (K + 1)) *
      ∑ m ∈ Finset.range (K - k + 1),
        (Nat.choose (K - k) m : ℝ) * (-1 : ℝ) ^ m * (1 + εs) ^ (K - k - m) *
          ∑ n ∈ Finset.range (k + 1),
            (Nat.choose k n : ℝ) * (-1 : ℝ) ^ n *
              (((1 + εs) ^ (m + n + 1) - 1) / ((m : ℝ) + (n : ℝ) + 1))
  conv_lhs => rw [Finset.mul_sum]
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm ↦ ?_)
  have hm_le : m ≤ K - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [intervalIntegral_finset_sum_cont _ _ (fun n _ ↦ by fun_prop)]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n hn ↦ ?_)
  have hn_le : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [intervalIntegral.integral_const_mul, integral_pow]
  have hmn1 : ((m : ℝ) + (n : ℝ) + 1) ≠ 0 := by positivity
  have hcast_mn : ((m + n : ℕ) : ℝ) + 1 = (m : ℝ) + (n : ℝ) + 1 := by push_cast; ring
  rw [hcast_mn]
  have hb_pow : b ^ (m + n + 1) - a ^ (m + n + 1) =
      (ε₀ / P_s) ^ (m + n + 1) * ((1 + εs) ^ (m + n + 1) - 1) := by
    simp only [b, a, eta₀_def, mul_pow]
    ring
  rw [hb_pow]
  have hc_eq : ε₀⁻¹ + 1 = (1 + ε₀) / ε₀ := by
    field_simp [hε₀.ne']
  rw [hc_eq]
  have hsign : (-1 : ℝ) ^ (k - n) = (-1 : ℝ) ^ k * (-1 : ℝ) ^ n := by
    have h1 : (-1 : ℝ) ^ (k - n) * (-1 : ℝ) ^ n = (-1 : ℝ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hn_le]
    have h2 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    calc
      (-1 : ℝ) ^ (k - n) = (-1 : ℝ) ^ (k - n) * ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) := by rw [h2, mul_one]
      _ = ((-1 : ℝ) ^ (k - n) * (-1 : ℝ) ^ n) * (-1 : ℝ) ^ n := by ring
      _ = (-1 : ℝ) ^ k * (-1 : ℝ) ^ n := by rw [h1]
  rw [hsign]
  have hε₀_ne : ε₀ ≠ 0 := hε₀.ne'
  have hPs_ne : P_s ≠ 0 := hPs.ne'
  calc
    phiK K k * ((Nat.choose (K - k) m : ℝ) * (-1 : ℝ) ^ m *
        ((1 + ε₀) * (1 + εs) / P_s) ^ (K - k - m) * ((1 + ε₀) / ε₀) ^ m *
        (Nat.choose k n : ℝ) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ n) * (ε₀⁻¹) ^ n * (P_s⁻¹) ^ (k - n) *
        (((ε₀ / P_s) ^ (m + n + 1) * ((1 + εs) ^ (m + n + 1) - 1)) / ((m : ℝ) + (n : ℝ) + 1)))
      = phiK K k * (Nat.choose (K - k) m : ℝ) * (-1 : ℝ) ^ m *
          (Nat.choose k n : ℝ) * (-1 : ℝ) ^ k * (-1 : ℝ) ^ n *
          (((1 + ε₀) / ε₀) ^ m * ((1 + ε₀) * (1 + εs) / P_s) ^ (K - k - m) *
            (P_s⁻¹) ^ (k - n)) *
          ((ε₀ / P_s) ^ (m + n + 1) * (ε₀⁻¹) ^ n) *
          (((1 + εs) ^ (m + n + 1) - 1) / ((m : ℝ) + (n : ℝ) + 1)) := by ring
    _ = (phiK K k * ε₀ * (1 + ε₀) ^ (K - k) * (-1 : ℝ) ^ k / P_s ^ (K + 1)) *
          ((Nat.choose (K - k) m : ℝ) * (-1 : ℝ) ^ m * (1 + εs) ^ (K - k - m) *
            ((Nat.choose k n : ℝ) * (-1 : ℝ) ^ n *
              (((1 + εs) ^ (m + n + 1) - 1) / ((m : ℝ) + (n : ℝ) + 1)))) := by
        simp only [div_pow, mul_pow, inv_pow]
        have hPs_sum : P_s ^ (K - k - m) * P_s ^ (k - n) * P_s ^ (m + n + 1) = P_s ^ (K + 1) := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
        have h1ε₀_sum : (1 + ε₀) ^ m * (1 + ε₀) ^ (K - k - m) = (1 + ε₀) ^ (K - k) := by
          rw [← pow_add, Nat.add_sub_of_le hm_le]
        have hε₀_sum : ε₀ ^ (m + n + 1) = ε₀ ^ m * ε₀ ^ n * ε₀ := by
          rw [pow_succ, pow_add]
        field_simp [hε₀_ne, hPs_ne, hmn1]
        rw [← hPs_sum, ← h1ε₀_sum, hε₀_sum]
        ring

/-- Exact polynomial integral identity (`app:QKm1` in Appendix B, repaired). -/
theorem integral_Ioo_poly_caseIIKSubOne {K : ℕ} (hK : 2 ≤ K) {P_s R_hat_0 R_hat_s : ℝ}
    (hPs : 0 < P_s) (hR₀ : 0 < R_hat_0) (hRs : 0 < R_hat_s) :
    (phiZero K / ((K : ℝ) - 1)) *
      (∫ x in Set.Ioo (eta₀ P_s R_hat_0) (eta₀ P_s R_hat_0 * (1 + epsilonS R_hat_s)),
        ((1 + epsilon₀ R_hat_0) * (1 + epsilonS R_hat_s) / P_s -
          ((epsilon₀ R_hat_0)⁻¹ + 1) * x) *
        ((epsilon₀ R_hat_0)⁻¹ * x - P_s⁻¹) ^ (K - 1)) =
      highSNRApproxIIKSubOne K P_s R_hat_0 R_hat_s := by
  rw [integral_Ioo_eta₀_eq_intervalIntegral hPs hR₀ hRs]
  let ε₀ := epsilon₀ R_hat_0
  let εs := epsilonS R_hat_s
  have hε₀ : 0 < ε₀ := epsilon₀_pos hR₀
  have hpw : ∀ x : ℝ,
      ((1 + ε₀) * (1 + εs) / P_s - (ε₀⁻¹ + 1) * x) * (ε₀⁻¹ * x - P_s⁻¹) ^ (K - 1) =
      ((1 + ε₀) * (εs / P_s)) * (ε₀⁻¹ * x - P_s⁻¹) ^ (K - 1) -
        (1 + ε₀) * (ε₀⁻¹ * x - P_s⁻¹) ^ K := by
    intro x
    have hlin : (1 + ε₀) * (1 + εs) / P_s - (ε₀⁻¹ + 1) * x =
        (1 + ε₀) * (εs / P_s) - (1 + ε₀) * (ε₀⁻¹ * x - P_s⁻¹) := by
      field_simp [hPs.ne', hε₀.ne']
      ring
    have hpow : (ε₀⁻¹ * x - P_s⁻¹) ^ K =
        (ε₀⁻¹ * x - P_s⁻¹) * (ε₀⁻¹ * x - P_s⁻¹) ^ (K - 1) := by
      conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ']
    rw [hlin, hpow]
    ring
  rw [intervalIntegral.integral_congr (fun x _ ↦ hpw x)]
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [intervalIntegral_inv_eps0_sub_inv_Ps_pow hPs hR₀ (K - 1),
    intervalIntegral_inv_eps0_sub_inv_Ps_pow hPs hR₀ K]
  have hK_sub : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by
    have : 1 ≤ K := by omega
    rw [Nat.cast_sub this]
    ring
  have hK_pow : K - 1 + 1 = K := by omega
  rw [hK_sub, hK_pow]
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK1 : ((K : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hPs_ne : P_s ≠ 0 := hPs.ne'
  have hε₀_ne : ε₀ ≠ 0 := hε₀.ne'
  simp only [highSNRApproxIIKSubOne]
  change (phiZero K / ((K : ℝ) - 1)) *
      (((1 + ε₀) * (εs / P_s)) * (ε₀ * ((εs / P_s) ^ K / (K : ℝ))) -
        (1 + ε₀) * (ε₀ * ((εs / P_s) ^ (K + 1) / ((K : ℝ) + 1)))) =
    (phiZero K * ε₀ * εs ^ K * (1 + ε₀) * (1 + εs)) /
        (P_s ^ (K + 1) * (K : ℝ) * ((K : ℝ) - 1)) -
      (phiZero K * ε₀ ^ 2 * εs ^ K * (ε₀⁻¹ + 1) * ((K : ℝ) * (1 + εs) + 1)) /
        (P_s ^ (K + 1) * (K : ℝ) * ((K : ℝ) - 1) * ((K : ℝ) + 1))
  rw [div_pow, div_pow, pow_succ εs K, pow_succ P_s K]
  field_simp [hK0, hK1, hK1_pos.ne', hPs_ne, hε₀_ne]
  ring

/-- Exact polynomial integral identity (`app:QK` in Appendix B) for the Case I integral. -/
theorem integral_Ioo_poly_caseI (K : ℕ) {P_s R_hat_0 R_hat_s : ℝ}
    (hPs : 0 < P_s) (hR₀ : 0 < R_hat_0) (hRs : 0 < R_hat_s) :
    (∫ x in Set.Ioo (eta₀ P_s R_hat_0) (eta₀ P_s R_hat_0 * (1 + epsilonS R_hat_s)),
      (((eta₀ P_s R_hat_0)⁻¹ * x - 1) / P_s) ^ K) =
      (epsilon₀ R_hat_0 * epsilonS R_hat_s ^ (K + 1)) / (P_s ^ (K + 1) * ((K : ℝ) + 1)) := by
  rw [integral_Ioo_eta₀_eq_intervalIntegral hPs hR₀ hRs]
  have hε₀ : 0 < epsilon₀ R_hat_0 := epsilon₀_pos hR₀
  have hpw : ∀ x : ℝ, (((eta₀ P_s R_hat_0)⁻¹ * x - 1) / P_s) ^ K =
      ((epsilon₀ R_hat_0)⁻¹ * x - P_s⁻¹) ^ K := by
    intro x
    congr 1
    simp only [eta₀_def]
    field_simp [hPs.ne', hε₀.ne']
  rw [intervalIntegral.integral_congr (fun x _ ↦ hpw x),
    intervalIntegral_inv_eps0_sub_inv_Ps_pow hPs hR₀ K, div_pow]
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hPs_ne : P_s ^ (K + 1) ≠ 0 := pow_ne_zero _ hPs.ne'
  field_simp [hK1_pos.ne', hPs_ne]

/-- Exact polynomial integral identity (`app:QKp1` in Appendix B) for the Case III integral. -/
theorem integral_Ioo_poly_caseIII (K : ℕ) {P_s R_hat_0 R_hat_s : ℝ}
    (hPs : 0 < P_s) (hR₀ : 0 < R_hat_0) (hRs : 0 < R_hat_s) :
    (∫ x in Set.Ioo 0 (eta₀ P_s R_hat_0),
      (etaS P_s R_hat_s * (P_s * x + 1)) ^ K * (1 - x)) =
      highSNRApproxIII K P_s R_hat_0 R_hat_s := by
  let ε₀ := epsilon₀ R_hat_0
  let εs := epsilonS R_hat_s
  let a := eta₀ P_s R_hat_0
  have hε₀ : 0 < ε₀ := epsilon₀_pos hR₀
  have hεs : 0 < εs := epsilonS_pos hRs
  have ha : 0 < a := eta₀_pos hPs hR₀
  rw [integral_Ioo_eq_intervalIntegral' ha.le]
  have hpw : ∀ x : ℝ, (etaS P_s R_hat_s * (P_s * x + 1)) ^ K * (1 - x) =
      (εs / P_s) ^ K * ((1 + P_s⁻¹) * (P_s * x + 1) ^ K - P_s⁻¹ * (P_s * x + 1) ^ (K + 1)) := by
    intro x
    have hx : 1 - x = (1 + P_s⁻¹) - P_s⁻¹ * (P_s * x + 1) := by
      field_simp [hPs.ne']
      ring
    have hpow : (P_s * x + 1) ^ (K + 1) = (P_s * x + 1) * (P_s * x + 1) ^ K := pow_succ' _ K
    rw [etaS_def, mul_pow, hx, hpow]
    ring
  simp_rw [hpw]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hint_m : ∀ m : ℕ,
      (∫ x in (0 : ℝ)..a, (P_s * x + 1) ^ m) =
        P_s⁻¹ * (((1 + ε₀) ^ (m + 1) - 1) / ((m : ℝ) + 1)) := by
    intro m
    have hcomp := intervalIntegral.integral_comp_mul_add (fun u : ℝ ↦ u ^ m)
      (a := 0) (b := a) hPs.ne' 1
    have hleft : P_s * 0 + 1 = 1 := by ring
    have hright : P_s * a + 1 = 1 + ε₀ := by
      simp only [a, eta₀_def]
      field_simp [hPs.ne']
      ring
    rw [hleft, hright, integral_pow, one_pow, smul_eq_mul] at hcomp
    exact hcomp
  rw [hint_m K, hint_m (K + 1)]
  have hK1_cast : ((K + 1 : ℕ) : ℝ) + 1 = (K : ℝ) + 2 := by push_cast; ring
  rw [hK1_cast]
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hK2_pos : (0 : ℝ) < (K : ℝ) + 2 := by positivity
  have hPs_ne : P_s ≠ 0 := hPs.ne'
  simp only [highSNRApproxIII]
  change (εs / P_s) ^ K *
      ((1 + P_s⁻¹) * (P_s⁻¹ * (((1 + ε₀) ^ (K + 1) - 1) / ((K : ℝ) + 1))) -
        P_s⁻¹ * (P_s⁻¹ * (((1 + ε₀) ^ (K + 2) - 1) / ((K : ℝ) + 2)))) =
    (εs ^ K * ((1 + ε₀) ^ (K + 1) - 1)) / (P_s ^ (K + 1) * ((K : ℝ) + 1)) -
      (εs ^ K * ((ε₀ * ((K : ℝ) + 1) - 1) * (1 + ε₀) ^ (K + 1) + 1)) /
        (P_s ^ (K + 2) * ((K : ℝ) + 2) * ((K : ℝ) + 1))
  rw [div_pow, pow_succ P_s K, pow_succ P_s (K + 1), pow_succ' (1 + ε₀) (K + 1)]
  field_simp [hK1_pos.ne', hK2_pos.ne', hPs_ne]
  ring

end AppendixBPolynomialIntegrals

section HighSNRErrorBounds

private lemma one_sub_exp_neg_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ 1 - Real.exp (-t) :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))

private lemma one_sub_exp_neg_le {t : ℝ} : 1 - Real.exp (-t) ≤ t := by
  have h := Real.add_one_le_exp (-t)
  linarith

private lemma abs_exp_neg_sub_one_le {t : ℝ} (ht : 0 ≤ t) : |Real.exp (-t) - 1| ≤ t := by
  rw [abs_le]
  have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 : -t + 1 ≤ Real.exp (-t) := Real.add_one_le_exp (-t)
  exact ⟨by linarith, by linarith⟩

private lemma abs_one_sub_exp_neg_sub_le {t : ℝ} (ht : 0 ≤ t) :
    |1 - Real.exp (-t) - t| ≤ t ^ 2 / 2 := by
  have hanti : AntitoneOn (fun s : ℝ ↦ Real.exp (-s) - (1 - s + s ^ 2 / 2)) (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (by fun_prop) (by fun_prop) (fun s _ ↦ ?_)
    have hderiv : deriv (fun u : ℝ ↦ Real.exp (-u) - (1 - u + u ^ 2 / 2)) s =
        (1 - s) - Real.exp (-s) := by
      have hd : HasDerivAt (fun u : ℝ ↦ Real.exp (-u) - (1 - u + u ^ 2 / 2))
          (-Real.exp (-s) - (-1 + 2 * s / 2)) s := by
        have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-s)) s :=
          ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).congr_deriv (by ring)
        have h2 : HasDerivAt (fun u : ℝ ↦ 1 - u + u ^ 2 / 2) (-1 + 2 * s / 2) s := by
          have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s) s := by
            simpa using hasDerivAt_pow 2 s
          exact (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).add
            (hp.div_const 2)).congr_deriv (by ring)
        exact h1.sub h2
      rw [hd.deriv]
      ring
    rw [hderiv]
    have h := Real.add_one_le_exp (-s)
    linarith
  have hle0 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [neg_zero, Real.exp_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, add_zero, sub_self] at hle0
  have hlow : 1 - Real.exp (-t) ≤ t := one_sub_exp_neg_le
  have hnn : 0 ≤ t ^ 2 / 2 := by positivity
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma abs_exp_neg_sub_one_sub_le {t : ℝ} (ht : 0 ≤ t) :
    |Real.exp (-t) - (1 - t)| ≤ t ^ 2 / 2 := by
  have heq : Real.exp (-t) - (1 - t) = -(1 - Real.exp (-t) - t) := by ring
  rw [heq, abs_neg]
  exact abs_one_sub_exp_neg_sub_le ht

private lemma abs_pow_sub_pow_le {a b M δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : |a - b| ≤ δ) (haM : a ≤ M) (hbM : b ≤ M) (m : ℕ) :
    |a ^ m - b ^ m| ≤ (m : ℝ) * M ^ (m - 1) * δ := by
  have hM : 0 ≤ M := ha.trans haM
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : a ^ (m + 1) - b ^ (m + 1) = (a - b) * a ^ m + b * (a ^ m - b ^ m) := by
      ring
    have h1 : |(a - b) * a ^ m| ≤ δ * M ^ m := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg ha m)]
      exact mul_le_mul hab (pow_le_pow_left₀ ha haM m) (pow_nonneg ha m) (abs_nonneg _ |>.trans hab)
    have h2 : |b * (a ^ m - b ^ m)| ≤ M * ((m : ℝ) * M ^ (m - 1) * δ) := by
      rw [abs_mul, abs_of_nonneg hb]
      exact mul_le_mul hbM ih (abs_nonneg _) hM
    have htri : |a ^ (m + 1) - b ^ (m + 1)| ≤ δ * M ^ m + M * ((m : ℝ) * M ^ (m - 1) * δ) := by
      rw [hsplit]
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    cases m with
    | zero =>
      simp only [Nat.cast_zero, pow_zero, mul_one, zero_mul] at htri
      simpa using htri
    | succ m' =>
      have hpow : M * M ^ m' = M ^ (m' + 1) := (pow_succ' M m').symm
      calc
        |a ^ (m' + 2) - b ^ (m' + 2)| ≤
            δ * M ^ (m' + 1) + M * (((m' + 1 : ℕ) : ℝ) * M ^ m' * δ) := htri
        _ = δ * M ^ (m' + 1) + ((m' + 1 : ℕ) : ℝ) * (M * M ^ m') * δ := by ring
        _ = ((m' + 2 : ℕ) : ℝ) * M ^ (m' + 1) * δ := by
          rw [hpow]
          push_cast
          ring

private lemma abs_triple_prod_sub_le {A₁ A₂ A₃ B₁ B₂ M₁ M₂ δ₁ δ₂ δ₃ : ℝ}
    (hA₁ : |A₁| ≤ M₁) (hA₂ : |A₂| ≤ M₂) (hA₃ : |A₃| ≤ 1)
    (hB₁ : |B₁| ≤ M₁) (hB₂ : |B₂| ≤ M₂)
    (hd₁ : |A₁ - B₁| ≤ δ₁) (hd₂ : |A₂ - B₂| ≤ δ₂) (hd₃ : |A₃ - 1| ≤ δ₃) :
    |A₁ * A₂ * A₃ - B₁ * B₂| ≤ δ₁ * M₂ + M₁ * δ₂ + M₁ * M₂ * δ₃ := by
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans hA₁
  have hM₂ : 0 ≤ M₂ := (abs_nonneg _).trans hA₂
  have hsplit : A₁ * A₂ * A₃ - B₁ * B₂ =
      (A₁ - B₁) * A₂ * A₃ + B₁ * (A₂ - B₂) * A₃ + B₁ * B₂ * (A₃ - 1) := by ring
  have t1 : |(A₁ - B₁) * A₂ * A₃| ≤ δ₁ * M₂ := by
    rw [abs_mul, abs_mul]
    calc
      |A₁ - B₁| * |A₂| * |A₃| ≤ (δ₁ * M₂) * 1 :=
        mul_le_mul (mul_le_mul hd₁ hA₂ (abs_nonneg _) ((abs_nonneg _).trans hd₁)) hA₃
          (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans hd₁) hM₂)
      _ = δ₁ * M₂ := mul_one _
  have t2 : |B₁ * (A₂ - B₂) * A₃| ≤ M₁ * δ₂ := by
    rw [abs_mul, abs_mul]
    calc
      |B₁| * |A₂ - B₂| * |A₃| ≤ (M₁ * δ₂) * 1 :=
        mul_le_mul (mul_le_mul hB₁ hd₂ (abs_nonneg _) hM₁) hA₃
          (abs_nonneg _) (mul_nonneg hM₁ ((abs_nonneg _).trans hd₂))
      _ = M₁ * δ₂ := mul_one _
  have t3 : |B₁ * B₂ * (A₃ - 1)| ≤ M₁ * M₂ * δ₃ := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hB₁ hB₂ (abs_nonneg _) hM₁) hd₃
      (abs_nonneg _) (mul_nonneg hM₁ hM₂)
  rw [hsplit]
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add t1 t2) t3)

private lemma abs_setIntegral_Ioo_sub_le {a b M : ℝ} (hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioo a b) volume)
    (hg : IntegrableOn g (Set.Ioo a b) volume)
    (hbound : ∀ x ∈ Set.Ioo a b, |f x - g x| ≤ M) :
    |(∫ x in Set.Ioo a b, f x) - (∫ x in Set.Ioo a b, g x)| ≤ M * (b - a) := by
  rw [← MeasureTheory.integral_sub hf hg]
  have hnorm : ∀ x ∈ Set.Ioo a b, ‖f x - g x‖ ≤ M := fun x hx ↦ by
    simpa [Real.norm_eq_abs] using hbound x hx
  have hmeas : volume.real (Set.Ioo a b) = b - a := by
    rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have hle := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := Set.Ioo a b) (f := fun x ↦ f x - g x) (C := M)
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top) hnorm
  simpa [Real.norm_eq_abs, hmeas] using hle

/-- Uniform `O(P_s^{-(K+2)})` Taylor error bound for each Case II branch `k : Fin K`. -/
theorem error_bound_caseIIPart {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h₀ : Ω → ℂ} {hGFU : Ω → Fin K → ℂ}
    (hh : HasLaw (fun ω ↦ Option.elim' (h₀ ω) (hGFU ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Option (Fin K)) (Option (Fin K)) ℂ)) P)
    {R_hat_0 R_hat_s : ℝ} (hR₀ : 0 < R_hat_0) (hRs : 0 < R_hat_s) (k : Fin K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P_s : ℝ}, 1 ≤ P_s →
      |outageProbIIPart P h₀ hGFU P_s P_s R_hat_0 R_hat_s k -
        (Nat.choose K k.1 : ℝ) *
          (∫ x in Set.Ioo (eta₀ P_s R_hat_0) (eta₀ P_s R_hat_0 * (1 + epsilonS R_hat_s)),
            ((1 + epsilon₀ R_hat_0) * (1 + epsilonS R_hat_s) / P_s -
              ((epsilon₀ R_hat_0)⁻¹ + 1) * x) ^ (K - k.1) *
            ((epsilon₀ R_hat_0)⁻¹ * x - P_s⁻¹) ^ k.1)| ≤
        C / P_s ^ (K + 2) := by
  let ε₀ := epsilon₀ R_hat_0
  let εs := epsilonS R_hat_s
  have hε₀ : 0 < ε₀ := epsilon₀_pos hR₀
  have hεs : 0 < εs := epsilonS_pos hRs
  let M₁ : ℝ := εs
  let M₂ : ℝ := (1 + ε₀) * εs
  let M₃ : ℝ := ε₀ * (1 + εs)
  let C_raw : ℝ := (Nat.choose K k.1 : ℝ) * (ε₀ * εs) *
    ((k.1 : ℝ) * M₁ ^ (k.1 - 1) * (M₁ ^ 2 / 2) * M₂ ^ (K - k.1) +
      M₁ ^ k.1 * ((K - k.1 : ℕ) * M₂ ^ (K - k.1 - 1) * (M₂ ^ 2 / 2)) +
      M₁ ^ k.1 * M₂ ^ (K - k.1) * ((K - k.1 : ℕ) * M₁ + M₃))
  refine ⟨max 0 C_raw, le_max_left 0 _, fun {P_s} hPs1 ↦ ?_⟩
  have hPs : 0 < P_s := by linarith
  let a := eta₀ P_s R_hat_0
  let b := eta₀ P_s R_hat_0 * (1 + εs)
  have ha : 0 < a := eta₀_pos hPs hR₀
  have hab : a ≤ b := le_mul_of_one_le_right ha.le (by linarith)
  rw [outageProbIIPart_eq_integral hh hPs hPs hR₀ hRs k]
  have hpul :
      (∫ x in Set.Ioo a b,
        (Nat.choose K k.1 : ℝ) *
          (1 - Real.exp (-((P_s * ε₀⁻¹ * x - 1) / P_s))) ^ k.1 *
          (Real.exp (-((P_s * ε₀⁻¹ * x - 1) / P_s)) -
            Real.exp (-(((1 + εs) * (1 + ε₀) - (1 + P_s * x)) / P_s))) ^ (K - k.1) *
          Real.exp (-x)) =
      (Nat.choose K k.1 : ℝ) *
        ∫ x in Set.Ioo a b,
          (1 - Real.exp (-((P_s * ε₀⁻¹ * x - 1) / P_s))) ^ k.1 *
          (Real.exp (-((P_s * ε₀⁻¹ * x - 1) / P_s)) -
            Real.exp (-(((1 + εs) * (1 + ε₀) - (1 + P_s * x)) / P_s))) ^ (K - k.1) *
          Real.exp (-x) := by
    simp_rw [mul_assoc (Nat.choose K k.1 : ℝ)]
    rw [MeasureTheory.integral_const_mul]
  rw [hpul, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have hf_int : IntegrableOn (fun x : ℝ ↦
      (1 - Real.exp (-((P_s * ε₀⁻¹ * x - 1) / P_s))) ^ k.1 *
        (Real.exp (-((P_s * ε₀⁻¹ * x - 1) / P_s)) -
          Real.exp (-(((1 + εs) * (1 + ε₀) - (1 + P_s * x)) / P_s))) ^ (K - k.1) *
        Real.exp (-x)) (Set.Ioo a b) volume :=
    (by fun_prop : Continuous _).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hg_int : IntegrableOn (fun x : ℝ ↦
      ((1 + ε₀) * (1 + εs) / P_s - (ε₀⁻¹ + 1) * x) ^ (K - k.1) *
        (ε₀⁻¹ * x - P_s⁻¹) ^ k.1) (Set.Ioo a b) volume :=
    (by fun_prop : Continuous _).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hpw : ∀ x ∈ Set.Ioo a b,
      |(1 - Real.exp (-((P_s * ε₀⁻¹ * x - 1) / P_s))) ^ k.1 *
          (Real.exp (-((P_s * ε₀⁻¹ * x - 1) / P_s)) -
            Real.exp (-(((1 + εs) * (1 + ε₀) - (1 + P_s * x)) / P_s))) ^ (K - k.1) *
          Real.exp (-x) -
        ((1 + ε₀) * (1 + εs) / P_s - (ε₀⁻¹ + 1) * x) ^ (K - k.1) *
          (ε₀⁻¹ * x - P_s⁻¹) ^ k.1| ≤
      ((k.1 : ℝ) * M₁ ^ (k.1 - 1) * (M₁ ^ 2 / 2) * M₂ ^ (K - k.1) +
        M₁ ^ k.1 * ((K - k.1 : ℕ) * M₂ ^ (K - k.1 - 1) * (M₂ ^ 2 / 2)) +
        M₁ ^ k.1 * M₂ ^ (K - k.1) * ((K - k.1 : ℕ) * M₁ + M₃)) / P_s ^ (K + 1) := by
    intro x hx
    let u₁ := ε₀⁻¹ * x - P_s⁻¹
    let δ := (1 + ε₀) * (1 + εs) / P_s - (ε₀⁻¹ + 1) * x
    have hu₁_eq : (P_s * ε₀⁻¹ * x - 1) / P_s = u₁ := by
      simp only [u₁]
      field_simp [hPs.ne']
    have hu₂_eq : ((1 + εs) * (1 + ε₀) - (1 + P_s * x)) / P_s = u₁ + δ := by
      simp only [u₁, δ]
      field_simp [hPs.ne']
      ring
    have hx_lo : ε₀ / P_s ≤ x := by
      have : a < x := hx.1
      simpa [a, eta₀_def] using this.le
    have hx_hi : x ≤ ε₀ * (1 + εs) / P_s := by
      have : x < b := hx.2
      have hb_eq : b = ε₀ * (1 + εs) / P_s := by
        simp only [b, eta₀_def]; ring
      linarith
    have hu₁_nn : 0 ≤ u₁ := by
      have h1 : ε₀⁻¹ * (ε₀ / P_s) ≤ ε₀⁻¹ * x :=
        mul_le_mul_of_nonneg_left hx_lo (inv_nonneg.mpr hε₀.le)
      have h2 : ε₀⁻¹ * (ε₀ / P_s) = P_s⁻¹ := by field_simp [hε₀.ne', hPs.ne']
      simp only [u₁]; linarith
    have hu₁_le : u₁ ≤ M₁ / P_s := by
      have h1 : ε₀⁻¹ * x ≤ ε₀⁻¹ * (ε₀ * (1 + εs) / P_s) :=
        mul_le_mul_of_nonneg_left hx_hi (inv_nonneg.mpr hε₀.le)
      have h2 : ε₀⁻¹ * (ε₀ * (1 + εs) / P_s) - P_s⁻¹ = M₁ / P_s := by
        simp only [M₁]; field_simp [hε₀.ne', hPs.ne']; ring
      simp only [u₁]; linarith
    have hδ_nn : 0 ≤ δ := by
      have hc : 0 ≤ ε₀⁻¹ + 1 := by positivity
      have h1 : (ε₀⁻¹ + 1) * x ≤ (ε₀⁻¹ + 1) * (ε₀ * (1 + εs) / P_s) :=
        mul_le_mul_of_nonneg_left hx_hi hc
      have h2 : (ε₀⁻¹ + 1) * (ε₀ * (1 + εs) / P_s) = (1 + ε₀) * (1 + εs) / P_s := by
        field_simp [hε₀.ne', hPs.ne']
      simp only [δ]; linarith
    have hδ_le : δ ≤ M₂ / P_s := by
      have hc : 0 ≤ ε₀⁻¹ + 1 := by positivity
      have h1 : (ε₀⁻¹ + 1) * (ε₀ / P_s) ≤ (ε₀⁻¹ + 1) * x :=
        mul_le_mul_of_nonneg_left hx_lo hc
      have h2 : (1 + ε₀) * (1 + εs) / P_s - (ε₀⁻¹ + 1) * (ε₀ / P_s) = M₂ / P_s := by
        simp only [M₂]; field_simp [hε₀.ne', hPs.ne']; ring
      simp only [δ]; linarith
    have hx_nn : 0 ≤ x := ha.le.trans hx.1.le
    have hx_le : x ≤ M₃ / P_s := by simpa [M₃] using hx_hi
    have hfac_eq :
        (1 - Real.exp (-u₁)) ^ k.1 *
          (Real.exp (-u₁) - Real.exp (-(u₁ + δ))) ^ (K - k.1) * Real.exp (-x) =
        (1 - Real.exp (-u₁)) ^ k.1 *
          (1 - Real.exp (-δ)) ^ (K - k.1) *
          (Real.exp (-u₁) ^ (K - k.1) * Real.exp (-x)) := by
      have hexp_sub : Real.exp (-u₁) - Real.exp (-(u₁ + δ)) =
          Real.exp (-u₁) * (1 - Real.exp (-δ)) := by
        rw [neg_add, Real.exp_add]
        ring
      rw [hexp_sub, mul_pow]
      ring
    rw [hu₁_eq, hu₂_eq, hfac_eq, mul_comm (δ ^ (K - k.1)) (u₁ ^ k.1)]
    let A₁ := (1 - Real.exp (-u₁)) ^ k.1
    let A₂ := (1 - Real.exp (-δ)) ^ (K - k.1)
    let A₃ := Real.exp (-u₁) ^ (K - k.1) * Real.exp (-x)
    let B₁ := u₁ ^ k.1
    let B₂ := δ ^ (K - k.1)
    have hA₁_nn : 0 ≤ A₁ := pow_nonneg (one_sub_exp_neg_nonneg hu₁_nn) _
    have hA₂_nn : 0 ≤ A₂ := pow_nonneg (one_sub_exp_neg_nonneg hδ_nn) _
    have hA₃_nn : 0 ≤ A₃ := mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (Real.exp_pos _).le
    have hA₃_le1 : A₃ ≤ 1 := by
      have h1 : Real.exp (-u₁) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h1p : Real.exp (-u₁) ^ (K - k.1) ≤ 1 := pow_le_one₀ (Real.exp_pos _).le h1
      calc
        Real.exp (-u₁) ^ (K - k.1) * Real.exp (-x) ≤ 1 * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right h1p (Real.exp_pos _).le
        _ ≤ 1 := by linarith
    have hA₁_le : |A₁| ≤ (M₁ / P_s) ^ k.1 := by
      rw [abs_of_nonneg hA₁_nn]
      exact pow_le_pow_left₀ (one_sub_exp_neg_nonneg hu₁_nn) (one_sub_exp_neg_le.trans hu₁_le) _
    have hA₂_le : |A₂| ≤ (M₂ / P_s) ^ (K - k.1) := by
      rw [abs_of_nonneg hA₂_nn]
      exact pow_le_pow_left₀ (one_sub_exp_neg_nonneg hδ_nn) (one_sub_exp_neg_le.trans hδ_le) _
    have hB₁_le : |B₁| ≤ (M₁ / P_s) ^ k.1 := by
      rw [abs_of_nonneg (pow_nonneg hu₁_nn _)]
      exact pow_le_pow_left₀ hu₁_nn hu₁_le _
    have hB₂_le : |B₂| ≤ (M₂ / P_s) ^ (K - k.1) := by
      rw [abs_of_nonneg (pow_nonneg hδ_nn _)]
      exact pow_le_pow_left₀ hδ_nn hδ_le _
    have hd₁ : |A₁ - B₁| ≤ (k.1 : ℝ) * (M₁ / P_s) ^ (k.1 - 1) * ((M₁ / P_s) ^ 2 / 2) := by
      have hbase := abs_pow_sub_pow_le (one_sub_exp_neg_nonneg hu₁_nn) hu₁_nn
        (abs_one_sub_exp_neg_sub_le hu₁_nn) (one_sub_exp_neg_le.trans hu₁_le) hu₁_le k.1
      have hsq : u₁ ^ 2 / 2 ≤ (M₁ / P_s) ^ 2 / 2 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hu₁_nn hu₁_le 2) (by norm_num)
      exact hbase.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
    have hd₂ : |A₂ - B₂| ≤
        ((K - k.1 : ℕ) : ℝ) * (M₂ / P_s) ^ (K - k.1 - 1) * ((M₂ / P_s) ^ 2 / 2) := by
      have hbase := abs_pow_sub_pow_le (one_sub_exp_neg_nonneg hδ_nn) hδ_nn
        (abs_one_sub_exp_neg_sub_le hδ_nn) (one_sub_exp_neg_le.trans hδ_le) hδ_le (K - k.1)
      have hsq : δ ^ 2 / 2 ≤ (M₂ / P_s) ^ 2 / 2 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hδ_nn hδ_le 2) (by norm_num)
      exact hbase.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
    have hd₃ : |A₃ - 1| ≤ ((K - k.1 : ℕ) * M₁ + M₃) / P_s := by
      have hA₃_exp : A₃ = Real.exp (-(((K - k.1 : ℕ) : ℝ) * u₁ + x)) := by
        simp only [A₃, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
      rw [hA₃_exp]
      have harg_nn : 0 ≤ ((K - k.1 : ℕ) : ℝ) * u₁ + x := by positivity
      have harg_le : ((K - k.1 : ℕ) : ℝ) * u₁ + x ≤ ((K - k.1 : ℕ) * M₁ + M₃) / P_s := by
        calc
          ((K - k.1 : ℕ) : ℝ) * u₁ + x ≤
              ((K - k.1 : ℕ) : ℝ) * (M₁ / P_s) + M₃ / P_s :=
            add_le_add (mul_le_mul_of_nonneg_left hu₁_le (Nat.cast_nonneg _)) hx_le
          _ = ((K - k.1 : ℕ) * M₁ + M₃) / P_s := by ring
      exact (abs_exp_neg_sub_one_le harg_nn).trans harg_le
    have htrip := abs_triple_prod_sub_le hA₁_le hA₂_le
      (by rw [abs_of_nonneg hA₃_nn]; exact hA₃_le1) hB₁_le hB₂_le hd₁ hd₂ hd₃
    refine htrip.trans (le_of_eq ?_)
    have hP_ne : P_s ≠ 0 := hPs.ne'
    have hpow_t1 :
        ((k.1 : ℝ) * (M₁ / P_s) ^ (k.1 - 1) * ((M₁ / P_s) ^ 2 / 2)) * (M₂ / P_s) ^ (K - k.1) =
        ((k.1 : ℝ) * M₁ ^ (k.1 - 1) * (M₁ ^ 2 / 2) * M₂ ^ (K - k.1)) / P_s ^ (K + 1) := by
      rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
      · simp [hk0]
      · simp only [div_pow]
        have hP_sum : P_s ^ (k.1 - 1) * P_s ^ 2 * P_s ^ (K - k.1) = P_s ^ (K + 1) := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
        field_simp [hP_ne]
        rw [← hP_sum]
        ring
    have hpow_t2 :
        (M₁ / P_s) ^ k.1 *
          (((K - k.1 : ℕ) : ℝ) * (M₂ / P_s) ^ (K - k.1 - 1) * ((M₂ / P_s) ^ 2 / 2)) =
        (M₁ ^ k.1 * ((K - k.1 : ℕ) * M₂ ^ (K - k.1 - 1) * (M₂ ^ 2 / 2))) / P_s ^ (K + 1) := by
      rcases Nat.eq_zero_or_pos (K - k.1) with hKk0 | hKkpos
      · simp [hKk0]
      · simp only [div_pow]
        have hP_sum : P_s ^ k.1 * (P_s ^ (K - k.1 - 1) * P_s ^ 2) = P_s ^ (K + 1) := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
        field_simp [hP_ne]
        rw [← hP_sum]
        ring
    have hpow_t3 :
        (M₁ / P_s) ^ k.1 * (M₂ / P_s) ^ (K - k.1) * (((K - k.1 : ℕ) * M₁ + M₃) / P_s) =
        (M₁ ^ k.1 * M₂ ^ (K - k.1) * ((K - k.1 : ℕ) * M₁ + M₃)) / P_s ^ (K + 1) := by
      simp only [div_pow]
      have hP_sum : P_s ^ k.1 * P_s ^ (K - k.1) * P_s = P_s ^ (K + 1) := by
        rw [← pow_add, ← pow_succ]
        congr 1
        omega
      field_simp [hP_ne]
      rw [← hP_sum]
      ring
    rw [hpow_t1, hpow_t2, hpow_t3]
    ring
  have hint_bound := abs_setIntegral_Ioo_sub_le hab hf_int hg_int hpw
  have hba : b - a = (ε₀ * εs) / P_s := by
    simp only [b, a, eta₀_def]
    ring
  rw [hba] at hint_bound
  have hmul_le := mul_le_mul_of_nonneg_left hint_bound (Nat.cast_nonneg (Nat.choose K k.1))
  refine hmul_le.trans ?_
  have hP_ne : P_s ≠ 0 := hPs.ne'
  have heq_C : (Nat.choose K k.1 : ℝ) *
      (((k.1 : ℝ) * M₁ ^ (k.1 - 1) * (M₁ ^ 2 / 2) * M₂ ^ (K - k.1) +
        M₁ ^ k.1 * ((K - k.1 : ℕ) * M₂ ^ (K - k.1 - 1) * (M₂ ^ 2 / 2)) +
        M₁ ^ k.1 * M₂ ^ (K - k.1) * ((K - k.1 : ℕ) * M₁ + M₃)) / P_s ^ (K + 1) *
        ((ε₀ * εs) / P_s)) =
      C_raw / P_s ^ (K + 2) := by
    simp only [C_raw, pow_succ P_s (K + 1)]
    field_simp [hP_ne]
  rw [heq_C]
  exact div_le_div_of_nonneg_right (le_max_right 0 C_raw) (pow_nonneg hPs.le _)

/-- Uniform `O(P_s^{-(K+1)})` Taylor error bound for Case I (`app:QK`). -/
theorem error_bound_caseI {K : ℕ} (hK : 1 ≤ K) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {h₀ : Ω → ℂ} {hGFU : Ω → Fin K → ℂ}
    (hh : HasLaw (fun ω ↦ Option.elim' (h₀ ω) (hGFU ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Option (Fin K)) (Option (Fin K)) ℂ)) P)
    {R_hat_0 R_hat_s : ℝ} (hR₀ : 0 < R_hat_0) (hRs : 0 < R_hat_s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P_s : ℝ}, 1 ≤ P_s →
      |outageProbI hK P h₀ hGFU P_s P_s R_hat_0 R_hat_s -
        highSNRApproxI K P_s R_hat_0 R_hat_s| ≤
        C / P_s ^ (K + 1) := by
  let ε₀ := epsilon₀ R_hat_0
  let εs := epsilonS R_hat_s
  have hε₀ : 0 < ε₀ := epsilon₀_pos hR₀
  have hεs : 0 < εs := epsilonS_pos hRs
  let M₁ : ℝ := εs
  let M₃ : ℝ := ε₀ * (1 + εs)
  let C_int : ℝ := (ε₀ * εs) * ((K : ℝ) * M₁ ^ (K - 1) * (M₁ ^ 2 / 2) + M₁ ^ K * M₃)
  let C_bdry : ℝ := (K : ℝ) * εs ^ (K - 1) * (εs ^ 2 / 2) + εs ^ K * (M₃ ^ 2 / 2)
  refine ⟨max 0 (C_int + C_bdry), le_max_left 0 _, fun {P_s} hPs1 ↦ ?_⟩
  have hPs : 0 < P_s := by linarith
  let a := eta₀ P_s R_hat_0
  let b := eta₀ P_s R_hat_0 * (1 + εs)
  have ha : 0 < a := eta₀_pos hPs hR₀
  have hab : a ≤ b := le_mul_of_one_le_right ha.le (by linarith)
  rw [outageProbI_eq_integral hK hh hPs hPs hR₀ hRs]
  have happrox_split : highSNRApproxI K P_s R_hat_0 R_hat_s =
      (∫ x in Set.Ioo a b, (((eta₀ P_s R_hat_0)⁻¹ * x - 1) / P_s) ^ K) +
        (etaS P_s R_hat_s) ^ K * (1 - eta₀ P_s R_hat_0 * (1 + εs)) := by
    rw [integral_Ioo_poly_caseI K hPs hR₀ hRs]
    simp only [highSNRApproxI, etaS_def, eta₀_def, div_pow, pow_succ P_s K]
    field_simp [hPs.ne']
    ring
  rw [happrox_split]
  have hsplit_diff :
      ((∫ x in Set.Ioo a b,
          (1 - Real.exp (-((P_s * ε₀⁻¹ * x - 1) / P_s))) ^ K * Real.exp (-x)) +
        (1 - Real.exp (-etaS P_s R_hat_s)) ^ K *
          Real.exp (-(eta₀ P_s R_hat_0 * (1 + εs)))) -
      ((∫ x in Set.Ioo a b, (((eta₀ P_s R_hat_0)⁻¹ * x - 1) / P_s) ^ K) +
        (etaS P_s R_hat_s) ^ K * (1 - eta₀ P_s R_hat_0 * (1 + εs))) =
      ((∫ x in Set.Ioo a b,
          (1 - Real.exp (-((P_s * ε₀⁻¹ * x - 1) / P_s))) ^ K * Real.exp (-x)) -
        (∫ x in Set.Ioo a b, (((eta₀ P_s R_hat_0)⁻¹ * x - 1) / P_s) ^ K)) +
      ((1 - Real.exp (-etaS P_s R_hat_s)) ^ K *
          Real.exp (-(eta₀ P_s R_hat_0 * (1 + εs))) -
        (etaS P_s R_hat_s) ^ K * (1 - eta₀ P_s R_hat_0 * (1 + εs))) := by ring
  rw [hsplit_diff]
  have hf_int : IntegrableOn (fun x : ℝ ↦
      (1 - Real.exp (-((P_s * ε₀⁻¹ * x - 1) / P_s))) ^ K * Real.exp (-x)) (Set.Ioo a b) volume :=
    (by fun_prop : Continuous _).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hg_int : IntegrableOn (fun x : ℝ ↦
      (((eta₀ P_s R_hat_0)⁻¹ * x - 1) / P_s) ^ K) (Set.Ioo a b) volume :=
    (by fun_prop : Continuous _).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hpw : ∀ x ∈ Set.Ioo a b,
      |(1 - Real.exp (-((P_s * ε₀⁻¹ * x - 1) / P_s))) ^ K * Real.exp (-x) -
        (((eta₀ P_s R_hat_0)⁻¹ * x - 1) / P_s) ^ K| ≤
      ((K : ℝ) * M₁ ^ (K - 1) * (M₁ ^ 2 / 2) + M₁ ^ K * M₃) / P_s ^ (K + 1) := by
    intro x hx
    let u := ((eta₀ P_s R_hat_0)⁻¹ * x - 1) / P_s
    have hu_eq : (P_s * ε₀⁻¹ * x - 1) / P_s = u := by
      simp only [u, eta₀_def, ε₀]
      field_simp [hPs.ne', hε₀.ne']
    have hx_lo : ε₀ / P_s ≤ x := by simpa [a, eta₀_def] using hx.1.le
    have hx_hi : x ≤ ε₀ * (1 + εs) / P_s := by
      have : x < b := hx.2
      have hb_eq : b = ε₀ * (1 + εs) / P_s := by simp only [b, eta₀_def]; ring
      linarith
    have hu_nn : 0 ≤ u := by
      have h1 : (eta₀ P_s R_hat_0)⁻¹ * (ε₀ / P_s) ≤ (eta₀ P_s R_hat_0)⁻¹ * x :=
        mul_le_mul_of_nonneg_left hx_lo (inv_nonneg.mpr ha.le)
      have h2 : (eta₀ P_s R_hat_0)⁻¹ * (ε₀ / P_s) = 1 := by
        rw [eta₀_def]
        exact inv_mul_cancel₀ (div_pos hε₀ hPs).ne'
      simp only [u]; exact div_nonneg (by linarith) hPs.le
    have hu_le : u ≤ M₁ / P_s := by
      have h1 : (eta₀ P_s R_hat_0)⁻¹ * x ≤ (eta₀ P_s R_hat_0)⁻¹ * (ε₀ * (1 + εs) / P_s) :=
        mul_le_mul_of_nonneg_left hx_hi (inv_nonneg.mpr ha.le)
      have h2 : ((eta₀ P_s R_hat_0)⁻¹ * (ε₀ * (1 + εs) / P_s) - 1) / P_s = M₁ / P_s := by
        rw [eta₀_def]
        have hε₀' : epsilon₀ R_hat_0 ≠ 0 := hε₀.ne'
        simp only [M₁, ε₀, εs]
        field_simp [hε₀', hPs.ne']
        ring
      simp only [u]
      exact (div_le_div_of_nonneg_right (by linarith) hPs.le).trans (le_of_eq h2)
    have hx_nn : 0 ≤ x := ha.le.trans hx.1.le
    have hx_le : x ≤ M₃ / P_s := by simpa [M₃] using hx_hi
    rw [hu_eq]
    have hd₁_u : (K : ℝ) * (M₁ / P_s) ^ (K - 1) * (u ^ 2 / 2) ≤
        (K : ℝ) * (M₁ / P_s) ^ (K - 1) * ((M₁ / P_s) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ hu_nn hu_le 2) (by norm_num)) (by positivity)
    have htrip := abs_triple_prod_sub_le (A₁ := (1 - Real.exp (-u)) ^ K) (A₂ := 1)
      (A₃ := Real.exp (-x)) (B₁ := u ^ K) (B₂ := 1) (M₁ := (M₁ / P_s) ^ K) (M₂ := 1)
      (δ₁ := (K : ℝ) * (M₁ / P_s) ^ (K - 1) * ((M₁ / P_s) ^ 2 / 2)) (δ₂ := 0)
      (δ₃ := M₃ / P_s)
      (by rw [abs_of_nonneg (pow_nonneg (one_sub_exp_neg_nonneg hu_nn) _)]
          exact pow_le_pow_left₀ (one_sub_exp_neg_nonneg hu_nn) (one_sub_exp_neg_le.trans hu_le) _)
      (by simp)
      (by rw [abs_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_one_iff.mpr (by linarith))
      (by rw [abs_of_nonneg (pow_nonneg hu_nn _)]; exact pow_le_pow_left₀ hu_nn hu_le _)
      (by simp)
      ((abs_pow_sub_pow_le (one_sub_exp_neg_nonneg hu_nn) hu_nn
        (abs_one_sub_exp_neg_sub_le hu_nn) (one_sub_exp_neg_le.trans hu_le) hu_le K).trans hd₁_u)
      (by simp)
      ((abs_exp_neg_sub_one_le hx_nn).trans hx_le)
    simp only [mul_one, mul_zero, add_zero] at htrip
    refine htrip.trans (le_of_eq ?_)
    simp only [div_pow]
    have hP_ne : P_s ≠ 0 := hPs.ne'
    have hP_sum : P_s ^ (K - 1) * P_s ^ 2 = P_s ^ (K + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hP_sum3 : P_s ^ (K - 1) * P_s = P_s ^ K := by
      rw [← pow_succ]
      congr 1
      omega
    field_simp [hP_ne]
    rw [hP_sum, hP_sum3]
    ring
  have h1_bound := abs_setIntegral_Ioo_sub_le hab hf_int hg_int hpw
  have hba : b - a = (ε₀ * εs) / P_s := by simp only [b, a, eta₀_def]; ring
  rw [hba] at h1_bound
  have h1_P : |(∫ x in Set.Ioo a b,
      (1 - Real.exp (-((P_s * ε₀⁻¹ * x - 1) / P_s))) ^ K * Real.exp (-x)) -
      (∫ x in Set.Ioo a b, (((eta₀ P_s R_hat_0)⁻¹ * x - 1) / P_s) ^ K)| ≤
      C_int / P_s ^ (K + 1) := by
    refine h1_bound.trans ?_
    have h1_le : 1 / P_s ≤ 1 := by rw [div_le_one hPs]; exact hPs1
    have heq1 : ((K : ℝ) * M₁ ^ (K - 1) * (M₁ ^ 2 / 2) + M₁ ^ K * M₃) / P_s ^ (K + 1) *
        ((ε₀ * εs) / P_s) = (C_int / P_s ^ (K + 1)) * (1 / P_s) := by
      simp only [C_int]; ring
    rw [heq1]
    exact mul_le_of_le_one_right (by positivity) h1_le
  have hηs_nn : 0 ≤ etaS P_s R_hat_s := (etaS_pos hPs hRs).le
  have hηs_eq : etaS P_s R_hat_s = εs / P_s := etaS_def P_s R_hat_s
  have hv_eq : eta₀ P_s R_hat_0 * (1 + εs) = M₃ / P_s := by simp only [M₃, eta₀_def]; ring
  have hd₁_bdry : (K : ℝ) * (εs / P_s) ^ (K - 1) * ((etaS P_s R_hat_s) ^ 2 / 2) ≤
      (K : ℝ) * (εs / P_s) ^ (K - 1) * ((εs / P_s) ^ 2 / 2) := by
    rw [hηs_eq]
  have hd₁_b : |(1 - Real.exp (-etaS P_s R_hat_s)) ^ K - (etaS P_s R_hat_s) ^ K| ≤
      (K : ℝ) * (εs / P_s) ^ (K - 1) * ((εs / P_s) ^ 2 / 2) :=
    (abs_pow_sub_pow_le (one_sub_exp_neg_nonneg hηs_nn) hηs_nn
      (abs_one_sub_exp_neg_sub_le hηs_nn) (one_sub_exp_neg_le.trans hηs_eq.le)
      hηs_eq.le K).trans hd₁_bdry
  have hd₃_b : |Real.exp (-(eta₀ P_s R_hat_0 * (1 + εs))) -
      (1 - eta₀ P_s R_hat_0 * (1 + εs))| ≤ (M₃ / P_s) ^ 2 / 2 := by
    rw [hv_eq]
    exact abs_exp_neg_sub_one_sub_le (div_nonneg (by positivity) hPs.le)
  have h2_split : (1 - Real.exp (-etaS P_s R_hat_s)) ^ K *
      Real.exp (-(eta₀ P_s R_hat_0 * (1 + εs))) -
      (etaS P_s R_hat_s) ^ K * (1 - eta₀ P_s R_hat_0 * (1 + εs)) =
      ((1 - Real.exp (-etaS P_s R_hat_s)) ^ K - (etaS P_s R_hat_s) ^ K) *
        Real.exp (-(eta₀ P_s R_hat_0 * (1 + εs))) +
      (etaS P_s R_hat_s) ^ K *
        (Real.exp (-(eta₀ P_s R_hat_0 * (1 + εs))) -
          (1 - eta₀ P_s R_hat_0 * (1 + εs))) := by ring
  have h2_t1 : |((1 - Real.exp (-etaS P_s R_hat_s)) ^ K - (etaS P_s R_hat_s) ^ K) *
      Real.exp (-(eta₀ P_s R_hat_0 * (1 + εs)))| ≤
      (K : ℝ) * (εs / P_s) ^ (K - 1) * ((εs / P_s) ^ 2 / 2) := by
    rw [abs_mul]
    have hexp1 : |Real.exp (-(eta₀ P_s R_hat_0 * (1 + εs)))| ≤ 1 := by
      rw [abs_of_nonneg (Real.exp_pos _).le, hv_eq]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    calc
      |(1 - Real.exp (-etaS P_s R_hat_s)) ^ K - (etaS P_s R_hat_s) ^ K| *
          |Real.exp (-(eta₀ P_s R_hat_0 * (1 + εs)))| ≤
          ((K : ℝ) * (εs / P_s) ^ (K - 1) * ((εs / P_s) ^ 2 / 2)) * 1 :=
        mul_le_mul hd₁_b hexp1 (abs_nonneg _) (by positivity)
      _ = (K : ℝ) * (εs / P_s) ^ (K - 1) * ((εs / P_s) ^ 2 / 2) := mul_one _
  have h2_t2 : |(etaS P_s R_hat_s) ^ K *
      (Real.exp (-(eta₀ P_s R_hat_0 * (1 + εs))) -
        (1 - eta₀ P_s R_hat_0 * (1 + εs)))| ≤
      (εs / P_s) ^ K * ((M₃ / P_s) ^ 2 / 2) := by
    rw [abs_mul]
    have hηK : |(etaS P_s R_hat_s) ^ K| ≤ (εs / P_s) ^ K := by
      rw [abs_of_nonneg (pow_nonneg hηs_nn _), hηs_eq]
    exact mul_le_mul hηK hd₃_b (abs_nonneg _) (by positivity)
  have h2_P : |(1 - Real.exp (-etaS P_s R_hat_s)) ^ K *
      Real.exp (-(eta₀ P_s R_hat_0 * (1 + εs))) -
      (etaS P_s R_hat_s) ^ K * (1 - eta₀ P_s R_hat_0 * (1 + εs))| ≤
      C_bdry / P_s ^ (K + 1) := by
    rw [h2_split]
    refine ((abs_add_le _ _).trans (add_le_add h2_t1 h2_t2)).trans ?_
    simp only [C_bdry, div_pow]
    have hP_ne : P_s ≠ 0 := hPs.ne'
    have hP_sum : P_s ^ (K - 1) * P_s ^ 2 = P_s ^ (K + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have h1_le : 1 / P_s ≤ 1 := by rw [div_le_one hPs]; exact hPs1
    have h_t1 : (K : ℝ) * (εs ^ (K - 1) / P_s ^ (K - 1)) * (εs ^ 2 / P_s ^ 2 / 2) =
        ((K : ℝ) * εs ^ (K - 1) * (εs ^ 2 / 2)) / P_s ^ (K + 1) := by
      field_simp [hP_ne]
      exact hP_sum.symm
    have h_t2 : (εs ^ K / P_s ^ K) * (M₃ ^ 2 / P_s ^ 2 / 2) =
        (εs ^ K * (M₃ ^ 2 / 2) / P_s ^ (K + 1)) * (1 / P_s) := by
      rw [pow_succ P_s K]
      field_simp [hP_ne]
    rw [h_t1, h_t2, add_div]
    refine add_le_add le_rfl ?_
    exact mul_le_of_le_one_right (by positivity) h1_le
  refine (abs_add_le _ _).trans ((add_le_add h1_P h2_P).trans ?_)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (le_max_right 0 _) (pow_nonneg hPs.le _)

/-- Uniform `O(P_s^{-(K+2)})` Taylor error bound for Case III (`app:QKp1`). -/
theorem error_bound_caseIII (K : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {h₀ : Ω → ℂ} {hGFU : Ω → Fin K → ℂ} (hK : 1 ≤ K)
    (hh : HasLaw (fun ω ↦ Option.elim' (h₀ ω) (hGFU ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Option (Fin K)) (Option (Fin K)) ℂ)) P)
    {R_hat_0 R_hat_s : ℝ} (hR₀ : 0 < R_hat_0) (hRs : 0 < R_hat_s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P_s : ℝ}, 1 ≤ P_s →
      |outageProbIII hK P h₀ hGFU P_s P_s R_hat_0 R_hat_s -
        highSNRApproxIII K P_s R_hat_0 R_hat_s| ≤
        C / P_s ^ (K + 2) := by
  let ε₀ := epsilon₀ R_hat_0
  let εs := epsilonS R_hat_s
  have hε₀ : 0 < ε₀ := epsilon₀_pos hR₀
  have hεs : 0 < εs := epsilonS_pos hRs
  let M : ℝ := εs * (1 + ε₀)
  let C_raw : ℝ := ε₀ * ((K : ℝ) * M ^ (K - 1) * (M ^ 2 / 2) + M ^ K * (ε₀ ^ 2 / 2))
  refine ⟨max 0 C_raw, le_max_left 0 _, fun {P_s} hPs1 ↦ ?_⟩
  have hPs : 0 < P_s := by linarith
  let a := eta₀ P_s R_hat_0
  have ha : 0 < a := eta₀_pos hPs hR₀
  rw [outageProbIII_eq_integral hK hh hPs hPs hR₀ hRs, ← integral_Ioo_poly_caseIII K hPs hR₀ hRs]
  have hf_int : IntegrableOn (fun x : ℝ ↦
      (1 - Real.exp (-(etaS P_s R_hat_s * (P_s * x + 1)))) ^ K * Real.exp (-x))
      (Set.Ioo 0 a) volume :=
    (by fun_prop : Continuous _).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hg_int : IntegrableOn (fun x : ℝ ↦
      (etaS P_s R_hat_s * (P_s * x + 1)) ^ K * (1 - x)) (Set.Ioo 0 a) volume :=
    (by fun_prop : Continuous _).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hpw : ∀ x ∈ Set.Ioo 0 a,
      |(1 - Real.exp (-(etaS P_s R_hat_s * (P_s * x + 1)))) ^ K * Real.exp (-x) -
        (etaS P_s R_hat_s * (P_s * x + 1)) ^ K * (1 - x)| ≤
      ((K : ℝ) * M ^ (K - 1) * (M ^ 2 / 2) + M ^ K * (ε₀ ^ 2 / 2)) / P_s ^ (K + 1) := by
    intro x hx
    let v := etaS P_s R_hat_s * (P_s * x + 1)
    have hx_nn : 0 ≤ x := hx.1.le
    have hx_le : x ≤ ε₀ / P_s := by simpa [a, eta₀_def] using hx.2.le
    have hv_nn : 0 ≤ v := by
      have : 0 ≤ etaS P_s R_hat_s := (etaS_pos hPs hRs).le
      positivity
    have hv_le : v ≤ M / P_s := by
      have h1 : P_s * x + 1 ≤ 1 + ε₀ := by
        have : P_s * x ≤ ε₀ := (le_div_iff₀' hPs).mp hx_le
        linarith
      simp only [v, etaS_def, M]
      calc
        (εs / P_s) * (P_s * x + 1) ≤ (εs / P_s) * (1 + ε₀) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = εs * (1 + ε₀) / P_s := by ring
    have hsplit : (1 - Real.exp (-v)) ^ K * Real.exp (-x) - v ^ K * (1 - x) =
        ((1 - Real.exp (-v)) ^ K - v ^ K) * Real.exp (-x) +
          v ^ K * (Real.exp (-x) - (1 - x)) := by ring
    have hd₁_v : (K : ℝ) * (M / P_s) ^ (K - 1) * (v ^ 2 / 2) ≤
        (K : ℝ) * (M / P_s) ^ (K - 1) * ((M / P_s) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ hv_nn hv_le 2) (by norm_num)) (by positivity)
    have hd₁ : |(1 - Real.exp (-v)) ^ K - v ^ K| ≤
        (K : ℝ) * (M / P_s) ^ (K - 1) * ((M / P_s) ^ 2 / 2) :=
      (abs_pow_sub_pow_le (one_sub_exp_neg_nonneg hv_nn) hv_nn
        (abs_one_sub_exp_neg_sub_le hv_nn) (one_sub_exp_neg_le.trans hv_le) hv_le K).trans hd₁_v
    have hd₃ : |Real.exp (-x) - (1 - x)| ≤ (ε₀ / P_s) ^ 2 / 2 :=
      (abs_exp_neg_sub_one_sub_le hx_nn).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx_nn hx_le 2) (by norm_num))
    have ht1 : |((1 - Real.exp (-v)) ^ K - v ^ K) * Real.exp (-x)| ≤
        (K : ℝ) * (M / P_s) ^ (K - 1) * ((M / P_s) ^ 2 / 2) := by
      rw [abs_mul]
      have hexp1 : |Real.exp (-x)| ≤ 1 := by
        rw [abs_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by linarith)
      calc
        |(1 - Real.exp (-v)) ^ K - v ^ K| * |Real.exp (-x)| ≤
            ((K : ℝ) * (M / P_s) ^ (K - 1) * ((M / P_s) ^ 2 / 2)) * 1 :=
          mul_le_mul hd₁ hexp1 (abs_nonneg _) (by positivity)
        _ = (K : ℝ) * (M / P_s) ^ (K - 1) * ((M / P_s) ^ 2 / 2) := mul_one _
    have ht2 : |v ^ K * (Real.exp (-x) - (1 - x))| ≤
        (M / P_s) ^ K * ((ε₀ / P_s) ^ 2 / 2) := by
      rw [abs_mul]
      have hvK : |v ^ K| ≤ (M / P_s) ^ K := by
        rw [abs_of_nonneg (pow_nonneg hv_nn _)]
        exact pow_le_pow_left₀ hv_nn hv_le K
      exact mul_le_mul hvK hd₃ (abs_nonneg _) (by positivity)
    rw [hsplit]
    refine ((abs_add_le _ _).trans (add_le_add ht1 ht2)).trans ?_
    simp only [div_pow]
    have hP_ne : P_s ≠ 0 := hPs.ne'
    have hP_sum : P_s ^ (K - 1) * P_s ^ 2 = P_s ^ (K + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have h1_le : 1 / P_s ≤ 1 := by rw [div_le_one hPs]; exact hPs1
    have h_t1 : (K : ℝ) * (M ^ (K - 1) / P_s ^ (K - 1)) * (M ^ 2 / P_s ^ 2 / 2) =
        ((K : ℝ) * M ^ (K - 1) * (M ^ 2 / 2)) / P_s ^ (K + 1) := by
      field_simp [hP_ne]
      calc
        M ^ (K - 1) * M ^ 2 * P_s ^ (K + 1) =
            M ^ (K - 1) * M ^ 2 * (P_s ^ (K - 1) * P_s ^ 2) := by rw [hP_sum]
        _ = M ^ (K - 1) * P_s ^ (K - 1) * M ^ 2 * P_s ^ 2 := by ring
    have h_t2 : (M ^ K / P_s ^ K) * (ε₀ ^ 2 / P_s ^ 2 / 2) =
        (M ^ K * (ε₀ ^ 2 / 2) / P_s ^ (K + 1)) * (1 / P_s) := by
      rw [pow_succ P_s K]
      field_simp [hP_ne]
    rw [h_t1, h_t2, add_div]
    refine add_le_add le_rfl ?_
    exact mul_le_of_le_one_right (by positivity) h1_le
  have hint_bound :
      |(∫ x in Set.Ioo 0 a,
          (1 - Real.exp (-(etaS P_s R_hat_s * (P_s * x + 1)))) ^ K * Real.exp (-x)) -
        ∫ x in Set.Ioo 0 a,
          (etaS P_s R_hat_s * (P_s * x + 1)) ^ K * (1 - x)| ≤
        (((K : ℝ) * M ^ (K - 1) * (M ^ 2 / 2) + M ^ K * (ε₀ ^ 2 / 2)) / P_s ^ (K + 1)) * a := by
    simpa using abs_setIntegral_Ioo_sub_le ha.le hf_int hg_int hpw
  calc
    |(∫ x in Set.Ioo 0 (eta₀ P_s R_hat_0),
        (1 - Real.exp (-(etaS P_s R_hat_s * (P_s * x + 1)))) ^ K * Real.exp (-x)) -
      ∫ x in Set.Ioo 0 (eta₀ P_s R_hat_0),
        (etaS P_s R_hat_s * (P_s * x + 1)) ^ K * (1 - x)| ≤
      (((K : ℝ) * M ^ (K - 1) * (M ^ 2 / 2) + M ^ K * (ε₀ ^ 2 / 2)) / P_s ^ (K + 1)) * a :=
    hint_bound
  _ = C_raw / P_s ^ (K + 2) := by
    simp only [C_raw, a, eta₀_def]
    rw [pow_succ P_s (K + 1)]
    field_simp [hPs.ne']
    ring
  _ ≤ max 0 C_raw / P_s ^ (K + 2) :=
    div_le_div_of_nonneg_right (le_max_right 0 _) (pow_nonneg hPs.le _)

end HighSNRErrorBounds

end arxiv_2208_07155

end Papers
