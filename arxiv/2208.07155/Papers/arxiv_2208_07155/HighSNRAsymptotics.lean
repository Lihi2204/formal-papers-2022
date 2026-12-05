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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2208_07155.HighSNRApproximation

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# High-SNR Asymptotic Outage Theorems, Diversity Gain, and Admission Symmetry (`arXiv:2208.07155v1`)

This module formalizes Theorem 2 (`eq:Pout_app`), Corollary 1, the asymptotic part of Corollary 2,
Remark 7 (full multiuser diversity gain `K` with zero outage floor), and Remark 1 (equal GFU
admission probability `1 / K`) of Hongwu Liu, Kyeong Jin Kim, Theodoros A. Tsiftsis, Bruno
Clerckx, Kyung Sup Kwak, and H. Vincent Poor, *"Cognitive Radio-Inspired Rate-Splitting Multiple
Access for Semi-Grant-Free Transmissions"* (`arXiv:2208.07155v1`), together with compiling
counterexamples for the two algebraic omissions in `eq:Pout_app` and `app:QKm1`.

## Main declarations
* `theorem_two_high_snr_approx` — Theorem 2 (`eq:Pout_app`), proving that for `K ≥ 2` and equal
  SNR `P_0 = P_s → ∞`, `P_out(P_s, P_s) - outageProbHighSNRApprox K P_s R_hat_0 R_hat_s =
  O(P_s^{-(K + 1)})`.
* `corollary_one_high_snr`, `corollary_one_diversity_gain` — Corollary 1 (`P_out ~ ε_s^K / P_s^K`)
  and full multiuser diversity gain `K` (Remark 7) for `K ≥ 2`.
* `corollary_two_high_snr` — Corollary 2 high-SNR asymptotic `P_out ~ ε_s P_s^{-1}` and diversity
  gain `1` for `K = 1`.
* `equal_admission_probability` — Remark 1 symmetry: every GFU `i : Fin K` is admitted with
  probability `1 / K`.
* `erratum_theorem_two_missing_epsilon0_sq_counterexample`,
  `erratum_theorem_two_k3_missing_sum_counterexample` — compiling counterexamples verifying the
  two algebraic omissions in `eq:Pout_app` and `app:QKm1` documented in
  `README.md#formalization-notes`.

## Source correspondence
* `SGF_NOMA_RS_v4.2_-_Arxiv.tex` §II-B (Remark 1), §III (Theorem 2, Eq. (31) `eq:Pout_app`,
  Corollary 1, Corollary 2 asymptotic part, Remark 7), and Appendix B (`app:QKm1`).
* Formalization repairs (documented in `README.md#formalization-notes`): restores the omitted outer
  summation `∑_{k=1}^{K-2}` on `app:Qk` in Theorem 2, Eq. (31) (`eq:Pout_app`, line 486), and
  restores the omitted `ε_0^2` factor in the second term of `app:QKm1` (line 860) and Eq. (31)
  (`eq:Pout_app`, line 492).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Topology

namespace Papers.arxiv_2208_07155

section MainAsymptoticTheorems

/-- Helper splitting `∑ k : Fin K, f k` into `k = 0`, `1 ≤ k ≤ K - 2`, and `k = K - 1`
for `K ≥ 2`. -/
private lemma sum_fin_split_ends' {K : ℕ} (hK : 2 ≤ K) (f : Fin K → ℝ) :
    (∑ k : Fin K, f k) =
      f ⟨0, by omega⟩ +
        (∑ k ∈ Finset.Icc 1 (K - 2), if hk : k < K then f ⟨k, hk⟩ else 0) +
        f ⟨K - 1, by omega⟩ := by
  have h1 : (∑ k : Fin K, f k) =
      ∑ i ∈ Finset.range K, if hi : i < K then f ⟨i, hi⟩ else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ if hi : i < K then f ⟨i, hi⟩ else 0)]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    simp [k.isLt]
  rw [h1]
  have hrange : Finset.range K = insert 0 (insert (K - 1) (Finset.Icc 1 (K - 2))) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnot0 : (0 : ℕ) ∉ insert (K - 1) (Finset.Icc 1 (K - 2)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hnotK1 : K - 1 ∉ Finset.Icc 1 (K - 2) := by
    simp only [Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert hnot0, Finset.sum_insert hnotK1]
  have h0 : (if hi : 0 < K then f ⟨0, hi⟩ else 0) = f ⟨0, by omega⟩ := by
    simp [show 0 < K by omega]
  have hK1 : (if hi : K - 1 < K then f ⟨K - 1, hi⟩ else 0) = f ⟨K - 1, by omega⟩ := by
    simp [show K - 1 < K by omega]
  rw [h0, hK1]
  ring

/-- **Theorem 2** (`eq:Pout_app` of `arXiv:2208.07155v1`, repaired): for `K ≥ 2` i.i.d. Rayleigh
fading GFUs and equal transmit SNR `P_0 = P_s`, the exact outage probability `P_out(P_s, P_s)` is
approximated in the high-SNR regime (`P_s → ∞`) by `outageProbHighSNRApprox K P_s R_hat_0 R_hat_s`
with uniform `O(P_s^{-(K + 1)})` remainder bound (`o(P_s^{-K})`). -/
theorem theorem_two_high_snr_approx {K : ℕ} (hK : 2 ≤ K) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {h₀ : Ω → ℂ} {hGFU : Ω → Fin K → ℂ}
    (hh : HasLaw (fun ω ↦ Option.elim' (h₀ ω) (hGFU ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Option (Fin K)) (Option (Fin K)) ℂ)) P)
    {R_hat_0 R_hat_s : ℝ} (hR₀ : 0 < R_hat_0) (hRs : 0 < R_hat_s) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ {P_s : ℝ}, 1 ≤ P_s →
      |outageProb (by omega : 1 ≤ K) P h₀ hGFU P_s P_s R_hat_0 R_hat_s -
        outageProbHighSNRApprox K P_s R_hat_0 R_hat_s| ≤ C / P_s ^ (K + 1)) ∧
    ((fun P_s : ℝ ↦
        outageProb (by omega : 1 ≤ K) P h₀ hGFU P_s P_s R_hat_0 R_hat_s -
          outageProbHighSNRApprox K P_s R_hat_0 R_hat_s)
      =O[atTop] (fun P_s : ℝ ↦ 1 / P_s ^ (K + 1))) := by
  have hpart_ex : ∀ k : Fin K, ∃ C : ℝ, 0 ≤ C ∧ ∀ {P_s : ℝ}, 1 ≤ P_s →
      |outageProbIIPart P h₀ hGFU P_s P_s R_hat_0 R_hat_s k -
        (Nat.choose K k.1 : ℝ) *
          (∫ x in Set.Ioo (eta₀ P_s R_hat_0) (eta₀ P_s R_hat_0 * (1 + epsilonS R_hat_s)),
            ((1 + epsilon₀ R_hat_0) * (1 + epsilonS R_hat_s) / P_s -
              ((epsilon₀ R_hat_0)⁻¹ + 1) * x) ^ (K - k.1) *
            ((epsilon₀ R_hat_0)⁻¹ * x - P_s⁻¹) ^ k.1)| ≤
        C / P_s ^ (K + 2) := fun k ↦ error_bound_caseIIPart hh hR₀ hRs k
  choose C_II hC_II_nn hC_II using hpart_ex
  obtain ⟨C_I, hC_I_nn, hC_I⟩ := error_bound_caseI (by omega : 1 ≤ K) hh hR₀ hRs
  obtain ⟨C_III, hC_III_nn, hC_III⟩ := error_bound_caseIII K (by omega : 1 ≤ K) hh hR₀ hRs
  let C_tot : ℝ := (∑ k : Fin K, C_II k) + C_I + C_III
  have hC_tot_nn : 0 ≤ C_tot :=
    add_nonneg (add_nonneg (Finset.sum_nonneg (fun k _ ↦ hC_II_nn k)) hC_I_nn) hC_III_nn
  have hbound : ∀ {P_s : ℝ}, 1 ≤ P_s →
      |outageProb (by omega : 1 ≤ K) P h₀ hGFU P_s P_s R_hat_0 R_hat_s -
        outageProbHighSNRApprox K P_s R_hat_0 R_hat_s| ≤ C_tot / P_s ^ (K + 1) := by
    intro P_s hPs1
    have hPs : 0 < P_s := by linarith
    have h1_le : 1 / P_s ≤ 1 := by rw [div_le_one hPs]; exact hPs1
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hK1 : ((K : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ K := by exact_mod_cast hK
      linarith
    have hII_poly_eq : ∀ k : Fin K,
        (Nat.choose K k.1 : ℝ) *
          (∫ x in Set.Ioo (eta₀ P_s R_hat_0) (eta₀ P_s R_hat_0 * (1 + epsilonS R_hat_s)),
            ((1 + epsilon₀ R_hat_0) * (1 + epsilonS R_hat_s) / P_s -
              ((epsilon₀ R_hat_0)⁻¹ + 1) * x) ^ (K - k.1) *
            ((epsilon₀ R_hat_0)⁻¹ * x - P_s⁻¹) ^ k.1) =
        highSNRApproxIIk K k.1 P_s R_hat_0 R_hat_s := by
      intro k
      rw [← phiK_eq_choose k.isLt.le, integral_Ioo_poly_caseIIk k.isLt.le hPs hR₀ hRs]
    have hII_sum_eq :
        (∑ k : Fin K, highSNRApproxIIk K k.1 P_s R_hat_0 R_hat_s) =
        highSNRApproxIIZero K P_s R_hat_0 R_hat_s +
          (∑ k ∈ Finset.Icc 1 (K - 2), highSNRApproxIIk K k P_s R_hat_0 R_hat_s) +
          highSNRApproxIIKSubOne K P_s R_hat_0 R_hat_s := by
      rw [sum_fin_split_ends' hK (fun k : Fin K ↦ highSNRApproxIIk K k.1 P_s R_hat_0 R_hat_s)]
      have h0 : highSNRApproxIIk K 0 P_s R_hat_0 R_hat_s =
          highSNRApproxIIZero K P_s R_hat_0 R_hat_s := by
        rw [← integral_Ioo_poly_caseIIk (Nat.zero_le K) hPs hR₀ hRs,
          ← integral_Ioo_poly_caseIIZero hK hPs hR₀ hRs]
        simp only [Nat.sub_zero, pow_zero, mul_one, phiK_eq_choose (Nat.zero_le K),
          Nat.choose_zero_right, Nat.cast_one, one_mul, phiZero_eq hK,
          div_self (mul_ne_zero hK0 hK1)]
      have hK_1 : highSNRApproxIIk K (K - 1) P_s R_hat_0 R_hat_s =
          highSNRApproxIIKSubOne K P_s R_hat_0 R_hat_s := by
        rw [← integral_Ioo_poly_caseIIk (Nat.sub_le K 1) hPs hR₀ hRs,
          ← integral_Ioo_poly_caseIIKSubOne hK hPs hR₀ hRs]
        have hsub : K - (K - 1) = 1 := by omega
        have hchoose : (Nat.choose K (K - 1) : ℝ) = (K : ℝ) := by
          have hc : Nat.choose K (K - 1) = K := by
            rw [← Nat.choose_symm (by omega : K - 1 ≤ K), hsub, Nat.choose_one_right]
          exact_mod_cast hc
        simp only [hsub, pow_one, phiK_eq_choose (Nat.sub_le K 1), hchoose, phiZero_eq hK,
          mul_div_cancel_right₀ _ hK1]
      have hmid : (∑ k ∈ Finset.Icc 1 (K - 2),
          if hk : k < K then highSNRApproxIIk K k P_s R_hat_0 R_hat_s else 0) =
          ∑ k ∈ Finset.Icc 1 (K - 2), highSNRApproxIIk K k P_s R_hat_0 R_hat_s := by
        refine Finset.sum_congr rfl (fun k hk ↦ ?_)
        have hlt : k < K := by have := (Finset.mem_Icc.mp hk).2; omega
        simp [hlt]
      rw [h0, hK_1, hmid]
    rw [outageProb_eq_sum (by omega : 1 ≤ K) hh hPs, outageProbII_def, outageProbHighSNRApprox_def,
      ← hII_sum_eq]
    have hrearr :
        (outageProbI (by omega : 1 ≤ K) P h₀ hGFU P_s P_s R_hat_0 R_hat_s +
          (∑ k : Fin K, outageProbIIPart P h₀ hGFU P_s P_s R_hat_0 R_hat_s k) +
          outageProbIII (by omega : 1 ≤ K) P h₀ hGFU P_s P_s R_hat_0 R_hat_s) -
        ((∑ k : Fin K, highSNRApproxIIk K k.1 P_s R_hat_0 R_hat_s) +
          highSNRApproxI K P_s R_hat_0 R_hat_s +
          highSNRApproxIII K P_s R_hat_0 R_hat_s) =
        (∑ k : Fin K, (outageProbIIPart P h₀ hGFU P_s P_s R_hat_0 R_hat_s k -
          highSNRApproxIIk K k.1 P_s R_hat_0 R_hat_s)) +
        (outageProbI (by omega : 1 ≤ K) P h₀ hGFU P_s P_s R_hat_0 R_hat_s -
          highSNRApproxI K P_s R_hat_0 R_hat_s) +
        (outageProbIII (by omega : 1 ≤ K) P h₀ hGFU P_s P_s R_hat_0 R_hat_s -
          highSNRApproxIII K P_s R_hat_0 R_hat_s) := by
      rw [Finset.sum_sub_distrib]
      ring
    rw [hrearr]
    have hII_bound :
        |∑ k : Fin K, (outageProbIIPart P h₀ hGFU P_s P_s R_hat_0 R_hat_s k -
          highSNRApproxIIk K k.1 P_s R_hat_0 R_hat_s)| ≤
        (∑ k : Fin K, C_II k) / P_s ^ (K + 1) := by
      calc
        |∑ k : Fin K, (outageProbIIPart P h₀ hGFU P_s P_s R_hat_0 R_hat_s k -
            highSNRApproxIIk K k.1 P_s R_hat_0 R_hat_s)| ≤
            ∑ k : Fin K, |outageProbIIPart P h₀ hGFU P_s P_s R_hat_0 R_hat_s k -
              highSNRApproxIIk K k.1 P_s R_hat_0 R_hat_s| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin K, C_II k / P_s ^ (K + 2) := by
            refine Finset.sum_le_sum (fun k _ ↦ ?_)
            rw [← hII_poly_eq k]
            exact hC_II k hPs1
        _ = ((∑ k : Fin K, C_II k) / P_s ^ (K + 1)) * (1 / P_s) := by
            rw [← Finset.sum_div, pow_succ P_s (K + 1)]
            ring
        _ ≤ (∑ k : Fin K, C_II k) / P_s ^ (K + 1) :=
            mul_le_of_le_one_right
              (div_nonneg (Finset.sum_nonneg (fun k _ ↦ hC_II_nn k)) (pow_nonneg hPs.le _)) h1_le
    have hIII_bound :
        |outageProbIII (by omega : 1 ≤ K) P h₀ hGFU P_s P_s R_hat_0 R_hat_s -
          highSNRApproxIII K P_s R_hat_0 R_hat_s| ≤
        C_III / P_s ^ (K + 1) := by
      calc
        |outageProbIII (by omega : 1 ≤ K) P h₀ hGFU P_s P_s R_hat_0 R_hat_s -
            highSNRApproxIII K P_s R_hat_0 R_hat_s| ≤ C_III / P_s ^ (K + 2) := hC_III hPs1
        _ = (C_III / P_s ^ (K + 1)) * (1 / P_s) := by rw [pow_succ P_s (K + 1)]; ring
        _ ≤ C_III / P_s ^ (K + 1) :=
            mul_le_of_le_one_right (div_nonneg hC_III_nn (pow_nonneg hPs.le _)) h1_le
    calc
      |(∑ k : Fin K, (outageProbIIPart P h₀ hGFU P_s P_s R_hat_0 R_hat_s k -
            highSNRApproxIIk K k.1 P_s R_hat_0 R_hat_s)) +
          (outageProbI (by omega : 1 ≤ K) P h₀ hGFU P_s P_s R_hat_0 R_hat_s -
            highSNRApproxI K P_s R_hat_0 R_hat_s) +
          (outageProbIII (by omega : 1 ≤ K) P h₀ hGFU P_s P_s R_hat_0 R_hat_s -
            highSNRApproxIII K P_s R_hat_0 R_hat_s)| ≤
          (∑ k : Fin K, C_II k) / P_s ^ (K + 1) + C_I / P_s ^ (K + 1) +
            C_III / P_s ^ (K + 1) :=
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
          (add_le_add (add_le_add hII_bound (hC_I hPs1)) hIII_bound)
      _ = C_tot / P_s ^ (K + 1) := by simp only [C_tot]; ring
  refine ⟨⟨C_tot, hC_tot_nn, hbound⟩, ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨C_tot, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with P_s hPs1
  have hPs : 0 < P_s := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg zero_le_one (pow_nonneg hPs.le _)), mul_one_div]
  exact hbound hPs1

/-- **Corollary 1 (leading asymptotic)** of `arXiv:2208.07155v1`: for `K ≥ 2`, the admitted GFU's
outage probability satisfies `P_out(P_s, P_s) - ε_s^K / P_s^K = O(P_s^{-(K + 1)})`, and hence
`P_s^K * P_out(P_s, P_s) → ε_s^K` as `P_s → ∞`. -/
theorem corollary_one_high_snr {K : ℕ} (hK : 2 ≤ K) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {h₀ : Ω → ℂ} {hGFU : Ω → Fin K → ℂ}
    (hh : HasLaw (fun ω ↦ Option.elim' (h₀ ω) (hGFU ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Option (Fin K)) (Option (Fin K)) ℂ)) P)
    {R_hat_0 R_hat_s : ℝ} (hR₀ : 0 < R_hat_0) (hRs : 0 < R_hat_s) :
    ((fun P_s : ℝ ↦
        outageProb (by omega : 1 ≤ K) P h₀ hGFU P_s P_s R_hat_0 R_hat_s -
          epsilonS R_hat_s ^ K / P_s ^ K)
      =O[atTop] (fun P_s : ℝ ↦ 1 / P_s ^ (K + 1))) ∧
    Tendsto (fun P_s : ℝ ↦
        P_s ^ K * outageProb (by omega : 1 ≤ K) P h₀ hGFU P_s P_s R_hat_0 R_hat_s)
      atTop (nhds (epsilonS R_hat_s ^ K)) := by
  obtain ⟨⟨C₂, hC₂_nn, hbound₂⟩, _⟩ := theorem_two_high_snr_approx hK hh hR₀ hRs
  let ε₀ := epsilon₀ R_hat_0
  let εs := epsilonS R_hat_s
  let C_sub : ℝ :=
    |highSNRApproxIIZero K 1 R_hat_0 R_hat_s| +
      (∑ k ∈ Finset.Icc 1 (K - 2), |highSNRApproxIIk K k 1 R_hat_0 R_hat_s|) +
      |highSNRApproxIIKSubOne K 1 R_hat_0 R_hat_s| +
      |(ε₀ * εs ^ (K + 1)) / ((K : ℝ) + 1) - ε₀ * εs ^ K * (1 + εs)| +
      |(εs ^ K * ((1 + ε₀) ^ (K + 1) - 1)) / ((K : ℝ) + 1)| +
      |(εs ^ K * ((ε₀ * ((K : ℝ) + 1) - 1) * (1 + ε₀) ^ (K + 1) + 1)) /
        (((K : ℝ) + 2) * ((K : ℝ) + 1))|
  have hsub_bound : ∀ {P_s : ℝ}, 1 ≤ P_s →
      |outageProbHighSNRApprox K P_s R_hat_0 R_hat_s - εs ^ K / P_s ^ K| ≤
        C_sub / P_s ^ (K + 1) := by
    intro P_s hPs1
    have hPs : 0 < P_s := by linarith
    have h1_le : 1 / P_s ≤ 1 := by rw [div_le_one hPs]; exact hPs1
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hK1 : ((K : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ K := by exact_mod_cast hK
      linarith
    have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hK2_pos : (0 : ℝ) < (K : ℝ) + 2 := by positivity
    have hscale_II0 : highSNRApproxIIZero K P_s R_hat_0 R_hat_s =
        highSNRApproxIIZero K 1 R_hat_0 R_hat_s / P_s ^ (K + 1) := by
      simp only [highSNRApproxIIZero_def, one_pow, one_mul]
      field_simp [hPs.ne', hK0, hK1]
    have hscale_IIk : ∀ k : ℕ, highSNRApproxIIk K k P_s R_hat_0 R_hat_s =
        highSNRApproxIIk K k 1 R_hat_0 R_hat_s / P_s ^ (K + 1) := by
      intro k
      simp only [highSNRApproxIIk_def, one_pow, div_one]
      ring
    have hscale_IIK1 : highSNRApproxIIKSubOne K P_s R_hat_0 R_hat_s =
        highSNRApproxIIKSubOne K 1 R_hat_0 R_hat_s / P_s ^ (K + 1) := by
      simp only [highSNRApproxIIKSubOne_def, one_pow, one_mul]
      field_simp [hPs.ne', hK0, hK1, hK1_pos.ne']
    have hdiff_eq : outageProbHighSNRApprox K P_s R_hat_0 R_hat_s - εs ^ K / P_s ^ K =
        highSNRApproxIIZero K 1 R_hat_0 R_hat_s / P_s ^ (K + 1) +
          (∑ k ∈ Finset.Icc 1 (K - 2), highSNRApproxIIk K k 1 R_hat_0 R_hat_s) / P_s ^ (K + 1) +
          highSNRApproxIIKSubOne K 1 R_hat_0 R_hat_s / P_s ^ (K + 1) +
          ((ε₀ * εs ^ (K + 1)) / ((K : ℝ) + 1) - ε₀ * εs ^ K * (1 + εs)) / P_s ^ (K + 1) +
          ((εs ^ K * ((1 + ε₀) ^ (K + 1) - 1)) / ((K : ℝ) + 1)) / P_s ^ (K + 1) -
          (((εs ^ K * ((ε₀ * ((K : ℝ) + 1) - 1) * (1 + ε₀) ^ (K + 1) + 1)) /
            (((K : ℝ) + 2) * ((K : ℝ) + 1))) / P_s ^ (K + 1)) * (1 / P_s) := by
      simp only [outageProbHighSNRApprox_def, hscale_II0, hscale_IIk, hscale_IIK1, ← Finset.sum_div,
        highSNRApproxI_def, highSNRApproxIII_def]
      field_simp [hPs.ne', hK1_pos.ne', hK2_pos.ne']
      ring
    rw [hdiff_eq]
    have hp_pos : 0 < P_s ^ (K + 1) := pow_pos hPs _
    have htri5 :
        |highSNRApproxIIZero K 1 R_hat_0 R_hat_s / P_s ^ (K + 1) +
          (∑ k ∈ Finset.Icc 1 (K - 2), highSNRApproxIIk K k 1 R_hat_0 R_hat_s) / P_s ^ (K + 1) +
          highSNRApproxIIKSubOne K 1 R_hat_0 R_hat_s / P_s ^ (K + 1) +
          ((ε₀ * εs ^ (K + 1)) / ((K : ℝ) + 1) - ε₀ * εs ^ K * (1 + εs)) / P_s ^ (K + 1) +
          ((εs ^ K * ((1 + ε₀) ^ (K + 1) - 1)) / ((K : ℝ) + 1)) / P_s ^ (K + 1) -
          (((εs ^ K * ((ε₀ * ((K : ℝ) + 1) - 1) * (1 + ε₀) ^ (K + 1) + 1)) /
            (((K : ℝ) + 2) * ((K : ℝ) + 1))) / P_s ^ (K + 1)) * (1 / P_s)| ≤
        |highSNRApproxIIZero K 1 R_hat_0 R_hat_s| / P_s ^ (K + 1) +
          |∑ k ∈ Finset.Icc 1 (K - 2), highSNRApproxIIk K k 1 R_hat_0 R_hat_s| / P_s ^ (K + 1) +
          |highSNRApproxIIKSubOne K 1 R_hat_0 R_hat_s| / P_s ^ (K + 1) +
          |(ε₀ * εs ^ (K + 1)) / ((K : ℝ) + 1) - ε₀ * εs ^ K * (1 + εs)| / P_s ^ (K + 1) +
          |(εs ^ K * ((1 + ε₀) ^ (K + 1) - 1)) / ((K : ℝ) + 1)| / P_s ^ (K + 1) +
          (|(εs ^ K * ((ε₀ * ((K : ℝ) + 1) - 1) * (1 + ε₀) ^ (K + 1) + 1)) /
            (((K : ℝ) + 2) * ((K : ℝ) + 1))| / P_s ^ (K + 1)) * (1 / P_s) := by
      have s1 := abs_add_le
        (highSNRApproxIIZero K 1 R_hat_0 R_hat_s / P_s ^ (K + 1) +
          (∑ k ∈ Finset.Icc 1 (K - 2), highSNRApproxIIk K k 1 R_hat_0 R_hat_s) / P_s ^ (K + 1) +
          highSNRApproxIIKSubOne K 1 R_hat_0 R_hat_s / P_s ^ (K + 1) +
          ((ε₀ * εs ^ (K + 1)) / ((K : ℝ) + 1) - ε₀ * εs ^ K * (1 + εs)) / P_s ^ (K + 1) +
          ((εs ^ K * ((1 + ε₀) ^ (K + 1) - 1)) / ((K : ℝ) + 1)) / P_s ^ (K + 1))
        (-((((εs ^ K * ((ε₀ * ((K : ℝ) + 1) - 1) * (1 + ε₀) ^ (K + 1) + 1)) /
          (((K : ℝ) + 2) * ((K : ℝ) + 1))) / P_s ^ (K + 1)) * (1 / P_s)))
      have s2 := abs_add_le
        (highSNRApproxIIZero K 1 R_hat_0 R_hat_s / P_s ^ (K + 1) +
          (∑ k ∈ Finset.Icc 1 (K - 2), highSNRApproxIIk K k 1 R_hat_0 R_hat_s) / P_s ^ (K + 1) +
          highSNRApproxIIKSubOne K 1 R_hat_0 R_hat_s / P_s ^ (K + 1) +
          ((ε₀ * εs ^ (K + 1)) / ((K : ℝ) + 1) - ε₀ * εs ^ K * (1 + εs)) / P_s ^ (K + 1))
        (((εs ^ K * ((1 + ε₀) ^ (K + 1) - 1)) / ((K : ℝ) + 1)) / P_s ^ (K + 1))
      have s3 := abs_add_le
        (highSNRApproxIIZero K 1 R_hat_0 R_hat_s / P_s ^ (K + 1) +
          (∑ k ∈ Finset.Icc 1 (K - 2), highSNRApproxIIk K k 1 R_hat_0 R_hat_s) / P_s ^ (K + 1) +
          highSNRApproxIIKSubOne K 1 R_hat_0 R_hat_s / P_s ^ (K + 1))
        (((ε₀ * εs ^ (K + 1)) / ((K : ℝ) + 1) - ε₀ * εs ^ K * (1 + εs)) / P_s ^ (K + 1))
      have s4 := abs_add_le
        (highSNRApproxIIZero K 1 R_hat_0 R_hat_s / P_s ^ (K + 1) +
          (∑ k ∈ Finset.Icc 1 (K - 2), highSNRApproxIIk K k 1 R_hat_0 R_hat_s) / P_s ^ (K + 1))
        (highSNRApproxIIKSubOne K 1 R_hat_0 R_hat_s / P_s ^ (K + 1))
      have s5 := abs_add_le
        (highSNRApproxIIZero K 1 R_hat_0 R_hat_s / P_s ^ (K + 1))
        ((∑ k ∈ Finset.Icc 1 (K - 2), highSNRApproxIIk K k 1 R_hat_0 R_hat_s) / P_s ^ (K + 1))
      rw [← sub_eq_add_neg, abs_neg, abs_mul] at s1
      simp only [abs_div _ (P_s ^ (K + 1)), abs_of_pos hp_pos,
        abs_of_pos (div_pos zero_lt_one hPs)] at s1 s2 s3 s4 s5
      linarith
    have hsum_abs : |∑ k ∈ Finset.Icc 1 (K - 2), highSNRApproxIIk K k 1 R_hat_0 R_hat_s| ≤
        ∑ k ∈ Finset.Icc 1 (K - 2), |highSNRApproxIIk K k 1 R_hat_0 R_hat_s| :=
      Finset.abs_sum_le_sum_abs _ _
    have hdiv_sum : |∑ k ∈ Finset.Icc 1 (K - 2), highSNRApproxIIk K k 1 R_hat_0 R_hat_s| /
        P_s ^ (K + 1) ≤
        (∑ k ∈ Finset.Icc 1 (K - 2), |highSNRApproxIIk K k 1 R_hat_0 R_hat_s|) /
          P_s ^ (K + 1) :=
      div_le_div_of_nonneg_right hsum_abs hp_pos.le
    have hlast : (|(εs ^ K * ((ε₀ * ((K : ℝ) + 1) - 1) * (1 + ε₀) ^ (K + 1) + 1)) /
        (((K : ℝ) + 2) * ((K : ℝ) + 1))| / P_s ^ (K + 1)) * (1 / P_s) ≤
        |(εs ^ K * ((ε₀ * ((K : ℝ) + 1) - 1) * (1 + ε₀) ^ (K + 1) + 1)) /
          (((K : ℝ) + 2) * ((K : ℝ) + 1))| / P_s ^ (K + 1) :=
      mul_le_of_le_one_right (by positivity) h1_le
    simp only [C_sub]
    have hadd : (|highSNRApproxIIZero K 1 R_hat_0 R_hat_s| +
        (∑ k ∈ Finset.Icc 1 (K - 2), |highSNRApproxIIk K k 1 R_hat_0 R_hat_s|) +
        |highSNRApproxIIKSubOne K 1 R_hat_0 R_hat_s| +
        |(ε₀ * εs ^ (K + 1)) / ((K : ℝ) + 1) - ε₀ * εs ^ K * (1 + εs)| +
        |(εs ^ K * ((1 + ε₀) ^ (K + 1) - 1)) / ((K : ℝ) + 1)| +
        |(εs ^ K * ((ε₀ * ((K : ℝ) + 1) - 1) * (1 + ε₀) ^ (K + 1) + 1)) /
          (((K : ℝ) + 2) * ((K : ℝ) + 1))|) / P_s ^ (K + 1) =
        |highSNRApproxIIZero K 1 R_hat_0 R_hat_s| / P_s ^ (K + 1) +
        (∑ k ∈ Finset.Icc 1 (K - 2), |highSNRApproxIIk K k 1 R_hat_0 R_hat_s|) / P_s ^ (K + 1) +
        |highSNRApproxIIKSubOne K 1 R_hat_0 R_hat_s| / P_s ^ (K + 1) +
        |(ε₀ * εs ^ (K + 1)) / ((K : ℝ) + 1) - ε₀ * εs ^ K * (1 + εs)| / P_s ^ (K + 1) +
        |(εs ^ K * ((1 + ε₀) ^ (K + 1) - 1)) / ((K : ℝ) + 1)| / P_s ^ (K + 1) +
        |(εs ^ K * ((ε₀ * ((K : ℝ) + 1) - 1) * (1 + ε₀) ^ (K + 1) + 1)) /
          (((K : ℝ) + 2) * ((K : ℝ) + 1))| / P_s ^ (K + 1) := by ring
    linarith
  have htot_bound : ∀ {P_s : ℝ}, 1 ≤ P_s →
      |outageProb (by omega : 1 ≤ K) P h₀ hGFU P_s P_s R_hat_0 R_hat_s - εs ^ K / P_s ^ K| ≤
        (C₂ + C_sub) / P_s ^ (K + 1) := by
    intro P_s hPs1
    have hsplit :
        outageProb (by omega : 1 ≤ K) P h₀ hGFU P_s P_s R_hat_0 R_hat_s - εs ^ K / P_s ^ K =
        (outageProb (by omega : 1 ≤ K) P h₀ hGFU P_s P_s R_hat_0 R_hat_s -
          outageProbHighSNRApprox K P_s R_hat_0 R_hat_s) +
        (outageProbHighSNRApprox K P_s R_hat_0 R_hat_s - εs ^ K / P_s ^ K) := by ring
    rw [hsplit, add_div]
    exact (abs_add_le _ _).trans (add_le_add (hbound₂ hPs1) (hsub_bound hPs1))
  refine ⟨?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨C₂ + C_sub, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with P_s hPs1
    have hPs : 0 < P_s := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg zero_le_one (pow_nonneg hPs.le _)), mul_one_div]
    exact htot_bound hPs1
  · have hlim_zero : Tendsto (fun P_s : ℝ ↦ (C₂ + C_sub) / P_s) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hlim_neg : Tendsto (fun P_s : ℝ ↦ -((C₂ + C_sub) / P_s)) atTop (nhds 0) := by
      simpa using hlim_zero.neg
    have hbound_prod : ∀ᶠ P_s : ℝ in atTop,
        -((C₂ + C_sub) / P_s) ≤
          P_s ^ K * outageProb (by omega : 1 ≤ K) P h₀ hGFU P_s P_s R_hat_0 R_hat_s - εs ^ K ∧
        P_s ^ K * outageProb (by omega : 1 ≤ K) P h₀ hGFU P_s P_s R_hat_0 R_hat_s - εs ^ K ≤
          (C₂ + C_sub) / P_s := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with P_s hPs1
      have hPs : 0 < P_s := by linarith
      have hPsK : 0 < P_s ^ K := pow_pos hPs K
      have habs := htot_bound hPs1
      rw [abs_le] at habs
      have hmul1 := mul_le_mul_of_nonneg_left habs.1 hPsK.le
      have hmul2 := mul_le_mul_of_nonneg_left habs.2 hPsK.le
      have hPsK_ne : P_s ^ K ≠ 0 := hPsK.ne'
      have hPs_ne : P_s ≠ 0 := hPs.ne'
      have heq_mid : P_s ^ K *
          (outageProb (by omega : 1 ≤ K) P h₀ hGFU P_s P_s R_hat_0 R_hat_s - εs ^ K / P_s ^ K) =
          P_s ^ K * outageProb (by omega : 1 ≤ K) P h₀ hGFU P_s P_s R_hat_0 R_hat_s - εs ^ K := by
        rw [mul_sub, mul_div_cancel₀ _ hPsK_ne]
      have heq_side : P_s ^ K * ((C₂ + C_sub) / P_s ^ (K + 1)) = (C₂ + C_sub) / P_s := by
        rw [pow_succ P_s K]
        field_simp [hPsK_ne, hPs_ne]
      rw [heq_mid, mul_neg, heq_side] at hmul1
      rw [heq_mid, heq_side] at hmul2
      exact ⟨hmul1, hmul2⟩
    have hdiff_lim := tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_neg hlim_zero
      (hbound_prod.mono fun _ h ↦ h.1) (hbound_prod.mono fun _ h ↦ h.2)
    simpa using hdiff_lim.add_const (εs ^ K)

private lemma diversity_gain_of_tendsto_pow_mul {d : ℕ} {f : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hlim : Tendsto (fun P_s : ℝ ↦ P_s ^ d * f P_s) atTop (nhds L)) :
    Tendsto (fun P_s : ℝ ↦ -Real.log (f P_s) / Real.log P_s) atTop (nhds (d : ℝ)) := by
  have hlog_lim : Tendsto (fun P_s : ℝ ↦ Real.log (P_s ^ d * f P_s)) atTop (nhds (Real.log L)) :=
    (Real.continuousAt_log hL.ne').tendsto.comp hlim
  have hdiv_lim :
      Tendsto (fun P_s : ℝ ↦ Real.log (P_s ^ d * f P_s) / Real.log P_s) atTop (nhds 0) :=
    hlog_lim.div_atTop Real.tendsto_log_atTop
  have hev_pos : ∀ᶠ P_s : ℝ in atTop, 0 < P_s ^ d * f P_s :=
    hlim.eventually (Ioi_mem_nhds hL)
  have hev_gt1 : ∀ᶠ P_s : ℝ in atTop, 1 < P_s := Filter.eventually_gt_atTop (1 : ℝ)
  have hcongr : (fun P_s : ℝ ↦ Real.log (P_s ^ d * f P_s) / Real.log P_s) =ᶠ[atTop]
      (fun P_s : ℝ ↦ (d : ℝ) - (-Real.log (f P_s) / Real.log P_s)) := by
    filter_upwards [hev_pos, hev_gt1] with P_s hprod hP1
    have hPs : 0 < P_s := zero_lt_one.trans hP1
    have hPsd : 0 < P_s ^ d := pow_pos hPs d
    have hf_pos : 0 < f P_s := (mul_pos_iff_of_pos_left hPsd).mp hprod
    have hlogP_ne : Real.log P_s ≠ 0 := (Real.log_pos hP1).ne'
    rw [Real.log_mul hPsd.ne' hf_pos.ne', Real.log_pow]
    field_simp [hlogP_ne]
    ring
  have hsub_lim : Tendsto (fun P_s : ℝ ↦ (d : ℝ) - (-Real.log (f P_s) / Real.log P_s))
      atTop (nhds 0) :=
    hdiv_lim.congr' hcongr
  have hfinal := tendsto_const_nhds (x := (d : ℝ)) |>.sub hsub_lim
  simpa using hfinal

/-- **Corollary 1 (diversity gain `K`, Remark 7)** of `arXiv:2208.07155v1`: for `K ≥ 2`, the
CR-RSMA-SGF outage probability achieves full multiuser diversity gain `K`:
`-log P_out(P_s, P_s) / log P_s → K` as `P_s → ∞` (with zero outage floor). -/
theorem corollary_one_diversity_gain {K : ℕ} (hK : 2 ≤ K) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {h₀ : Ω → ℂ} {hGFU : Ω → Fin K → ℂ}
    (hh : HasLaw (fun ω ↦ Option.elim' (h₀ ω) (hGFU ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Option (Fin K)) (Option (Fin K)) ℂ)) P)
    {R_hat_0 R_hat_s : ℝ} (hR₀ : 0 < R_hat_0) (hRs : 0 < R_hat_s) :
    Tendsto (fun P_s : ℝ ↦
        -Real.log (outageProb (by omega : 1 ≤ K) P h₀ hGFU P_s P_s R_hat_0 R_hat_s) /
          Real.log P_s)
      atTop (nhds (K : ℝ)) :=
  diversity_gain_of_tendsto_pow_mul (pow_pos (epsilonS_pos hRs) K)
    (corollary_one_high_snr hK hh hR₀ hRs).2

/-- **Corollary 2 (asymptotic part & diversity gain `1`, Remark 7)** of `arXiv:2208.07155v1`:
for a single GFU (`K = 1`), `P_out(P_s, P_s) - ε_s P_s^{-1} = O(P_s^{-2})`, so
`P_s * P_out(P_s, P_s) → ε_s` and `-log P_out(P_s, P_s) / log P_s → 1` as `P_s → ∞`. -/
theorem corollary_two_high_snr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h₀ : Ω → ℂ} {hGFU : Ω → Fin 1 → ℂ}
    (hh : HasLaw (fun ω ↦ Option.elim' (h₀ ω) (hGFU ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Option (Fin 1)) (Option (Fin 1)) ℂ)) P)
    {R_hat_0 R_hat_s : ℝ} (hR₀ : 0 < R_hat_0) (hRs : 0 < R_hat_s) :
    ((fun P_s : ℝ ↦
        outageProb le_rfl P h₀ hGFU P_s P_s R_hat_0 R_hat_s -
          epsilonS R_hat_s * P_s⁻¹)
      =O[atTop] (fun P_s : ℝ ↦ 1 / P_s ^ 2)) ∧
    Tendsto (fun P_s : ℝ ↦
        P_s * outageProb le_rfl P h₀ hGFU P_s P_s R_hat_0 R_hat_s)
      atTop (nhds (epsilonS R_hat_s)) ∧
    Tendsto (fun P_s : ℝ ↦
        -Real.log (outageProb le_rfl P h₀ hGFU P_s P_s R_hat_0 R_hat_s) / Real.log P_s)
      atTop (nhds 1) := by
  obtain ⟨C_I, hC_I_nn, hC_I⟩ := error_bound_caseI le_rfl hh hR₀ hRs
  obtain ⟨C_II, hC_II_nn, hC_II⟩ := error_bound_caseIIPart hh hR₀ hRs 0
  obtain ⟨C_III, hC_III_nn, hC_III⟩ := error_bound_caseIII 1 le_rfl hh hR₀ hRs
  let ε₀ := epsilon₀ R_hat_0
  let εs := epsilonS R_hat_s
  have hεs : 0 < εs := epsilonS_pos hRs
  let C_tot : ℝ := C_I + C_II + C_III +
    |highSNRApproxIIk 1 0 1 R_hat_0 R_hat_s| +
    |(ε₀ * εs ^ 2) / 2 - ε₀ * εs * (1 + εs)| +
    |(εs * ((1 + ε₀) ^ 2 - 1)) / 2| +
    |(εs * ((ε₀ * 2 - 1) * (1 + ε₀) ^ 2 + 1)) / 6|
  have hbound : ∀ {P_s : ℝ}, 1 ≤ P_s →
      |outageProb le_rfl P h₀ hGFU P_s P_s R_hat_0 R_hat_s - εs * P_s⁻¹| ≤ C_tot / P_s ^ 2 := by
    intro P_s hPs1
    have hPs : 0 < P_s := by linarith
    have h1_le : 1 / P_s ≤ 1 := by rw [div_le_one hPs]; exact hPs1
    have hpoly :
        (Nat.choose 1 0 : ℝ) *
          (∫ x in Set.Ioo (eta₀ P_s R_hat_0) (eta₀ P_s R_hat_0 * (1 + εs)),
            ((1 + ε₀) * (1 + εs) / P_s - (ε₀⁻¹ + 1) * x) ^ (1 - 0) *
            (ε₀⁻¹ * x - P_s⁻¹) ^ 0) =
        highSNRApproxIIk 1 0 1 R_hat_0 R_hat_s / P_s ^ 2 := by
      have h1 := integral_Ioo_poly_caseIIk (K := 1) (k := 0) (Nat.zero_le 1) hPs hR₀ hRs
      rw [phiK_eq_choose (Nat.zero_le 1)] at h1
      rw [h1]
      simp only [highSNRApproxIIk_def, one_pow, div_one]
      ring
    rw [outageProb_eq_sum le_rfl hh hPs, outageProbII_def, Fin.sum_univ_one]
    have hsplit :
        (outageProbI le_rfl P h₀ hGFU P_s P_s R_hat_0 R_hat_s +
          outageProbIIPart P h₀ hGFU P_s P_s R_hat_0 R_hat_s 0 +
          outageProbIII le_rfl P h₀ hGFU P_s P_s R_hat_0 R_hat_s) - εs * P_s⁻¹ =
        (outageProbI le_rfl P h₀ hGFU P_s P_s R_hat_0 R_hat_s -
          highSNRApproxI 1 P_s R_hat_0 R_hat_s) +
        (outageProbIIPart P h₀ hGFU P_s P_s R_hat_0 R_hat_s 0 -
          highSNRApproxIIk 1 0 1 R_hat_0 R_hat_s / P_s ^ 2) +
        (outageProbIII le_rfl P h₀ hGFU P_s P_s R_hat_0 R_hat_s -
          highSNRApproxIII 1 P_s R_hat_0 R_hat_s) +
        (highSNRApproxI 1 P_s R_hat_0 R_hat_s +
          highSNRApproxIIk 1 0 1 R_hat_0 R_hat_s / P_s ^ 2 +
          highSNRApproxIII 1 P_s R_hat_0 R_hat_s - εs * P_s⁻¹) := by ring
    rw [hsplit]
    have hrem_eq :
        highSNRApproxI 1 P_s R_hat_0 R_hat_s +
          highSNRApproxIIk 1 0 1 R_hat_0 R_hat_s / P_s ^ 2 +
          highSNRApproxIII 1 P_s R_hat_0 R_hat_s - εs * P_s⁻¹ =
        highSNRApproxIIk 1 0 1 R_hat_0 R_hat_s / P_s ^ 2 +
          ((ε₀ * εs ^ 2) / 2 - ε₀ * εs * (1 + εs)) / P_s ^ 2 +
          ((εs * ((1 + ε₀) ^ 2 - 1)) / 2) / P_s ^ 2 -
          (((εs * ((ε₀ * 2 - 1) * (1 + ε₀) ^ 2 + 1)) / 6) / P_s ^ 2) * (1 / P_s) := by
      simp only [highSNRApproxI_def, highSNRApproxIII_def, Nat.cast_one]
      norm_num
      field_simp [hPs.ne']
      ring
    have hp2 : 0 < P_s ^ 2 := sq_pos_of_pos hPs
    have hII_le : |outageProbIIPart P h₀ hGFU P_s P_s R_hat_0 R_hat_s 0 -
        highSNRApproxIIk 1 0 1 R_hat_0 R_hat_s / P_s ^ 2| ≤ C_II / P_s ^ 2 := by
      rw [← hpoly]
      calc
        _ ≤ C_II / P_s ^ 3 := hC_II hPs1
        _ = (C_II / P_s ^ 2) * (1 / P_s) := by ring
        _ ≤ C_II / P_s ^ 2 := mul_le_of_le_one_right (div_nonneg hC_II_nn hp2.le) h1_le
    have hIII_le : |outageProbIII le_rfl P h₀ hGFU P_s P_s R_hat_0 R_hat_s -
        highSNRApproxIII 1 P_s R_hat_0 R_hat_s| ≤ C_III / P_s ^ 2 := by
      calc
        _ ≤ C_III / P_s ^ 3 := hC_III hPs1
        _ = (C_III / P_s ^ 2) * (1 / P_s) := by ring
        _ ≤ C_III / P_s ^ 2 := mul_le_of_le_one_right (div_nonneg hC_III_nn hp2.le) h1_le
    have hrem_le : |highSNRApproxI 1 P_s R_hat_0 R_hat_s +
        highSNRApproxIIk 1 0 1 R_hat_0 R_hat_s / P_s ^ 2 +
        highSNRApproxIII 1 P_s R_hat_0 R_hat_s - εs * P_s⁻¹| ≤
        (|highSNRApproxIIk 1 0 1 R_hat_0 R_hat_s| +
          |(ε₀ * εs ^ 2) / 2 - ε₀ * εs * (1 + εs)| +
          |(εs * ((1 + ε₀) ^ 2 - 1)) / 2| +
          |(εs * ((ε₀ * 2 - 1) * (1 + ε₀) ^ 2 + 1)) / 6|) / P_s ^ 2 := by
      rw [hrem_eq]
      have htri :
          |highSNRApproxIIk 1 0 1 R_hat_0 R_hat_s / P_s ^ 2 +
            ((ε₀ * εs ^ 2) / 2 - ε₀ * εs * (1 + εs)) / P_s ^ 2 +
            ((εs * ((1 + ε₀) ^ 2 - 1)) / 2) / P_s ^ 2 -
            (((εs * ((ε₀ * 2 - 1) * (1 + ε₀) ^ 2 + 1)) / 6) / P_s ^ 2) * (1 / P_s)| ≤
          |highSNRApproxIIk 1 0 1 R_hat_0 R_hat_s / P_s ^ 2| +
            |((ε₀ * εs ^ 2) / 2 - ε₀ * εs * (1 + εs)) / P_s ^ 2| +
            |((εs * ((1 + ε₀) ^ 2 - 1)) / 2) / P_s ^ 2| +
            |(((εs * ((ε₀ * 2 - 1) * (1 + ε₀) ^ 2 + 1)) / 6) / P_s ^ 2) * (1 / P_s)| := by
        have t1 := abs_add_le
          (highSNRApproxIIk 1 0 1 R_hat_0 R_hat_s / P_s ^ 2 +
            ((ε₀ * εs ^ 2) / 2 - ε₀ * εs * (1 + εs)) / P_s ^ 2 +
            ((εs * ((1 + ε₀) ^ 2 - 1)) / 2) / P_s ^ 2)
          (-((((εs * ((ε₀ * 2 - 1) * (1 + ε₀) ^ 2 + 1)) / 6) / P_s ^ 2) * (1 / P_s)))
        have t2 := abs_add_le
          (highSNRApproxIIk 1 0 1 R_hat_0 R_hat_s / P_s ^ 2 +
            ((ε₀ * εs ^ 2) / 2 - ε₀ * εs * (1 + εs)) / P_s ^ 2)
          (((εs * ((1 + ε₀) ^ 2 - 1)) / 2) / P_s ^ 2)
        have t3 := abs_add_le
          (highSNRApproxIIk 1 0 1 R_hat_0 R_hat_s / P_s ^ 2)
          (((ε₀ * εs ^ 2) / 2 - ε₀ * εs * (1 + εs)) / P_s ^ 2)
        rw [← sub_eq_add_neg, abs_neg] at t1
        linarith
      rw [abs_div _ (P_s ^ 2), abs_div _ (P_s ^ 2), abs_div _ (P_s ^ 2), abs_mul,
        abs_div _ (P_s ^ 2), abs_of_pos hp2, abs_of_pos (div_pos zero_lt_one hPs)] at htri
      have hlast : (|(εs * ((ε₀ * 2 - 1) * (1 + ε₀) ^ 2 + 1)) / 6| / P_s ^ 2) * (1 / P_s) ≤
          |(εs * ((ε₀ * 2 - 1) * (1 + ε₀) ^ 2 + 1)) / 6| / P_s ^ 2 :=
        mul_le_of_le_one_right (by positivity) h1_le
      have hdiv_add : (|highSNRApproxIIk 1 0 1 R_hat_0 R_hat_s| +
          |(ε₀ * εs ^ 2) / 2 - ε₀ * εs * (1 + εs)| +
          |(εs * ((1 + ε₀) ^ 2 - 1)) / 2| +
          |(εs * ((ε₀ * 2 - 1) * (1 + ε₀) ^ 2 + 1)) / 6|) / P_s ^ 2 =
          |highSNRApproxIIk 1 0 1 R_hat_0 R_hat_s| / P_s ^ 2 +
          |(ε₀ * εs ^ 2) / 2 - ε₀ * εs * (1 + εs)| / P_s ^ 2 +
          |(εs * ((1 + ε₀) ^ 2 - 1)) / 2| / P_s ^ 2 +
          |(εs * ((ε₀ * 2 - 1) * (1 + ε₀) ^ 2 + 1)) / 6| / P_s ^ 2 := by ring
      linarith
    have hI_le := hC_I hPs1
    simp only [C_tot]
    have hdiv_tot : (C_I + C_II + C_III + |highSNRApproxIIk 1 0 1 R_hat_0 R_hat_s| +
        |(ε₀ * εs ^ 2) / 2 - ε₀ * εs * (1 + εs)| +
        |(εs * ((1 + ε₀) ^ 2 - 1)) / 2| +
        |(εs * ((ε₀ * 2 - 1) * (1 + ε₀) ^ 2 + 1)) / 6|) / P_s ^ 2 =
        C_I / P_s ^ 2 + C_II / P_s ^ 2 + C_III / P_s ^ 2 +
        (|highSNRApproxIIk 1 0 1 R_hat_0 R_hat_s| +
          |(ε₀ * εs ^ 2) / 2 - ε₀ * εs * (1 + εs)| +
          |(εs * ((1 + ε₀) ^ 2 - 1)) / 2| +
          |(εs * ((ε₀ * 2 - 1) * (1 + ε₀) ^ 2 + 1)) / 6|) / P_s ^ 2 := by ring
    exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) hIII_le)) hrem_le)).trans (by linarith)
  have hbigO : ((fun P_s : ℝ ↦
      outageProb le_rfl P h₀ hGFU P_s P_s R_hat_0 R_hat_s - εs * P_s⁻¹)
    =O[atTop] (fun P_s : ℝ ↦ 1 / P_s ^ 2)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨C_tot, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with P_s hPs1
    have hPs : 0 < P_s := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg zero_le_one (sq_nonneg P_s)), mul_one_div]
    exact hbound hPs1
  have hlim_prod : Tendsto (fun P_s : ℝ ↦
      P_s * outageProb le_rfl P h₀ hGFU P_s P_s R_hat_0 R_hat_s) atTop (nhds εs) := by
    have hlim_zero : Tendsto (fun P_s : ℝ ↦ C_tot / P_s) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hlim_neg : Tendsto (fun P_s : ℝ ↦ -(C_tot / P_s)) atTop (nhds 0) := by
      simpa using hlim_zero.neg
    have hbound_prod : ∀ᶠ P_s : ℝ in atTop,
        -(C_tot / P_s) ≤ P_s * outageProb le_rfl P h₀ hGFU P_s P_s R_hat_0 R_hat_s - εs ∧
        P_s * outageProb le_rfl P h₀ hGFU P_s P_s R_hat_0 R_hat_s - εs ≤ C_tot / P_s := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with P_s hPs1
      have hPs : 0 < P_s := by linarith
      have habs := hbound hPs1
      rw [abs_le] at habs
      have hmul1 := mul_le_mul_of_nonneg_left habs.1 hPs.le
      have hmul2 := mul_le_mul_of_nonneg_left habs.2 hPs.le
      have hPs_ne : P_s ≠ 0 := hPs.ne'
      have heq_mid : P_s * (outageProb le_rfl P h₀ hGFU P_s P_s R_hat_0 R_hat_s - εs * P_s⁻¹) =
          P_s * outageProb le_rfl P h₀ hGFU P_s P_s R_hat_0 R_hat_s - εs := by
        calc
          P_s * (outageProb le_rfl P h₀ hGFU P_s P_s R_hat_0 R_hat_s - εs * P_s⁻¹) =
              P_s * outageProb le_rfl P h₀ hGFU P_s P_s R_hat_0 R_hat_s - εs * (P_s * P_s⁻¹) := by
            ring
          _ = P_s * outageProb le_rfl P h₀ hGFU P_s P_s R_hat_0 R_hat_s - εs := by
            rw [mul_inv_cancel₀ hPs_ne, mul_one]
      have heq_side : P_s * (C_tot / P_s ^ 2) = C_tot / P_s := by
        rw [sq]
        field_simp [hPs_ne]
      rw [heq_mid, mul_neg, heq_side] at hmul1
      rw [heq_mid, heq_side] at hmul2
      exact ⟨hmul1, hmul2⟩
    have hdiff_lim := tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_neg hlim_zero
      (hbound_prod.mono fun _ h ↦ h.1) (hbound_prod.mono fun _ h ↦ h.2)
    simpa using hdiff_lim.add_const εs
  have hdiv1 : Tendsto (fun P_s : ℝ ↦
      -Real.log (outageProb le_rfl P h₀ hGFU P_s P_s R_hat_0 R_hat_s) / Real.log P_s)
      atTop (nhds 1) := by
    have h1 : Tendsto (fun P_s : ℝ ↦
        -Real.log (outageProb le_rfl P h₀ hGFU P_s P_s R_hat_0 R_hat_s) / Real.log P_s)
        atTop (nhds ((1 : ℕ) : ℝ)) :=
      diversity_gain_of_tendsto_pow_mul hεs (by simpa using hlim_prod)
    simpa using h1
  exact ⟨hbigO, hlim_prod, hdiv1⟩

/-- **Remark 1 (equal admission probability `1 / K`)** of `arXiv:2208.07155v1`: because the `K`
GFUs have i.i.d. Rayleigh fading channels (`properComplexGaussianMeasure 0 1`), every GFU `i`
attains the strictly greatest channel gain (and is admitted) with equal probability `1 / K`. -/
theorem equal_admission_probability {K : ℕ} (hK : 1 ≤ K) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {h₀ : Ω → ℂ} {hGFU : Ω → Fin K → ℂ}
    (hh : HasLaw (fun ω ↦ Option.elim' (h₀ ω) (hGFU ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Option (Fin K)) (Option (Fin K)) ℂ)) P) (i : Fin K) :
    P.real {ω | ∀ j : Fin K, j ≠ i → ‖hGFU ω j‖ ^ 2 < ‖hGFU ω i‖ ^ 2} = 1 / (K : ℝ) := by
  let ρ : Measure (Fin K → ℝ) := Measure.pi (fun _ : Fin K ↦ expMeasure 1)
  have := isProbabilityMeasure_expMeasure one_pos
  have hlaw_gfu : HasLaw (fun ω i ↦ ‖hGFU ω i‖ ^ 2) ρ P :=
    (iIndepFun_gfuChannelGain hh).hasLaw_pi (hasLaw_gfuChannelGain hh)
  let A : Fin K → Set (Fin K → ℝ) := fun idx ↦ {g | ∀ j : Fin K, j ≠ idx → g j < g idx}
  have hmA : ∀ idx : Fin K, MeasurableSet (A idx) := by
    intro idx
    have heq : A idx = ⋂ j ∈ Finset.univ.erase idx, {g : Fin K → ℝ | g j < g idx} := by
      ext g
      simp only [A, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_erase, Finset.mem_univ, and_true]
    rw [heq]
    exact MeasurableSet.biInter (Finset.univ.erase idx).countable_toSet (fun j _ ↦
      measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply idx))
  rw [hlaw_gfu.measureReal_eq (hmA i)]
  change ρ.real (A i) = 1 / (K : ℝ)
  have hswap_eq : ∀ idx : Fin K, ρ.real (A idx) = ρ.real (A i) := by
    intro idx
    let σ : Equiv.Perm (Fin K) := Equiv.swap idx i
    have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin K ↦ ℝ) σ) ρ ρ :=
      measurePreserving_piCongrLeft (fun _ : Fin K ↦ expMeasure 1) σ
    have hpre : (MeasurableEquiv.piCongrLeft (fun _ : Fin K ↦ ℝ) σ) ⁻¹' A i = A idx := by
      ext g
      simp only [Set.mem_preimage, A, Set.mem_ofPred_eq, MeasurableEquiv.coe_piCongrLeft]
      constructor
      · intro h j hj
        have h1 := h (σ j) (fun heq ↦
          hj (σ.injective (heq.trans (Equiv.swap_apply_left idx i).symm)))
        have hi : i = σ idx := (Equiv.swap_apply_left idx i).symm
        rw [hi, Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply] at h1
        exact h1
      · intro h j hj
        have h1 := h (σ.symm j) (fun heq ↦ hj (by
          have : j = σ idx := (Equiv.symm_apply_eq σ).mp heq
          simpa only [σ, Equiv.swap_apply_left] using this))
        have hj' : j = σ (σ.symm j) := (Equiv.apply_symm_apply σ j).symm
        have hi : i = σ idx := (Equiv.swap_apply_left idx i).symm
        rw [hj', hi, Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]
        exact h1
    rw [← hpre, hmp.measureReal_preimage (hmA i).nullMeasurableSet]
  let N_tie : Set (Fin K → ℝ) := {g | ∃ j₁ j₂ : Fin K, j₁ ≠ j₂ ∧ g j₁ = g j₂}
  have hN_tie : ρ N_tie = 0 := by
    have hu : N_tie =
        ⋃ p : {p : Fin K × Fin K // p.1 ≠ p.2}, {g : Fin K → ℝ | g p.1.1 = g p.1.2} := by
      ext g
      simp only [N_tie, Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
      exact ⟨fun ⟨a, b, hne, heq⟩ ↦ ⟨(a, b), hne, heq⟩, fun ⟨⟨a, b⟩, hne, heq⟩ ↦ ⟨a, b, hne, heq⟩⟩
    rw [hu]
    refine measure_iUnion_null (fun ⟨⟨j₁, j₂⟩, hne⟩ ↦ ?_)
    have hm : MeasurableSet {g : Fin K → ℝ | g j₁ = g j₂} :=
      measurableSet_eq_fun (measurable_pi_apply j₁) (measurable_pi_apply j₂)
    obtain ⟨m, rfl⟩ := K.exists_eq_succ_of_ne_zero (by omega)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j₁
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ expMeasure 1) j₁
    have hzero_prod : ((expMeasure 1).prod (Measure.pi fun _ : Fin m ↦ expMeasure 1))
        (e.symm ⁻¹' {g : Fin (m + 1) → ℝ | g j₁ = g j₂}) = 0 := by
      rw [Measure.prod_apply (hm.preimage e.symm.measurable)]
      refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall (fun x ↦ ?_))
      have hslice : Prod.mk x ⁻¹' (e.symm ⁻¹' {g : Fin (m + 1) → ℝ | g j₁ = g j₂}) =
          {y : Fin m → ℝ | e.symm (x, y) j₂ = x} := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, e,
          MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
          Fin.insertNth_apply_same, eq_comm]
      change (Measure.pi fun _ : Fin m ↦ expMeasure 1) (Prod.mk x ⁻¹' _) = 0
      rw [hslice]
      obtain ⟨k₂, hk₂⟩ : ∃ k₂ : Fin m, j₁.succAbove k₂ = j₂ :=
        Fin.exists_succAbove_eq hne.symm
      have hcoord : {y : Fin m → ℝ | e.symm (x, y) j₂ = x} = {y : Fin m → ℝ | y k₂ = x} := by
        ext y
        simp only [Set.mem_ofPred_eq, e, ← hk₂, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove]
      rw [hcoord]
      have hpi_k : {y : Fin m → ℝ | y k₂ = x} =
          Set.univ.pi (fun r : Fin m ↦ if r = k₂ then {x} else Set.univ) := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
        constructor
        · intro h r; split_ifs with hr <;> [subst hr; trivial]; exact Set.mem_singleton_iff.mpr h
        · intro h; simpa using h k₂
      rw [hpi_k, Measure.pi_pi]
      refine Finset.prod_eq_zero (Finset.mem_univ k₂) ?_
      simp
    rw [← hmp.symm.measure_preimage hm.nullMeasurableSet]
    exact hzero_prod
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    intro j₁ j₂ hne
    rw [Function.onFun, Set.disjoint_iff]
    intro g ⟨hg₁, hg₂⟩
    exact lt_asymm (hg₁ j₂ hne.symm) (hg₂ j₁ hne)
  have hunion_congr : ρ.real (⋃ idx : Fin K, A idx) = ρ.real Set.univ := by
    refine measureReal_congr (Filter.eventuallyEqSet_iff.mpr
      (measure_mono_null (fun g hg ↦ ?_) hN_tie))
    have hunion_not : ¬(g ∈ ⋃ idx : Fin K, A idx) :=
      fun hmem ↦ hg ⟨fun _ ↦ Set.mem_univ g, fun _ ↦ hmem⟩
    simp only [Set.mem_iUnion, not_exists] at hunion_not
    obtain ⟨idx₀, _, hmax⟩ := Finset.exists_max_image Finset.univ g
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hnot := hunion_not idx₀
    simp only [A, Set.mem_ofPred_eq, not_forall, not_lt] at hnot
    obtain ⟨j, hj, hge⟩ := hnot
    exact ⟨j, idx₀, hj, le_antisymm (hmax j (Finset.mem_univ j)) hge⟩
  rw [measureReal_def, measure_iUnion hdisj hmA, tsum_fintype,
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)] at hunion_congr
  simp_rw [← measureReal_def, hswap_eq] at hunion_congr
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    probReal_univ] at hunion_congr
  exact eq_one_div_of_mul_eq_one_right hunion_congr

/-- **ERRATA Counterexample 1**: for `K = 2, P_s = 1, R_hat_0 = 2, R_hat_s = 1` (`ε_0 = 3`,
`ε_s = 1`), the repaired `highSNRApproxIIKSubOne` matches the exact `app:QKm1` integral (`= 4`),
whereas the un-repaired source expression `highSNRApproxIIKSubOneSource` omitting `ε_0^2` evaluates
to `196 / 9 ≠ 4`. -/
theorem erratum_theorem_two_missing_epsilon0_sq_counterexample :
    (phiZero 2 / ((2 : ℝ) - 1)) *
        (∫ x in Set.Ioo (eta₀ 1 2) (eta₀ 1 2 * (1 + epsilonS 1)),
          ((1 + epsilon₀ 2) * (1 + epsilonS 1) / 1 - ((epsilon₀ 2)⁻¹ + 1) * x) *
            ((epsilon₀ 2)⁻¹ * x - (1 : ℝ)⁻¹) ^ (2 - 1)) =
      highSNRApproxIIKSubOne 2 1 2 1 ∧
    highSNRApproxIIKSubOne 2 1 2 1 ≠ highSNRApproxIIKSubOneSource 2 1 2 1 := by
  have hint := integral_Ioo_poly_caseIIKSubOne (K := 2) le_rfl zero_lt_one
    (by norm_num : (0 : ℝ) < 2) zero_lt_one
  refine ⟨hint, ?_⟩
  have hε₀ : epsilon₀ 2 = 3 := by norm_num [epsilon₀_def]
  have hεs : epsilonS 1 = 1 := by norm_num [epsilonS_def]
  have hφ : phiZero 2 = 2 := by rw [phiZero_eq le_rfl]; norm_num
  simp only [highSNRApproxIIKSubOne_def, highSNRApproxIIKSubOneSource_def, hε₀, hεs, hφ]
  norm_num

/-- **ERRATA Counterexample 2**: for `K = 3, P_s = 1, R_hat_0 = 1, R_hat_s = 1`, the intermediate
Case II sum `∑ k ∈ Finset.Icc 1 (K - 2), highSNRApproxIIk K k P_s R_hat_0 R_hat_s` equals `1 ≠ 0`,
confirming that omitting `∑_{k=1}^{K-2}` in `eq:Pout_app` drops a nonzero `O(P_s^{-(K+1)})` term
for all `K ≥ 3`. -/
theorem erratum_theorem_two_k3_missing_sum_counterexample :
    (∑ k ∈ Finset.Icc 1 (3 - 2), highSNRApproxIIk 3 k 1 1 1) = 1 := by
  have hIcc : Finset.Icc 1 (3 - 2) = {1} := by decide
  rw [hIcc, Finset.sum_singleton]
  have hε₀ : epsilon₀ 1 = 1 := by norm_num [epsilon₀_def]
  have hεs : epsilonS 1 = 1 := by norm_num [epsilonS_def]
  have hφ : phiK 3 1 = 3 := by rw [phiK_eq_choose (by decide : 1 ≤ 3)]; norm_num
  simp only [highSNRApproxIIk_def, hε₀, hεs, hφ]
  rw [show (3 - 1 + 1 : ℕ) = 3 by decide, show (1 + 1 : ℕ) = 2 by decide]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

end MainAsymptoticTheorems

end Papers.arxiv_2208_07155
