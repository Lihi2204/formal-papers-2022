/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyun Li, Ping Li, "Analysis of Error
   Feedback in Federated Non-Convex Optimization with Biased Compression", arXiv:2211.14292
   (v1), https://arxiv.org/abs/2211.14292. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14292.MomentumBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Error-Accumulator Moving-Average, Second-Moment, and Denominator-Drift Bounds (Lemmas 6–8)

Formalization of intermediate adaptive second-moment and error-accumulator moving-average bounds
(Lemmas 6–8, Appendix `\ref{app:lemmas}`) together with the Fed-EF-AMS virtual-iterate recurrence
from Xiaoyun Li and Ping Li (*Analysis of Error Feedback in Federated Non-Convex Optimization with
Biased Compression*, `arXiv:2211.14292v1`):

- **Lemma 6**:
  - Uniform norm bound `errorMom_norm_sq_le` and summed second-moment bound
    `sum_errorMom_norm_sq_le` for the error-accumulator moving average $\mathcal{E}_t$.
- **Lemma 7 & Fed-EF-AMS virtual-iterate recurrence**:
  - Monotonicity `fedEfAms_sec_nonneg_and_vHat_mono`, uniform upper bound `fedEfAms_vHat_le`, and
    the exact virtual-iterate recurrence `fedEfAmsVirtual_succ`.
- **Lemma 8**:
  - Telescoping $\ell_1$ and squared-$\ell_2$ bounds `invSqrtDiff_l1_sum_le` and
    `invSqrtDiff_norm_sq_sum_le` for $D_t = (\hat{v}_{\mathrm{prev},t} + \epsilon)^{-1/2} -
    (\hat{v}_t + \epsilon)^{-1/2}$.

## Main declarations

- **Lemma 6**: `errorMom_norm_sq_le`, `memLp_errorMom`, `sum_errorMom_norm_sq_le`,
  `fedEfAms_errorMom_norm_sq_le`, `fedEfAms_sum_errorMom_norm_sq_le`.
- **Lemma 7 & virtual recurrence**: `fedEfAms_sec_nonneg_and_vHat_mono`, `fedEfAms_vHat_le`,
  `fedEfAmsVirtual_succ`.
- **Lemma 8**: `invSqrtDiff_l1_sum_le`, `invSqrtDiff_norm_sq_sum_le`,
  `norm_invSqrtDiff_le_sum_abs`, `norm_coordMul_le_norm_mul`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2211.14292v1`):
- `\label{lemma:bound big E_t}`: `errorMom_norm_sq_le`, `sum_errorMom_norm_sq_le`.
- `\label{lemma:bound v_t}`: `fedEfAms_vHat_le`.
- Fed-EF-AMS virtual-iterate recurrence (Appendix `\ref{app:lemmas}`, proof of Theorem 3):
  `fedEfAmsVirtual_succ`.
- `\label{lemma:bound difference}`: `invSqrtDiff_l1_sum_le`, `invSqrtDiff_norm_sq_sum_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory Optimization ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2211_14292

private lemma norm_add_sq_le_two_sq' {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma finset_sum_apply' {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (l : Fin d) :
    (∑ i ∈ s, f i) l = ∑ i ∈ s, f i l := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-! ### Lemma 6: Error-accumulator moving-average bounds -/

section Lemma6BoundBigE

/-- **Lemma 6, Part 1**: uniform norm-squared bound
$\|\mathcal{E}_t(\omega)\|^2 \le \frac{4 \eta_l^2 q^2 K^2 G^2}{(1 - q^2)^2}$. -/
theorem errorMom_norm_sq_le {n d : ℕ} {Ω : Type*}
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_C q : ℝ}
    (hC : IsDeviateCompressor C q_C) (hqC : q_C ≤ q) (hq1 : q < 1)
    {g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T K : ℕ} {η_l G β₁ : ℝ}
    (hgrad : HasBoundedGradients g θ T K η_l G) (hη_l : 0 ≤ η_l)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ ≤ 1)
    (e : ℕ → Ω → Fin n → EuclideanSpace ℝ (Fin d))
    (he0 : ∀ ω i, e 0 ω i = 0)
    (he_succ : ∀ t < T, ∀ ω i,
      e (t + 1) ω i =
        e t ω i + localDelta (θ t) g t η_l K i ω -
          C (localDelta (θ t) g t η_l K i ω + e t ω i))
    {t : ℕ} (ht : t ≤ T) (ω : Ω) :
    ‖errorMom e β₁ t ω‖ ^ 2 ≤ 4 * η_l ^ 2 * q ^ 2 * (K : ℝ) ^ 2 * G ^ 2 / (1 - q ^ 2) ^ 2 := by
  have hG := hgrad.1
  have hq0 : 0 ≤ q := hC.nonneg.trans hqC
  have h1qC : 0 < 1 - q_C ^ 2 := sub_pos.mpr (by nlinarith [hC.nonneg, hC.lt_one])
  have h1q : 0 < 1 - q ^ 2 := sub_pos.mpr (by nlinarith)
  let B : ℝ := 2 * η_l * q * (K : ℝ) * G / (1 - q ^ 2)
  have hB_nn : 0 ≤ B := by positivity
  have hnorm_le : ∀ s ≤ T, ‖errorMom e β₁ s ω‖ ≤ B := by
    intro s hs
    induction s with
    | zero =>
      simp only [errorMom_zero, norm_zero]
      exact hB_nn
    | succ s ih =>
      have hs_lt : s < T := Nat.lt_of_succ_le hs
      have hprev := ih hs_lt.le
      have herr_avg : ‖(n : ℝ)⁻¹ • ∑ i : Fin n, e (s + 1) ω i‖ ≤ B := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [hB_nn]
        · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          have hi_norm : ∀ i : Fin n, ‖e (s + 1) ω i‖ ≤ B := fun i ↦ by
            have hsq1 := errorSeq_norm_sq_le hC hgrad hη_l e he0 he_succ hs i ω
            have hsq2 :
                4 * η_l ^ 2 * q_C ^ 2 * (K : ℝ) ^ 2 * G ^ 2 / (1 - q_C ^ 2) ^ 2 ≤ B ^ 2 := by
              have hB2 :
                  B ^ 2 = 4 * η_l ^ 2 * q ^ 2 * (K : ℝ) ^ 2 * G ^ 2 / (1 - q ^ 2) ^ 2 := by
                dsimp only [B]
                field_simp [h1q.ne']
                ring
              rw [hB2]
              have hqC_sq : q_C ^ 2 ≤ q ^ 2 := sq_le_sq' (by linarith [hC.nonneg]) hqC
              have hden : (1 - q ^ 2) ^ 2 ≤ (1 - q_C ^ 2) ^ 2 :=
                sq_le_sq' (by linarith) (by linarith)
              have hnum1 : 4 * η_l ^ 2 * q_C ^ 2 * (K : ℝ) ^ 2 * G ^ 2 ≤
                  4 * η_l ^ 2 * q ^ 2 * (K : ℝ) ^ 2 * G ^ 2 := by
                have hfac : 0 ≤ 4 * η_l ^ 2 * (K : ℝ) ^ 2 * G ^ 2 := by positivity
                nlinarith
              calc 4 * η_l ^ 2 * q_C ^ 2 * (K : ℝ) ^ 2 * G ^ 2 / (1 - q_C ^ 2) ^ 2
                  ≤ 4 * η_l ^ 2 * q ^ 2 * (K : ℝ) ^ 2 * G ^ 2 / (1 - q_C ^ 2) ^ 2 :=
                      div_le_div_of_nonneg_right hnum1 (sq_nonneg _)
                _ ≤ 4 * η_l ^ 2 * q ^ 2 * (K : ℝ) ^ 2 * G ^ 2 / (1 - q ^ 2) ^ 2 :=
                      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h1q) hden
            exact le_of_sq_le_sq (hsq1.trans hsq2) hB_nn
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
          have hsum : ‖∑ i : Fin n, e (s + 1) ω i‖ ≤ (n : ℝ) * B :=
            (norm_sum_le _ _).trans (by
              simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hi_norm i)
          calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, e (s + 1) ω i‖
              ≤ (n : ℝ)⁻¹ * ((n : ℝ) * B) :=
                  mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
            _ = B := by field_simp [hn_pos.ne']
      rw [errorMom_succ]
      calc ‖β₁ • errorMom e β₁ s ω + (1 - β₁) • ((n : ℝ)⁻¹ • ∑ i : Fin n, e (s + 1) ω i)‖
          ≤ ‖β₁ • errorMom e β₁ s ω‖ +
              ‖(1 - β₁) • ((n : ℝ)⁻¹ • ∑ i : Fin n, e (s + 1) ω i)‖ := norm_add_le _ _
        _ = β₁ * ‖errorMom e β₁ s ω‖ +
              (1 - β₁) * ‖(n : ℝ)⁻¹ • ∑ i : Fin n, e (s + 1) ω i‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hβ₁0,
              Real.norm_of_nonneg (sub_nonneg.mpr hβ₁1)]
        _ ≤ β₁ * B + (1 - β₁) * B := by nlinarith
        _ = B := by ring
  have hB2 : B ^ 2 = 4 * η_l ^ 2 * q ^ 2 * (K : ℝ) ^ 2 * G ^ 2 / (1 - q ^ 2) ^ 2 := by
    dsimp only [B]
    field_simp [h1q.ne']
    ring
  rw [← hB2]
  exact pow_le_pow_left₀ (norm_nonneg _) (hnorm_le t ht) 2

/-- Square-integrability of `errorMom e β₁ t` for $t \le T$. -/
lemma memLp_errorMom {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_C : ℝ}
    (hC_meas : Measurable C) (hC : IsDeviateCompressor C q_C)
    {g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T K : ℕ} {η_l σ σ_g β₁ : ℝ}
    (hvar : HasBoundedVariance P ℱ gradF g θ T K η_l σ σ_g)
    (e : ℕ → Ω → Fin n → EuclideanSpace ℝ (Fin d))
    (he0 : ∀ ω i, e 0 ω i = 0)
    (he_succ : ∀ t < T, ∀ ω i,
      e (t + 1) ω i =
        e t ω i + localDelta (θ t) g t η_l K i ω -
          C (localDelta (θ t) g t η_l K i ω + e t ω i))
    {t : ℕ} (ht : t ≤ T) :
    MemLp (errorMom e β₁ t) 2 P := by
  induction t with
  | zero =>
    change MemLp (fun _ ↦ (0 : EuclideanSpace ℝ (Fin d))) 2 P
    exact memLp_const 0
  | succ t ih =>
    have ht_lt : t < T := Nat.lt_of_succ_le ht
    have hprev := ih ht_lt.le
    have havg : MemLp (fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, e (t + 1) ω i) 2 P :=
      (memLp_finsetSum'' Finset.univ fun i _ ↦
        memLp_errorSeq hC_meas hC hvar e he0 he_succ ht i).const_smul (n : ℝ)⁻¹
    have hfun : errorMom e β₁ (t + 1) = fun ω ↦
        β₁ • errorMom e β₁ t ω + (1 - β₁) • ((n : ℝ)⁻¹ • ∑ i : Fin n, e (t + 1) ω i) := rfl
    rw [hfun]
    exact (hprev.const_smul β₁).add (havg.const_smul (1 - β₁))

/-- **Lemma 6, Part 2**: summed second-moment bound for
$\mathcal{E}_t$. -/
theorem sum_errorMom_norm_sq_le {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_C q_A q : ℝ}
    (hC_meas : Measurable C) (hC : IsDeviateCompressor C q_C)
    (hsmooth : IsSmoothClients L f gradF)
    {g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T K : ℕ} {η_l σ σ_g β₁ : ℝ}
    (hvar : HasBoundedVariance P ℱ gradF g θ T K η_l σ σ_g)
    (hη_l_nonneg : 0 ≤ η_l) (hη_l : 8 * (K : ℝ) * L * η_l ≤ 1)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (e : ℕ → Ω → Fin n → EuclideanSpace ℝ (Fin d))
    (he0 : ∀ ω i, e 0 ω i = 0)
    (he_succ : ∀ t < T, ∀ ω i,
      e (t + 1) ω i =
        e t ω i + localDelta (θ t) g t η_l K i ω -
          C (localDelta (θ t) g t η_l K i ω + e t ω i))
    (hdisc : HasCompressionDiscrepancy P C
      (fun t i ω ↦ localDelta (θ t) g t η_l K i ω) (fun t i ω ↦ e t ω i) T q_A)
    (hqA : q_A ≤ q) (hq1 : q < 1) :
    ∑ t ∈ Finset.range T, ∫ ω, ‖errorMom e β₁ (t + 1) ω‖ ^ 2 ∂P ≤
      (8 * q ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * (60 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 + 1) /
        (1 - q ^ 2) ^ 2) *
        ∑ t ∈ Finset.range T, ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P +
        (16 * (T : ℝ) * η_l ^ 2 * q ^ 2 * (K : ℝ) / ((1 - q ^ 2) ^ 2 * (n : ℝ))) * σ ^ 2 +
        (80 * (T : ℝ) * η_l ^ 4 * q ^ 2 * (K : ℝ) ^ 3 * L ^ 2 / (1 - q ^ 2) ^ 2) *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) := by
  let a : ℕ → ℝ := fun t ↦ ∫ ω, ‖errorMom e β₁ t ω‖ ^ 2 ∂P
  let b : ℕ → ℝ := fun t ↦ ∫ ω, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, e (t + 1) ω i‖ ^ 2 ∂P
  have ha0 : a 0 = 0 := by simp [a]
  have ha_nonneg : ∀ t, 0 ≤ a t := fun t ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hstep : ∀ t < T, a (t + 1) ≤ β₁ * a t + (1 - β₁) * b t := by
    intro t ht
    have hm_int : Integrable (fun ω ↦ ‖errorMom e β₁ t ω‖ ^ 2) P :=
      integrable_norm_sq_of_memLp'' (memLp_errorMom hC_meas hC hvar e he0 he_succ ht.le)
    have hd_int : Integrable (fun ω ↦ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, e (t + 1) ω i‖ ^ 2) P :=
      integrable_norm_sq_of_memLp''
        ((memLp_finsetSum'' Finset.univ fun i _ ↦
          memLp_errorSeq hC_meas hC hvar e he0 he_succ ht i).const_smul (n : ℝ)⁻¹)
    have hsucc_int : Integrable (fun ω ↦ ‖errorMom e β₁ (t + 1) ω‖ ^ 2) P :=
      integrable_norm_sq_of_memLp'' (memLp_errorMom hC_meas hC hvar e he0 he_succ ht)
    have hrhs_int : Integrable (fun ω ↦
        β₁ * ‖errorMom e β₁ t ω‖ ^ 2 +
          (1 - β₁) * ‖(n : ℝ)⁻¹ • ∑ i : Fin n, e (t + 1) ω i‖ ^ 2) P :=
      (hm_int.const_mul β₁).add (hd_int.const_mul (1 - β₁))
    refine (integral_mono hsucc_int hrhs_int fun ω ↦ ?_).trans_eq ?_
    · exact norm_convex_comb_sq_le hβ₁0 hβ₁1.le _ _
    · rw [integral_add (hm_int.const_mul β₁) (hd_int.const_mul (1 - β₁)),
        integral_const_mul, integral_const_mul]
  exact (sum_convex_recurrence_le hβ₁0 hβ₁1 ha0 ha_nonneg T hstep).trans
    (sum_avgErr_norm_sq_le hC_meas hC hsmooth hvar hη_l_nonneg hη_l e he0 he_succ hdisc hqA hq1)

/-- Fed-EF-AMS specialization of Lemma 6 Part 1 (`errorMom_norm_sq_le`). -/
theorem fedEfAms_errorMom_norm_sq_le {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_C q : ℝ}
    (hC : IsDeviateCompressor C q_C) (hqC : q_C ≤ q) (hq1 : q < 1)
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {T K : ℕ} {η η_l β₁ β₂ ε G : ℝ}
    (hgrad : HasBoundedGradients g
      (fun t ω ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).theta) T K η_l G)
    (hη_l : 0 ≤ η_l) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ ≤ 1)
    {t : ℕ} (ht : t ≤ T) (ω : Ω) :
    ‖errorMom (fun s ω' ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω').err) β₁ t ω‖ ^ 2 ≤
      4 * η_l ^ 2 * q ^ 2 * (K : ℝ) ^ 2 * G ^ 2 / (1 - q ^ 2) ^ 2 :=
  errorMom_norm_sq_le hC hqC hq1 hgrad hη_l hβ₁0 hβ₁1
    (fun s ω' ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω').err)
    (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) ht ω

/-- Fed-EF-AMS specialization of Lemma 6 Part 2 (`sum_errorMom_norm_sq_le`). -/
theorem fedEfAms_sum_errorMom_norm_sq_le {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_C q_A q : ℝ}
    (hC_meas : Measurable C) (hC : IsDeviateCompressor C q_C)
    (hsmooth : IsSmoothClients L f gradF)
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {T K : ℕ} {η η_l β₁ β₂ ε σ σ_g : ℝ}
    (hvar : HasBoundedVariance P ℱ gradF g
      (fun t ω ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).theta) T K η_l σ σ_g)
    (hη_l_nonneg : 0 ≤ η_l) (hη_l : 8 * (K : ℝ) * L * η_l ≤ 1)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hdisc : HasCompressionDiscrepancy P C
      (fun t i ω ↦
        localDelta (fun ω' ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω').theta) g t η_l K i ω)
      (fun t i ω ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).err i) T q_A)
    (hqA : q_A ≤ q) (hq1 : q < 1) :
    ∑ t ∈ Finset.range T,
        ∫ ω, ‖errorMom (fun s ω' ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω').err)
          β₁ (t + 1) ω‖ ^ 2 ∂P ≤
      (8 * q ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * (60 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 + 1) /
        (1 - q ^ 2) ^ 2) *
        ∑ t ∈ Finset.range T,
          ∫ ω, ‖clientAvgGrad gradF ((fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).theta)‖ ^ 2 ∂P +
        (16 * (T : ℝ) * η_l ^ 2 * q ^ 2 * (K : ℝ) / ((1 - q ^ 2) ^ 2 * (n : ℝ))) * σ ^ 2 +
        (80 * (T : ℝ) * η_l ^ 4 * q ^ 2 * (K : ℝ) ^ 3 * L ^ 2 / (1 - q ^ 2) ^ 2) *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) :=
  sum_errorMom_norm_sq_le hC_meas hC hsmooth hvar hη_l_nonneg hη_l hβ₁0 hβ₁1
    (fun s ω' ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω').err)
    (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) hdisc hqA hq1

end Lemma6BoundBigE

/-! ### Lemma 7 & Fed-EF-AMS virtual-iterate recurrence -/

section Lemma7BoundVAndVirtual

/-- Nonnegativity and monotonicity of the Fed-EF-AMS second-moment sequences $v_t$ and
$\hat{v}_t$ for all $t \ge 0$ when $0 \le \beta_2 \le 1$. -/
theorem fedEfAms_sec_nonneg_and_vHat_mono {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η η_l β₁ β₂ ε : ℝ) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (t : ℕ) (ω : Ω) (j : Fin d) :
    0 ≤ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).sec j ∧
      0 ≤ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).vHat j ∧
      (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).vHat j ≤
        (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε (t + 1) ω).vHat j := by
  have hnonneg : ∀ s,
      0 ≤ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω).sec j ∧
      0 ≤ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω).vHat j := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      obtain ⟨hsec_s, hvHat_s⟩ := ih
      rw [fedEfAmsSeq_succ]
      dsimp only
      have hsec_succ :
          0 ≤ β₂ * (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω).sec j +
            (1 - β₂) * (((n : ℝ)⁻¹ • ∑ i : Fin n, C (localDelta (fun ω' ↦
              (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω').theta) g s η_l K i ω +
              (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω).err i)) j) ^ 2 :=
        add_nonneg (mul_nonneg hβ₂0 hsec_s) (mul_nonneg (sub_nonneg.mpr hβ₂1) (sq_nonneg _))
      exact ⟨hsec_succ, le_max_of_le_left hsec_succ⟩
  obtain ⟨hsec_t, hvHat_t⟩ := hnonneg t
  refine ⟨hsec_t, hvHat_t, ?_⟩
  rw [fedEfAmsSeq_succ]
  exact le_max_right _ _

/-- **Lemma 7**: uniform upper bound on $\hat{v}_{t,j}$ in Fed-EF-AMS
for all $t \le T$ and $j \in [d]$. -/
theorem fedEfAms_vHat_le {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_C q : ℝ}
    (hC : IsDeviateCompressor C q_C) (hqC : q_C ≤ q) (hq1 : q < 1)
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {T K : ℕ} {η η_l β₁ β₂ ε G : ℝ}
    (hgrad : HasBoundedGradients g
      (fun t ω ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).theta) T K η_l G)
    (hη_l : 0 ≤ η_l) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    {t : ℕ} (ht : t ≤ T) (ω : Ω) (j : Fin d) :
    (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).vHat j ≤
      4 * η_l ^ 2 * (1 + q ^ 2) ^ 3 * (K : ℝ) ^ 2 * G ^ 2 / (1 - q ^ 2) ^ 2 := by
  have hG := hgrad.1
  have hq0 : 0 ≤ q := hC.nonneg.trans hqC
  have h1qC : 0 < 1 - q_C ^ 2 := sub_pos.mpr (by nlinarith [hC.nonneg, hC.lt_one])
  have h1q : 0 < 1 - q ^ 2 := sub_pos.mpr (by nlinarith)
  let M : ℝ := 4 * η_l ^ 2 * (1 + q ^ 2) ^ 3 * (K : ℝ) ^ 2 * G ^ 2 / (1 - q ^ 2) ^ 2
  have hM_nn : 0 ≤ M := by positivity
  have havgComp_sq : ∀ s < T,
      let st := fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω
      let avgComp := (n : ℝ)⁻¹ • ∑ i : Fin n,
        C (localDelta (fun ω' ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω').theta) g s η_l K i ω +
          st.err i)
      (avgComp j) ^ 2 ≤ M := by
    intro s hs st avgComp
    have hcomp_i : ∀ i : Fin n,
        ‖C (localDelta (fun ω' ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω').theta) g s η_l K i ω +
          st.err i)‖ ^ 2 ≤ M := by
      intro i
      let z :=
        localDelta (fun ω' ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω').theta) g s η_l K i ω +
          st.err i
      have htri : ‖C z‖ ^ 2 ≤ 2 * ‖C z - z‖ ^ 2 + 2 * ‖z‖ ^ 2 := by
        have h1 : ‖C z‖ ≤ ‖C z - z‖ + ‖z‖ := by
          simpa using norm_add_le (C z - z) z
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (‖C z - z‖ - ‖z‖)]
      have hq_sq : q_C ^ 2 ≤ q ^ 2 := sq_le_sq' (by linarith [hC.nonneg]) hqC
      have hCz : ‖C z - z‖ ^ 2 ≤ q ^ 2 * ‖z‖ ^ 2 :=
        (hC.norm_sub_sq_le z).trans (mul_le_mul_of_nonneg_right hq_sq (sq_nonneg _))
      have hz : ‖z‖ ^ 2 ≤ 2 * (η_l ^ 2 * (K : ℝ) ^ 2 * G ^ 2) +
          2 * (4 * η_l ^ 2 * q ^ 2 * (K : ℝ) ^ 2 * G ^ 2 / (1 - q ^ 2) ^ 2) := by
        have h2 := norm_add_sq_le_two_sq'
          (localDelta (fun ω' ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω').theta) g s η_l K i ω)
          (st.err i)
        have hΔ := localDelta_norm_le
          (fun ω' ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω').theta)
          g s K η_l G hη_l (hgrad.2 s hs) i ω
        have hΔ2 : ‖localDelta (fun ω' ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω').theta)
            g s η_l K i ω‖ ^ 2 ≤ η_l ^ 2 * (K : ℝ) ^ 2 * G ^ 2 := by
          simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hΔ 2
        have herr2 : ‖st.err i‖ ^ 2 ≤
            4 * η_l ^ 2 * q ^ 2 * (K : ℝ) ^ 2 * G ^ 2 / (1 - q ^ 2) ^ 2 := by
          have herrC := fedEfAms_err_norm_sq_le θ₀ hC g hgrad hη_l hs.le i ω
          have hden : (1 - q ^ 2) ^ 2 ≤ (1 - q_C ^ 2) ^ 2 := sq_le_sq' (by linarith) (by linarith)
          have hnum : 4 * η_l ^ 2 * q_C ^ 2 * (K : ℝ) ^ 2 * G ^ 2 ≤
              4 * η_l ^ 2 * q ^ 2 * (K : ℝ) ^ 2 * G ^ 2 := by
            have hfac : 0 ≤ 4 * η_l ^ 2 * (K : ℝ) ^ 2 * G ^ 2 := by positivity
            nlinarith
          calc ‖st.err i‖ ^ 2
              ≤ 4 * η_l ^ 2 * q_C ^ 2 * (K : ℝ) ^ 2 * G ^ 2 / (1 - q_C ^ 2) ^ 2 := herrC
            _ ≤ 4 * η_l ^ 2 * q ^ 2 * (K : ℝ) ^ 2 * G ^ 2 / (1 - q_C ^ 2) ^ 2 :=
                div_le_div_of_nonneg_right hnum (sq_nonneg _)
            _ ≤ 4 * η_l ^ 2 * q ^ 2 * (K : ℝ) ^ 2 * G ^ 2 / (1 - q ^ 2) ^ 2 :=
                div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h1q) hden
        nlinarith
      calc ‖C z‖ ^ 2
          ≤ 2 * (q ^ 2 + 1) * ‖z‖ ^ 2 := by linarith
        _ ≤ 2 * (q ^ 2 + 1) * (2 * (η_l ^ 2 * (K : ℝ) ^ 2 * G ^ 2) +
            2 * (4 * η_l ^ 2 * q ^ 2 * (K : ℝ) ^ 2 * G ^ 2 / (1 - q ^ 2) ^ 2)) := by
            nlinarith
        _ = M := by
            dsimp only [M]
            field_simp [h1q.ne']
            ring
    have hcoord_sq : (avgComp j) ^ 2 ≤ ‖avgComp‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le avgComp j) 2
    have hnorm_sq : ‖avgComp‖ ^ 2 ≤ M := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [avgComp, hM_nn]
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hnorm_le : ‖avgComp‖ ≤ Real.sqrt M := by
          dsimp only [avgComp]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
          have hsum : ‖∑ i : Fin n,
              C (localDelta (fun ω' ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω').theta)
                g s η_l K i ω + st.err i)‖ ≤ (n : ℝ) * Real.sqrt M :=
            (norm_sum_le _ _).trans (by
              simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
                Real.le_sqrt_of_sq_le (hcomp_i i))
          calc (n : ℝ)⁻¹ * ‖∑ i : Fin n,
                  C (localDelta (fun ω' ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω').theta)
                    g s η_l K i ω + st.err i)‖
              ≤ (n : ℝ)⁻¹ * ((n : ℝ) * Real.sqrt M) :=
                  mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
            _ = Real.sqrt M := by field_simp [hn_pos.ne']
        simpa [Real.sq_sqrt hM_nn] using pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    exact hcoord_sq.trans hnorm_sq
  have hboth : ∀ s ≤ T,
      (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω).sec j ≤ M ∧
      (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω).vHat j ≤ M := by
    intro s hs
    induction s with
    | zero => simp [hM_nn]
    | succ s ih =>
      have hs_lt : s < T := Nat.lt_of_succ_le hs
      obtain ⟨hsec_s, hvHat_s⟩ := ih hs_lt.le
      have hcomp_s := havgComp_sq s hs_lt
      rw [fedEfAmsSeq_succ]
      dsimp only
      have hsec_succ :
          β₂ * (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω).sec j +
            (1 - β₂) * (((n : ℝ)⁻¹ • ∑ i : Fin n, C (localDelta (fun ω' ↦
              (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω').theta) g s η_l K i ω +
              (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω).err i)) j) ^ 2 ≤ M := by
        nlinarith
      exact ⟨hsec_succ, max_le hsec_succ hvHat_s⟩
  exact (hboth t ht).2

/-- Exact coordinatewise virtual-iterate recurrence for Fed-EF-AMS:
$$x_{t+1,j} = x_{t,j} - \eta \frac{\overline{\Delta}_{t,j}}{\sqrt{\hat{v}_{t+1,j} + \epsilon}} +
\eta \frac{\beta_1}{1 - \beta_1} D_{t+1,j} m'_{t,j} + \eta D_{t+1,j} \mathcal{E}_{t,j}$$
for all $t \ge 0$, whenever $\beta_1 \ne 1$. -/
theorem fedEfAmsVirtual_succ {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η η_l β₁ β₂ ε : ℝ) (hβ₁ : β₁ ≠ 1) (t : ℕ) (ω : Ω) (j : Fin d) :
    let st := fun s ↦ fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω
    let θSeq := fun s ω' ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω').theta
    let errSeq := fun s ω' ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω').err
    let m' := uncompressedMom θSeq g K η_l β₁
    let E := errorMom errSeq β₁
    let D := invSqrtDiff st ε
    fedEfAmsVirtual θ₀ C g K η η_l β₁ β₂ ε (t + 1) ω j =
      fedEfAmsVirtual θ₀ C g K η η_l β₁ β₂ ε t ω j -
        η * (avgDelta (θSeq t) g t η_l K ω j / Real.sqrt ((st (t + 1)).vHat j + ε)) +
        η * (β₁ / (1 - β₁)) * D (t + 1) j * m' t ω j +
        η * D (t + 1) j * E t ω j := by
  intro st θSeq errSeq m' E D
  have hmom_plus_E : ∀ s, (st (s + 1)).mom + E (s + 1) ω = m' (s + 1) ω + E s ω := by
    intro s
    induction s with
    | zero =>
      ext l
      have h0_mom : (st 0).mom = 0 := rfl
      have h0_err : ∀ i, (st 0).err i = 0 := fun _ ↦ rfl
      change (β₁ • (st 0).mom + (1 - β₁) • ((n : ℝ)⁻¹ • ∑ i : Fin n,
          C (localDelta (θSeq 0) g 0 η_l K i ω + (st 0).err i))) l +
        (β₁ • E 0 ω + (1 - β₁) • ((n : ℝ)⁻¹ • ∑ i : Fin n,
          ((st 0).err i + localDelta (θSeq 0) g 0 η_l K i ω -
            C (localDelta (θSeq 0) g 0 η_l K i ω + (st 0).err i)))) l =
        (β₁ • m' 0 ω + (1 - β₁) • avgDelta (θSeq 0) g 0 η_l K ω) l + E 0 ω l
      simp only [h0_mom, h0_err, E, errorMom_zero, m', uncompressedMom_zero, avgDelta_def,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        finset_sum_apply', zero_add, add_zero, mul_zero]
      rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib]
      refine congrArg (fun z ↦ (1 - β₁) * ((n : ℝ)⁻¹ * z)) ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    | succ s ih =>
      ext l
      have hih_coord : (st (s + 1)).mom l + E (s + 1) ω l = m' (s + 1) ω l + E s ω l := by
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v l) ih
      change (β₁ • (st (s + 1)).mom + (1 - β₁) • ((n : ℝ)⁻¹ • ∑ i : Fin n,
          C (localDelta (θSeq (s + 1)) g (s + 1) η_l K i ω + (st (s + 1)).err i))) l +
        (β₁ • E (s + 1) ω + (1 - β₁) • ((n : ℝ)⁻¹ • ∑ i : Fin n,
          ((st (s + 1)).err i + localDelta (θSeq (s + 1)) g (s + 1) η_l K i ω -
            C (localDelta (θSeq (s + 1)) g (s + 1) η_l K i ω + (st (s + 1)).err i)))) l =
        (β₁ • m' (s + 1) ω + (1 - β₁) • avgDelta (θSeq (s + 1)) g (s + 1) η_l K ω) l +
        (β₁ • E s ω + (1 - β₁) • ((n : ℝ)⁻¹ • ∑ i : Fin n, errSeq (s + 1) ω i)) l
      have herr_eq : ∀ i : Fin n, errSeq (s + 1) ω i = (st (s + 1)).err i := fun _ ↦ rfl
      simp_rw [herr_eq]
      simp only [avgDelta_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, finset_sum_apply']
      have hsum_eq :
          (∑ x : Fin n, C (localDelta (θSeq (s + 1)) g (s + 1) η_l K x ω +
            (st (s + 1)).err x) l) +
          (∑ x : Fin n, ((st (s + 1)).err x l +
            localDelta (θSeq (s + 1)) g (s + 1) η_l K x ω l -
            C (localDelta (θSeq (s + 1)) g (s + 1) η_l K x ω +
              (st (s + 1)).err x) l)) =
          (∑ x : Fin n, localDelta (θSeq (s + 1)) g (s + 1) η_l K x ω l) +
          (∑ x : Fin n, (st (s + 1)).err x l) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        ring
      calc
        (β₁ * (st (s + 1)).mom l +
          (1 - β₁) * ((n : ℝ)⁻¹ * ∑ x : Fin n,
            C (localDelta (θSeq (s + 1)) g (s + 1) η_l K x ω +
              (st (s + 1)).err x) l)) +
        (β₁ * E (s + 1) ω l +
          (1 - β₁) * ((n : ℝ)⁻¹ * ∑ x : Fin n,
            ((st (s + 1)).err x l +
              localDelta (θSeq (s + 1)) g (s + 1) η_l K x ω l -
              C (localDelta (θSeq (s + 1)) g (s + 1) η_l K x ω +
                (st (s + 1)).err x) l)))
          = β₁ * ((st (s + 1)).mom l + E (s + 1) ω l) +
            (1 - β₁) * ((n : ℝ)⁻¹ *
              ((∑ x : Fin n, C (localDelta (θSeq (s + 1)) g (s + 1) η_l K x ω +
                (st (s + 1)).err x) l) +
              (∑ x : Fin n, ((st (s + 1)).err x l +
                localDelta (θSeq (s + 1)) g (s + 1) η_l K x ω l -
                C (localDelta (θSeq (s + 1)) g (s + 1) η_l K x ω +
                  (st (s + 1)).err x) l)))) := by ring
        _ = β₁ * (m' (s + 1) ω l + E s ω l) +
            (1 - β₁) * ((n : ℝ)⁻¹ *
              ((∑ x : Fin n, localDelta (θSeq (s + 1)) g (s + 1) η_l K x ω l) +
              (∑ x : Fin n, (st (s + 1)).err x l))) := by
            rw [hsum_eq, hih_coord]
        _ = (β₁ * m' (s + 1) ω l +
              (1 - β₁) * ((n : ℝ)⁻¹ *
                ∑ x : Fin n, localDelta (θSeq (s + 1)) g (s + 1) η_l K x ω l)) +
            (β₁ * E s ω l +
              (1 - β₁) * ((n : ℝ)⁻¹ *
                ∑ x : Fin n, (st (s + 1)).err x l)) := by ring
  have hmom_coord : (st (t + 1)).mom j + E (t + 1) ω j = m' (t + 1) ω j + E t ω j := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) (hmom_plus_E t)
  have h1β : 1 - β₁ ≠ 0 := sub_ne_zero.mpr hβ₁.symm
  have hm'_eq :
      m' (t + 1) ω j + (β₁ / (1 - β₁)) * m' (t + 1) ω j =
        avgDelta (θSeq t) g t η_l K ω j + (β₁ / (1 - β₁)) * m' t ω j := by
    simp only [m', uncompressedMom_succ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [h1β]
    ring
  have hvPrev : (st (t + 1)).vHatPrev j = (st t).vHat j := rfl
  have hD_eq : D (t + 1) j =
      (Real.sqrt ((st t).vHat j + ε))⁻¹ - (Real.sqrt ((st (t + 1)).vHat j + ε))⁻¹ := by
    simp only [D, invSqrtDiff_succ_apply, hvPrev]
  have hθ_succ : (st (t + 1)).theta j =
      (st t).theta j - η * ((st (t + 1)).mom j / Real.sqrt ((st (t + 1)).vHat j + ε)) := by
    simp only [st, fedEfAmsSeq_succ]
  rw [fedEfAmsVirtual_apply, fedEfAmsVirtual_apply, hθ_succ, hD_eq]
  change (st t).theta j - η * ((st (t + 1)).mom j / Real.sqrt ((st (t + 1)).vHat j + ε)) -
      η * ((E (t + 1) ω j + (β₁ / (1 - β₁)) * m' (t + 1) ω j) /
        Real.sqrt ((st (t + 1)).vHat j + ε)) =
    (st t).theta j - η * ((E t ω j + (β₁ / (1 - β₁)) * m' t ω j) /
        Real.sqrt ((st t).vHat j + ε)) -
      η * (avgDelta (θSeq t) g t η_l K ω j / Real.sqrt ((st (t + 1)).vHat j + ε)) +
      η * (β₁ / (1 - β₁)) *
        ((Real.sqrt ((st t).vHat j + ε))⁻¹ - (Real.sqrt ((st (t + 1)).vHat j + ε))⁻¹) *
        m' t ω j +
      η * ((Real.sqrt ((st t).vHat j + ε))⁻¹ - (Real.sqrt ((st (t + 1)).vHat j + ε))⁻¹) *
        E t ω j
  have hcomb :
      (st (t + 1)).mom j + (E (t + 1) ω j + (β₁ / (1 - β₁)) * m' (t + 1) ω j) =
        avgDelta (θSeq t) g t η_l K ω j + (E t ω j + (β₁ / (1 - β₁)) * m' t ω j) := by
    linarith [hmom_coord, hm'_eq]
  rw [div_eq_mul_inv _ (Real.sqrt ((st (t + 1)).vHat j + ε)),
    div_eq_mul_inv _ (Real.sqrt ((st (t + 1)).vHat j + ε)),
    div_eq_mul_inv _ (Real.sqrt ((st t).vHat j + ε)),
    div_eq_mul_inv _ (Real.sqrt ((st (t + 1)).vHat j + ε))]
  calc (st t).theta j - η * ((st (t + 1)).mom j * (Real.sqrt ((st (t + 1)).vHat j + ε))⁻¹) -
        η * ((E (t + 1) ω j + (β₁ / (1 - β₁)) * m' (t + 1) ω j) *
          (Real.sqrt ((st (t + 1)).vHat j + ε))⁻¹)
      = (st t).theta j -
          η * (((st (t + 1)).mom j + (E (t + 1) ω j + (β₁ / (1 - β₁)) * m' (t + 1) ω j)) *
            (Real.sqrt ((st (t + 1)).vHat j + ε))⁻¹) := by ring
    _ = (st t).theta j -
          η * ((avgDelta (θSeq t) g t η_l K ω j + (E t ω j + (β₁ / (1 - β₁)) * m' t ω j)) *
            (Real.sqrt ((st (t + 1)).vHat j + ε))⁻¹) := by rw [hcomb]
    _ = (st t).theta j - η * ((E t ω j + (β₁ / (1 - β₁)) * m' t ω j) *
            (Real.sqrt ((st t).vHat j + ε))⁻¹) -
          η * (avgDelta (θSeq t) g t η_l K ω j * (Real.sqrt ((st (t + 1)).vHat j + ε))⁻¹) +
          η * (β₁ / (1 - β₁)) *
            ((Real.sqrt ((st t).vHat j + ε))⁻¹ - (Real.sqrt ((st (t + 1)).vHat j + ε))⁻¹) *
            m' t ω j +
          η * ((Real.sqrt ((st t).vHat j + ε))⁻¹ - (Real.sqrt ((st (t + 1)).vHat j + ε))⁻¹) *
            E t ω j := by ring

end Lemma7BoundVAndVirtual

/-! ### Lemma 8: Telescoping bounds for $D_t$ -/

section Lemma8BoundDifference

/-- **Lemma 8, Part 1**: telescoping $\ell_1$-norm sum bound
$\sum_{t=0}^{T-1} \|D_{t+1}\|_1 \le \frac{d}{\sqrt{\epsilon}}$. -/
theorem invSqrtDiff_l1_sum_le {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η η_l β₁ β₂ ε : ℝ)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hε : 0 < ε) (T : ℕ) (ω : Ω) :
    let st := fun s ↦ fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω
    ∑ t ∈ Finset.range T, ∑ j : Fin d, |invSqrtDiff st ε (t + 1) j| ≤
      (d : ℝ) / Real.sqrt ε := by
  intro st
  have hnonneg : ∀ t : ℕ, ∀ j : Fin d, 0 ≤ invSqrtDiff st ε (t + 1) j := by
    intro t j
    obtain ⟨_, hv0, hv_mono⟩ := fedEfAms_sec_nonneg_and_vHat_mono θ₀ C g K η η_l β₁ β₂ ε
      hβ₂0 hβ₂1 t ω j
    change 0 ≤ (Real.sqrt ((st t).vHat j + ε))⁻¹ - (Real.sqrt ((st (t + 1)).vHat j + ε))⁻¹
    have hpos1 : 0 < Real.sqrt ((st t).vHat j + ε) := Real.sqrt_pos.mpr (by linarith)
    have hle : Real.sqrt ((st t).vHat j + ε) ≤ Real.sqrt ((st (t + 1)).vHat j + ε) :=
      Real.sqrt_le_sqrt (by linarith)
    exact sub_nonneg.mpr (inv_anti₀ hpos1 hle)
  have habs_eq :
      (∑ t ∈ Finset.range T, ∑ j : Fin d, |invSqrtDiff st ε (t + 1) j|) =
        ∑ j : Fin d, ∑ t ∈ Finset.range T,
          ((Real.sqrt ((st t).vHat j + ε))⁻¹ - (Real.sqrt ((st (t + 1)).vHat j + ε))⁻¹) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    rw [abs_of_nonneg (hnonneg t j)]
    rfl
  rw [habs_eq]
  have hcoord_le : ∀ j : Fin d,
      (∑ t ∈ Finset.range T,
        ((Real.sqrt ((st t).vHat j + ε))⁻¹ - (Real.sqrt ((st (t + 1)).vHat j + ε))⁻¹)) ≤
        (Real.sqrt ε)⁻¹ := by
    intro j
    rw [Finset.sum_range_sub' (fun s ↦ (Real.sqrt ((st s).vHat j + ε))⁻¹) T]
    have hv0 : (st 0).vHat j = 0 := by simp [st]
    obtain ⟨_, hvT, _⟩ := fedEfAms_sec_nonneg_and_vHat_mono θ₀ C g K η η_l β₁ β₂ ε
      hβ₂0 hβ₂1 T ω j
    have hinv_nn : 0 ≤ (Real.sqrt ((st T).vHat j + ε))⁻¹ :=
      inv_nonneg.mpr (Real.sqrt_nonneg _)
    rw [hv0, zero_add]
    linarith
  calc ∑ j : Fin d, ∑ t ∈ Finset.range T,
        ((Real.sqrt ((st t).vHat j + ε))⁻¹ - (Real.sqrt ((st (t + 1)).vHat j + ε))⁻¹)
      ≤ ∑ _j : Fin d, (Real.sqrt ε)⁻¹ := Finset.sum_le_sum fun j _ ↦ hcoord_le j
    _ = (d : ℝ) / Real.sqrt ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]

/-- **Lemma 8, Part 2**: telescoping squared-$\ell_2$ norm sum
bound $\sum_{t=0}^{T-1} \|D_{t+1}\|^2 \le \frac{d}{\epsilon}$. -/
theorem invSqrtDiff_norm_sq_sum_le {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η η_l β₁ β₂ ε : ℝ)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hε : 0 < ε) (T : ℕ) (ω : Ω) :
    let st := fun s ↦ fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω
    ∑ t ∈ Finset.range T, ‖invSqrtDiff st ε (t + 1)‖ ^ 2 ≤ (d : ℝ) / ε := by
  intro st
  have hsq_le : ∀ t : ℕ, ∀ j : Fin d,
      (invSqrtDiff st ε (t + 1) j) ^ 2 ≤
        ((st t).vHat j + ε)⁻¹ - ((st (t + 1)).vHat j + ε)⁻¹ := by
    intro t j
    obtain ⟨_, hv0, hv_mono⟩ := fedEfAms_sec_nonneg_and_vHat_mono θ₀ C g K η η_l β₁ β₂ ε
      hβ₂0 hβ₂1 t ω j
    let a : ℝ := (Real.sqrt ((st t).vHat j + ε))⁻¹
    let b : ℝ := (Real.sqrt ((st (t + 1)).vHat j + ε))⁻¹
    have hpos1 : 0 < Real.sqrt ((st t).vHat j + ε) := Real.sqrt_pos.mpr (by linarith)
    have hle : Real.sqrt ((st t).vHat j + ε) ≤ Real.sqrt ((st (t + 1)).vHat j + ε) :=
      Real.sqrt_le_sqrt (by linarith)
    have hb_nn : 0 ≤ b := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hba : b ≤ a := inv_anti₀ hpos1 hle
    have h1 : (a - b) ^ 2 ≤ (a - b) * (a + b) := by nlinarith
    have ha2 : a ^ 2 = ((st t).vHat j + ε)⁻¹ := by
      dsimp only [a]
      rw [inv_pow, Real.sq_sqrt (by linarith)]
    have hb2 : b ^ 2 = ((st (t + 1)).vHat j + ε)⁻¹ := by
      dsimp only [b]
      rw [inv_pow, Real.sq_sqrt (by linarith)]
    have hdiff : (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
    change (a - b) ^ 2 ≤ ((st t).vHat j + ε)⁻¹ - ((st (t + 1)).vHat j + ε)⁻¹
    linarith
  have hsum_eq :
      (∑ t ∈ Finset.range T, ‖invSqrtDiff st ε (t + 1)‖ ^ 2) =
        ∑ j : Fin d, ∑ t ∈ Finset.range T, (invSqrtDiff st ε (t + 1) j) ^ 2 := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_comm
  rw [hsum_eq]
  have hcoord_le : ∀ j : Fin d,
      (∑ t ∈ Finset.range T, (invSqrtDiff st ε (t + 1) j) ^ 2) ≤ ε⁻¹ := by
    intro j
    calc ∑ t ∈ Finset.range T, (invSqrtDiff st ε (t + 1) j) ^ 2
        ≤ ∑ t ∈ Finset.range T, (((st t).vHat j + ε)⁻¹ - ((st (t + 1)).vHat j + ε)⁻¹) :=
            Finset.sum_le_sum fun t _ ↦ hsq_le t j
      _ = ((st 0).vHat j + ε)⁻¹ - ((st T).vHat j + ε)⁻¹ :=
            Finset.sum_range_sub' (fun s ↦ ((st s).vHat j + ε)⁻¹) T
      _ ≤ ε⁻¹ := by
          have hv0 : (st 0).vHat j = 0 := by simp [st]
          obtain ⟨_, hvT, _⟩ := fedEfAms_sec_nonneg_and_vHat_mono θ₀ C g K η η_l β₁ β₂ ε
            hβ₂0 hβ₂1 T ω j
          have hinv_nn : 0 ≤ ((st T).vHat j + ε)⁻¹ := inv_nonneg.mpr (by linarith)
          rw [hv0, zero_add]
          linarith
  calc ∑ j : Fin d, ∑ t ∈ Finset.range T, (invSqrtDiff st ε (t + 1) j) ^ 2
      ≤ ∑ _j : Fin d, ε⁻¹ := Finset.sum_le_sum fun j _ ↦ hcoord_le j
    _ = (d : ℝ) / ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]

/-- Euclidean norm is bounded by the coordinatewise $\ell_1$ norm: $\|v\| \le \sum_j |v_j|$. -/
lemma norm_invSqrtDiff_le_sum_abs {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ≤ ∑ j : Fin d, |v j| := by
  have hsq : ‖v‖ ^ 2 ≤ (∑ j : Fin d, |v j|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have habs : ∑ j : Fin d, (v j) ^ 2 = ∑ j : Fin d, |v j| ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ (sq_abs (v j)).symm
    rw [habs]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ abs_nonneg (v j)
  exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Coordinatewise Hadamard product norm bound: $\|u \odot v\| \le \|u\| \|v\|$. -/
lemma norm_coordMul_le_norm_mul {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ‖(WithLp.toLp 2 fun j ↦ u j * v j : EuclideanSpace ℝ (Fin d))‖ ≤ ‖u‖ * ‖v‖ := by
  have hsq :
      ‖(WithLp.toLp 2 fun j ↦ u j * v j : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [mul_pow]
    have hvj : (v j) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j) 2
    exact mul_le_mul_of_nonneg_left hvj (sq_nonneg (u j))
  exact le_of_sq_le_sq hsq (by positivity)

end Lemma8BoundDifference

end Papers.arxiv_2211_14292
