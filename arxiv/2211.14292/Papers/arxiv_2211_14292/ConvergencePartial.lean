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

public import Papers.arxiv_2211_14292.PartialParticipation

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Partial-Participation Fed-EF-SGD Convergence Rate (Theorem 4)

Formalization of the convergence theorem and tuned step-size asymptotic rate for
partial-participation Fed-EF-SGD (`\label{theo:partial-simple}`, Appendix
`\ref{app sec:partial-simple}`) from Xiaoyun Li and Ping Li (*Analysis of Error Feedback in
Federated Non-Convex Optimization with Biased Compression*, `arXiv:2211.14292v1`):

- **Error-accumulator recurrence bound**: `sum_partial_avgErr_norm_sq_le` bounding
  $\sum_{t=0}^{T-1}\mathbb{E}\bigl[\bigl\|\frac{1}{m}\sum_{i=1}^n e_{t,i}\bigr\|^2\bigr]$
  using the without-replacement variance identity (`uniform_powersetCard_partial_update_le`),
  `avgDelta_norm_sq_bound_local`, and `partial_per_client_err_sum_le`.
- **Theorem 4 (`\label{theo:partial-simple}`, repaired)**: `fedEfPartial_convergence` under the
  repaired step-size bound `128 * C₁ * n ^ 2 * K * L * η * η_l ≤ m ^ 2`.
- **Tuned step-size rate**: `fedEfPartial_coro_rate`, specializing to $\eta = \sqrt{K m}$ and
  $\eta_l = \frac{\sqrt{m}}{8 K L \sqrt{T n}}$ to recover the
  $O\bigl(\sqrt{\frac{n}{m}}\bigl(\frac{f(\theta_0) - f(\theta^*) + \sigma^2}{\sqrt{T K m}} +
  \frac{\sqrt{K}}{\sqrt{T m}}\sigma_g^2\bigr)\bigr)$ partial-participation convergence rate.

## Main declarations

- **Theorem 4 & tuned rate**: `fedEfPartial_convergence`, `fedEfPartial_coro_rate`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2211.14292v1`):
- `\label{theo:partial-simple}` & `\label{app sec:partial-simple}`: `fedEfPartial_convergence`,
  `fedEfPartial_coro_rate`.

## Formalization Notes

- **Omitted $m^2 / n^2$ factor in Theorem 4 step-size condition**: In `arxiv.tex:443`, the fifth
  condition `32 * C₁ * K * L * η * η_l ≤ 1` omits the $m^2 / n^2$ ratio present in the
  error-accumulator bound (`arxiv.tex:1812`, `1831`). `fedEfPartial_convergence` states the
  repaired condition `128 * C₁ * n ^ 2 * K * L * η * η_l ≤ m ^ 2`; counterexample in
  `PartialWitnesses.lean`.
-/

@[expose] public section

open Filter Finset MeasureTheory Optimization ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2211_14292

section ConvergencePartial

private lemma inner_grad_avgDelta_M_eq {n d : ℕ} {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m₀} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {M : ℕ → Ω → Finset (Fin n)}
    {T K m : ℕ} {η_l σ σ_g : ℝ} (hsmooth : IsSmoothClients L f gradF)
    (hvar : HasBoundedVariance P ℱ gradF g θ T K η_l σ σ_g)
    (hsamp : IsUniformClientSampling P ℱ g θ M T K m η_l) {t : ℕ} (ht : t < T) :
    ∫ ω, ⟪clientAvgGrad gradF (θ t ω),
        (m : ℝ)⁻¹ • ∑ i ∈ M t ω, localDelta (θ t) g t η_l K i ω⟫ ∂P =
      ∫ ω, ⟪clientAvgGrad gradF (θ t ω), avgDelta (θ t) g t η_l K ω⟫ ∂P := by
  have hm1 := hsamp.1; have hmn := hsamp.2.1
  have hn1 : 1 ≤ n := hm1.trans hmn
  have hch_pos : (0 : ℝ) < Nat.choose n m := Nat.cast_pos.mpr (Nat.choose_pos hmn)
  let Sm := Finset.powersetCard m (Finset.univ : Finset (Fin n))
  let Δ : Fin n → Ω → EuclideanSpace ℝ (Fin d) := fun i ω ↦ localDelta (θ t) g t η_l K i ω
  obtain ⟨hth_sm, hth_lp⟩ := hvar.2.2.1 t ht
  have havg_sm : StronglyMeasurable[roundPreSamplingSigma ℱ g θ K η_l t]
      (fun ω ↦ clientAvgGrad gradF (θ t ω)) := by
    have hfun : (fun ω ↦ clientAvgGrad gradF (θ t ω)) =
        (n : ℝ)⁻¹ • ∑ i : Fin n, fun ω ↦ gradF i (θ t ω) := by
      ext ω j; simp [clientAvgGrad_def]
    rw [hfun]
    exact ((Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
      (hsmooth.2 i).continuous_grad.comp_stronglyMeasurable hth_sm).const_smul (n : ℝ)⁻¹).mono
      (by rw [roundPreSamplingSigma_def]; exact le_sup_left)
  have havg_lp := memLp_clientAvgGrad_of_memLp hsmooth
    (hth_sm.mono (ℱ.le _)).aestronglyMeasurable hth_lp
  let F_in : Finset (Fin n) → Ω → ℝ := fun S ω ↦
    ⟪clientAvgGrad gradF (θ t ω), (m : ℝ)⁻¹ • ∑ i ∈ S, Δ i ω⟫
  have hF_sm : ∀ S ∈ Sm, StronglyMeasurable[roundPreSamplingSigma ℱ g θ K η_l t] (F_in S) :=
    fun S _ ↦ havg_sm.inner ((Finset.stronglyMeasurable_fun_sum S fun i _ ↦
      localDelta_sm_preSampling t i).const_smul (m : ℝ)⁻¹)
  have hF_int : ∀ S ∈ Sm, Integrable (F_in S) P := fun S _ ↦ integrable_inner_of_memLp havg_lp
    ((memLp_finsetSum_conv S fun i _ ↦ memLp_localDelta hvar ht i).const_smul (m : ℝ)⁻¹)
  have hunif := (integral_uniformClientSampling_eq hsamp ht F_in hF_sm hF_int).2
  change ∫ ω, F_in (M t ω) ω ∂P = _
  rw [hunif]
  have hsum_in : (Nat.choose n m : ℝ)⁻¹ * ∑ S ∈ Sm, ∫ ω, F_in S ω ∂P =
      ∫ ω, ⟪clientAvgGrad gradF (θ t ω), (Nat.choose n m : ℝ)⁻¹ •
        ∑ S ∈ Sm, (m : ℝ)⁻¹ • ∑ i ∈ S, Δ i ω⟫ ∂P := by
    have hint1 : Integrable (fun ω ↦ ∑ S ∈ Sm, F_in S ω) P := integrable_finsetSum Sm hF_int
    rw [← integral_finsetSum Sm hF_int, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    dsimp only [F_in]; rw [inner_smul_right, inner_sum]
  rw [hsum_in]
  refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
  dsimp only [Sm]
  rw [uniform_powersetCard_mean hm1 hmn (fun i ↦ Δ i ω), avgDelta_def]

private lemma memLp_avgDelta_M {n d : ℕ} {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ m₀}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {M : ℕ → Ω → Finset (Fin n)}
    {T K m : ℕ} {η_l σ σ_g : ℝ}
    (hvar : HasBoundedVariance P ℱ gradF g θ T K η_l σ σ_g)
    (hsamp : IsUniformClientSampling P ℱ g θ M T K m η_l) {t : ℕ} (ht : t < T) :
    MemLp (fun ω ↦ (m : ℝ)⁻¹ • ∑ i ∈ M t ω, localDelta (θ t) g t η_l K i ω) 2 P := by
  obtain ⟨_, hM_meas, _, _⟩ := hsamp.2.2 t ht
  have hset_m0 : ∀ i : Fin n, NullMeasurableSet {ω | i ∈ M t ω} P := fun i ↦
    (ℱ.le _ _ (hM_meas (.of_discrete :
      MeasurableSet {S : Finset (Fin n) | i ∈ S}))).nullMeasurableSet
  have hfn : (fun ω ↦ (m : ℝ)⁻¹ • ∑ i ∈ M t ω, localDelta (θ t) g t η_l K i ω) =
      fun ω ↦ (m : ℝ)⁻¹ • ∑ i : Fin n,
        {ω' | i ∈ M t ω'}.indicator (localDelta (θ t) g t η_l K i) ω := by
    funext ω; congr 1
    rw [show (∑ i : Fin n, {ω' | i ∈ M t ω'}.indicator (localDelta (θ t) g t η_l K i) ω) =
        ∑ i : Fin n, if i ∈ M t ω then localDelta (θ t) g t η_l K i ω else 0 from
      Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ M t ω <;> simp [hi]]
    rw [← Finset.sum_filter, Finset.filter_univ_mem]
  rw [hfn]
  exact (memLp_finsetSum_conv (p := (2 : ℝ≥0∞)) Finset.univ fun i _ ↦
    MemLp.indicator (s := {ω' | i ∈ M t ω'}) (hset_m0 i) (memLp_localDelta hvar ht i)).const_smul
    (m : ℝ)⁻¹

private lemma cprime_mul_n_le_two_mul_sub {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    (((n - m : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) * (n : ℝ) ≤ 2 * ((n - m : ℕ) : ℝ) := by
  have hn1 : 1 ≤ n := hm1.trans hmn
  rcases Nat.eq_or_lt_of_le hn1 with rfl | hn2
  · have hm_eq : m = 1 := by omega
    subst hm_eq; simp
  · have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
      have : n ≤ 2 * (n - 1) := by omega
      exact_mod_cast this
    rw [div_mul_eq_mul_div, div_le_iff₀ hn1_pos, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (n - m))).trans_eq (by ring)

private lemma sum_partial_avgErr_norm_sq_le {n d : ℕ} {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m₀} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_C q_A q : ℝ}
    (hC_meas : Measurable C) (hC : IsDeviateCompressor C q_C)
    (hsmooth : IsSmoothClients L f gradF)
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (M : ℕ → Ω → Finset (Fin n)) {T K m : ℕ} (hT : 1 ≤ T) (hn : 1 ≤ n)
    {η η_l σ σ_g : ℝ}
    (hvar : HasBoundedVariance P ℱ gradF g
      (fun t ω ↦ (fedEfPartialSeq θ₀ C g M K m η η_l t ω).theta) T K η_l σ σ_g)
    (hsamp : IsUniformClientSampling P ℱ g
      (fun t ω ↦ (fedEfPartialSeq θ₀ C g M K m η η_l t ω).theta) M T K m η_l)
    (hη_l_nonneg : 0 ≤ η_l) (hη_l : 6 * (K : ℝ) * L * η_l ≤ 1)
    (hdisc : HasCompressionDiscrepancy P C
      (fun t i ω ↦ localDelta
        (fun ω' ↦ (fedEfPartialSeq θ₀ C g M K m η η_l t ω').theta) g t η_l K i ω)
      (fun t i ω ↦ (fedEfPartialSeq θ₀ C g M K m η η_l t ω).err i) T q_A)
    (hqC : q_C ≤ q) (hqA : q_A ≤ q) (hq1 : q < 1) :
    let θ : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
      fun t ω ↦ (fedEfPartialSeq θ₀ C g M K m η η_l t ω).theta
    let C₁ : ℝ := q ^ 2 / (1 - q ^ 2) ^ 3
    ∑ t ∈ Finset.range T, ∫ ω, ‖(m : ℝ)⁻¹ •
        ∑ i : Fin n, (fedEfPartialSeq θ₀ C g M K m η η_l t ω).err i‖ ^ 2 ∂P ≤
        (8 * C₁ * η_l ^ 2 / (m : ℝ) ^ 2) * ∑ t ∈ Finset.range T, ∫ ω,
            ‖∑ i : Fin n, ∑ k ∈ Finset.range K, gradF i (localTheta (θ t) g t η_l i k ω)‖ ^ 2 ∂P +
          (8 * C₁ * η_l ^ 2 * (K : ℝ) * (n : ℝ) / (m : ℝ) ^ 2) * (T : ℝ) * σ ^ 2 +
          (560 * C₁ * ((n - m : ℕ) : ℝ) * η_l ^ 2 * (K : ℝ) / (m : ℝ) ^ 2) *
            (T : ℝ) * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
          (3360 * C₁ * ((n - m : ℕ) : ℝ) * η_l ^ 2 * (K : ℝ) ^ 2 / (m : ℝ) ^ 2) *
            ∑ t ∈ Finset.range T, ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P := by
  intro θ C₁
  have hm1 := hsamp.1; have hmn := hsamp.2.1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hch_pos : (0 : ℝ) < Nat.choose n m := Nat.cast_pos.mpr (Nat.choose_pos hmn)
  have hq0 : 0 ≤ q := hC.nonneg.trans hqC
  have h1q2 : 0 < 1 - q ^ 2 := sub_pos.mpr (by nlinarith)
  have h1q2_le1 : 1 - q ^ 2 ≤ 1 := by linarith [sq_nonneg q]
  have hsm_all := fedEfPartial_sm_and_memLp θ₀ hC_meas hC g M hT hvar hsamp
  let e : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) :=
    fun t i ω ↦ (fedEfPartialSeq θ₀ C g M K m η η_l t ω).err i
  let Δ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) :=
    fun t i ω ↦ localDelta (θ t) g t η_l K i ω
  let eTilde : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) :=
    fun t i ω ↦ e t i ω + Δ t i ω - C (Δ t i ω + e t i ω)
  let C' : ℝ := ((n - m : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)
  have hC'_nn : 0 ≤ C' := by dsimp [C']; positivity
  let a : ℕ → ℝ := fun t ↦ ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin n, e t i ω‖ ^ 2 ∂P
  let b1 : ℕ → ℝ := fun t ↦ (4 * q ^ 2 / (1 - q ^ 2) ^ 2) * ((n : ℝ) / (m : ℝ)) ^ 2 *
    ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P
  let b2 : ℕ → ℝ := fun t ↦ (4 * C' * (n : ℝ) / ((m : ℝ) ^ 2 * (1 - q ^ 2))) *
    ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, (‖eTilde t i ω‖ ^ 2 + ‖e t i ω‖ ^ 2) ∂P)
  let β : ℝ := 1 - (m : ℝ) * (1 - q ^ 2) / (2 * (n : ℝ))
  have hmn_le : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hβ0 : 0 ≤ β := by
    dsimp only [β]
    have h1 : (m : ℝ) * (1 - q ^ 2) / (2 * (n : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg q]
    linarith
  have hβ1 : β < 1 := by
    dsimp only [β]; linarith [show 0 < (m : ℝ) * (1 - q ^ 2) / (2 * (n : ℝ)) by positivity]
  have ha0 : a 0 = 0 := by simp [a, e, fedEfPartialSeq_zero]
  have ha_nn : ∀ t, 0 ≤ a t := fun t ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hstep : ∀ t < T, a (t + 1) ≤ β * a t + (1 - β) * (b1 t + b2 t) := by
    intro t ht
    have he_sm : ∀ i : Fin n, StronglyMeasurable[roundPreSamplingSigma ℱ g θ K η_l t] (e t i) :=
      fun i ↦ ((hsm_all t ht.le).2.2.2 i).1.mono
        (by rw [roundPreSamplingSigma_def]; exact le_sup_left)
    have hΔ_sm : ∀ i : Fin n, StronglyMeasurable[roundPreSamplingSigma ℱ g θ K η_l t] (Δ t i) :=
      fun i ↦ localDelta_sm_preSampling t i
    have heT_sm : ∀ i : Fin n,
        StronglyMeasurable[roundPreSamplingSigma ℱ g θ K η_l t] (eTilde t i) := fun i ↦
      ((he_sm i).add (hΔ_sm i)).sub
        ((hC_meas.comp ((hΔ_sm i).add (he_sm i)).measurable).stronglyMeasurable)
    have he_lp : ∀ i : Fin n, MemLp (e t i) 2 P := fun i ↦ ((hsm_all t ht.le).2.2.2 i).2
    have hΔ_lp : ∀ i : Fin n, MemLp (Δ t i) 2 P := fun i ↦ memLp_localDelta hvar ht i
    have heT_lp : ∀ i : Fin n, MemLp (eTilde t i) 2 P := fun i ↦
      ((he_lp i).add (hΔ_lp i)).sub (memLp_comp_deviate_of_memLp hC_meas hC
        ((hΔ_lp i).add (he_lp i)))
    let F_e : Finset (Fin n) → Ω → ℝ := fun S ω ↦
      ‖(m : ℝ)⁻¹ • ∑ i : Fin n, if i ∈ S then eTilde t i ω else e t i ω‖ ^ 2
    have hF_sm : ∀ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
        StronglyMeasurable[roundPreSamplingSigma ℱ g θ K η_l t] (F_e S) := fun S _ ↦
      ((Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ by
        by_cases hi : i ∈ S <;> simp [hi, heT_sm i, he_sm i]).const_smul (m : ℝ)⁻¹).norm.pow 2
    have hF_int : ∀ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
        Integrable (F_e S) P := fun S _ ↦ integrable_norm_sq_of_memLp_conv
      ((memLp_finsetSum_conv Finset.univ fun i _ ↦ by
        by_cases hi : i ∈ S <;> simp [hi, heT_lp i, he_lp i]).const_smul (m : ℝ)⁻¹)
    have hpt_next : (fun ω ↦ ‖(m : ℝ)⁻¹ • ∑ i : Fin n, e (t + 1) i ω‖ ^ 2) =
        fun ω ↦ F_e (M t ω) ω := by
      funext ω; dsimp only [F_e, e, eTilde, Δ, θ]; congr 3
    have hunif := (integral_uniformClientSampling_eq hsamp ht F_e hF_sm hF_int).2
    let Sm := Finset.powersetCard m (Finset.univ : Finset (Fin n))
    have hpt_comb : ∀ ω, (Nat.choose n m : ℝ)⁻¹ * ∑ S ∈ Sm, F_e S ω ≤
        ((m : ℝ) / (n : ℝ)) * ‖(m : ℝ)⁻¹ • ∑ i : Fin n, eTilde t i ω‖ ^ 2 +
          (((n - m : ℕ) : ℝ) / (n : ℝ)) * ‖(m : ℝ)⁻¹ • ∑ i : Fin n, e t i ω‖ ^ 2 +
          (2 * C' / ((m : ℝ) * (n : ℝ))) * ∑ i : Fin n, (‖eTilde t i ω‖ ^ 2 + ‖e t i ω‖ ^ 2) := by
      intro ω
      have hdet := uniform_powersetCard_partial_update_le hm1 hmn (fun i ↦ e t i ω)
        (fun i ↦ eTilde t i ω)
      have hmul := mul_le_mul_of_nonneg_left hdet (inv_nonneg.mpr (sq_nonneg (m : ℝ)))
      have hL : ((m : ℝ) ^ 2)⁻¹ * ((Nat.choose n m : ℝ)⁻¹ *
            ∑ S ∈ Sm, ‖∑ i : Fin n, if i ∈ S then eTilde t i ω else e t i ω‖ ^ 2) =
          (Nat.choose n m : ℝ)⁻¹ * ∑ S ∈ Sm, F_e S ω := by
        rw [← mul_assoc, mul_comm ((m : ℝ) ^ 2)⁻¹, mul_assoc, Finset.mul_sum]; congr 2
        ext S
        dsimp only [F_e]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le), mul_pow,
          inv_pow]
      have hR1 : ((m : ℝ) ^ 2)⁻¹ * (((m : ℝ) / (n : ℝ)) * ‖∑ i : Fin n, eTilde t i ω‖ ^ 2) =
          ((m : ℝ) / (n : ℝ)) * ‖(m : ℝ)⁻¹ • ∑ i : Fin n, eTilde t i ω‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le), mul_pow, inv_pow]; ring
      have hR2 : ((m : ℝ) ^ 2)⁻¹ * ((((n - m : ℕ) : ℝ) / (n : ℝ)) *
            ‖∑ i : Fin n, e t i ω‖ ^ 2) =
          (((n - m : ℕ) : ℝ) / (n : ℝ)) * ‖(m : ℝ)⁻¹ • ∑ i : Fin n, e t i ω‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le), mul_pow, inv_pow]; ring
      have hR3 : ((m : ℝ) ^ 2)⁻¹ *
            ((2 * (m : ℝ) * (((n - m : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) / (n : ℝ)) *
              ∑ i : Fin n, (‖eTilde t i ω‖ ^ 2 + ‖e t i ω‖ ^ 2)) =
          (2 * C' / ((m : ℝ) * (n : ℝ))) * ∑ i : Fin n, (‖eTilde t i ω‖ ^ 2 + ‖e t i ω‖ ^ 2) := by
        dsimp only [C']; field_simp [hm_pos.ne', hn_pos.ne']
      rw [hL, mul_add, mul_add, hR1, hR2, hR3] at hmul; exact hmul
    have hint_eT_sum : Integrable (fun ω ↦ ‖(m : ℝ)⁻¹ • ∑ i : Fin n, eTilde t i ω‖ ^ 2) P :=
      integrable_norm_sq_of_memLp_conv
        ((memLp_finsetSum_conv Finset.univ fun i _ ↦ heT_lp i).const_smul (m : ℝ)⁻¹)
    have hint_e_sum : Integrable (fun ω ↦ ‖(m : ℝ)⁻¹ • ∑ i : Fin n, e t i ω‖ ^ 2) P :=
      integrable_norm_sq_of_memLp_conv
        ((memLp_finsetSum_conv Finset.univ fun i _ ↦ he_lp i).const_smul (m : ℝ)⁻¹)
    have hint_i_sum : ∀ i : Fin n, Integrable (fun ω ↦ ‖eTilde t i ω‖ ^ 2 + ‖e t i ω‖ ^ 2) P :=
      fun i ↦ (integrable_norm_sq_of_memLp_conv (heT_lp i)).add
        (integrable_norm_sq_of_memLp_conv (he_lp i))
    have hint_comb : a (t + 1) ≤
        ((m : ℝ) / (n : ℝ)) * ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin n, eTilde t i ω‖ ^ 2 ∂P +
          (((n - m : ℕ) : ℝ) / (n : ℝ)) * a t +
          (2 * C' / ((m : ℝ) * (n : ℝ))) *
            ∑ i : Fin n, ∫ ω, (‖eTilde t i ω‖ ^ 2 + ‖e t i ω‖ ^ 2) ∂P := by
      have hi1 := hint_eT_sum.const_mul ((m : ℝ) / (n : ℝ))
      have hi2 := hint_e_sum.const_mul (((n - m : ℕ) : ℝ) / (n : ℝ))
      have hi3 := (integrable_finsetSum Finset.univ fun i _ ↦ hint_i_sum i).const_mul
        (2 * C' / ((m : ℝ) * (n : ℝ)))
      have hiL := (integrable_finsetSum Sm hF_int).const_mul (Nat.choose n m : ℝ)⁻¹
      have hm : ∫ ω, (Nat.choose n m : ℝ)⁻¹ * ∑ S ∈ Sm, F_e S ω ∂P ≤
          ((m : ℝ) / (n : ℝ)) * ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin n, eTilde t i ω‖ ^ 2 ∂P +
            (((n - m : ℕ) : ℝ) / (n : ℝ)) * a t +
            (2 * C' / ((m : ℝ) * (n : ℝ))) *
              ∑ i : Fin n, ∫ ω, (‖eTilde t i ω‖ ^ 2 + ‖e t i ω‖ ^ 2) ∂P := by
        have h12 : Integrable (fun x ↦ ((m : ℝ) / (n : ℝ)) *
            ‖(m : ℝ)⁻¹ • ∑ i : Fin n, eTilde t i x‖ ^ 2 +
            (((n - m : ℕ) : ℝ) / (n : ℝ)) * ‖(m : ℝ)⁻¹ • ∑ i : Fin n, e t i x‖ ^ 2) P :=
          hi1.add hi2
        have h_rhs :
            ∫ x, (((m : ℝ) / (n : ℝ)) * ‖(m : ℝ)⁻¹ • ∑ i : Fin n, eTilde t i x‖ ^ 2 +
              (((n - m : ℕ) : ℝ) / (n : ℝ)) * ‖(m : ℝ)⁻¹ • ∑ i : Fin n, e t i x‖ ^ 2) +
              (2 * C' / ((m : ℝ) * (n : ℝ))) *
                ∑ i : Fin n, (‖eTilde t i x‖ ^ 2 + ‖e t i x‖ ^ 2) ∂P =
            ((m : ℝ) / (n : ℝ)) * ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin n, eTilde t i ω‖ ^ 2 ∂P +
              (((n - m : ℕ) : ℝ) / (n : ℝ)) * a t +
              (2 * C' / ((m : ℝ) * (n : ℝ))) *
                ∑ i : Fin n, ∫ ω, (‖eTilde t i ω‖ ^ 2 + ‖e t i ω‖ ^ 2) ∂P := by
          rw [integral_add h12 hi3, integral_add hi1 hi2, integral_const_mul,
            integral_const_mul, integral_const_mul,
            integral_finsetSum Finset.univ fun i _ ↦ hint_i_sum i]
        exact (integral_mono hiL (h12.add hi3) hpt_comb).trans_eq h_rhs
      have hunif' : ∫ ω, F_e (M t ω) ω ∂P =
          ∫ ω, (Nat.choose n m : ℝ)⁻¹ * ∑ S ∈ Sm, F_e S ω ∂P := by
        rw [hunif, ← integral_finsetSum Sm hF_int, ← integral_const_mul]
      change ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin n, e (t + 1) i ω‖ ^ 2 ∂P ≤ _
      rw [hpt_next, hunif']
      exact hm
    have hdisc_bd : ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin n, eTilde t i ω‖ ^ 2 ∂P ≤
        ((1 + q ^ 2) / 2) * a t +
          (2 * q ^ 2 / (1 - q ^ 2)) * ((n : ℝ) / (m : ℝ)) ^ 2 *
            ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P := by
      have hscale : ∀ v : EuclideanSpace ℝ (Fin d),
          ‖(m : ℝ)⁻¹ • v‖ ^ 2 = ((n : ℝ) / (m : ℝ)) ^ 2 * ‖(n : ℝ)⁻¹ • v‖ ^ 2 := fun v ↦ by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le),
          Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), mul_pow, mul_pow]
        field_simp [hm_pos.ne', hn_pos.ne']
      have hdisc_raw : ∫ ω, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, eTilde t i ω‖ ^ 2 ∂P ≤
          q ^ 2 * ∫ ω, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (Δ t i ω + e t i ω)‖ ^ 2 ∂P := by
        have h1 : (fun ω ↦ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, eTilde t i ω‖ ^ 2) = fun ω ↦
            ‖(n : ℝ)⁻¹ • ∑ i : Fin n, C (Δ t i ω + e t i ω) -
              (n : ℝ)⁻¹ • ∑ i : Fin n, (Δ t i ω + e t i ω)‖ ^ 2 := by
          ext ω; rw [← norm_neg]
          congr 1; simp only [eTilde, Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_sub,
            smul_add, add_comm]; abel_nf
        rw [h1]
        have hq_sq : q_A ^ 2 ≤ q ^ 2 := sq_le_sq' (by linarith only [hdisc.1, hq0]) hqA
        exact (hdisc.2.2 t ht).trans (mul_le_mul_of_nonneg_right hq_sq
          (integral_nonneg fun _ ↦ sq_nonneg _))
      have hsc_bd : ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin n, eTilde t i ω‖ ^ 2 ∂P ≤
          q ^ 2 * ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin n, (Δ t i ω + e t i ω)‖ ^ 2 ∂P := by
        have hpt1 : (fun ω ↦ ‖(m : ℝ)⁻¹ • ∑ i : Fin n, eTilde t i ω‖ ^ 2) = fun ω ↦
            ((n : ℝ) / (m : ℝ)) ^ 2 * ‖(n : ℝ)⁻¹ • ∑ i : Fin n, eTilde t i ω‖ ^ 2 :=
          funext fun ω ↦ hscale _
        have hpt2 : (fun ω ↦ ‖(m : ℝ)⁻¹ • ∑ i : Fin n, (Δ t i ω + e t i ω)‖ ^ 2) = fun ω ↦
            ((n : ℝ) / (m : ℝ)) ^ 2 * ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (Δ t i ω + e t i ω)‖ ^ 2 :=
          funext fun ω ↦ hscale _
        rw [hpt1, hpt2, integral_const_mul, integral_const_mul]
        calc ((n : ℝ) / (m : ℝ)) ^ 2 * ∫ ω, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, eTilde t i ω‖ ^ 2 ∂P
            ≤ ((n : ℝ) / (m : ℝ)) ^ 2 *
                (q ^ 2 * ∫ ω, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (Δ t i ω + e t i ω)‖ ^ 2 ∂P) :=
              mul_le_mul_of_nonneg_left hdisc_raw (sq_nonneg _)
          _ = q ^ 2 * (((n : ℝ) / (m : ℝ)) ^ 2 *
                ∫ ω, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (Δ t i ω + e t i ω)‖ ^ 2 ∂P) := by ring
      rcases eq_or_lt_of_le hq0 with rfl | hq_pos
      · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero,
          add_zero, sub_zero, div_one] at hsc_bd ⊢
        exact hsc_bd.trans (mul_nonneg (by norm_num) (ha_nn t))
      · let γ : ℝ := (1 - q ^ 2) / (2 * q ^ 2)
        have hγ_pos : 0 < γ := by positivity
        have hsum_lp : MemLp (fun ω ↦ (m : ℝ)⁻¹ • ∑ i : Fin n, (Δ t i ω + e t i ω)) 2 P :=
          (memLp_finsetSum_conv Finset.univ fun i _ ↦ (hΔ_lp i).add (he_lp i)).const_smul (m : ℝ)⁻¹
        have h1g : q ^ 2 * (1 + γ) = (1 + q ^ 2) / 2 := by
          dsimp only [γ]; field_simp [hq_pos.ne']; ring
        have h2g : q ^ 2 * (1 + γ⁻¹) ≤ 2 * q ^ 2 / (1 - q ^ 2) := by
          have hid : q ^ 2 * (1 + γ⁻¹) = q ^ 2 * (1 + q ^ 2) / (1 - q ^ 2) := by
            dsimp only [γ]; field_simp [hq_pos.ne', h1q2.ne']; ring
          rw [hid, div_le_div_iff_of_pos_right h1q2]
          have hq2_le1 : q ^ 2 ≤ 1 := by nlinarith only [hq0, hq1]
          nlinarith only [sq_nonneg q, hq2_le1]
        have hy_pt : ∀ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin n, (Δ t i ω + e t i ω)‖ ^ 2 ≤
            (1 + γ) * ‖(m : ℝ)⁻¹ • ∑ i : Fin n, e t i ω‖ ^ 2 +
              (1 + γ⁻¹) * (((n : ℝ) / (m : ℝ)) ^ 2 * ‖avgDelta (θ t) g t η_l K ω‖ ^ 2) := by
          intro ω
          have hid : (m : ℝ)⁻¹ • ∑ i : Fin n, (Δ t i ω + e t i ω) =
              (m : ℝ)⁻¹ • ∑ i : Fin n, e t i ω +
                ((n : ℝ) / (m : ℝ)) • avgDelta (θ t) g t η_l K ω := by
            simp only [avgDelta_def, Finset.sum_add_distrib, smul_add, smul_smul]
            rw [show ((n : ℝ) / (m : ℝ)) * (n : ℝ)⁻¹ = (m : ℝ)⁻¹ by
              field_simp [hn_pos.ne', hm_pos.ne']]; abel
          rw [hid]
          have hy := norm_add_smul_sq_le'' ((m : ℝ)⁻¹ • ∑ i : Fin n, e t i ω)
            (((n : ℝ) / (m : ℝ)) • avgDelta (θ t) g t η_l K ω) hγ_pos
          have hnm_norm : ‖((n : ℝ) / (m : ℝ)) • avgDelta (θ t) g t η_l K ω‖ =
              ((n : ℝ) / (m : ℝ)) * ‖avgDelta (θ t) g t η_l K ω‖ := by
            rw [norm_smul, Real.norm_of_nonneg (div_nonneg hn_pos.le hm_pos.le)]
          rw [hnm_norm, mul_pow] at hy; exact hy
        have hi1 := hint_e_sum.const_mul (1 + γ)
        have hi2 := ((integrable_norm_sq_of_memLp_conv (memLp_avgDelta hvar ht)).const_mul
          (((n : ℝ) / (m : ℝ)) ^ 2)).const_mul (1 + γ⁻¹)
        have hy_int := integral_mono (integrable_norm_sq_of_memLp_conv hsum_lp) (hi1.add hi2) hy_pt
        rw [Pi.add_def, integral_add hi1 hi2, integral_const_mul, integral_const_mul,
          integral_const_mul] at hy_int
        have hmul := (hsc_bd.trans (mul_le_mul_of_nonneg_left hy_int (sq_nonneg q))).trans
          (le_of_eq (by rw [mul_add, ← mul_assoc, h1g]))
        have havg_nn : 0 ≤ ((n : ℝ) / (m : ℝ)) ^ 2 *
            ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P :=
          mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
        have h2_le : q ^ 2 * ((1 + γ⁻¹) * (((n : ℝ) / (m : ℝ)) ^ 2 *
              ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P)) ≤
            (2 * q ^ 2 / (1 - q ^ 2)) * ((n : ℝ) / (m : ℝ)) ^ 2 *
              ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P := by
          rw [← mul_assoc]
          exact (mul_le_mul_of_nonneg_right h2g havg_nn).trans_eq (by ring)
        linarith only [hmul, h2_le]
    have hcoeff1 : ((m : ℝ) / (n : ℝ)) * ((1 + q ^ 2) / 2) + (((n - m : ℕ) : ℝ) / (n : ℝ)) = β := by
      dsimp only [β]; rw [Nat.cast_sub hmn]; field_simp [hn_pos.ne']; ring
    have hcoeff2 : ((m : ℝ) / (n : ℝ)) *
        ((2 * q ^ 2 / (1 - q ^ 2)) * ((n : ℝ) / (m : ℝ)) ^ 2 *
          ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P) = (1 - β) * b1 t := by
      dsimp only [β, b1]; field_simp [hm_pos.ne', hn_pos.ne', h1q2.ne']; ring
    have hcoeff3 : (2 * C' / ((m : ℝ) * (n : ℝ))) *
          ∑ i : Fin n, ∫ ω, (‖eTilde t i ω‖ ^ 2 + ‖e t i ω‖ ^ 2) ∂P =
        (1 - β) * b2 t := by
      dsimp only [β, b2]; field_simp [hm_pos.ne', hn_pos.ne', h1q2.ne']; ring
    calc a (t + 1)
        ≤ ((m : ℝ) / (n : ℝ)) * (((1 + q ^ 2) / 2) * a t +
            (2 * q ^ 2 / (1 - q ^ 2)) * ((n : ℝ) / (m : ℝ)) ^ 2 *
              ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P) +
            (((n - m : ℕ) : ℝ) / (n : ℝ)) * a t +
            (2 * C' / ((m : ℝ) * (n : ℝ))) *
              ∑ i : Fin n, ∫ ω, (‖eTilde t i ω‖ ^ 2 + ‖e t i ω‖ ^ 2) ∂P :=
          hint_comb.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hdisc_bd
            (div_nonneg hm_pos.le hn_pos.le)) le_rfl) le_rfl)
      _ = (((m : ℝ) / (n : ℝ)) * ((1 + q ^ 2) / 2) + (((n - m : ℕ) : ℝ) / (n : ℝ))) * a t +
            ((m : ℝ) / (n : ℝ)) * ((2 * q ^ 2 / (1 - q ^ 2)) * ((n : ℝ) / (m : ℝ)) ^ 2 *
              ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P) +
            (2 * C' / ((m : ℝ) * (n : ℝ))) *
              ∑ i : Fin n, ∫ ω, (‖eTilde t i ω‖ ^ 2 + ‖e t i ω‖ ^ 2) ∂P := by ring
      _ = β * a t + (1 - β) * (b1 t + b2 t) := by rw [hcoeff1, hcoeff2, hcoeff3]; ring
  have hrec := sum_convex_recurrence_le hβ0 hβ1 ha0 ha_nn T hstep
  have hshift : ∑ t ∈ Finset.range T, a t ≤ ∑ t ∈ Finset.range T, a (t + 1) := by
    have h1 : ∑ t ∈ Finset.range T, a t + a T = a 0 + ∑ t ∈ Finset.range T, a (t + 1) := by
      rw [← Finset.sum_range_succ, Finset.sum_range_succ']; ring
    linarith only [h1, ha0, ha_nn T]
  have hb1_sum : ∑ t ∈ Finset.range T, b1 t ≤
      (8 * C₁ * η_l ^ 2 / (m : ℝ) ^ 2) * ∑ t ∈ Finset.range T, ∫ ω,
          ‖∑ i : Fin n, ∑ k ∈ Finset.range K, gradF i (localTheta (θ t) g t η_l i k ω)‖ ^ 2 ∂P +
        (8 * C₁ * η_l ^ 2 * (K : ℝ) * (n : ℝ) / (m : ℝ) ^ 2) * (T : ℝ) * σ ^ 2 := by
    have hq_C1 : q ^ 2 / (1 - q ^ 2) ^ 2 ≤ C₁ := by
      dsimp only [C₁]
      rw [div_le_div_iff₀ (pow_pos h1q2 2) (pow_pos h1q2 3)]
      calc q ^ 2 * (1 - q ^ 2) ^ 3
          = (q ^ 2 * (1 - q ^ 2) ^ 2) * (1 - q ^ 2) := by ring
        _ ≤ (q ^ 2 * (1 - q ^ 2) ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left h1q2_le1 (mul_nonneg (sq_nonneg q) (sq_nonneg _))
        _ = q ^ 2 * (1 - q ^ 2) ^ 2 := by ring
    have h_bd : ∑ t ∈ Finset.range T, ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P ≤
        (2 * η_l ^ 2 / (n : ℝ) ^ 2) * ∑ t ∈ Finset.range T, ∫ ω,
            ‖∑ i : Fin n, ∑ k ∈ Finset.range K, gradF i (localTheta (θ t) g t η_l i k ω)‖ ^ 2 ∂P +
          (2 * η_l ^ 2 * (K : ℝ) / (n : ℝ)) * (T : ℝ) * σ ^ 2 := by
      calc ∑ t ∈ Finset.range T, ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P
          ≤ ∑ t ∈ Finset.range T, ((2 * η_l ^ 2 / (n : ℝ) ^ 2) * ∫ ω,
              ‖∑ i : Fin n, ∑ k ∈ Finset.range K,
                gradF i (localTheta (θ t) g t η_l i k ω)‖ ^ 2 ∂P +
              (2 * η_l ^ 2 * (K : ℝ) / (n : ℝ)) * σ ^ 2) :=
            Finset.sum_le_sum fun t ht ↦
              avgDelta_norm_sq_bound_local hsmooth hvar (Finset.mem_range.mp ht)
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← Finset.mul_sum]; ring
    have hfac : (4 * q ^ 2 / (1 - q ^ 2) ^ 2) * ((n : ℝ) / (m : ℝ)) ^ 2 ≤
        4 * C₁ * ((n : ℝ) / (m : ℝ)) ^ 2 := by
      have h4q : 4 * q ^ 2 / (1 - q ^ 2) ^ 2 ≤ 4 * C₁ :=
        (mul_div_assoc (4 : ℝ) (q ^ 2) ((1 - q ^ 2) ^ 2)).symm ▸
          mul_le_mul_of_nonneg_left hq_C1 zero_le_four
      exact mul_le_mul_of_nonneg_right h4q (sq_nonneg _)
    have hfac_nn : 0 ≤ 4 * C₁ * ((n : ℝ) / (m : ℝ)) ^ 2 := by
      have : 0 ≤ C₁ := div_nonneg (sq_nonneg q) (pow_pos h1q2 3).le
      exact mul_nonneg (mul_nonneg (by norm_num) this) (sq_nonneg _)
    have hsum_nn : 0 ≤ ∑ t ∈ Finset.range T, ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    rw [show ∑ t ∈ Finset.range T, b1 t =
        (4 * q ^ 2 / (1 - q ^ 2) ^ 2) * ((n : ℝ) / (m : ℝ)) ^ 2 *
          ∑ t ∈ Finset.range T, ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P from
      (Finset.mul_sum _ _ _).symm]
    calc (4 * q ^ 2 / (1 - q ^ 2) ^ 2) * ((n : ℝ) / (m : ℝ)) ^ 2 *
          ∑ t ∈ Finset.range T, ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P
        ≤ 4 * C₁ * ((n : ℝ) / (m : ℝ)) ^ 2 *
            ∑ t ∈ Finset.range T, ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P :=
          mul_le_mul_of_nonneg_right hfac hsum_nn
      _ ≤ 4 * C₁ * ((n : ℝ) / (m : ℝ)) ^ 2 *
            ((2 * η_l ^ 2 / (n : ℝ) ^ 2) * ∑ t ∈ Finset.range T, ∫ ω, ‖∑ i : Fin n,
                ∑ k ∈ Finset.range K, gradF i (localTheta (θ t) g t η_l i k ω)‖ ^ 2 ∂P +
              (2 * η_l ^ 2 * (K : ℝ) / (n : ℝ)) * (T : ℝ) * σ ^ 2) :=
          mul_le_mul_of_nonneg_left h_bd hfac_nn
      _ = _ := by field_simp [hn_pos.ne', hm_pos.ne']; ring
  have hb2_sum : ∑ t ∈ Finset.range T, b2 t ≤
      (560 * C₁ * ((n - m : ℕ) : ℝ) * η_l ^ 2 * (K : ℝ) / (m : ℝ) ^ 2) *
        (T : ℝ) * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
      (3360 * C₁ * ((n - m : ℕ) : ℝ) * η_l ^ 2 * (K : ℝ) ^ 2 / (m : ℝ) ^ 2) *
        ∑ t ∈ Finset.range T, ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P := by
    have heT_pt : ∀ t < T, ∀ i : Fin n, ∀ ω,
        ‖eTilde t i ω‖ ^ 2 ≤ 2 * q ^ 2 * ‖e t i ω‖ ^ 2 + 2 * q ^ 2 * ‖Δ t i ω‖ ^ 2 := by
      intro t _ i ω
      have hq_sq : ‖C (Δ t i ω + e t i ω) - (Δ t i ω + e t i ω)‖ ^ 2 ≤
          q ^ 2 * ‖Δ t i ω + e t i ω‖ ^ 2 :=
        (hC.norm_sub_sq_le _).trans (mul_le_mul_of_nonneg_right
          (sq_le_sq' (by linarith only [hC.nonneg, hq0]) hqC) (sq_nonneg _))
      have heq : eTilde t i ω = -(C (Δ t i ω + e t i ω) - (Δ t i ω + e t i ω)) := by
        dsimp only [eTilde]; abel
      rw [heq, norm_neg]
      have h2 := norm_add_sq_le_two_conv (e t i ω) (Δ t i ω)
      rw [add_comm (e t i ω) (Δ t i ω)] at h2
      exact hq_sq.trans ((mul_le_mul_of_nonneg_left h2 (sq_nonneg q)).trans_eq (by ring))
    have heT_int : ∀ t < T, ∀ i : Fin n,
        ∫ ω, (‖eTilde t i ω‖ ^ 2 + ‖e t i ω‖ ^ 2) ∂P ≤
          (2 * q ^ 2 + 1) * ∫ ω, ‖e t i ω‖ ^ 2 ∂P + 2 * q ^ 2 * ∫ ω, ‖Δ t i ω‖ ^ 2 ∂P := by
      intro t ht i
      have he_lp := ((hsm_all t ht.le).2.2.2 i).2
      have hΔ_lp := memLp_localDelta hvar ht i
      have heT_lp : MemLp (eTilde t i) 2 P :=
        (he_lp.add hΔ_lp).sub (memLp_comp_deviate_of_memLp hC_meas hC (hΔ_lp.add he_lp))
      have hi_L : Integrable (fun ω ↦ ‖eTilde t i ω‖ ^ 2) P :=
        integrable_norm_sq_of_memLp_conv heT_lp
      have hi_e := integrable_norm_sq_of_memLp_conv he_lp
      have hi_Δ := integrable_norm_sq_of_memLp_conv hΔ_lp
      have hi_e' := hi_e.const_mul (2 * q ^ 2)
      have hi_Δ' := hi_Δ.const_mul (2 * q ^ 2)
      have hmono := integral_mono hi_L (hi_e'.add hi_Δ') (heT_pt t ht i)
      have hadd_r : ∫ ω, (2 * q ^ 2 * ‖e t i ω‖ ^ 2 + 2 * q ^ 2 * ‖Δ t i ω‖ ^ 2) ∂P =
          (2 * q ^ 2) * ∫ ω, ‖e t i ω‖ ^ 2 ∂P + (2 * q ^ 2) * ∫ ω, ‖Δ t i ω‖ ^ 2 ∂P :=
        (integral_add hi_e' hi_Δ').trans (by rw [integral_const_mul, integral_const_mul])
      have hadd := integral_add hi_L hi_e
      change ∫ ω, (‖eTilde t i ω‖ ^ 2 + ‖e t i ω‖ ^ 2) ∂P =
          ∫ ω, ‖eTilde t i ω‖ ^ 2 ∂P + ∫ ω, ‖e t i ω‖ ^ 2 ∂P at hadd
      have hmono' : ∫ ω, ‖eTilde t i ω‖ ^ 2 ∂P ≤
          (2 * q ^ 2) * ∫ ω, ‖e t i ω‖ ^ 2 ∂P + (2 * q ^ 2) * ∫ ω, ‖Δ t i ω‖ ^ 2 ∂P :=
        hmono.trans_eq hadd_r
      rw [hadd]; linarith only [hmono']
    let Se := ∑ t ∈ Finset.range T, (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖e t i ω‖ ^ 2 ∂P
    let SΔ := ∑ t ∈ Finset.range T, (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖Δ t i ω‖ ^ 2 ∂P
    have hsum_eT :
        ∑ t ∈ Finset.range T, (n : ℝ)⁻¹ * ∑ i : Fin n,
          ∫ ω, (‖eTilde t i ω‖ ^ 2 + ‖e t i ω‖ ^ 2) ∂P ≤
        (14 * q ^ 2 / (1 - q ^ 2) ^ 2) * SΔ := by
      have h1 : ∀ t ∈ Finset.range T, (n : ℝ)⁻¹ * ∑ i : Fin n,
          ∫ ω, (‖eTilde t i ω‖ ^ 2 + ‖e t i ω‖ ^ 2) ∂P ≤
          (2 * q ^ 2 + 1) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖e t i ω‖ ^ 2 ∂P) +
            2 * q ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖Δ t i ω‖ ^ 2 ∂P) := fun t ht ↦ by
        have hs := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦
            heT_int t (Finset.mem_range.mp ht) i) (inv_nonneg.mpr hn_pos.le)
        calc (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, (‖eTilde t i ω‖ ^ 2 + ‖e t i ω‖ ^ 2) ∂P
            ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ((2 * q ^ 2 + 1) * ∫ ω, ‖e t i ω‖ ^ 2 ∂P +
                2 * q ^ 2 * ∫ ω, ‖Δ t i ω‖ ^ 2 ∂P) := hs
          _ = _ := by
              rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, ← Finset.mul_sum]; ring
      have hsum1 : ∑ t ∈ Finset.range T, (n : ℝ)⁻¹ * ∑ i : Fin n,
            ∫ ω, (‖eTilde t i ω‖ ^ 2 + ‖e t i ω‖ ^ 2) ∂P ≤
          (2 * q ^ 2 + 1) * Se + 2 * q ^ 2 * SΔ := by
        calc ∑ t ∈ Finset.range T, (n : ℝ)⁻¹ * ∑ i : Fin n,
                ∫ ω, (‖eTilde t i ω‖ ^ 2 + ‖e t i ω‖ ^ 2) ∂P
            ≤ ∑ t ∈ Finset.range T, ((2 * q ^ 2 + 1) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
                ∫ ω, ‖e t i ω‖ ^ 2 ∂P) + 2 * q ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
                ∫ ω, ‖Δ t i ω‖ ^ 2 ∂P)) := Finset.sum_le_sum h1
          _ = (2 * q ^ 2 + 1) * Se + 2 * q ^ 2 * SΔ := by
              rw [Finset.sum_add_distrib]; congr 1 <;> rw [← Finset.mul_sum]
      have herr_p : Se ≤ (4 * q ^ 2 / (1 - q ^ 2) ^ 2) * SΔ := by
        have hraw := partial_per_client_err_sum_le hC_meas hC M hT hn hvar hsamp hqC hq1
        calc Se = (n : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∑ i : Fin n, ∫ ω, ‖e t i ω‖ ^ 2 ∂P :=
              (Finset.mul_sum _ _ _).symm
          _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ t ∈ Finset.range T, ∫ ω, ‖e t i ω‖ ^ 2 ∂P := by
              rw [Finset.sum_comm]
          _ ≤ (4 * q ^ 2 / (1 - q ^ 2) ^ 2) * SΔ := hraw
      have hcomb : (2 * q ^ 2 + 1) * (4 * q ^ 2 / (1 - q ^ 2) ^ 2) + 2 * q ^ 2 ≤
          14 * q ^ 2 / (1 - q ^ 2) ^ 2 := by
        have hq2_le : q ^ 2 ≤ 1 := by nlinarith only [hq0, hq1]
        have hsq_pos : 0 < (1 - q ^ 2) ^ 2 := sq_pos_of_pos h1q2
        have hnum : (2 * q ^ 2 + 1) * (4 * q ^ 2) + 2 * q ^ 2 * (1 - q ^ 2) ^ 2 ≤ 14 * q ^ 2 := by
          have h1 : 2 * q ^ 2 + 1 ≤ 3 := by linarith only [hq2_le]
          have h2 : (1 - q ^ 2) ^ 2 ≤ 1 := pow_le_one₀ h1q2.le h1q2_le1
          calc (2 * q ^ 2 + 1) * (4 * q ^ 2) + 2 * q ^ 2 * (1 - q ^ 2) ^ 2
              ≤ 3 * (4 * q ^ 2) + 2 * q ^ 2 * 1 :=
                  add_le_add (mul_le_mul_of_nonneg_right h1 (mul_nonneg zero_le_four (sq_nonneg q)))
                    (mul_le_mul_of_nonneg_left h2 (mul_nonneg zero_le_two (sq_nonneg q)))
            _ = 14 * q ^ 2 := by ring
        calc (2 * q ^ 2 + 1) * (4 * q ^ 2 / (1 - q ^ 2) ^ 2) + 2 * q ^ 2
            = ((2 * q ^ 2 + 1) * (4 * q ^ 2) + 2 * q ^ 2 * (1 - q ^ 2) ^ 2) /
                (1 - q ^ 2) ^ 2 := by field_simp [hsq_pos.ne']
          _ ≤ 14 * q ^ 2 / (1 - q ^ 2) ^ 2 := div_le_div_of_nonneg_right hnum hsq_pos.le
      have hΔ_nn : 0 ≤ SΔ := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (inv_nonneg.mpr hn_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      calc ∑ t ∈ Finset.range T, (n : ℝ)⁻¹ * ∑ i : Fin n,
              ∫ ω, (‖eTilde t i ω‖ ^ 2 + ‖e t i ω‖ ^ 2) ∂P
          ≤ (2 * q ^ 2 + 1) * Se + 2 * q ^ 2 * SΔ := hsum1
        _ ≤ (2 * q ^ 2 + 1) * ((4 * q ^ 2 / (1 - q ^ 2) ^ 2) * SΔ) + 2 * q ^ 2 * SΔ :=
            add_le_add (mul_le_mul_of_nonneg_left herr_p (by linarith only [sq_nonneg q])) le_rfl
        _ = ((2 * q ^ 2 + 1) * (4 * q ^ 2 / (1 - q ^ 2) ^ 2) + 2 * q ^ 2) * SΔ := by ring
        _ ≤ (14 * q ^ 2 / (1 - q ^ 2) ^ 2) * SΔ := mul_le_mul_of_nonneg_right hcomb hΔ_nn
    have hsum_Δ : SΔ ≤
        5 * η_l ^ 2 * (K : ℝ) * (T : ℝ) * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
          30 * η_l ^ 2 * (K : ℝ) ^ 2 *
            ∑ t ∈ Finset.range T, ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P := by
      calc SΔ ≤ ∑ t ∈ Finset.range T,
              (5 * η_l ^ 2 * (K : ℝ) * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
                30 * η_l ^ 2 * (K : ℝ) ^ 2 * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P) :=
            Finset.sum_le_sum fun t ht ↦ per_client_localDelta_norm_sq_le hn hsmooth hvar
              hη_l_nonneg hη_l (Finset.mem_range.mp ht)
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← Finset.mul_sum]; dsimp only [Δ, θ]; ring
    have hcoeff : (4 * C' * (n : ℝ) / ((m : ℝ) ^ 2 * (1 - q ^ 2))) *
          (14 * q ^ 2 / (1 - q ^ 2) ^ 2) ≤
        112 * C₁ * ((n - m : ℕ) : ℝ) / (m : ℝ) ^ 2 := by
      have hcn := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (cprime_mul_n_le_two_mul_sub hm1 hmn)
          (by norm_num : (0 : ℝ) ≤ 4))
        (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 14) (sq_nonneg q))
          (mul_nonneg (sq_nonneg (m : ℝ)) (pow_pos h1q2 3).le))
      have hL_eq : (4 * C' * (n : ℝ) / ((m : ℝ) ^ 2 * (1 - q ^ 2))) *
            (14 * q ^ 2 / (1 - q ^ 2) ^ 2) =
          4 * (C' * (n : ℝ)) * (14 * q ^ 2 / ((m : ℝ) ^ 2 * (1 - q ^ 2) ^ 3)) := by
        field_simp [hm_pos.ne', h1q2.ne']
      have hR_eq : 4 * (2 * ((n - m : ℕ) : ℝ)) * (14 * q ^ 2 / ((m : ℝ) ^ 2 * (1 - q ^ 2) ^ 3)) =
          112 * C₁ * ((n - m : ℕ) : ℝ) / (m : ℝ) ^ 2 := by
        dsimp only [C₁]; field_simp [hm_pos.ne', h1q2.ne']; ring
      exact hL_eq.le.trans (hcn.trans_eq hR_eq)
    have hpre_nn : 0 ≤ 4 * C' * (n : ℝ) / ((m : ℝ) ^ 2 * (1 - q ^ 2)) :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC'_nn) hn_pos.le)
        (mul_nonneg (sq_nonneg (m : ℝ)) h1q2.le)
    have hC1_nn : 0 ≤ C₁ := div_nonneg (sq_nonneg q) (pow_pos h1q2 3).le
    have h112_nn : 0 ≤ 112 * C₁ * ((n - m : ℕ) : ℝ) / (m : ℝ) ^ 2 :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC1_nn) (Nat.cast_nonneg _)) (sq_nonneg _)
    have hΔ_nn : 0 ≤ SΔ := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (inv_nonneg.mpr hn_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    calc ∑ t ∈ Finset.range T, b2 t
        = (4 * C' * (n : ℝ) / ((m : ℝ) ^ 2 * (1 - q ^ 2))) * ∑ t ∈ Finset.range T,
            (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, (‖eTilde t i ω‖ ^ 2 + ‖e t i ω‖ ^ 2) ∂P :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (4 * C' * (n : ℝ) / ((m : ℝ) ^ 2 * (1 - q ^ 2))) *
            ((14 * q ^ 2 / (1 - q ^ 2) ^ 2) * SΔ) := mul_le_mul_of_nonneg_left hsum_eT hpre_nn
      _ = ((4 * C' * (n : ℝ) / ((m : ℝ) ^ 2 * (1 - q ^ 2))) *
            (14 * q ^ 2 / (1 - q ^ 2) ^ 2)) * SΔ := by ring
      _ ≤ (112 * C₁ * ((n - m : ℕ) : ℝ) / (m : ℝ) ^ 2) * SΔ :=
          mul_le_mul_of_nonneg_right hcoeff hΔ_nn
      _ ≤ (112 * C₁ * ((n - m : ℕ) : ℝ) / (m : ℝ) ^ 2) *
            (5 * η_l ^ 2 * (K : ℝ) * (T : ℝ) * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
              30 * η_l ^ 2 * (K : ℝ) ^ 2 *
                ∑ t ∈ Finset.range T, ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P) :=
          mul_le_mul_of_nonneg_left hsum_Δ h112_nn
      _ = _ := by ring
  rw [Finset.sum_add_distrib] at hrec
  exact ((hshift.trans hrec).trans (add_le_add hb1_sum hb2_sum)).trans_eq (by ring)

private lemma partial_sSum_absorb {K : ℝ} {n m : ℕ} {L η η_l C₁ S_sum : ℝ}
    (hK : 0 < K) (hn : 0 < n) (hm : 0 < m) (_hL : 0 ≤ L) (hη : 0 ≤ η) (hη_l : 0 ≤ η_l)
    (_hC1 : 0 ≤ C₁) (hS : 0 ≤ S_sum) (hstep4 : 4 * K * L * η * η_l ≤ 1)
    (hstep5 : 128 * C₁ * (n : ℝ) ^ 2 * K * L * η * η_l ≤ (m : ℝ) ^ 2) :
    -((η * η_l / (2 * K * (n : ℝ) ^ 2)) * S_sum) +
      ((3 / 2 : ℝ) * η ^ 2 * η_l ^ 2 * L / (n : ℝ) ^ 2) * S_sum +
      (8 * η ^ 2 * η_l ^ 2 * C₁ * L / (m : ℝ) ^ 2) * S_sum ≤ 0 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : (3 / 2 : ℝ) * η ^ 2 * η_l ^ 2 * L / (n : ℝ) ^ 2 =
      (3 / 4 : ℝ) * (4 * K * L * η * η_l) * (η * η_l / (2 * K * (n : ℝ) ^ 2)) := by
    field_simp [hK.ne', hn_pos.ne']
  have h2 : 8 * η ^ 2 * η_l ^ 2 * C₁ * L / (m : ℝ) ^ 2 =
      (1 / 8 : ℝ) * (128 * C₁ * (n : ℝ) ^ 2 * K * L * η * η_l / (m : ℝ) ^ 2) *
        (η * η_l / (2 * K * (n : ℝ) ^ 2)) := by
    field_simp [hK.ne', hn_pos.ne', hm_pos.ne']; ring
  have h5' : 128 * C₁ * (n : ℝ) ^ 2 * K * L * η * η_l / (m : ℝ) ^ 2 ≤ 1 :=
    (div_le_one (sq_pos_of_pos hm_pos)).mpr hstep5
  have h_pos : 0 ≤ η * η_l / (2 * K * (n : ℝ) ^ 2) := by positivity
  have hcoeff : (3 / 2 : ℝ) * η ^ 2 * η_l ^ 2 * L / (n : ℝ) ^ 2 +
      8 * η ^ 2 * η_l ^ 2 * C₁ * L / (m : ℝ) ^ 2 ≤ η * η_l / (2 * K * (n : ℝ) ^ 2) := by
    calc (3 / 2 : ℝ) * η ^ 2 * η_l ^ 2 * L / (n : ℝ) ^ 2 +
          8 * η ^ 2 * η_l ^ 2 * C₁ * L / (m : ℝ) ^ 2
        = ((3 / 4 : ℝ) * (4 * K * L * η * η_l) +
            (1 / 8 : ℝ) * (128 * C₁ * (n : ℝ) ^ 2 * K * L * η * η_l / (m : ℝ) ^ 2)) *
            (η * η_l / (2 * K * (n : ℝ) ^ 2)) := by rw [h1, h2]; ring
      _ ≤ ((3 / 4 : ℝ) * 1 + (1 / 8 : ℝ) * 1) * (η * η_l / (2 * K * (n : ℝ) ^ 2)) := by gcongr
      _ ≤ 1 * (η * η_l / (2 * K * (n : ℝ) ^ 2)) := by gcongr; norm_num
      _ = η * η_l / (2 * K * (n : ℝ) ^ 2) := one_mul _
  nlinarith only [mul_le_mul_of_nonneg_right hcoeff hS]

private lemma partial_gSum_absorb {K : ℝ} {n m : ℕ} {L η η_l C₁ gSum : ℝ}
    (hK : 0 ≤ K) (hm : 0 < m) (_hL : 0 ≤ L) (hη : 0 ≤ η) (hη_l : 0 ≤ η_l)
    (_hC1 : 0 ≤ C₁) (hg : 0 ≤ gSum) (hstep1 : 6 * K * L * η_l ≤ 1)
    (hstep2 : 96 * (((n - m : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) * K * L * η * η_l ≤ (m : ℝ))
    (hstep3 : 53760 * ((n - m : ℕ) : ℝ) * C₁ * K * L * η * η_l ≤ (m : ℝ) ^ 2) :
    let C' := ((n - m : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ);
    -(η * η_l * K / 4) * gSum +
      (99 / 2 : ℝ) * (C' * η ^ 2 * η_l ^ 4 * K ^ 4 * L ^ 3 / (m : ℝ)) * gSum +
      (3360 * η ^ 2 * η_l ^ 2 * C₁ * ((n - m : ℕ) : ℝ) * K ^ 2 * L / (m : ℝ) ^ 2) * gSum ≤
      -(η * η_l * K / 6) * gSum := by
  intro C'
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hC'_nn : 0 ≤ C' := by dsimp [C']; positivity
  have hkl : (K * L * η_l) ^ 2 ≤ 1 / 36 := by
    have hsq : (6 * K * L * η_l) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) hstep1 2
    linarith only [hsq]
  have h2' : C' * K * L * η * η_l / (m : ℝ) ≤ 1 / 96 := by
    have hstep2' : 96 * C' * K * L * η * η_l ≤ (m : ℝ) := hstep2
    have hdiv : 96 * (C' * K * L * η * η_l) / (m : ℝ) ≤ 1 :=
      (div_le_one hm_pos).mpr (by linarith only [hstep2'])
    calc C' * K * L * η * η_l / (m : ℝ)
        = (1 / 96 : ℝ) * (96 * (C' * K * L * η * η_l) / (m : ℝ)) := by ring
      _ ≤ (1 / 96 : ℝ) * 1 := mul_le_mul_of_nonneg_left hdiv (by norm_num)
      _ = 1 / 96 := mul_one _
  have h3' : 3360 * η ^ 2 * η_l ^ 2 * C₁ * ((n - m : ℕ) : ℝ) * K ^ 2 * L / (m : ℝ) ^ 2 ≤
      (1 / 16 : ℝ) * (η * η_l * K) := by
    have h3m : 3360 * ((n - m : ℕ) : ℝ) * C₁ * K * L * η * η_l / (m : ℝ) ^ 2 ≤ 1 / 16 := by
      have hdiv : 53760 * ((n - m : ℕ) : ℝ) * C₁ * K * L * η * η_l / (m : ℝ) ^ 2 ≤ 1 :=
        (div_le_one (sq_pos_of_pos hm_pos)).mpr hstep3
      calc 3360 * ((n - m : ℕ) : ℝ) * C₁ * K * L * η * η_l / (m : ℝ) ^ 2
          = (1 / 16 : ℝ) * (53760 * ((n - m : ℕ) : ℝ) * C₁ * K * L * η * η_l / (m : ℝ) ^ 2) := by
              ring
        _ ≤ (1 / 16 : ℝ) * 1 := mul_le_mul_of_nonneg_left hdiv (by norm_num)
        _ = 1 / 16 := mul_one _
    rw [show 3360 * η ^ 2 * η_l ^ 2 * C₁ * ((n - m : ℕ) : ℝ) * K ^ 2 * L / (m : ℝ) ^ 2 =
        (3360 * ((n - m : ℕ) : ℝ) * C₁ * K * L * η * η_l / (m : ℝ) ^ 2) * (η * η_l * K) by ring]
    exact mul_le_mul_of_nonneg_right h3m (by positivity)
  have h2m : (99 / 2 : ℝ) * (C' * η ^ 2 * η_l ^ 4 * K ^ 4 * L ^ 3 / (m : ℝ)) ≤
      (1 / 48 : ℝ) * (η * η_l * K) := by
    have hc : (99 / 2 : ℝ) * (K * L * η_l) ^ 2 * (C' * K * L * η * η_l / (m : ℝ)) ≤ 1 / 48 := by
      have h1 : (99 / 2 : ℝ) * (K * L * η_l) ^ 2 ≤ 99 / 72 := by linarith only [hkl]
      have hmul : ((99 / 2 : ℝ) * (K * L * η_l) ^ 2) *
          (C' * K * L * η * η_l / (m : ℝ)) ≤ (99 / 72 : ℝ) * (1 / 96) :=
        mul_le_mul h1 h2' (by positivity) (by norm_num)
      linarith only [hmul]
    rw [show (99 / 2 : ℝ) * (C' * η ^ 2 * η_l ^ 4 * K ^ 4 * L ^ 3 / (m : ℝ)) =
        ((99 / 2 : ℝ) * (K * L * η_l) ^ 2 * (C' * K * L * η * η_l / (m : ℝ))) *
          (η * η_l * K) by ring]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  have htot : -(η * η_l * K / 4) +
      (99 / 2 : ℝ) * (C' * η ^ 2 * η_l ^ 4 * K ^ 4 * L ^ 3 / (m : ℝ)) +
      3360 * η ^ 2 * η_l ^ 2 * C₁ * ((n - m : ℕ) : ℝ) * K ^ 2 * L / (m : ℝ) ^ 2 ≤
      -(η * η_l * K / 6) := by
    have hlin := mul_le_mul_of_nonneg_right
      (by norm_num : -(1 / 4 : ℝ) + 1 / 48 + 1 / 16 ≤ -(1 / 6)) (by positivity : 0 ≤ η * η_l * K)
    linarith only [h2m, h3', hlin]
  rw [← add_mul, ← add_mul]; exact mul_le_mul_of_nonneg_right htot hg

private lemma partial_scale6_le_nine {a b1 b2 c d : ℝ}
    (ha : 0 ≤ a) (_hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    6 * (a + ((3 / 2 : ℝ) * b1 + b2) + (9 / 4 : ℝ) * c + d) ≤
      9 * (a + (b1 + b2) + 3 * c + d) := by linarith only [ha, _hb1, hb2, hc, hd]


/-- **Theorem 4**: Convergence rate of partial-participation
Fed-EF-SGD (`fedEfPartialSeq`) when $m \in [1, n]$ clients participate uniformly without replacement
per round, under smoothness, bounded variance, compression discrepancy, and the repaired step-size
bound `128 * C₁ * n ^ 2 * K * L * η * η_l ≤ m ^ 2`. -/
theorem fedEfPartial_convergence {n d : ℕ} {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m₀} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_C q_A q : ℝ}
    (hC_meas : Measurable C) (hC : IsDeviateCompressor C q_C)
    (hsmooth : IsSmoothClients L f gradF)
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (M : ℕ → Ω → Finset (Fin n))
    {T K m : ℕ} (hT : 1 ≤ T) (hK : 1 ≤ K) (hn : 1 ≤ n)
    {η η_l σ σ_g : ℝ}
    (hvar : HasBoundedVariance P ℱ gradF g
      (fun t ω ↦ (fedEfPartialSeq θ₀ C g M K m η η_l t ω).theta) T K η_l σ σ_g)
    (hη_pos : 0 < η) (hη_l_pos : 0 < η_l)
    (hdisc : HasCompressionDiscrepancy P C
      (fun t i ω ↦ localDelta
        (fun ω' ↦ (fedEfPartialSeq θ₀ C g M K m η η_l t ω').theta) g t η_l K i ω)
      (fun t i ω ↦ (fedEfPartialSeq θ₀ C g M K m η η_l t ω).err i) T q_A)
    (hsamp : IsUniformClientSampling P ℱ g
      (fun t ω ↦ (fedEfPartialSeq θ₀ C g M K m η η_l t ω).theta) M T K m η_l)
    (hqC : q_C ≤ q) (hqA : q_A ≤ q) (hq1 : q < 1)
    (hstep1 : 6 * (K : ℝ) * L * η_l ≤ 1)
    (hstep2 : 96 * (((n - m : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) * (K : ℝ) * L * η * η_l ≤ (m : ℝ))
    (hstep3 : let C₁ : ℝ := q ^ 2 / (1 - q ^ 2) ^ 3
      53760 * ((n - m : ℕ) : ℝ) * C₁ * (K : ℝ) * L * η * η_l ≤ (m : ℝ) ^ 2)
    (hstep4 : 4 * (K : ℝ) * L * η * η_l ≤ 1)
    (hstep5 : let C₁ : ℝ := q ^ 2 / (1 - q ^ 2) ^ 3
      128 * C₁ * (n : ℝ) ^ 2 * (K : ℝ) * L * η * η_l ≤ (m : ℝ) ^ 2)
    {θStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (clientAvgObj f) Set.univ θStar) :
    let C' : ℝ := ((n - m : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)
    let C₁ : ℝ := q ^ 2 / (1 - q ^ 2) ^ 3
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖clientAvgGrad gradF ((fedEfPartialSeq θ₀ C g M K m η η_l t ω).theta)‖ ^ 2 ∂P ≤
      9 * ((∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar) /
          (η * η_l * (T : ℝ) * (K : ℝ)) +
        (η * η_l * L / (m : ℝ) + 8 * η * η_l * C₁ * L * (n : ℝ) / (m : ℝ) ^ 2) * σ ^ 2 +
        (3 * η * η_l * C' * (K : ℝ) * L / (m : ℝ)) * σ_g ^ 2 +
        ((5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 +
          15 * η * η_l ^ 3 * C' * (K : ℝ) ^ 2 * L ^ 3 / (m : ℝ) +
          560 * η * η_l * C₁ * ((n - m : ℕ) : ℝ) * L / (m : ℝ) ^ 2) *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)) := by
  intro C' C₁
  have hm1 := hsamp.1; have hmn := hsamp.2.1
  have hL := hsmooth.1; have hσ := hvar.1; have hσg := hvar.2.1
  have hq0 : 0 ≤ q := hC.nonneg.trans hqC
  have h1q2 : 0 < 1 - q ^ 2 := sub_pos.mpr (by nlinarith)
  have hC1_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC'_nn : 0 ≤ C' := by dsimp [C']; positivity
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  let θ : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦ (fedEfPartialSeq θ₀ C g M K m η η_l t ω).theta
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fedEfPartialVirtual θ₀ C g M K m η η_l
  let avgΔ_M : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦ (m : ℝ)⁻¹ • ∑ i ∈ M t ω, localDelta (θ t) g t η_l K i ω
  have hsm_all := fedEfPartial_sm_and_memLp θ₀ hC_meas hC g M hT hvar hsamp
  have hround_desc : ∀ t < T,
      ∫ ω, clientAvgObj f (x (t + 1) ω) ∂P - ∫ ω, clientAvgObj f (x t ω) ∂P ≤
        -(η * ∫ ω, ⟪clientAvgGrad gradF (θ t ω), avgDelta (θ t) g t η_l K ω⟫ ∂P) +
          (3 / 4 : ℝ) * η ^ 2 * L * ∫ ω, ‖avgΔ_M t ω‖ ^ 2 ∂P +
          L * ∫ ω, ‖θ t ω - x t ω‖ ^ 2 ∂P := by
    intro t ht
    have hdesc := smooth_descent_step_le hsmooth (hsm_all t ht.le).2.2.1 (hsm_all (t + 1) ht).2.2.1
    have hth_lp := (hvar.2.2.1 t ht).2
    have hd_lp := memLp_avgDelta_M hvar hsamp ht
    have hg_th_lp : MemLp (fun ω ↦ clientAvgGrad gradF (θ t ω)) 2 P :=
      memLp_clientAvgGrad_of_memLp hsmooth
        ((hvar.2.2.1 t ht).1.mono (ℱ.le _)).aestronglyMeasurable hth_lp
    have hg_x_lp : MemLp (fun ω ↦ clientAvgGrad gradF (x t ω)) 2 P :=
      memLp_clientAvgGrad_of_memLp hsmooth
        (hsm_all t ht.le).2.2.1.aestronglyMeasurable (hsm_all t ht.le).2.2.1
    have hdiff_eq : ∀ ω, x (t + 1) ω - x t ω = -(η • avgΔ_M t ω) := fun ω ↦ by
      dsimp only [x, avgΔ_M, θ]; rw [fedEfPartialVirtual_succ]; abel
    have hstep_sq : ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ 2 ∂P = η ^ 2 * ∫ ω, ‖avgΔ_M t ω‖ ^ 2 ∂P := by
      have hpt : (fun ω ↦ ‖x (t + 1) ω - x t ω‖ ^ 2) = fun ω ↦ η ^ 2 * ‖avgΔ_M t ω‖ ^ 2 := by
        ext ω; rw [hdiff_eq ω, norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow]
      rw [hpt, integral_const_mul]
    have hinner_split :
        ∫ ω, ⟪clientAvgGrad gradF (x t ω), x (t + 1) ω - x t ω⟫ ∂P =
          -(η * ∫ ω, ⟪clientAvgGrad gradF (θ t ω), avgΔ_M t ω⟫ ∂P) +
            η * ∫ ω, ⟪clientAvgGrad gradF (θ t ω) - clientAvgGrad gradF (x t ω),
              avgΔ_M t ω⟫ ∂P := by
      have hint1 : Integrable (fun ω ↦ ⟪clientAvgGrad gradF (θ t ω), avgΔ_M t ω⟫) P :=
        integrable_inner_of_memLp hg_th_lp hd_lp
      have hint2 : Integrable
          (fun ω ↦ ⟪clientAvgGrad gradF (θ t ω) - clientAvgGrad gradF (x t ω), avgΔ_M t ω⟫) P :=
        integrable_inner_of_memLp (hg_th_lp.sub hg_x_lp) hd_lp
      have hpt : (fun ω ↦ ⟪clientAvgGrad gradF (x t ω), x (t + 1) ω - x t ω⟫) =
          fun ω ↦ -(η * ⟪clientAvgGrad gradF (θ t ω), avgΔ_M t ω⟫) +
            η * ⟪clientAvgGrad gradF (θ t ω) - clientAvgGrad gradF (x t ω), avgΔ_M t ω⟫ := by
        ext ω; rw [hdiff_eq ω, inner_neg_right, inner_smul_right, inner_sub_left]; ring
      have hint1' : Integrable (fun ω ↦ -(η * ⟪clientAvgGrad gradF (θ t ω), avgΔ_M t ω⟫)) P :=
        (hint1.const_mul η).neg
      have hint2' : Integrable (fun ω ↦
          η * ⟪clientAvgGrad gradF (θ t ω) - clientAvgGrad gradF (x t ω), avgΔ_M t ω⟫) P :=
        hint2.const_mul η
      rw [hpt, integral_add hint1' hint2', integral_neg, integral_const_mul, integral_const_mul]
    have hcross :
        η * ∫ ω, ⟪clientAvgGrad gradF (θ t ω) - clientAvgGrad gradF (x t ω), avgΔ_M t ω⟫ ∂P ≤
          L * ∫ ω, ‖θ t ω - x t ω‖ ^ 2 ∂P +
            (η ^ 2 * L / 4) * ∫ ω, ‖avgΔ_M t ω‖ ^ 2 ∂P := by
      have hpt : ∀ ω, η * ⟪clientAvgGrad gradF (θ t ω) - clientAvgGrad gradF (x t ω),
          avgΔ_M t ω⟫ ≤ L * ‖θ t ω - x t ω‖ ^ 2 + (η ^ 2 * L / 4) * ‖avgΔ_M t ω‖ ^ 2 := by
        intro ω
        have hcs := real_inner_le_norm (clientAvgGrad gradF (θ t ω) - clientAvgGrad gradF (x t ω))
          (avgΔ_M t ω)
        have hlip := (hasLipschitzGrad_clientAvg hsmooth).lipschitz (θ t ω) (x t ω)
        have hmul1 : η * ⟪clientAvgGrad gradF (θ t ω) - clientAvgGrad gradF (x t ω),
            avgΔ_M t ω⟫ ≤ L * (η * (‖θ t ω - x t ω‖ * ‖avgΔ_M t ω‖)) := by
          calc η * ⟪clientAvgGrad gradF (θ t ω) - clientAvgGrad gradF (x t ω), avgΔ_M t ω⟫
              ≤ η * (‖clientAvgGrad gradF (θ t ω) - clientAvgGrad gradF (x t ω)‖ *
                  ‖avgΔ_M t ω‖) := mul_le_mul_of_nonneg_left hcs hη_pos.le
            _ ≤ η * ((L * ‖θ t ω - x t ω‖) * ‖avgΔ_M t ω‖) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlip (norm_nonneg _))
                  hη_pos.le
            _ = L * (η * (‖θ t ω - x t ω‖ * ‖avgΔ_M t ω‖)) := by ring
        have hsq : 0 ≤ (‖θ t ω - x t ω‖ - (η / 2) * ‖avgΔ_M t ω‖) ^ 2 := sq_nonneg _
        have hyoung : η * (‖θ t ω - x t ω‖ * ‖avgΔ_M t ω‖) ≤
            ‖θ t ω - x t ω‖ ^ 2 + (η ^ 2 / 4) * ‖avgΔ_M t ω‖ ^ 2 := by linarith
        linarith [mul_le_mul_of_nonneg_left hyoung hL]
      have hint_l : Integrable
          (fun ω ↦ η * ⟪clientAvgGrad gradF (θ t ω) - clientAvgGrad gradF (x t ω),
            avgΔ_M t ω⟫) P :=
        (integrable_inner_of_memLp (hg_th_lp.sub hg_x_lp) hd_lp).const_mul η
      have hi1 := (integrable_norm_sq_of_memLp_conv
        (hth_lp.sub (hsm_all t ht.le).2.2.1)).const_mul L
      have hi2 := (integrable_norm_sq_of_memLp_conv hd_lp).const_mul (η ^ 2 * L / 4)
      rw [← integral_const_mul]
      refine (integral_mono hint_l (hi1.add hi2) hpt).trans_eq ?_
      rw [Pi.add_def, integral_add hi1 hi2, integral_const_mul, integral_const_mul]
      rfl
    rw [hstep_sq, hinner_split, inner_grad_avgDelta_M_eq hsmooth hvar hsamp ht] at hdesc
    linarith
  have hsum_desc := Finset.sum_le_sum fun t ht ↦ hround_desc t (Finset.mem_range.mp ht)
  rw [Finset.sum_range_sub (fun t ↦ ∫ ω, clientAvgObj f (x t ω) ∂P) T] at hsum_desc
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum] at hsum_desc
  let gSum : ℝ := ∑ t ∈ Finset.range T, ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P
  let S_sum : ℝ := ∑ t ∈ Finset.range T, ∫ ω,
    ‖∑ i : Fin n, ∑ k ∈ Finset.range K, gradF i (localTheta (θ t) g t η_l i k ω)‖ ^ 2 ∂P
  let D : ℝ := σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2
  have hgSum_nn : 0 ≤ gSum := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hS_nn : 0 ≤ S_sum := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hterm1 : -(η * ∑ t ∈ Finset.range T,
        ∫ ω, ⟪clientAvgGrad gradF (θ t ω), avgDelta (θ t) g t η_l K ω⟫ ∂P) ≤
      -(η * η_l * (K : ℝ) / 4) * gSum +
        (5 / 2 : ℝ) * η * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 * (T : ℝ) * D -
        (η * η_l / (2 * (K : ℝ) * (n : ℝ) ^ 2)) * S_sum := by
    have ht : ∀ t ∈ Finset.range T,
        -∫ ω, ⟪clientAvgGrad gradF (θ t ω), avgDelta (θ t) g t η_l K ω⟫ ∂P ≤
          -(η_l * (K : ℝ) / 4) * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P +
            (5 / 2 : ℝ) * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 * D -
            (η_l / (2 * (K : ℝ) * (n : ℝ) ^ 2)) * ∫ ω, ‖∑ i : Fin n,
              ∑ k ∈ Finset.range K, gradF i (localTheta (θ t) g t η_l i k ω)‖ ^ 2 ∂P :=
      fun t ht ↦ inner_grad_avgDelta_with_localSum_le hn hK hsmooth hvar hη_l_pos hstep1
        (Finset.mem_range.mp ht)
    have hs := Finset.sum_le_sum ht
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at hs
    have hmul := mul_le_mul_of_nonneg_left hs hη_pos.le
    rw [neg_mul_eq_mul_neg]
    exact hmul.trans_eq (by dsimp only [gSum, S_sum]; ring)
  have hterm2 : (3 / 4 : ℝ) * η ^ 2 * L * ∑ t ∈ Finset.range T, ∫ ω, ‖avgΔ_M t ω‖ ^ 2 ∂P ≤
      (3 / 2 : ℝ) * (η ^ 2 * η_l ^ 2 * (K : ℝ) * L / (m : ℝ)) * (T : ℝ) * σ ^ 2 +
        ((3 / 2 : ℝ) * η ^ 2 * η_l ^ 2 * L / (n : ℝ) ^ 2) * S_sum +
        (9 / 4 : ℝ) * (C' * η ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * L / (m : ℝ)) * (T : ℝ) * σ_g ^ 2 +
        (33 / 4 : ℝ) * (C' * η ^ 2 * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 3 / (m : ℝ)) * (T : ℝ) * D +
        (99 / 2 : ℝ) * (C' * η ^ 2 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 3 / (m : ℝ)) * gSum := by
    have ht : ∀ t ∈ Finset.range T, ∫ ω, ‖avgΔ_M t ω‖ ^ 2 ∂P ≤
        2 * (η_l ^ 2 * (K : ℝ) / (m : ℝ)) * σ ^ 2 +
          (2 * η_l ^ 2 / (n : ℝ) ^ 2) * ∫ ω, ‖∑ i : Fin n,
            ∑ k ∈ Finset.range K, gradF i (localTheta (θ t) g t η_l i k ω)‖ ^ 2 ∂P +
          3 * (C' * η_l ^ 2 * (K : ℝ) ^ 2 / (m : ℝ)) * σ_g ^ 2 +
          11 * (C' * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 2 / (m : ℝ)) * D +
          66 * (C' * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2 / (m : ℝ)) *
            ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P := fun t ht ↦
      subset_avgDelta_norm_sq_le hn hsmooth hvar hsamp hη_l_pos.le hstep1 (Finset.mem_range.mp ht)
    have hs := mul_le_mul_of_nonneg_left (Finset.sum_le_sum ht)
      (by positivity : 0 ≤ (3 / 4 : ℝ) * η ^ 2 * L)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum] at hs
    exact hs.trans_eq (by dsimp only [gSum, S_sum]; ring)
  have hterm3 : L * ∑ t ∈ Finset.range T, ∫ ω, ‖θ t ω - x t ω‖ ^ 2 ∂P ≤
      (8 * η ^ 2 * η_l ^ 2 * C₁ * L / (m : ℝ) ^ 2) * S_sum +
        (8 * η ^ 2 * η_l ^ 2 * C₁ * (K : ℝ) * L * (n : ℝ) / (m : ℝ) ^ 2) * (T : ℝ) * σ ^ 2 +
        (560 * η ^ 2 * η_l ^ 2 * C₁ * ((n - m : ℕ) : ℝ) * (K : ℝ) * L / (m : ℝ) ^ 2) *
          (T : ℝ) * D +
        (3360 * η ^ 2 * η_l ^ 2 * C₁ * ((n - m : ℕ) : ℝ) * (K : ℝ) ^ 2 * L / (m : ℝ) ^ 2) *
          gSum := by
    have hdiff_eq : ∀ t ω, ‖θ t ω - x t ω‖ ^ 2 =
        η ^ 2 * ‖(m : ℝ)⁻¹ • ∑ i : Fin n, (fedEfPartialSeq θ₀ C g M K m η η_l t ω).err i‖ ^ 2 :=
      fun t ω ↦ by
        have hs : θ t ω - x t ω =
            η • ((m : ℝ)⁻¹ • ∑ i : Fin n, (fedEfPartialSeq θ₀ C g M K m η η_l t ω).err i) := by
          dsimp only [θ, x]; rw [fedEfPartialVirtual_def]; abel
        rw [hs, norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow]
    simp_rw [hdiff_eq, integral_const_mul, ← Finset.mul_sum]
    have herr := sum_partial_avgErr_norm_sq_le θ₀ hC_meas hC hsmooth g M hT hn hvar hsamp
      hη_l_pos.le hstep1 hdisc hqC hqA hq1
    have hm := mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ L * η ^ 2)
    rw [← mul_assoc]
    exact hm.trans_eq (by dsimp only [gSum, S_sum, D]; ring)
  have hS_absorb := partial_sSum_absorb hK_pos hn hm1 hL hη_pos.le hη_l_pos.le hC1_nn hS_nn
    hstep4 hstep5
  have hG_absorb := partial_gSum_absorb (K := (K : ℝ)) (n := n) (m := m) (L := L) hK_pos.le hm1 hL
    hη_pos.le hη_l_pos.le hC1_nn hgSum_nn hstep1 hstep2 hstep3
  have hsub_min : ∫ ω, clientAvgObj f (x 0 ω) ∂P - ∫ ω, clientAvgObj f (x T ω) ∂P ≤
      ∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar := by
    have h0_eq : ∫ ω, clientAvgObj f (x 0 ω) ∂P = ∫ ω, clientAvgObj f (θ₀ ω) ∂P := by
      congr 1; ext ω; simp [x, fedEfPartialVirtual_zero]
    rw [← h0_eq]
    exact sub_integral_le_sub_isMin hsmooth (hsm_all 0 (Nat.zero_le T)).2.2.1
      (hsm_all T le_rfl).2.2.1 hmin
  have h6 : (η * η_l * (K : ℝ) / 6) * gSum ≤
      (∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar) +
        (T : ℝ) * (η * η_l * (K : ℝ)) *
          (((3 / 2 : ℝ) * (η * η_l * L / (m : ℝ)) +
              8 * η * η_l * C₁ * L * (n : ℝ) / (m : ℝ) ^ 2) * σ ^ 2 +
            (9 / 4 : ℝ) * (η * η_l * C' * (K : ℝ) * L / (m : ℝ)) * σ_g ^ 2 +
            ((5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 +
              15 * η * η_l ^ 3 * C' * (K : ℝ) ^ 2 * L ^ 3 / (m : ℝ) +
              560 * η * η_l * C₁ * ((n - m : ℕ) : ℝ) * L / (m : ℝ) ^ 2) * D) := by
    have hc33 : (33 / 4 : ℝ) * η * η_l ^ 3 * C' * (K : ℝ) ^ 2 * L ^ 3 / (m : ℝ) ≤
        15 * η * η_l ^ 3 * C' * (K : ℝ) ^ 2 * L ^ 3 / (m : ℝ) := by
      rw [show (33 / 4 : ℝ) * η * η_l ^ 3 * C' * (K : ℝ) ^ 2 * L ^ 3 / (m : ℝ) =
          (33 / 4 : ℝ) * (η * η_l ^ 3 * C' * (K : ℝ) ^ 2 * L ^ 3 / (m : ℝ)) by ring,
        show 15 * η * η_l ^ 3 * C' * (K : ℝ) ^ 2 * L ^ 3 / (m : ℝ) =
          15 * (η * η_l ^ 3 * C' * (K : ℝ) ^ 2 * L ^ 3 / (m : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have hsplit1 :
        (-(η * η_l * (K : ℝ) / 4) * gSum +
            (5 / 2 : ℝ) * η * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 * (T : ℝ) * D -
            (η * η_l / (2 * (K : ℝ) * (n : ℝ) ^ 2)) * S_sum) +
          ((3 / 2 : ℝ) * (η ^ 2 * η_l ^ 2 * (K : ℝ) * L / (m : ℝ)) * (T : ℝ) * σ ^ 2 +
            ((3 / 2 : ℝ) * η ^ 2 * η_l ^ 2 * L / (n : ℝ) ^ 2) * S_sum +
            (9 / 4 : ℝ) * (C' * η ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * L / (m : ℝ)) * (T : ℝ) * σ_g ^ 2 +
            (33 / 4 : ℝ) * (C' * η ^ 2 * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 3 / (m : ℝ)) * (T : ℝ) * D +
            (99 / 2 : ℝ) * (C' * η ^ 2 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 3 / (m : ℝ)) * gSum) +
          ((8 * η ^ 2 * η_l ^ 2 * C₁ * L / (m : ℝ) ^ 2) * S_sum +
            (8 * η ^ 2 * η_l ^ 2 * C₁ * (K : ℝ) * L * (n : ℝ) / (m : ℝ) ^ 2) * (T : ℝ) * σ ^ 2 +
            (560 * η ^ 2 * η_l ^ 2 * C₁ * ((n - m : ℕ) : ℝ) * (K : ℝ) * L / (m : ℝ) ^ 2) *
              (T : ℝ) * D +
            (3360 * η ^ 2 * η_l ^ 2 * C₁ * ((n - m : ℕ) : ℝ) * (K : ℝ) ^ 2 * L / (m : ℝ) ^ 2) *
              gSum) =
        (-(η * η_l * (K : ℝ) / 4) * gSum +
            (99 / 2 : ℝ) * (C' * η ^ 2 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 3 / (m : ℝ)) * gSum +
            (3360 * η ^ 2 * η_l ^ 2 * C₁ * ((n - m : ℕ) : ℝ) * (K : ℝ) ^ 2 * L / (m : ℝ) ^ 2) *
              gSum) +
          (-((η * η_l / (2 * (K : ℝ) * (n : ℝ) ^ 2)) * S_sum) +
            ((3 / 2 : ℝ) * η ^ 2 * η_l ^ 2 * L / (n : ℝ) ^ 2) * S_sum +
            (8 * η ^ 2 * η_l ^ 2 * C₁ * L / (m : ℝ) ^ 2) * S_sum) +
          ((T : ℝ) * (η * η_l * (K : ℝ)) *
            (((3 / 2 : ℝ) * (η * η_l * L / (m : ℝ)) +
                8 * η * η_l * C₁ * L * (n : ℝ) / (m : ℝ) ^ 2) * σ ^ 2 +
              (9 / 4 : ℝ) * (η * η_l * C' * (K : ℝ) * L / (m : ℝ)) * σ_g ^ 2 +
              ((5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 +
                (33 / 4 : ℝ) * η * η_l ^ 3 * C' * (K : ℝ) ^ 2 * L ^ 3 / (m : ℝ) +
                560 * η * η_l * C₁ * ((n - m : ℕ) : ℝ) * L / (m : ℝ) ^ 2) * D)) := by ring
    have htot := hsum_desc.trans (add_le_add (add_le_add hterm1 hterm2) hterm3)
    rw [hsplit1] at htot
    have hc_rhs :
        (T : ℝ) * (η * η_l * (K : ℝ)) *
          (((3 / 2 : ℝ) * (η * η_l * L / (m : ℝ)) +
              8 * η * η_l * C₁ * L * (n : ℝ) / (m : ℝ) ^ 2) * σ ^ 2 +
            (9 / 4 : ℝ) * (η * η_l * C' * (K : ℝ) * L / (m : ℝ)) * σ_g ^ 2 +
            ((5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 +
              (33 / 4 : ℝ) * η * η_l ^ 3 * C' * (K : ℝ) ^ 2 * L ^ 3 / (m : ℝ) +
              560 * η * η_l * C₁ * ((n - m : ℕ) : ℝ) * L / (m : ℝ) ^ 2) * D) ≤
        (T : ℝ) * (η * η_l * (K : ℝ)) *
          (((3 / 2 : ℝ) * (η * η_l * L / (m : ℝ)) +
              8 * η * η_l * C₁ * L * (n : ℝ) / (m : ℝ) ^ 2) * σ ^ 2 +
            (9 / 4 : ℝ) * (η * η_l * C' * (K : ℝ) * L / (m : ℝ)) * σ_g ^ 2 +
            ((5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 +
              15 * η * η_l ^ 3 * C' * (K : ℝ) ^ 2 * L ^ 3 / (m : ℝ) +
              560 * η * η_l * C₁ * ((n - m : ℕ) : ℝ) * L / (m : ℝ) ^ 2) * D) := by
      gcongr
    have htot' := htot.trans (add_le_add (add_le_add hG_absorb hS_absorb) hc_rhs)
    rw [add_zero] at htot'
    have hmove : (η * η_l * (K : ℝ) / 6) * gSum ≤
        (∫ ω, clientAvgObj f (x 0 ω) ∂P - ∫ ω, clientAvgObj f (x T ω) ∂P) +
          (T : ℝ) * (η * η_l * (K : ℝ)) *
            (((3 / 2 : ℝ) * (η * η_l * L / (m : ℝ)) +
                8 * η * η_l * C₁ * L * (n : ℝ) / (m : ℝ) ^ 2) * σ ^ 2 +
              (9 / 4 : ℝ) * (η * η_l * C' * (K : ℝ) * L / (m : ℝ)) * σ_g ^ 2 +
              ((5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 +
                15 * η * η_l ^ 3 * C' * (K : ℝ) ^ 2 * L ^ 3 / (m : ℝ) +
                560 * η * η_l * C₁ * ((n - m : ℕ) : ℝ) * L / (m : ℝ) ^ 2) * D) := by
      linarith only [htot']
    exact hmove.trans (add_le_add hsub_min le_rfl)
  have hdiv6 : (T : ℝ)⁻¹ * gSum ≤
      6 * ((∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar) /
          (η * η_l * (T : ℝ) * (K : ℝ)) +
        ((3 / 2 : ℝ) * (η * η_l * L / (m : ℝ) * σ ^ 2) +
            8 * η * η_l * C₁ * L * (n : ℝ) / (m : ℝ) ^ 2 * σ ^ 2) +
        (9 / 4 : ℝ) * (η * η_l * C' * (K : ℝ) * L / (m : ℝ) * σ_g ^ 2) +
        ((5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 +
          15 * η * η_l ^ 3 * C' * (K : ℝ) ^ 2 * L ^ 3 / (m : ℝ) +
          560 * η * η_l * C₁ * ((n - m : ℕ) : ℝ) * L / (m : ℝ) ^ 2) * D) := by
    calc (T : ℝ)⁻¹ * gSum
        = (6 / (η * η_l * (T : ℝ) * (K : ℝ))) * ((η * η_l * (K : ℝ) / 6) * gSum) := by
            field_simp [hη_pos.ne', hη_l_pos.ne', hT_pos.ne', hK_pos.ne']
      _ ≤ _ := (mul_le_mul_of_nonneg_left h6 (by positivity)).trans_eq
          (by field_simp [hη_pos.ne', hη_l_pos.ne', hT_pos.ne', hK_pos.ne']; ring)
  have hfGap_nn : 0 ≤ ∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar :=
    sub_nonneg.mpr (by
      rw [show clientAvgObj f θStar = ∫ _ : Ω, clientAvgObj f θStar ∂P by simp]
      exact integral_mono (integrable_const _)
        (integrable_clientAvgObj_of_memLp hsmooth
          ((hvar.2.2.1 0 hT).1.mono (ℱ.le _)).aestronglyMeasurable (hvar.2.2.1 0 hT).2)
        fun ω ↦ hmin (Set.mem_univ _))
  have h69 := partial_scale6_le_nine
    (show 0 ≤ (∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar) /
        (η * η_l * (T : ℝ) * (K : ℝ)) by positivity)
    (show 0 ≤ η * η_l * L / (m : ℝ) * σ ^ 2 by positivity)
    (show 0 ≤ 8 * η * η_l * C₁ * L * (n : ℝ) / (m : ℝ) ^ 2 * σ ^ 2 by positivity)
    (show 0 ≤ η * η_l * C' * (K : ℝ) * L / (m : ℝ) * σ_g ^ 2 by positivity)
    (show 0 ≤ ((5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 +
        15 * η * η_l ^ 3 * C' * (K : ℝ) ^ 2 * L ^ 3 / (m : ℝ) +
        560 * η * η_l * C₁ * ((n - m : ℕ) : ℝ) * L / (m : ℝ) ^ 2) * D by positivity)
  have hfinal := (hdiv6.trans h69).trans_eq (show
      9 * ((∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar) /
          (η * η_l * (T : ℝ) * (K : ℝ)) +
        (η * η_l * L / (m : ℝ) * σ ^ 2 +
          8 * η * η_l * C₁ * L * (n : ℝ) / (m : ℝ) ^ 2 * σ ^ 2) +
        3 * (η * η_l * C' * (K : ℝ) * L / (m : ℝ) * σ_g ^ 2) +
        ((5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 +
          15 * η * η_l ^ 3 * C' * (K : ℝ) ^ 2 * L ^ 3 / (m : ℝ) +
          560 * η * η_l * C₁ * ((n - m : ℕ) : ℝ) * L / (m : ℝ) ^ 2) * D) =
      9 * ((∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar) /
          (η * η_l * (T : ℝ) * (K : ℝ)) +
        (η * η_l * L / (m : ℝ) + 8 * η * η_l * C₁ * L * (n : ℝ) / (m : ℝ) ^ 2) * σ ^ 2 +
        3 * η * η_l * C' * (K : ℝ) * L / (m : ℝ) * σ_g ^ 2 +
        ((5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 +
          15 * η * η_l ^ 3 * C' * (K : ℝ) ^ 2 * L ^ 3 / (m : ℝ) +
          560 * η * η_l * C₁ * ((n - m : ℕ) : ℝ) * L / (m : ℝ) ^ 2) *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)) by dsimp only [D]; ring)
  exact hfinal

/-- **Theorem 4 tuned asymptotic rate (`\label{theo:partial-simple}`, `arxiv.tex:448-451`)**:
Choosing $\eta = \sqrt{K m}$ and $\eta_l = \frac{\sqrt{m}}{8 K L \sqrt{T n}}$ under
sufficiently large horizon $T$ (`hKm_T`, `hK_Tn`, `hT_C1`) yields the
$O\bigl(\sqrt{\frac{n}{m}}\bigl(\frac{f(\theta_0) - f(\theta^*)}{\sqrt{T K m}} +
\frac{\sigma^2}{\sqrt{T K m}} + \frac{\sqrt{K}}{\sqrt{T m}}\sigma_g^2\bigr)\bigr)$
partial-participation convergence rate, exhibiting the exact $\sqrt{n/m}$ delay slowdown over
full-precision partial participation and reducing to $O(1/\sqrt{T K n})$ at $m = n$. -/
theorem fedEfPartial_coro_rate {n d : ℕ} {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m₀} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_C q_A q : ℝ}
    (hC_meas : Measurable C) (hC : IsDeviateCompressor C q_C)
    (hsmooth : IsSmoothClients L f gradF) (hL_pos : 0 < L)
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (M : ℕ → Ω → Finset (Fin n))
    {T K m : ℕ} (hT : 1 ≤ T) (hK : 1 ≤ K) (hn : 1 ≤ n)
    (hKm_T : K * m ^ 2 ≤ 4 * T * n) (hK_Tn : 144 * K ≤ T * n)
    {σ σ_g : ℝ} (hqC : q_C ≤ q) (hqA : q_A ≤ q) (hq1 : q < 1)
    (hT_C1 : let C₁ : ℝ := q ^ 2 / (1 - q ^ 2) ^ 3
      6720 * (n : ℝ) ^ 2 * C₁ * Real.sqrt K ≤ (m : ℝ) * Real.sqrt ((T : ℝ) * (n : ℝ)))
    {θStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (clientAvgObj f) Set.univ θStar)
    (hvar : let η : ℝ := Real.sqrt ((K : ℝ) * (m : ℝ))
      let η_l : ℝ := Real.sqrt m / (8 * (K : ℝ) * L * Real.sqrt ((T : ℝ) * (n : ℝ)))
      HasBoundedVariance P ℱ gradF g
        (fun t ω ↦ (fedEfPartialSeq θ₀ C g M K m η η_l t ω).theta) T K η_l σ σ_g)
    (hdisc : let η : ℝ := Real.sqrt ((K : ℝ) * (m : ℝ))
      let η_l : ℝ := Real.sqrt m / (8 * (K : ℝ) * L * Real.sqrt ((T : ℝ) * (n : ℝ)))
      HasCompressionDiscrepancy P C
        (fun t i ω ↦ localDelta
          (fun ω' ↦ (fedEfPartialSeq θ₀ C g M K m η η_l t ω').theta) g t η_l K i ω)
        (fun t i ω ↦ (fedEfPartialSeq θ₀ C g M K m η η_l t ω).err i) T q_A)
    (hsamp : let η : ℝ := Real.sqrt ((K : ℝ) * (m : ℝ))
      let η_l : ℝ := Real.sqrt m / (8 * (K : ℝ) * L * Real.sqrt ((T : ℝ) * (n : ℝ)))
      IsUniformClientSampling P ℱ g
        (fun t ω ↦ (fedEfPartialSeq θ₀ C g M K m η η_l t ω).theta) M T K m η_l) :
    let C₁ : ℝ := q ^ 2 / (1 - q ^ 2) ^ 3
    let η : ℝ := Real.sqrt ((K : ℝ) * (m : ℝ))
    let η_l : ℝ := Real.sqrt m / (8 * (K : ℝ) * L * Real.sqrt ((T : ℝ) * (n : ℝ)))
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖clientAvgGrad gradF ((fedEfPartialSeq θ₀ C g M K m η η_l t ω).theta)‖ ^ 2 ∂P ≤
      9 * (Real.sqrt n / Real.sqrt m *
        ((8 * L * (∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar)) /
            Real.sqrt ((T : ℝ) * (K : ℝ) * (m : ℝ)) +
          ((1 + 71 * C₁) / Real.sqrt ((T : ℝ) * (K : ℝ) * (m : ℝ))) * σ ^ 2 +
          ((1 + 420 * C₁) * Real.sqrt K / Real.sqrt ((T : ℝ) * (m : ℝ))) * σ_g ^ 2)) := by
  intro C₁ η η_l
  have hm1 := hsamp.1; have hmn := hsamp.2.1
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hq0 : 0 ≤ q := hC.nonneg.trans hqC
  have h1q2 : 0 < 1 - q ^ 2 := sub_pos.mpr (by nlinarith only [hq0, hq1])
  have hC1_nn : 0 ≤ C₁ := div_nonneg (sq_nonneg q) (pow_pos h1q2 3).le
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (mul_pos hK_pos hm_pos)
  have hη_l_pos : 0 < η_l := by positivity
  have hmn_le : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm1
  have hT_ge1 : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT
  have hK_ge1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
  have hsqrt_Tn_pos : 0 < Real.sqrt ((T : ℝ) * (n : ℝ)) := Real.sqrt_pos.mpr (mul_pos hT_pos hn_pos)
  have hsqrt_m_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hsqrt_n_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqrt_K_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK_pos
  have hsqrt_T_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hη_eq : η = Real.sqrt K * Real.sqrt m := Real.sqrt_mul hK_pos.le (m : ℝ)
  have hsqrt_Tn_eq : Real.sqrt ((T : ℝ) * (n : ℝ)) = Real.sqrt T * Real.sqrt n :=
    Real.sqrt_mul hT_pos.le (n : ℝ)
  have hprod_eq : (K : ℝ) * L * η * η_l =
      (m : ℝ) * Real.sqrt K / (8 * Real.sqrt ((T : ℝ) * (n : ℝ))) := by
    have hsqm : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm_pos.le
    dsimp only [η_l]; rw [hη_eq]
    field_simp [hK_pos.ne', hL_pos.ne', hsqrt_Tn_pos.ne']; rw [hsqm]
  have hKm_T_r : (K : ℝ) * (m : ℝ) ^ 2 ≤ 4 * (T : ℝ) * (n : ℝ) := by exact_mod_cast hKm_T
  have hK_Tn_r : 144 * (K : ℝ) ≤ (T : ℝ) * (n : ℝ) := by exact_mod_cast hK_Tn
  have hstep1 : 6 * (K : ℝ) * L * η_l ≤ 1 := by
    have heq : 8 * (K : ℝ) * L * η_l = Real.sqrt m / Real.sqrt ((T : ℝ) * (n : ℝ)) := by
      dsimp only [η_l]; field_simp [hK_pos.ne', hL_pos.ne', hsqrt_Tn_pos.ne']
    have hnn : 0 ≤ (K : ℝ) * L * η_l := by positivity
    linarith only [hnn, heq ▸ (div_le_one hsqrt_Tn_pos).mpr
      (Real.sqrt_le_sqrt (by nlinarith only [hT_ge1, hm_ge1, hmn_le]))]
  have hC'_le1 : (((n - m : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) ≤ 1 := by
    rcases Nat.eq_or_lt_of_le (hm1.trans hmn) with rfl | hn2
    · have hm_eq : m = 1 := by omega
      subst hm_eq; simp
    · have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_one hn1_pos]; exact_mod_cast show n - m ≤ n - 1 by omega
  have hstep2 : 96 * (((n - m : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) * (K : ℝ) * L * η * η_l ≤ (m : ℝ) := by
    have h12 : 12 * Real.sqrt K ≤ Real.sqrt ((T : ℝ) * (n : ℝ)) := by
      have hsq : (12 * Real.sqrt K) ^ 2 ≤ (T : ℝ) * (n : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hK_pos.le]; linarith only [hK_Tn_r]
      exact (Real.sqrt_sq (by positivity : 0 ≤ 12 * Real.sqrt K)).symm.le.trans
        (Real.sqrt_le_sqrt hsq)
    have hmul : 96 * (K : ℝ) * L * η * η_l ≤ (m : ℝ) := by
      rw [show 96 * (K : ℝ) * L * η * η_l = 96 * ((K : ℝ) * L * η * η_l) by ring, hprod_eq,
        show 96 * ((m : ℝ) * Real.sqrt K / (8 * Real.sqrt ((T : ℝ) * (n : ℝ)))) =
          (m : ℝ) * ((12 * Real.sqrt K) / Real.sqrt ((T : ℝ) * (n : ℝ))) by ring]
      simpa using mul_le_mul_of_nonneg_left ((div_le_one hsqrt_Tn_pos).mpr h12) hm_pos.le
    calc 96 * (((n - m : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) * (K : ℝ) * L * η * η_l
        = (((n - m : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) * (96 * (K : ℝ) * L * η * η_l) := by ring
      _ ≤ 1 * (m : ℝ) := mul_le_mul hC'_le1 hmul (by positivity) zero_le_one
      _ = (m : ℝ) := one_mul _
  have hstep3 : 53760 * ((n - m : ℕ) : ℝ) * C₁ * (K : ℝ) * L * η * η_l ≤ (m : ℝ) ^ 2 := by
    have hnm_le : ((n - m : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h1 : ((n - m : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le n m)
      have hn1_r : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      have h2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn1_r]
      exact h1.trans h2
    have h1 : 6720 * ((n - m : ℕ) : ℝ) * C₁ * Real.sqrt K ≤
        (m : ℝ) * Real.sqrt ((T : ℝ) * (n : ℝ)) := by
      refine le_trans ?_ hT_C1; gcongr
    rw [show 53760 * ((n - m : ℕ) : ℝ) * C₁ * (K : ℝ) * L * η * η_l =
        53760 * ((n - m : ℕ) : ℝ) * C₁ * ((K : ℝ) * L * η * η_l) by ring, hprod_eq]
    calc 53760 * ((n - m : ℕ) : ℝ) * C₁ *
          ((m : ℝ) * Real.sqrt K / (8 * Real.sqrt ((T : ℝ) * (n : ℝ))))
        = (m : ℝ) * ((6720 * ((n - m : ℕ) : ℝ) * C₁ * Real.sqrt K) /
            Real.sqrt ((T : ℝ) * (n : ℝ))) := by ring
      _ ≤ (m : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_left ((div_le_iff₀ hsqrt_Tn_pos).mpr h1)
            hm_pos.le
      _ = (m : ℝ) ^ 2 := (sq (m : ℝ)).symm
  have hstep4 : 4 * (K : ℝ) * L * η * η_l ≤ 1 := by
    have hkm : (m : ℝ) * Real.sqrt K ≤ 2 * Real.sqrt ((T : ℝ) * (n : ℝ)) := by
      have hsq : ((m : ℝ) * Real.sqrt K) ^ 2 ≤ (2 * Real.sqrt ((T : ℝ) * (n : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hK_pos.le, mul_pow, Real.sq_sqrt (mul_pos hT_pos hn_pos).le]
        linarith only [hKm_T_r]
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
    rw [show 4 * (K : ℝ) * L * η * η_l = 4 * ((K : ℝ) * L * η * η_l) by ring, hprod_eq,
      show 4 * ((m : ℝ) * Real.sqrt K / (8 * Real.sqrt ((T : ℝ) * (n : ℝ)))) =
        ((m : ℝ) * Real.sqrt K) / (2 * Real.sqrt ((T : ℝ) * (n : ℝ))) by ring,
      div_le_one (by positivity)]
    exact hkm
  have hstep5 : 128 * C₁ * (n : ℝ) ^ 2 * (K : ℝ) * L * η * η_l ≤ (m : ℝ) ^ 2 := by
    have h1 : 16 * (n : ℝ) ^ 2 * C₁ * Real.sqrt K ≤ (m : ℝ) * Real.sqrt ((T : ℝ) * (n : ℝ)) := by
      refine le_trans ?_ hT_C1; gcongr; norm_num
    rw [show 128 * C₁ * (n : ℝ) ^ 2 * (K : ℝ) * L * η * η_l =
        128 * C₁ * (n : ℝ) ^ 2 * ((K : ℝ) * L * η * η_l) by ring, hprod_eq]
    calc 128 * C₁ * (n : ℝ) ^ 2 * ((m : ℝ) * Real.sqrt K / (8 * Real.sqrt ((T : ℝ) * (n : ℝ))))
        = (m : ℝ) * ((16 * (n : ℝ) ^ 2 * C₁ * Real.sqrt K) / Real.sqrt ((T : ℝ) * (n : ℝ))) := by
            ring
      _ ≤ (m : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_left ((div_le_iff₀ hsqrt_Tn_pos).mpr h1)
            hm_pos.le
      _ = (m : ℝ) ^ 2 := (sq (m : ℝ)).symm
  have hthm := fedEfPartial_convergence θ₀ hC_meas hC hsmooth g M hT hK hn hvar hη_pos hη_l_pos
    hdisc hsamp hqC hqA hq1 hstep1 hstep2 hstep3 hstep4 hstep5 hmin
  have hsqm2 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm_pos.le
  have hsqn2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_pos.le
  have hsqK2 : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK_pos.le
  have hsqT2 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT_pos.le
  have hTKm_eq : Real.sqrt ((T : ℝ) * (K : ℝ) * (m : ℝ)) =
      Real.sqrt T * Real.sqrt K * Real.sqrt m := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hT_pos.le]
  have hTm_eq : Real.sqrt ((T : ℝ) * (m : ℝ)) = Real.sqrt T * Real.sqrt m :=
    Real.sqrt_mul hT_pos.le (m : ℝ)
  have hηηl_eq : η * η_l =
      (m : ℝ) / (8 * L * Real.sqrt T * Real.sqrt K * Real.sqrt n) := by
    dsimp only [η_l]; rw [hη_eq, hsqrt_Tn_eq]
    field_simp [hL_pos.ne', hK_pos.ne', hsqrt_K_pos.ne', hsqrt_T_pos.ne', hsqrt_n_pos.ne']
    rw [hsqm2, hsqK2]
  have hinit : (∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar) /
      (η * η_l * (T : ℝ) * (K : ℝ)) =
      Real.sqrt n / Real.sqrt m * ((8 * L * (∫ ω, clientAvgObj f (θ₀ ω) ∂P -
        clientAvgObj f θStar)) / Real.sqrt ((T : ℝ) * (K : ℝ) * (m : ℝ))) := by
    rw [hηηl_eq, hTKm_eq]
    field_simp [hL_pos.ne', hsqrt_T_pos.ne', hsqrt_K_pos.ne', hsqrt_m_pos.ne', hsqrt_n_pos.ne']
    rw [hsqT2, hsqK2, hsqm2]; ring
  have hm_div_n : (m : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hmn_le
  have hvar1 : η * η_l * L / (m : ℝ) ≤
      (1 / 8 : ℝ) * (Real.sqrt n / Real.sqrt m / Real.sqrt ((T : ℝ) * (K : ℝ) * (m : ℝ))) := by
    have heq : η * η_l * L / (m : ℝ) = ((m : ℝ) / (n : ℝ) / 8) *
        (Real.sqrt n / Real.sqrt m / Real.sqrt ((T : ℝ) * (K : ℝ) * (m : ℝ))) := by
      rw [hηηl_eq, hTKm_eq]
      field_simp [hL_pos.ne', hsqrt_T_pos.ne', hsqrt_K_pos.ne', hsqrt_m_pos.ne', hsqrt_n_pos.ne']
      rw [hsqm2, hsqn2]; ring
    rw [heq]; exact mul_le_mul_of_nonneg_right (by linarith only [hm_div_n]) (by positivity)
  have hvar2 : 8 * η * η_l * C₁ * L * (n : ℝ) / (m : ℝ) ^ 2 =
      C₁ * (Real.sqrt n / Real.sqrt m / Real.sqrt ((T : ℝ) * (K : ℝ) * (m : ℝ))) := by
    rw [show 8 * η * η_l * C₁ * L * (n : ℝ) / (m : ℝ) ^ 2 =
        8 * (η * η_l) * C₁ * L * (n : ℝ) / (m : ℝ) ^ 2 by ring, hηηl_eq, hTKm_eq]
    field_simp [hL_pos.ne', hsqrt_T_pos.ne', hsqrt_K_pos.ne', hsqrt_m_pos.ne', hsqrt_n_pos.ne']
    rw [hsqn2, hsqm2]; ring
  have hhet : 3 * η * η_l * (((n - m : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) * (K : ℝ) * L / (m : ℝ) ≤
      (3 / 8 : ℝ) *
        (Real.sqrt n / Real.sqrt m * (Real.sqrt K / Real.sqrt ((T : ℝ) * (m : ℝ)))) := by
    have heq : 3 * η * η_l * (K : ℝ) * L / (m : ℝ) = ((3 / 8 : ℝ) * ((m : ℝ) / (n : ℝ))) *
        (Real.sqrt n / Real.sqrt m * (Real.sqrt K / Real.sqrt ((T : ℝ) * (m : ℝ)))) := by
      rw [show 3 * η * η_l * (K : ℝ) * L / (m : ℝ) =
          3 * (η * η_l) * (K : ℝ) * L / (m : ℝ) by ring, hηηl_eq, hTm_eq]
      field_simp [hL_pos.ne', hsqrt_T_pos.ne', hsqrt_K_pos.ne', hsqrt_m_pos.ne', hsqrt_n_pos.ne']
      rw [hsqm2, hsqK2, hsqn2]; ring
    calc 3 * η * η_l * (((n - m : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) * (K : ℝ) * L / (m : ℝ)
        ≤ 3 * η * η_l * 1 * (K : ℝ) * L / (m : ℝ) := by gcongr
      _ = ((3 / 8 : ℝ) * ((m : ℝ) / (n : ℝ))) *
            (Real.sqrt n / Real.sqrt m * (Real.sqrt K / Real.sqrt ((T : ℝ) * (m : ℝ)))) := by
          simpa using heq
      _ ≤ (3 / 8 : ℝ) *
            (Real.sqrt n / Real.sqrt m * (Real.sqrt K / Real.sqrt ((T : ℝ) * (m : ℝ)))) :=
          mul_le_mul_of_nonneg_right (by linarith only [hm_div_n]) (by positivity)
  have hm2_bound : (m : ℝ) ^ 2 / ((n : ℝ) * Real.sqrt n * Real.sqrt T * Real.sqrt K) ≤ 2 := by
    have hsq_le : ((m : ℝ) ^ 2) ^ 2 ≤
        (2 * (n : ℝ) * Real.sqrt n * Real.sqrt T * Real.sqrt K) ^ 2 := by
      have hm2_le : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ hm_pos.le hmn_le 2
      have hK_sq : (m : ℝ) ^ 2 ≤ 4 * (T : ℝ) * (n : ℝ) := by
        nlinarith only [hKm_T_r, hK_ge1, sq_nonneg (m : ℝ)]
      have hprod : ((m : ℝ) ^ 2) ^ 2 ≤ (n : ℝ) ^ 2 * (4 * (T : ℝ) * (n : ℝ)) := by
        rw [sq ((m : ℝ) ^ 2)]
        exact mul_le_mul hm2_le hK_sq (sq_nonneg _) (sq_nonneg _)
      have hK1 : 4 * (T : ℝ) * (n : ℝ) ^ 3 ≤ 4 * (T : ℝ) * (K : ℝ) * (n : ℝ) ^ 3 := by
        calc 4 * (T : ℝ) * (n : ℝ) ^ 3 = (4 * (T : ℝ) * (n : ℝ) ^ 3) * 1 := (mul_one _).symm
          _ ≤ (4 * (T : ℝ) * (n : ℝ) ^ 3) * (K : ℝ) :=
              mul_le_mul_of_nonneg_left hK_ge1 (by positivity)
          _ = 4 * (T : ℝ) * (K : ℝ) * (n : ℝ) ^ 3 := by ring
      have hpow4 : ((m : ℝ) ^ 2) ^ 2 ≤ 4 * (T : ℝ) * (K : ℝ) * (n : ℝ) ^ 3 :=
        hprod.trans ((le_of_eq (by ring)).trans hK1)
      calc ((m : ℝ) ^ 2) ^ 2 ≤ 4 * (T : ℝ) * (K : ℝ) * (n : ℝ) ^ 3 := hpow4
        _ = (2 * (n : ℝ) * Real.sqrt n * Real.sqrt T * Real.sqrt K) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, hsqn2, hsqT2, hsqK2]; ring
    have h1 := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_le
    rw [div_le_iff₀ (by positivity)]
    exact h1.trans_eq (by ring)
  have hηl_sq_eq : η_l ^ 2 = (m : ℝ) / (64 * (K : ℝ) ^ 2 * L ^ 2 * (T : ℝ) * (n : ℝ)) := by
    dsimp only [η_l]
    rw [div_pow, mul_pow, mul_pow, mul_pow, hsqm2, Real.sq_sqrt (mul_pos hT_pos hn_pos).le]
    ring
  have hd1_sig : (5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 ≤
      (5 / 64 : ℝ) * (Real.sqrt n / Real.sqrt m / Real.sqrt ((T : ℝ) * (K : ℝ) * (m : ℝ))) := by
    have heq : (5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 =
        ((5 / 128 : ℝ) * ((m : ℝ) ^ 2 / ((n : ℝ) * Real.sqrt n * Real.sqrt T * Real.sqrt K))) *
          (Real.sqrt n / Real.sqrt m / Real.sqrt ((T : ℝ) * (K : ℝ) * (m : ℝ))) := by
      rw [hηl_sq_eq, hTKm_eq]
      field_simp [hL_pos.ne', hK_pos.ne', hT_pos.ne', hn_pos.ne', hm_pos.ne',
        hsqrt_T_pos.ne', hsqrt_K_pos.ne', hsqrt_m_pos.ne', hsqrt_n_pos.ne']
      rw [hsqT2, hsqK2, hsqm2]; ring
    rw [heq]
    have hc : (5 / 128 : ℝ) * ((m : ℝ) ^ 2 / ((n : ℝ) * Real.sqrt n * Real.sqrt T * Real.sqrt K)) ≤
        5 / 64 := by linarith only [hm2_bound]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  have hd1_sigg : (5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 * (6 * (K : ℝ)) ≤
      (15 / 32 : ℝ) *
        (Real.sqrt n / Real.sqrt m * (Real.sqrt K / Real.sqrt ((T : ℝ) * (m : ℝ)))) := by
    have heq : (5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 * (6 * (K : ℝ)) =
        ((15 / 64 : ℝ) * ((m : ℝ) ^ 2 / ((n : ℝ) * Real.sqrt n * Real.sqrt T * Real.sqrt K))) *
          (Real.sqrt n / Real.sqrt m * (Real.sqrt K / Real.sqrt ((T : ℝ) * (m : ℝ)))) := by
      rw [hηl_sq_eq, hTm_eq]
      field_simp [hL_pos.ne', hK_pos.ne', hT_pos.ne', hn_pos.ne', hm_pos.ne',
        hsqrt_T_pos.ne', hsqrt_K_pos.ne', hsqrt_m_pos.ne', hsqrt_n_pos.ne']
      rw [hsqT2, hsqm2]; ring
    rw [heq]
    have hc : (15 / 64 : ℝ) * ((m : ℝ) ^ 2 / ((n : ℝ) * Real.sqrt n * Real.sqrt T * Real.sqrt K)) ≤
        15 / 32 := by linarith only [hm2_bound]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  have hd2_le : 15 * η * η_l ^ 3 * (((n - m : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) *
        (K : ℝ) ^ 2 * L ^ 3 / (m : ℝ) ≤
      (15 / 64 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 := by
    have hη_fac : η * η_l * (K : ℝ) * L / (m : ℝ) ≤ 1 / 64 := by
      have hkm : 8 * Real.sqrt K ≤ Real.sqrt ((T : ℝ) * (n : ℝ)) := by
        have hsq : (8 * Real.sqrt K) ^ 2 ≤ (T : ℝ) * (n : ℝ) := by
          rw [mul_pow, Real.sq_sqrt hK_pos.le]; linarith only [hK_Tn_r, hK_pos]
        exact (Real.sqrt_sq (by positivity : 0 ≤ 8 * Real.sqrt K)).symm.le.trans
          (Real.sqrt_le_sqrt hsq)
      have hdiv : Real.sqrt K / Real.sqrt ((T : ℝ) * (n : ℝ)) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ hsqrt_Tn_pos (by norm_num)]; linarith only [hkm]
      rw [show η * η_l * (K : ℝ) * L / (m : ℝ) = ((K : ℝ) * L * η * η_l) / (m : ℝ) by ring,
        hprod_eq, show (m : ℝ) * Real.sqrt K / (8 * Real.sqrt ((T : ℝ) * (n : ℝ))) / (m : ℝ) =
        (Real.sqrt K / Real.sqrt ((T : ℝ) * (n : ℝ))) / 8 by field_simp [hm_pos.ne']]
      linarith only [hdiv]
    calc 15 * η * η_l ^ 3 * (((n - m : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) *
          (K : ℝ) ^ 2 * L ^ 3 / (m : ℝ)
        ≤ 15 * η * η_l ^ 3 * 1 * (K : ℝ) ^ 2 * L ^ 3 / (m : ℝ) := by gcongr
      _ = 15 * (η * η_l * (K : ℝ) * L / (m : ℝ)) * η_l ^ 2 * (K : ℝ) * L ^ 2 := by ring
      _ ≤ 15 * (1 / 64 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 := by gcongr
      _ = (15 / 64 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 := by ring
  have hnm_le_n : ((n - m : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le n m)
  have hd3_sig : 560 * η * η_l * C₁ * ((n - m : ℕ) : ℝ) * L / (m : ℝ) ^ 2 ≤
      70 * C₁ * (Real.sqrt n / Real.sqrt m / Real.sqrt ((T : ℝ) * (K : ℝ) * (m : ℝ))) := by
    have heq : 560 * η * η_l * C₁ * (n : ℝ) * L / (m : ℝ) ^ 2 =
        70 * C₁ * (Real.sqrt n / Real.sqrt m / Real.sqrt ((T : ℝ) * (K : ℝ) * (m : ℝ))) := by
      rw [show 560 * η * η_l * C₁ * (n : ℝ) * L / (m : ℝ) ^ 2 =
          560 * (η * η_l) * C₁ * (n : ℝ) * L / (m : ℝ) ^ 2 by ring, hηηl_eq, hTKm_eq]
      field_simp [hL_pos.ne', hsqrt_T_pos.ne', hsqrt_K_pos.ne', hsqrt_m_pos.ne', hsqrt_n_pos.ne']
      rw [hsqn2, hsqm2]; ring
    exact (show 560 * η * η_l * C₁ * ((n - m : ℕ) : ℝ) * L / (m : ℝ) ^ 2 ≤
      560 * η * η_l * C₁ * (n : ℝ) * L / (m : ℝ) ^ 2 by gcongr).trans_eq heq
  have hd3_sigg : 560 * η * η_l * C₁ * ((n - m : ℕ) : ℝ) * L / (m : ℝ) ^ 2 * (6 * (K : ℝ)) ≤
      420 * C₁ * (Real.sqrt n / Real.sqrt m * (Real.sqrt K / Real.sqrt ((T : ℝ) * (m : ℝ)))) := by
    have heq : 560 * η * η_l * C₁ * (n : ℝ) * L / (m : ℝ) ^ 2 * (6 * (K : ℝ)) =
        420 * C₁ * (Real.sqrt n / Real.sqrt m * (Real.sqrt K / Real.sqrt ((T : ℝ) * (m : ℝ)))) := by
      rw [show 560 * η * η_l * C₁ * (n : ℝ) * L / (m : ℝ) ^ 2 * (6 * (K : ℝ)) =
          560 * (η * η_l) * C₁ * (n : ℝ) * L / (m : ℝ) ^ 2 * (6 * (K : ℝ)) by ring,
        hηηl_eq, hTm_eq]
      field_simp [hL_pos.ne', hsqrt_T_pos.ne', hsqrt_K_pos.ne', hsqrt_m_pos.ne', hsqrt_n_pos.ne']
      rw [hsqn2, hsqm2, hsqK2]; ring
    exact (show 560 * η * η_l * C₁ * ((n - m : ℕ) : ℝ) * L / (m : ℝ) ^ 2 * (6 * (K : ℝ)) ≤
      560 * η * η_l * C₁ * (n : ℝ) * L / (m : ℝ) ^ 2 * (6 * (K : ℝ)) by gcongr).trans_eq heq
  have hd2_sig : (15 / 64 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 ≤
      (15 / 2048 : ℝ) * (Real.sqrt n / Real.sqrt m / Real.sqrt ((T : ℝ) * (K : ℝ) * (m : ℝ))) := by
    rw [show (15 / 64 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 =
        (3 / 32 : ℝ) * ((5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2) by ring]
    exact (mul_le_mul_of_nonneg_left hd1_sig (by norm_num)).trans_eq (by ring)
  have hd2_sigg : (15 / 64 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 * (6 * (K : ℝ)) ≤
      (45 / 1024 : ℝ) *
        (Real.sqrt n / Real.sqrt m * (Real.sqrt K / Real.sqrt ((T : ℝ) * (m : ℝ)))) := by
    rw [show (15 / 64 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 * (6 * (K : ℝ)) =
        (3 / 32 : ℝ) * ((5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 * (6 * (K : ℝ))) by ring]
    exact (mul_le_mul_of_nonneg_left hd1_sigg (by norm_num)).trans_eq (by ring)
  have hsig_comb :
      (η * η_l * L / (m : ℝ) + 8 * η * η_l * C₁ * L * (n : ℝ) / (m : ℝ) ^ 2) * σ ^ 2 +
        ((5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 +
          15 * η * η_l ^ 3 * (((n - m : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) *
            (K : ℝ) ^ 2 * L ^ 3 / (m : ℝ) +
          560 * η * η_l * C₁ * ((n - m : ℕ) : ℝ) * L / (m : ℝ) ^ 2) * σ ^ 2 ≤
      Real.sqrt n / Real.sqrt m *
        ((1 + 71 * C₁) / Real.sqrt ((T : ℝ) * (K : ℝ) * (m : ℝ))) * σ ^ 2 := by
    let R := Real.sqrt n / Real.sqrt m / Real.sqrt ((T : ℝ) * (K : ℝ) * (m : ℝ))
    have hR : 0 ≤ R := by positivity
    have hconst : (1 / 8 : ℝ) + 5 / 64 + 15 / 2048 ≤ 1 := by norm_num
    have hcoeff : η * η_l * L / (m : ℝ) + 8 * η * η_l * C₁ * L * (n : ℝ) / (m : ℝ) ^ 2 +
          ((5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 +
            15 * η * η_l ^ 3 * (((n - m : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) *
              (K : ℝ) ^ 2 * L ^ 3 / (m : ℝ) +
            560 * η * η_l * C₁ * ((n - m : ℕ) : ℝ) * L / (m : ℝ) ^ 2) ≤
        Real.sqrt n / Real.sqrt m *
          ((1 + 71 * C₁) / Real.sqrt ((T : ℝ) * (K : ℝ) * (m : ℝ))) := by
      calc η * η_l * L / (m : ℝ) + 8 * η * η_l * C₁ * L * (n : ℝ) / (m : ℝ) ^ 2 +
            ((5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 +
              15 * η * η_l ^ 3 * (((n - m : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) *
                (K : ℝ) ^ 2 * L ^ 3 / (m : ℝ) +
              560 * η * η_l * C₁ * ((n - m : ℕ) : ℝ) * L / (m : ℝ) ^ 2)
          ≤ (1 / 8 : ℝ) * R + C₁ * R +
              ((5 / 64 : ℝ) * R + (15 / 2048 : ℝ) * R + 70 * C₁ * R) := by
            dsimp only [R]
            exact add_le_add (add_le_add hvar1 hvar2.le)
              (add_le_add (add_le_add hd1_sig (hd2_le.trans hd2_sig)) hd3_sig)
        _ = ((1 / 8 : ℝ) + 5 / 64 + 15 / 2048 + 71 * C₁) * R := by ring
        _ ≤ (1 + 71 * C₁) * R := by gcongr
        _ = Real.sqrt n / Real.sqrt m *
              ((1 + 71 * C₁) / Real.sqrt ((T : ℝ) * (K : ℝ) * (m : ℝ))) := by
            dsimp only [R]; ring
    exact (le_of_eq (add_mul _ _ _).symm).trans (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg σ))
  have hsigg_comb :
      (3 * η * η_l * (((n - m : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) * (K : ℝ) * L / (m : ℝ)) *
          σ_g ^ 2 +
        ((5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 +
          15 * η * η_l ^ 3 * (((n - m : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) *
            (K : ℝ) ^ 2 * L ^ 3 / (m : ℝ) +
          560 * η * η_l * C₁ * ((n - m : ℕ) : ℝ) * L / (m : ℝ) ^ 2) *
            (6 * (K : ℝ) * σ_g ^ 2) ≤
      Real.sqrt n / Real.sqrt m *
        ((1 + 420 * C₁) * Real.sqrt K / Real.sqrt ((T : ℝ) * (m : ℝ))) * σ_g ^ 2 := by
    let R := Real.sqrt n / Real.sqrt m * (Real.sqrt K / Real.sqrt ((T : ℝ) * (m : ℝ)))
    have hR : 0 ≤ R := by positivity
    have hconst : (3 / 8 : ℝ) + 15 / 32 + 45 / 1024 ≤ 1 := by norm_num
    have hd2_mul := mul_le_mul_of_nonneg_right hd2_le (by positivity : (0 : ℝ) ≤ 6 * (K : ℝ))
    have hcoeff : 3 * η * η_l * (((n - m : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) * (K : ℝ) * L / (m : ℝ) +
          ((5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 +
            15 * η * η_l ^ 3 * (((n - m : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) *
              (K : ℝ) ^ 2 * L ^ 3 / (m : ℝ) +
            560 * η * η_l * C₁ * ((n - m : ℕ) : ℝ) * L / (m : ℝ) ^ 2) * (6 * (K : ℝ)) ≤
        Real.sqrt n / Real.sqrt m *
          ((1 + 420 * C₁) * Real.sqrt K / Real.sqrt ((T : ℝ) * (m : ℝ))) := by
      calc 3 * η * η_l * (((n - m : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) * (K : ℝ) * L / (m : ℝ) +
            ((5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 +
              15 * η * η_l ^ 3 * (((n - m : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) *
                (K : ℝ) ^ 2 * L ^ 3 / (m : ℝ) +
              560 * η * η_l * C₁ * ((n - m : ℕ) : ℝ) * L / (m : ℝ) ^ 2) * (6 * (K : ℝ))
          = 3 * η * η_l * (((n - m : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) * (K : ℝ) * L / (m : ℝ) +
              ((5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 * (6 * (K : ℝ)) +
                15 * η * η_l ^ 3 * (((n - m : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) *
                  (K : ℝ) ^ 2 * L ^ 3 / (m : ℝ) * (6 * (K : ℝ)) +
                560 * η * η_l * C₁ * ((n - m : ℕ) : ℝ) * L / (m : ℝ) ^ 2 * (6 * (K : ℝ))) := by
              ring
        _ ≤ (3 / 8 : ℝ) * R + ((15 / 32 : ℝ) * R + (45 / 1024 : ℝ) * R + 420 * C₁ * R) := by
            dsimp only [R]
            exact add_le_add hhet
              (add_le_add (add_le_add hd1_sigg (hd2_mul.trans hd2_sigg)) hd3_sigg)
        _ = ((3 / 8 : ℝ) + 15 / 32 + 45 / 1024 + 420 * C₁) * R := by ring
        _ ≤ (1 + 420 * C₁) * R := by gcongr
        _ = Real.sqrt n / Real.sqrt m *
              ((1 + 420 * C₁) * Real.sqrt K / Real.sqrt ((T : ℝ) * (m : ℝ))) := by
            dsimp only [R]; ring
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg σ_g))
  refine hthm.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [hinit]
  linarith only [hsig_comb, hsigg_comb]

end ConvergencePartial

end Papers.arxiv_2211_14292
