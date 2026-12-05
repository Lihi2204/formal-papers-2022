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

public import PaperLib.Probability.Martingale.ContractionDrift
public import Papers.arxiv_2211_14292.Algorithms

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Consensus Error Bound and Martingale $L^2$ Helpers

Formalization of the local-SGD consensus error bound from Appendix
`\ref{app:lemmas}` of Xiaoyun Li and Ping Li (*Analysis of Error Feedback in Federated Non-Convex
Optimization with Biased Compression*, `arXiv:2211.14292v1`), with martingale-difference and
$L^2$-integrability helpers and the per-client consensus counterexample.

## Main declarations

- **Martingale & $L^2$ helpers**: `memLp_two_of_norm_le_linear`,
  `integrable_clientAvgObj_of_memLp`, `memLp_gradF_of_memLp`, `memLp_clientAvgGrad_of_memLp`,
  `memLp_comp_deviate_of_memLp`, `stronglyMeasurable_and_memLp_localTheta`,
  `stronglyMeasurable_and_memLp_gradF_localTheta`, `memLp_localDelta`, `memLp_avgDelta`,
  `integral_inner_condExp_zero`, `integral_norm_add_sq_of_inner_zero`,
  `integral_norm_sum_sq_martingale`, `integral_norm_sum_sq_clients_le`.
- **Consensus error bound & counterexample**: `consensus_error_bound_sharp`,
  `consensus_error_bound`, `exists_per_client_consensus_counterexample`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2211.14292v1`):
- `\label{lemma:consensus}`: `consensus_error_bound_sharp`, `consensus_error_bound`.

## Formalization Notes

- **Lemma 1 (`\label{lemma:consensus}`, `arxiv.tex:1485-1490`) per-client vs. client-averaged
  bound**: The compiled statement claims the consensus bound holds pointwise for each individual
  client $i \in [n]$ under Assumption 2, which only bounds the
  client-averaged heterogeneity $\frac{1}{n}\sum_{i=1}^n \|\nabla f_i(\theta_t) -
  \nabla f(\theta_t)\|^2 \le \sigma_g^2$. For $n = 1000$ clients with two opposing linear client
  objectives, the average consensus bound holds while client $0$'s individual drift exceeds the
  stated bound (`exists_per_client_consensus_counterexample`). The formalization establishes the
  valid client-averaged form used throughout all downstream convergence proofs
  (`consensus_error_bound`, `consensus_error_bound_sharp`).
-/

@[expose] public section

open Filter Finset MeasureTheory Optimization ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2211_14292

/-! ### Square-integrability and conditional-expectation martingale helpers -/

section MartingaleAndLpHelpers

private lemma integrable_norm_sq_of_memLp {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] {f : Ω → E} (hf : MemLp f 2 P) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) P := by
  have h1 : Integrable (fun ω ↦ ‖f ω‖ ^ (2 : ℝ≥0∞).toReal) P :=
    memLp_one_iff_integrable.mp (hf.norm_rpow two_ne_zero (by norm_num))
  simpa using h1

private lemma integrable_norm_mul_of_memLp {Ω E₁ E₂ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] {f : Ω → E₁} {g : Ω → E₂}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ ‖f ω‖ * ‖g ω‖) P :=
  memLp_one_iff_integrable.mp (hf.norm.mul (r := 1) hg.norm)

private lemma memLp_finsetSum {ι Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → Ω → E} {p : ℝ≥0∞}
    (hf : ∀ i ∈ s, MemLp (f i) p P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      rw [Finset.sum_insert ha]
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma condExp_finsetSum {ι Ω E : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) {f : ι → Ω → E} (hf : ∀ i ∈ s, Integrable (f i) P) :
    P[fun ω ↦ ∑ i ∈ s, f i ω | m] =ᵐ[P] fun ω ↦ ∑ i ∈ s, P[f i | m] ω := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact (condExp_zero : P[(0 : Ω → E) | m] = 0).eventuallyEq
  | insert a s ha ih =>
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω
      simp [Finset.sum_insert ha]
    have ha_int : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P :=
      integrable_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [hfun]
    refine (condExp_add ha_int hs_int m).trans ?_
    filter_upwards [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)] with ω hω
    simp [Finset.sum_insert ha, hω]

lemma memLp_two_of_norm_le_linear {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] {f : Ω → E} {g : Ω → ℝ}
    (hf_meas : AEStronglyMeasurable f P) (hg : MemLp g 2 P)
    (a b : ℝ) (hle : ∀ ω, ‖f ω‖ ≤ a + b * ‖g ω‖) :
    MemLp f 2 P := by
  have hrhs : MemLp (fun ω ↦ a + b * ‖g ω‖) 2 P :=
    (memLp_const a).add (hg.norm.const_mul b)
  refine MemLp.of_le hrhs hf_meas (ae_of_all P fun ω ↦ ?_)
  exact (hle ω).trans (le_abs_self _)

lemma integrable_clientAvgObj_of_memLp {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothClients L f gradF) {x : Ω → EuclideanSpace ℝ (Fin d)}
    (hx_meas : AEStronglyMeasurable x P) (hx_lp : MemLp x 2 P) :
    Integrable (fun ω ↦ clientAvgObj f (x ω)) P := by
  have hcont_i : ∀ i : Fin n, Continuous (f i) := fun i ↦ (hsmooth.2 i).continuous
  have hcont : Continuous (clientAvgObj f) := by
    change Continuous fun θ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i θ
    fun_prop
  have hmeas : AEStronglyMeasurable (fun ω ↦ clientAvgObj f (x ω)) P :=
    hcont.comp_aestronglyMeasurable hx_meas
  let C0 : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, |f i 0|
  let C1 : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradF i 0‖
  have hint_dom : Integrable (fun ω ↦ C0 + C1 * ‖x ω‖ + (L / 2) * ‖x ω‖ ^ 2) P := by
    refine ((integrable_const C0).add
      ((hx_lp.integrable one_le_two).norm.const_mul C1)).add ?_
    exact (integrable_norm_sq_of_memLp hx_lp).const_mul (L / 2)
  refine hint_dom.mono' hmeas (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs, clientAvgObj_def, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  have hsum_abs : |∑ i : Fin n, f i (x ω)| ≤
      ∑ i : Fin n, (|f i 0| + ‖gradF i 0‖ * ‖x ω‖ + (L / 2) * ‖x ω‖ ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hquad := (hsmooth.2 i).abs_sub_sub_inner_le 0 (x ω)
    rw [sub_zero] at hquad
    have htri : |f i (x ω)| ≤ |f i (x ω) - f i 0 - ⟪gradF i 0, x ω⟫| + |f i 0| +
        |⟪gradF i 0, x ω⟫| := by
      have h1 : f i (x ω) = (f i (x ω) - f i 0 - ⟪gradF i 0, x ω⟫ + f i 0) +
          ⟪gradF i 0, x ω⟫ := by ring
      nth_rw 1 [h1]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hcs : |⟪gradF i 0, x ω⟫| ≤ ‖gradF i 0‖ * ‖x ω‖ :=
      abs_real_inner_le_norm (gradF i 0) (x ω)
    linarith
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_mul] at hsum_abs
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hmul := mul_le_mul_of_nonneg_left hsum_abs hn_nonneg
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hL := hsmooth.1
    simp only [CharP.cast_eq_zero, inv_zero, zero_mul, add_zero, C0, C1]
    positivity
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have heq : (n : ℝ)⁻¹ * (∑ i : Fin n, |f i 0| + (∑ i : Fin n, ‖gradF i 0‖) * ‖x ω‖ +
        (n : ℝ) * (L / 2 * ‖x ω‖ ^ 2)) = C0 + C1 * ‖x ω‖ + L / 2 * ‖x ω‖ ^ 2 := by
      dsimp only [C0, C1]
      field_simp [hn_pos.ne']
    linarith

lemma memLp_gradF_of_memLp {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothClients L f gradF) {x : Ω → EuclideanSpace ℝ (Fin d)}
    (hx_meas : AEStronglyMeasurable x P) (hx_lp : MemLp x 2 P) (i : Fin n) :
    MemLp (fun ω ↦ gradF i (x ω)) 2 P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ gradF i (x ω)) P :=
    (hsmooth.2 i).continuous_grad.comp_aestronglyMeasurable hx_meas
  refine memLp_two_of_norm_le_linear hmeas hx_lp.norm ‖gradF i 0‖ L fun ω ↦ ?_
  have hlip := (hsmooth.2 i).lipschitz (x ω) 0
  rw [sub_zero] at hlip
  calc ‖gradF i (x ω)‖
      = ‖(gradF i (x ω) - gradF i 0) + gradF i 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖gradF i (x ω) - gradF i 0‖ + ‖gradF i 0‖ := norm_add_le _ _
    _ ≤ L * ‖x ω‖ + ‖gradF i 0‖ := add_le_add hlip le_rfl
    _ = ‖gradF i 0‖ + L * ‖‖x ω‖‖ := by rw [norm_norm, add_comm]

lemma memLp_clientAvgGrad_of_memLp {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothClients L f gradF) {x : Ω → EuclideanSpace ℝ (Fin d)}
    (hx_meas : AEStronglyMeasurable x P) (hx_lp : MemLp x 2 P) :
    MemLp (fun ω ↦ clientAvgGrad gradF (x ω)) 2 P := by
  change MemLp (fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, gradF i (x ω)) 2 P
  exact (memLp_finsetSum Finset.univ fun i _ ↦
    memLp_gradF_of_memLp hsmooth hx_meas hx_lp i).const_smul (n : ℝ)⁻¹

lemma memLp_comp_deviate_of_memLp {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q : ℝ}
    (hC_meas : Measurable C) (hC : IsDeviateCompressor C q)
    {x : Ω → EuclideanSpace ℝ (Fin d)} (hx_lp : MemLp x 2 P) :
    MemLp (fun ω ↦ C (x ω)) 2 P := by
  refine memLp_two_of_norm_le_linear
    (hC_meas.comp_aemeasurable hx_lp.aemeasurable).aestronglyMeasurable
    hx_lp.norm 0 (q + 1) fun ω ↦ ?_
  have hsub_sq := hC.norm_sub_sq_le (x ω)
  have hsub : ‖C (x ω) - x ω‖ ≤ q * ‖x ω‖ := by
    by_contra! hlt
    have h1 : 0 ≤ q * ‖x ω‖ := mul_nonneg hC.nonneg (norm_nonneg _)
    nlinarith
  calc ‖C (x ω)‖
      = ‖(C (x ω) - x ω) + x ω‖ := by rw [sub_add_cancel]
    _ ≤ ‖C (x ω) - x ω‖ + ‖x ω‖ := norm_add_le _ _
    _ ≤ q * ‖x ω‖ + ‖x ω‖ := add_le_add hsub le_rfl
    _ = 0 + (q + 1) * ‖‖x ω‖‖ := by rw [norm_norm]; ring

lemma stronglyMeasurable_and_memLp_localTheta {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ m}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T K : ℕ} {η_l σ σ_g : ℝ}
    (hvar : HasBoundedVariance P ℱ gradF g θ T K η_l σ σ_g)
    {t : ℕ} (ht : t < T) (i : Fin n) {k : ℕ} (hk : k ≤ K) :
    StronglyMeasurable[ℱ (t * K + k)] (localTheta (θ t) g t η_l i k) ∧
      MemLp (localTheta (θ t) g t η_l i k) 2 P := by
  induction k with
  | zero =>
    obtain ⟨hsm0, hlp0⟩ := hvar.2.2.1 t ht
    exact ⟨hsm0, hlp0⟩
  | succ k ih =>
    obtain ⟨hsm_prev, hlp_prev⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨hsm_grad, hlp_grad, _, _⟩ := hvar.2.2.2.1 t ht i k hk
    have hsm_prev' : StronglyMeasurable[ℱ (t * K + (k + 1))] (localTheta (θ t) g t η_l i k) :=
      hsm_prev.mono (ℱ.mono (by omega))
    have hsm_grad' : StronglyMeasurable[ℱ (t * K + (k + 1))] (localGrad (θ t) g t η_l i k) := by
      simpa only [add_assoc] using hsm_grad
    have hfun : localTheta (θ t) g t η_l i (k + 1) =
        fun ω ↦ localTheta (θ t) g t η_l i k ω - η_l • localGrad (θ t) g t η_l i k ω := rfl
    rw [hfun]
    exact ⟨hsm_prev'.sub (hsm_grad'.const_smul η_l), hlp_prev.sub (hlp_grad.const_smul η_l)⟩

lemma stronglyMeasurable_and_memLp_gradF_localTheta {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T K : ℕ} {η_l σ σ_g : ℝ}
    (hsmooth : IsSmoothClients L f gradF)
    (hvar : HasBoundedVariance P ℱ gradF g θ T K η_l σ σ_g)
    {t : ℕ} (ht : t < T) (i : Fin n) {k : ℕ} (hk : k ≤ K) :
    StronglyMeasurable[ℱ (t * K + k)]
        (fun ω ↦ gradF i (localTheta (θ t) g t η_l i k ω)) ∧
      MemLp (fun ω ↦ gradF i (localTheta (θ t) g t η_l i k ω)) 2 P := by
  obtain ⟨hsm_th, hlp_th⟩ := stronglyMeasurable_and_memLp_localTheta hvar ht i hk
  refine ⟨(hsmooth.2 i).continuous_grad.comp_stronglyMeasurable hsm_th, ?_⟩
  exact memLp_gradF_of_memLp hsmooth (hsm_th.mono (ℱ.le _)).aestronglyMeasurable hlp_th i

lemma memLp_localDelta {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ m}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T K : ℕ} {η_l σ σ_g : ℝ}
    (hvar : HasBoundedVariance P ℱ gradF g θ T K η_l σ σ_g)
    {t : ℕ} (ht : t < T) (i : Fin n) :
    MemLp (localDelta (θ t) g t η_l K i) 2 P := by
  change MemLp (fun ω ↦ η_l • ∑ k ∈ Finset.range K, localGrad (θ t) g t η_l i k ω) 2 P
  refine (memLp_finsetSum (Finset.range K) fun k hk ↦ ?_).const_smul η_l
  exact (hvar.2.2.2.1 t ht i k (Finset.mem_range.mp hk)).2.1

lemma memLp_avgDelta {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ m}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T K : ℕ} {η_l σ σ_g : ℝ}
    (hvar : HasBoundedVariance P ℱ gradF g θ T K η_l σ σ_g)
    {t : ℕ} (ht : t < T) :
    MemLp (avgDelta (θ t) g t η_l K) 2 P := by
  change MemLp (fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, localDelta (θ t) g t η_l K i ω) 2 P
  exact (memLp_finsetSum Finset.univ fun i _ ↦ memLp_localDelta hvar ht i).const_smul (n : ℝ)⁻¹

lemma integral_inner_condExp_zero {Ω E : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (hm : m ≤ mΩ) {u v : Ω → E}
    (hu_meas : StronglyMeasurable[m] u) (hu_lp : MemLp u 2 P) (hv_lp : MemLp v 2 P)
    (hce : P[v | m] =ᵐ[P] 0) :
    ∫ ω, ⟪u ω, v ω⟫ ∂P = 0 := by
  have huv_int : Integrable (fun ω ↦ ⟪u ω, v ω⟫) P := by
    refine Integrable.mono' (integrable_norm_mul_of_memLp hu_lp hv_lp)
      ((hu_meas.mono hm).aestronglyMeasurable.inner hv_lp.aestronglyMeasurable)
      (ae_of_all P fun ω ↦ ?_)
    simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (u ω) (v ω)
  have hpull : P[fun ω ↦ (innerSL ℝ (u ω)) (v ω) | m] =ᵐ[P]
      fun ω ↦ (innerSL ℝ (u ω)) (P[v | m] ω) :=
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hu_meas huv_int
      (hv_lp.integrable one_le_two)
  calc ∫ ω, ⟪u ω, v ω⟫ ∂P
      = ∫ ω, P[fun ω' ↦ ⟪u ω', v ω'⟫ | m] ω ∂P := (integral_condExp hm).symm
    _ = ∫ ω, ⟪u ω, P[v | m] ω⟫ ∂P := integral_congr_ae hpull
    _ = ∫ ω, ⟪u ω, (0 : E)⟫ ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hce] with ω hω
        simp [hω]
    _ = 0 := by simp

lemma integral_norm_add_sq_of_inner_zero {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : Ω → E} (hu_lp : MemLp u 2 P) (hv_lp : MemLp v 2 P)
    (hinner : ∫ ω, ⟪u ω, v ω⟫ ∂P = 0) :
    ∫ ω, ‖u ω + v ω‖ ^ 2 ∂P = ∫ ω, ‖u ω‖ ^ 2 ∂P + ∫ ω, ‖v ω‖ ^ 2 ∂P := by
  have hu2 : Integrable (fun ω ↦ ‖u ω‖ ^ 2) P := integrable_norm_sq_of_memLp hu_lp
  have hv2 : Integrable (fun ω ↦ ‖v ω‖ ^ 2) P := integrable_norm_sq_of_memLp hv_lp
  have huv : Integrable (fun ω ↦ 2 * ⟪u ω, v ω⟫) P := by
    refine Integrable.mono' ((integrable_norm_mul_of_memLp hu_lp hv_lp).const_mul 2)
      ((hu_lp.aestronglyMeasurable.inner hv_lp.aestronglyMeasurable).const_mul 2)
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (u ω) (v ω)) (by norm_num)
  have hexp : (fun ω ↦ ‖u ω + v ω‖ ^ 2) =
      fun ω ↦ (‖u ω‖ ^ 2 + 2 * ⟪u ω, v ω⟫) + ‖v ω‖ ^ 2 := by
    ext ω
    rw [norm_add_sq_real]
  rw [hexp, integral_add (f := fun ω ↦ ‖u ω‖ ^ 2 + 2 * ⟪u ω, v ω⟫) (g := fun ω ↦ ‖v ω‖ ^ 2)
      (hu2.add huv) hv2,
    integral_add (f := fun ω ↦ ‖u ω‖ ^ 2) (g := fun ω ↦ 2 * ⟪u ω, v ω⟫) hu2 huv,
    integral_const_mul, hinner, mul_zero, add_zero]

lemma integral_norm_sum_sq_martingale {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ℕ) (X : ℕ → Ω → E)
    (hX_lp : ∀ k < K, MemLp (X k) 2 P)
    (hX_orth : ∀ j k, j < k → k < K → ∫ ω, ⟪X j ω, X k ω⟫ ∂P = 0) :
    ∫ ω, ‖∑ k ∈ Finset.range K, X k ω‖ ^ 2 ∂P =
      ∑ k ∈ Finset.range K, ∫ ω, ‖X k ω‖ ^ 2 ∂P := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hK_lt : ∀ k < K, k < K + 1 := fun k hk ↦ Nat.lt_succ_of_lt hk
    simp_rw [Finset.sum_range_succ]
    rw [← ih (fun k hk ↦ hX_lp k (hK_lt k hk))
      (fun j k hjk hk ↦ hX_orth j k hjk (hK_lt k hk))]
    refine integral_norm_add_sq_of_inner_zero
      (memLp_finsetSum (Finset.range K) fun k hk ↦
        hX_lp k (hK_lt k (Finset.mem_range.mp hk)))
      (hX_lp K (Nat.lt_succ_self K)) ?_
    have hsum_inner : (fun ω ↦ ⟪∑ k ∈ Finset.range K, X k ω, X K ω⟫) =
        fun ω ↦ ∑ k ∈ Finset.range K, ⟪X k ω, X K ω⟫ := by
      ext ω
      rw [sum_inner]
    rw [hsum_inner, integral_finsetSum (Finset.range K) fun k hk ↦ ?_]
    · exact Finset.sum_eq_zero fun k hk ↦
        hX_orth k K (Finset.mem_range.mp hk) (Nat.lt_succ_self K)
    · have hk_lp := hX_lp k (hK_lt k (Finset.mem_range.mp hk))
      have hK_lp := hX_lp K (Nat.lt_succ_self K)
      refine Integrable.mono' (integrable_norm_mul_of_memLp hk_lp hK_lp)
        (hk_lp.aestronglyMeasurable.inner hK_lp.aestronglyMeasurable)
        (ae_of_all P fun ω ↦ ?_)
      simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (X k ω) (X K ω)

lemma integral_norm_sum_sq_clients_le {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T K : ℕ} {η_l σ σ_g : ℝ}
    (hsmooth : IsSmoothClients L f gradF)
    (hvar : HasBoundedVariance P ℱ gradF g θ T K η_l σ σ_g)
    {t : ℕ} (ht : t < T) :
    ∫ ω, ‖∑ i : Fin n, ∑ k ∈ Finset.range K,
        (localGrad (θ t) g t η_l i k ω - gradF i (localTheta (θ t) g t η_l i k ω))‖ ^ 2 ∂P ≤
      (n : ℝ) * (K : ℝ) * σ ^ 2 := by
  let ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦
    ∑ i : Fin n, (localGrad (θ t) g t η_l i k ω - gradF i (localTheta (θ t) g t η_l i k ω))
  have hswap : (fun ω ↦ ‖∑ i : Fin n, ∑ k ∈ Finset.range K,
      (localGrad (θ t) g t η_l i k ω - gradF i (localTheta (θ t) g t η_l i k ω))‖ ^ 2) =
      fun ω ↦ ‖∑ k ∈ Finset.range K, ξ k ω‖ ^ 2 := by
    ext ω
    rw [Finset.sum_comm]
  rw [hswap]
  have hξ_lp : ∀ k < K, MemLp (ξ k) 2 P := fun k hk ↦ by
    refine memLp_finsetSum Finset.univ fun i _ ↦ ?_
    exact (hvar.2.2.2.1 t ht i k hk).2.1.sub
      (stronglyMeasurable_and_memLp_gradF_localTheta hsmooth hvar ht i hk.le).2
  have hξ_sm : ∀ k < K, StronglyMeasurable[ℱ (t * K + k + 1)] (ξ k) := fun k hk ↦ by
    refine Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
    have h1 := (hvar.2.2.2.1 t ht i k hk).1
    have h2 := ((stronglyMeasurable_and_memLp_gradF_localTheta hsmooth hvar ht i hk.le).1).mono
      (ℱ.mono (Nat.le_succ (t * K + k)))
    exact h1.sub h2
  have hξ_ce : ∀ k < K, P[ξ k | ℱ (t * K + k)] =ᵐ[P] 0 := fun k hk ↦ by
    have hint_term : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        Integrable (fun ω ↦ localGrad (θ t) g t η_l i k ω -
          gradF i (localTheta (θ t) g t η_l i k ω)) P := fun i _ ↦
      ((hvar.2.2.2.1 t ht i k hk).2.1.sub
        (stronglyMeasurable_and_memLp_gradF_localTheta hsmooth hvar ht i hk.le).2).integrable
        one_le_two
    have hsum_ce := condExp_finsetSum (m := ℱ (t * K + k)) Finset.univ hint_term
    refine hsum_ce.trans ?_
    have hzero : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        P[fun ω ↦ localGrad (θ t) g t η_l i k ω -
          gradF i (localTheta (θ t) g t η_l i k ω) | ℱ (t * K + k)] =ᵐ[P] 0 := fun i _ ↦ by
      have hg_int := (hvar.2.2.2.1 t ht i k hk).2.1.integrable one_le_two
      have hgf_sm := (stronglyMeasurable_and_memLp_gradF_localTheta hsmooth hvar ht i hk.le).1
      have hgf_int := (stronglyMeasurable_and_memLp_gradF_localTheta
        hsmooth hvar ht i hk.le).2.integrable one_le_two
      refine (condExp_sub hg_int hgf_int (ℱ (t * K + k))).trans ?_
      filter_upwards [(hvar.2.2.2.1 t ht i k hk).2.2.1,
        ae_of_all P (congrFun (condExp_of_stronglyMeasurable (ℱ.le _) hgf_sm hgf_int))]
        with ω h1 h2
      simp [h1, h2]
    have hae : ∀ s : Finset (Fin n),
        (fun ω ↦ ∑ i ∈ s, P[fun ω' ↦ localGrad (θ t) g t η_l i k ω' -
          gradF i (localTheta (θ t) g t η_l i k ω') | ℱ (t * K + k)] ω) =ᵐ[P] 0 := by
      intro s
      induction s using Finset.induction with
      | empty => simp; rfl
      | insert a s ha ih =>
        filter_upwards [hzero a (Finset.mem_univ a), ih] with ω ha0 hs0
        have hadd :
            (∑ i ∈ insert a s, P[fun ω' ↦ localGrad (θ t) g t η_l i k ω' -
              gradF i (localTheta (θ t) g t η_l i k ω') | ℱ (t * K + k)] ω) =
            P[fun ω' ↦ localGrad (θ t) g t η_l a k ω' -
              gradF a (localTheta (θ t) g t η_l a k ω') | ℱ (t * K + k)] ω +
            ∑ i ∈ s, P[fun ω' ↦ localGrad (θ t) g t η_l i k ω' -
              gradF i (localTheta (θ t) g t η_l i k ω') | ℱ (t * K + k)] ω :=
          Finset.sum_insert ha
        rw [hadd, ha0, hs0]
        simp
    filter_upwards [hae Finset.univ] with ω hω
    simpa using hω
  rw [integral_norm_sum_sq_martingale K ξ hξ_lp fun j k hjk hk ↦ by
    have hsm_j : StronglyMeasurable[ℱ (t * K + k)] (ξ j) :=
      (hξ_sm j (hjk.trans hk)).mono (ℱ.mono (by omega))
    exact integral_inner_condExp_zero (ℱ.le _) hsm_j
      (hξ_lp j (hjk.trans hk)) (hξ_lp k hk) (hξ_ce k hk)]
  have hstep : ∀ k ∈ Finset.range K, ∫ ω, ‖ξ k ω‖ ^ 2 ∂P ≤ (n : ℝ) * σ ^ 2 := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    let η_err : Fin n → Ω → EuclideanSpace ℝ (Fin d) := fun i ω ↦
      localGrad (θ t) g t η_l i k ω - gradF i (localTheta (θ t) g t η_l i k ω)
    have h_lp : ∀ i : Fin n, MemLp (η_err i) 2 P := fun i ↦
      (hvar.2.2.2.1 t ht i k hk').2.1.sub
        (stronglyMeasurable_and_memLp_gradF_localTheta hsmooth hvar ht i hk'.le).2
    have h_int_in : ∀ i j : Fin n, Integrable (fun ω ↦ ⟪η_err i ω, η_err j ω⟫) P := fun i j ↦
      Integrable.mono' (integrable_norm_mul_of_memLp (h_lp i) (h_lp j))
        ((h_lp i).aestronglyMeasurable.inner (h_lp j).aestronglyMeasurable)
        (ae_of_all P fun ω ↦ by
          simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (η_err i ω) (η_err j ω))
    have hexp : (fun ω ↦ ‖ξ k ω‖ ^ 2) =
        fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, ⟪η_err i ω, η_err j ω⟫ := by
      ext ω
      rw [← real_inner_self_eq_norm_sq]
      simp only [ξ, η_err, sum_inner, inner_sum]
      rw [Finset.sum_comm]
    rw [hexp, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ h_int_in i j]
    have hrow : ∀ i : Fin n,
        (∫ ω, ∑ j : Fin n, ⟪η_err i ω, η_err j ω⟫ ∂P) = ∫ ω, ‖η_err i ω‖ ^ 2 ∂P := by
      intro i
      rw [integral_finsetSum Finset.univ fun j _ ↦ h_int_in i j,
        Finset.sum_eq_single i]
      · simp_rw [real_inner_self_eq_norm_sq]
      · intro j _ hij
        exact hvar.2.2.2.2.1 t ht k hk' i j (Ne.symm hij)
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    simp_rw [hrow]
    calc ∑ i : Fin n, ∫ ω, ‖η_err i ω‖ ^ 2 ∂P
        ≤ ∑ _i : Fin n, σ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ (hvar.2.2.2.1 t ht i k hk').2.2.2
      _ = (n : ℝ) * σ ^ 2 := by simp
  calc ∑ k ∈ Finset.range K, ∫ ω, ‖ξ k ω‖ ^ 2 ∂P
      ≤ ∑ _k ∈ Finset.range K, (n : ℝ) * σ ^ 2 := Finset.sum_le_sum hstep
    _ = (n : ℝ) * (K : ℝ) * σ ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

end MartingaleAndLpHelpers

/-! ### Lemma 1: Consensus error bound and per-client counterexample -/

section Lemma1Consensus

private lemma sum_three_norm_sq_le {E : Type*} [NormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)
  have h2 : (‖a‖ + ‖b‖ + ‖c‖) ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]
  have h3 : 0 ≤ ‖a‖ + ‖b‖ + ‖c‖ := by positivity
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

private lemma norm_sub_smul_sq_le {E : Type*} [NormedAddCommGroup E]
    (u v : E) {γ : ℝ} (hγ : 0 < γ) :
    ‖u - v‖ ^ 2 ≤ (1 + γ) * ‖u‖ ^ 2 + (1 + γ⁻¹) * ‖v‖ ^ 2 := by
  have htri : ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
  have hsq : ‖u - v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hyoung : 2 * ‖u‖ * ‖v‖ ≤ γ * ‖u‖ ^ 2 + γ⁻¹ * ‖v‖ ^ 2 := by
    have h0 : 0 ≤ (γ * ‖u‖ - ‖v‖) ^ 2 := sq_nonneg _
    have hmul : γ⁻¹ * (γ * ‖u‖ - ‖v‖) ^ 2 =
        γ * ‖u‖ ^ 2 - 2 * ‖u‖ * ‖v‖ + γ⁻¹ * ‖v‖ ^ 2 := by
      field_simp [hγ.ne']
      ring
    linarith [mul_nonneg (inv_nonneg.mpr hγ.le) h0]
  linarith

private lemma consensus_one_step_le {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T K : ℕ} {η_l σ σ_g : ℝ}
    (hsmooth : IsSmoothClients L f gradF)
    (hvar : HasBoundedVariance P ℱ gradF g θ T K η_l σ σ_g)
    (hK : 2 ≤ K) (hη_l : 0 ≤ η_l)
    {t : ℕ} (ht : t < T) {k : ℕ} (hk : k < K) :
    (n : ℝ)⁻¹ * ∑ i : Fin n,
        ∫ ω, ‖localTheta (θ t) g t η_l i (k + 1) ω - θ t ω‖ ^ 2 ∂P ≤
      (1 + 1 / (2 * (K : ℝ) - 1) + 6 * (K : ℝ) * η_l ^ 2 * L ^ 2) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2 ∂P) +
      η_l ^ 2 * σ ^ 2 + 6 * (K : ℝ) * η_l ^ 2 * σ_g ^ 2 +
      6 * (K : ℝ) * η_l ^ 2 * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P := by
  have hK_real : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h2K1_pos : (0 : ℝ) < 2 * (K : ℝ) - 1 := by linarith
  have hclient : ∀ i : Fin n,
      ∫ ω, ‖localTheta (θ t) g t η_l i (k + 1) ω - θ t ω‖ ^ 2 ∂P ≤
        (1 + 1 / (2 * (K : ℝ) - 1) + 6 * (K : ℝ) * η_l ^ 2 * L ^ 2) *
          ∫ ω, ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2 ∂P +
        η_l ^ 2 * σ ^ 2 +
        6 * (K : ℝ) * η_l ^ 2 *
          ∫ ω, ‖gradF i (θ t ω) - clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P +
        6 * (K : ℝ) * η_l ^ 2 * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P := by
    intro i
    obtain ⟨hsm_th, hlp_th⟩ := stronglyMeasurable_and_memLp_localTheta hvar ht i hk.le
    obtain ⟨hsm_grad, hlp_grad, hce_grad, hvar_grad⟩ := hvar.2.2.2.1 t ht i k hk
    obtain ⟨hsm_gf, hlp_gf⟩ :=
      stronglyMeasurable_and_memLp_gradF_localTheta hsmooth hvar ht i hk.le
    have hsm_th0 : StronglyMeasurable[ℱ (t * K + k)] (θ t) :=
      (hvar.2.2.1 t ht).1.mono (ℱ.mono (Nat.le_add_right (t * K) k))
    have hlp_th0 : MemLp (θ t) 2 P := (hvar.2.2.1 t ht).2
    let detTerm : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      (localTheta (θ t) g t η_l i k ω - θ t ω) -
        η_l • gradF i (localTheta (θ t) g t η_l i k ω)
    let noiseTerm : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      -(η_l • (localGrad (θ t) g t η_l i k ω - gradF i (localTheta (θ t) g t η_l i k ω)))
    have hdet_sm : StronglyMeasurable[ℱ (t * K + k)] detTerm :=
      (hsm_th.sub hsm_th0).sub (hsm_gf.const_smul η_l)
    have hdet_lp : MemLp detTerm 2 P := (hlp_th.sub hlp_th0).sub (hlp_gf.const_smul η_l)
    have hnoise_lp : MemLp noiseTerm 2 P := ((hlp_grad.sub hlp_gf).const_smul η_l).neg
    have hnoise_ce : P[noiseTerm | ℱ (t * K + k)] =ᵐ[P] 0 := by
      have hgf_int := hlp_gf.integrable one_le_two
      have hgrad_int := hlp_grad.integrable one_le_two
      have hce0 : P[fun ω ↦ localGrad (θ t) g t η_l i k ω -
          gradF i (localTheta (θ t) g t η_l i k ω) | ℱ (t * K + k)] =ᵐ[P] 0 := by
        refine (condExp_sub hgrad_int hgf_int (ℱ (t * K + k))).trans ?_
        filter_upwards [hce_grad,
          ae_of_all P (congrFun (condExp_of_stronglyMeasurable (ℱ.le _) hsm_gf hgf_int))]
          with ω h1 h2
        simp [h1, h2]
      refine (condExp_neg _ (ℱ (t * K + k))).trans ?_
      refine (EventuallyEq.neg (condExp_smul η_l _ (ℱ (t * K + k)))).trans ?_
      filter_upwards [hce0] with ω hω
      simp only [Pi.neg_apply, Pi.smul_apply, hω, Pi.zero_apply, smul_zero, neg_zero]
    have hsplit : ∀ ω, localTheta (θ t) g t η_l i (k + 1) ω - θ t ω = detTerm ω + noiseTerm ω := by
      intro ω
      simp only [localTheta_succ, localGrad_def, detTerm, noiseTerm, smul_sub]
      abel_nf
    have horth : ∫ ω, ⟪detTerm ω, noiseTerm ω⟫ ∂P = 0 :=
      integral_inner_condExp_zero (ℱ.le _) hdet_sm hdet_lp hnoise_lp hnoise_ce
    have hint_eq : ∫ ω, ‖localTheta (θ t) g t η_l i (k + 1) ω - θ t ω‖ ^ 2 ∂P =
        ∫ ω, ‖detTerm ω + noiseTerm ω‖ ^ 2 ∂P := by
      simp_rw [hsplit]
    rw [hint_eq, integral_norm_add_sq_of_inner_zero hdet_lp hnoise_lp horth]
    have hnoise_bound : ∫ ω, ‖noiseTerm ω‖ ^ 2 ∂P ≤ η_l ^ 2 * σ ^ 2 := by
      have hpt : (fun ω ↦ ‖noiseTerm ω‖ ^ 2) = fun ω ↦
          η_l ^ 2 * ‖localGrad (θ t) g t η_l i k ω -
            gradF i (localTheta (θ t) g t η_l i k ω)‖ ^ 2 := by
        ext ω
        simp only [noiseTerm, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [hpt, integral_const_mul]
      exact mul_le_mul_of_nonneg_left hvar_grad (sq_nonneg η_l)
    have hth0_aem : AEStronglyMeasurable (θ t) P :=
      ((hvar.2.2.1 t ht).1.mono (ℱ.le _)).aestronglyMeasurable
    have hlp_gf0 : MemLp (fun ω ↦ gradF i (θ t ω)) 2 P :=
      memLp_gradF_of_memLp hsmooth hth0_aem hlp_th0 i
    have hlp_avg : MemLp (fun ω ↦ clientAvgGrad gradF (θ t ω)) 2 P :=
      memLp_clientAvgGrad_of_memLp hsmooth hth0_aem hlp_th0
    have hint_diff : Integrable (fun ω ↦ ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2) P :=
      integrable_norm_sq_of_memLp (hlp_th.sub hlp_th0)
    have hint_het : Integrable (fun ω ↦ ‖gradF i (θ t ω) - clientAvgGrad gradF (θ t ω)‖ ^ 2) P :=
      integrable_norm_sq_of_memLp (hlp_gf0.sub hlp_avg)
    have hint_avg : Integrable (fun ω ↦ ‖clientAvgGrad gradF (θ t ω)‖ ^ 2) P :=
      integrable_norm_sq_of_memLp hlp_avg
    have hdet_pt : ∀ ω, ‖detTerm ω‖ ^ 2 ≤
        (1 + 1 / (2 * (K : ℝ) - 1) + 6 * (K : ℝ) * η_l ^ 2 * L ^ 2) *
          ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2 +
        6 * (K : ℝ) * η_l ^ 2 * ‖gradF i (θ t ω) - clientAvgGrad gradF (θ t ω)‖ ^ 2 +
        6 * (K : ℝ) * η_l ^ 2 * ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 := by
      intro ω
      have h1 := norm_sub_smul_sq_le (localTheta (θ t) g t η_l i k ω - θ t ω)
        (η_l • gradF i (localTheta (θ t) g t η_l i k ω)) (inv_pos.mpr h2K1_pos)
      rw [inv_inv] at h1
      have h1_inv : 1 + (2 * (K : ℝ) - 1) = 2 * (K : ℝ) := by ring
      rw [h1_inv, norm_smul, Real.norm_of_nonneg hη_l, mul_pow] at h1
      have hsplit_g : gradF i (localTheta (θ t) g t η_l i k ω) =
          (gradF i (localTheta (θ t) g t η_l i k ω) - gradF i (θ t ω)) +
            (gradF i (θ t ω) - clientAvgGrad gradF (θ t ω)) +
            clientAvgGrad gradF (θ t ω) := by abel
      have h3 := sum_three_norm_sq_le
        (gradF i (localTheta (θ t) g t η_l i k ω) - gradF i (θ t ω))
        (gradF i (θ t ω) - clientAvgGrad gradF (θ t ω))
        (clientAvgGrad gradF (θ t ω))
      rw [← hsplit_g] at h3
      have hlip_sq : ‖gradF i (localTheta (θ t) g t η_l i k ω) - gradF i (θ t ω)‖ ^ 2 ≤
          L ^ 2 * ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2 := by
        have hlip := (hsmooth.2 i).lipschitz (localTheta (θ t) g t η_l i k ω) (θ t ω)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hlip 2
        simpa [mul_pow] using hsq
      have h2K_pos : (0 : ℝ) ≤ 2 * (K : ℝ) * η_l ^ 2 := by positivity
      have hmul3 : 2 * (K : ℝ) * (η_l ^ 2 * ‖gradF i (localTheta (θ t) g t η_l i k ω)‖ ^ 2) ≤
          2 * (K : ℝ) * η_l ^ 2 * (3 * (L ^ 2 * ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2) +
            3 * ‖gradF i (θ t ω) - clientAvgGrad gradF (θ t ω)‖ ^ 2 +
            3 * ‖clientAvgGrad gradF (θ t ω)‖ ^ 2) := by
        nlinarith
      rw [inv_eq_one_div, add_mul, one_mul] at h1
      dsimp only [detTerm]
      linarith
    have hdet_int : Integrable (fun ω ↦ ‖detTerm ω‖ ^ 2) P :=
      integrable_norm_sq_of_memLp hdet_lp
    have hdet_bound : ∫ ω, ‖detTerm ω‖ ^ 2 ∂P ≤
        (1 + 1 / (2 * (K : ℝ) - 1) + 6 * (K : ℝ) * η_l ^ 2 * L ^ 2) *
          ∫ ω, ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2 ∂P +
        6 * (K : ℝ) * η_l ^ 2 *
          ∫ ω, ‖gradF i (θ t ω) - clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P +
        6 * (K : ℝ) * η_l ^ 2 * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P := by
      have hint_12 : Integrable (fun ω ↦
          (1 + 1 / (2 * (K : ℝ) - 1) + 6 * (K : ℝ) * η_l ^ 2 * L ^ 2) *
            ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2 +
          6 * (K : ℝ) * η_l ^ 2 * ‖gradF i (θ t ω) - clientAvgGrad gradF (θ t ω)‖ ^ 2) P :=
        (hint_diff.const_mul _).add (hint_het.const_mul _)
      have hrhs_int : Integrable (fun ω ↦
          ((1 + 1 / (2 * (K : ℝ) - 1) + 6 * (K : ℝ) * η_l ^ 2 * L ^ 2) *
            ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2 +
          6 * (K : ℝ) * η_l ^ 2 * ‖gradF i (θ t ω) - clientAvgGrad gradF (θ t ω)‖ ^ 2) +
          6 * (K : ℝ) * η_l ^ 2 * ‖clientAvgGrad gradF (θ t ω)‖ ^ 2) P :=
        hint_12.add (hint_avg.const_mul _)
      refine (integral_mono hdet_int hrhs_int hdet_pt).trans_eq ?_
      rw [integral_add hint_12 (hint_avg.const_mul _),
        integral_add (hint_diff.const_mul _) (hint_het.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul]
    linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [CharP.cast_eq_zero, inv_zero, Finset.univ_eq_empty, Finset.sum_empty, mul_zero,
      zero_add]
    have hgrad0 : clientAvgGrad gradF = 0 := by
      ext θ x
      simp [clientAvgGrad_def]
    simp only [hgrad0, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, integral_zero, mul_zero]
    positivity
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦ hclient i
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum] at hsum_le
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
    have hth0_aem : AEStronglyMeasurable (θ t) P :=
      ((hvar.2.2.1 t ht).1.mono (ℱ.le _)).aestronglyMeasurable
    have hhet_int : ∀ i : Fin n,
        Integrable (fun ω ↦ ‖gradF i (θ t ω) - clientAvgGrad gradF (θ t ω)‖ ^ 2) P := fun i ↦
      integrable_norm_sq_of_memLp
        ((memLp_gradF_of_memLp hsmooth hth0_aem (hvar.2.2.1 t ht).2 i).sub
          (memLp_clientAvgGrad_of_memLp hsmooth hth0_aem (hvar.2.2.1 t ht).2))
    have hhet_eq : (n : ℝ)⁻¹ * ∑ i : Fin n,
        ∫ ω, ‖gradF i (θ t ω) - clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P =
        ∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖gradF i (θ t ω) - clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P := by
      rw [← integral_finsetSum Finset.univ fun i _ ↦ hhet_int i, ← integral_const_mul]
    have hhet_bd := hvar.2.2.2.2.2 t ht
    have h6K_nonneg : 0 ≤ 6 * (K : ℝ) * η_l ^ 2 := by positivity
    calc (n : ℝ)⁻¹ * ∑ i : Fin n,
          ∫ ω, ‖localTheta (θ t) g t η_l i (k + 1) ω - θ t ω‖ ^ 2 ∂P
        ≤ (1 + 1 / (2 * (K : ℝ) - 1) + 6 * (K : ℝ) * η_l ^ 2 * L ^ 2) *
            ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2 ∂P) +
          η_l ^ 2 * σ ^ 2 +
          6 * (K : ℝ) * η_l ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
            ∫ ω, ‖gradF i (θ t ω) - clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P) +
          6 * (K : ℝ) * η_l ^ 2 * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P := by
            refine hmul.trans_eq ?_
            field_simp [hn_pos.ne']
      _ ≤ (1 + 1 / (2 * (K : ℝ) - 1) + 6 * (K : ℝ) * η_l ^ 2 * L ^ 2) *
            ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2 ∂P) +
          η_l ^ 2 * σ ^ 2 + 6 * (K : ℝ) * η_l ^ 2 * σ_g ^ 2 +
          6 * (K : ℝ) * η_l ^ 2 * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P := by
            rw [hhet_eq]
            nlinarith

private lemma norm_add_sq_le_two_sq {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  have h2 : (‖a‖ + ‖b‖) ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  linarith

/-- Sharper client-averaged consensus error bound (`11/6` and `11` constants) valid for all
$\eta_l \le \frac{1}{6 K L}$. -/
theorem consensus_error_bound_sharp {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T K : ℕ} {η_l σ σ_g : ℝ}
    (hsmooth : IsSmoothClients L f gradF)
    (hvar : HasBoundedVariance P ℱ gradF g θ T K η_l σ σ_g)
    (hη_l_nonneg : 0 ≤ η_l) (hη_l : 6 * (K : ℝ) * L * η_l ≤ 1)
    {t : ℕ} (ht : t < T) {k : ℕ} (hk : k ≤ K) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2 ∂P ≤
      (11 / 6 : ℝ) * η_l ^ 2 * (K : ℝ) * σ ^ 2 +
        11 * η_l ^ 2 * (K : ℝ) ^ 2 * σ_g ^ 2 +
        11 * η_l ^ 2 * (K : ℝ) ^ 2 * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P := by
  have hσ := hvar.1
  have hσg := hvar.2.1
  have hL := hsmooth.1
  have hg_nonneg : 0 ≤ ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rcases Nat.lt_trichotomy K 1 with hK0 | hK1 | hK2
  · have hK0' : K = 0 := by omega
    subst hK0'
    have hk0 : k = 0 := by omega
    subst hk0
    simp
  · subst hK1
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp only [Nat.cast_one, mul_one, one_pow, localTheta_zero, sub_self, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero,
        Finset.sum_const_zero, mul_zero]
      positivity
    · have hk_eq : k = 1 := by omega
      subst hk_eq
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [Nat.cast_one, mul_one, one_pow, CharP.cast_eq_zero, inv_zero,
          Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
        positivity
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hth0_sm := (hvar.2.2.1 t ht).1
        have hth0_lp := (hvar.2.2.1 t ht).2
        have hth0_aem : AEStronglyMeasurable (θ t) P :=
          (hth0_sm.mono (ℱ.le _)).aestronglyMeasurable
        have hclient : ∀ i : Fin n,
            ∫ ω, ‖localTheta (θ t) g t η_l i 1 ω - θ t ω‖ ^ 2 ∂P ≤
              η_l ^ 2 * σ ^ 2 + η_l ^ 2 * ∫ ω, ‖gradF i (θ t ω)‖ ^ 2 ∂P := by
          intro i
          obtain ⟨_, hlp_grad, hce_grad, hvar_grad⟩ :=
            hvar.2.2.2.1 t ht i 0 zero_lt_one
          have hgf_sm : StronglyMeasurable[ℱ (t * 1)] (fun ω ↦ gradF i (θ t ω)) :=
            (hsmooth.2 i).continuous_grad.comp_stronglyMeasurable hth0_sm
          have hgf_lp : MemLp (fun ω ↦ gradF i (θ t ω)) 2 P :=
            memLp_gradF_of_memLp hsmooth hth0_aem hth0_lp i
          let detT : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ -(η_l • gradF i (θ t ω))
          let noiseT : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
            -(η_l • (localGrad (θ t) g t η_l i 0 ω - gradF i (θ t ω)))
          have hdet_sm : StronglyMeasurable[ℱ (t * 1 + 0)] detT :=
            (hgf_sm.const_smul η_l).neg
          have hdet_lp : MemLp detT 2 P := (hgf_lp.const_smul η_l).neg
          have hnoise_lp : MemLp noiseT 2 P := ((hlp_grad.sub hgf_lp).const_smul η_l).neg
          have hnoise_ce : P[noiseT | ℱ (t * 1 + 0)] =ᵐ[P] 0 := by
            have hgrad_int := hlp_grad.integrable one_le_two
            have hgf_int := hgf_lp.integrable one_le_two
            have hgf_sm0 : StronglyMeasurable[ℱ (t * 1 + 0)] (fun ω ↦ gradF i (θ t ω)) := by
              simpa using hgf_sm
            have hce_grad0 : P[localGrad (θ t) g t η_l i 0 | ℱ (t * 1 + 0)] =ᵐ[P]
                fun ω ↦ gradF i (θ t ω) := by
              simpa [localTheta_zero] using hce_grad
            have hce0 : P[fun ω ↦ localGrad (θ t) g t η_l i 0 ω - gradF i (θ t ω) |
                ℱ (t * 1 + 0)] =ᵐ[P] 0 := by
              refine (condExp_sub hgrad_int hgf_int (ℱ (t * 1 + 0))).trans ?_
              filter_upwards [hce_grad0,
                ae_of_all P (congrFun (condExp_of_stronglyMeasurable (ℱ.le _) hgf_sm0 hgf_int))]
                with ω h1 h2
              rw [Pi.sub_apply, Pi.zero_apply, h1, h2, sub_self]
            refine (condExp_neg _ (ℱ (t * 1 + 0))).trans ?_
            refine (EventuallyEq.neg (condExp_smul η_l _ (ℱ (t * 1 + 0)))).trans ?_
            filter_upwards [hce0] with ω hω
            simp only [Pi.neg_apply, Pi.smul_apply, hω, Pi.zero_apply, smul_zero, neg_zero]
          have hsplit : ∀ ω, localTheta (θ t) g t η_l i 1 ω - θ t ω = detT ω + noiseT ω := by
            intro ω
            simp only [localTheta_succ, localTheta_zero, localGrad_def, detT, noiseT, smul_sub]
            abel_nf
          have horth := integral_inner_condExp_zero (ℱ.le _) hdet_sm hdet_lp hnoise_lp hnoise_ce
          have hint_eq : ∫ ω, ‖localTheta (θ t) g t η_l i 1 ω - θ t ω‖ ^ 2 ∂P =
              ∫ ω, ‖detT ω + noiseT ω‖ ^ 2 ∂P := by
            simp_rw [hsplit]
          rw [hint_eq, integral_norm_add_sq_of_inner_zero hdet_lp hnoise_lp horth]
          have hdet_eq : ∫ ω, ‖detT ω‖ ^ 2 ∂P = η_l ^ 2 * ∫ ω, ‖gradF i (θ t ω)‖ ^ 2 ∂P := by
            simp only [detT, norm_neg, norm_smul, Real.norm_of_nonneg hη_l_nonneg, mul_pow,
              integral_const_mul]
          have hnoise_le : ∫ ω, ‖noiseT ω‖ ^ 2 ∂P ≤ η_l ^ 2 * σ ^ 2 := by
            simp only [noiseT, norm_neg, norm_smul, Real.norm_of_nonneg hη_l_nonneg, mul_pow,
              integral_const_mul]
            exact mul_le_mul_of_nonneg_left (by simpa [localTheta_zero] using hvar_grad)
              (sq_nonneg η_l)
          linarith
        have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦ hclient i
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum] at hsum_le
        have hgf_lp : ∀ i : Fin n, MemLp (fun ω ↦ gradF i (θ t ω)) 2 P := fun i ↦
          memLp_gradF_of_memLp hsmooth hth0_aem hth0_lp i
        have havg_lp := memLp_clientAvgGrad_of_memLp hsmooth hth0_aem hth0_lp
        have hgf_sq : ∀ i : Fin n,
            ∫ ω, ‖gradF i (θ t ω)‖ ^ 2 ∂P ≤
              2 * ∫ ω, ‖gradF i (θ t ω) - clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P +
              2 * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P := by
          intro i
          have hint1 : Integrable (fun ω ↦ ‖gradF i (θ t ω)‖ ^ 2) P :=
            integrable_norm_sq_of_memLp (hgf_lp i)
          have hint2 : Integrable
              (fun ω ↦ ‖gradF i (θ t ω) - clientAvgGrad gradF (θ t ω)‖ ^ 2) P :=
            integrable_norm_sq_of_memLp ((hgf_lp i).sub havg_lp)
          have hint3 : Integrable (fun ω ↦ ‖clientAvgGrad gradF (θ t ω)‖ ^ 2) P :=
            integrable_norm_sq_of_memLp havg_lp
          have hint23 : Integrable
              (fun ω ↦ 2 * ‖gradF i (θ t ω) - clientAvgGrad gradF (θ t ω)‖ ^ 2 +
                2 * ‖clientAvgGrad gradF (θ t ω)‖ ^ 2) P :=
            (hint2.const_mul 2).add (hint3.const_mul 2)
          refine (integral_mono hint1 hint23 fun ω ↦ ?_).trans_eq ?_
          · have h1 : gradF i (θ t ω) =
                (gradF i (θ t ω) - clientAvgGrad gradF (θ t ω)) +
                  clientAvgGrad gradF (θ t ω) := by abel
            nth_rw 1 [h1]
            exact norm_add_sq_le_two_sq _ _
          · rw [integral_add
                (f := fun ω ↦ 2 * ‖gradF i (θ t ω) - clientAvgGrad gradF (θ t ω)‖ ^ 2)
                (g := fun ω ↦ 2 * ‖clientAvgGrad gradF (θ t ω)‖ ^ 2)
                (hint2.const_mul 2) (hint3.const_mul 2),
              integral_const_mul, integral_const_mul]
        have hhet_sum : (n : ℝ)⁻¹ * ∑ i : Fin n,
            ∫ ω, ‖gradF i (θ t ω) - clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P ≤ σ_g ^ 2 := by
          have hint_het : ∀ i : Fin n,
              Integrable (fun ω ↦ ‖gradF i (θ t ω) - clientAvgGrad gradF (θ t ω)‖ ^ 2) P :=
            fun i ↦ integrable_norm_sq_of_memLp ((hgf_lp i).sub havg_lp)
          rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_het i, ← integral_const_mul]
          exact hvar.2.2.2.2.2 t ht
        have havg_gf : (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖gradF i (θ t ω)‖ ^ 2 ∂P ≤
            2 * σ_g ^ 2 + 2 * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P := by
          have hs := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦ hgf_sq i
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum] at hs
          have hm := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hn_pos.le)
          have heq : (n : ℝ)⁻¹ * (2 * ∑ i : Fin n,
              ∫ ω, ‖gradF i (θ t ω) - clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P +
              (n : ℝ) * (2 * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P)) =
              2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
                ∫ ω, ‖gradF i (θ t ω) - clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P) +
              2 * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P := by
            field_simp [hn_pos.ne']
          linarith
        have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
        have hdiv : (n : ℝ)⁻¹ * ((n : ℝ) * (η_l ^ 2 * σ ^ 2) +
            η_l ^ 2 * ∑ i : Fin n, ∫ ω, ‖gradF i (θ t ω)‖ ^ 2 ∂P) =
            η_l ^ 2 * σ ^ 2 +
            η_l ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖gradF i (θ t ω)‖ ^ 2 ∂P) := by
          field_simp [hn_pos.ne']
        have hη2 : 0 ≤ η_l ^ 2 := sq_nonneg η_l
        have hbd1 : (n : ℝ)⁻¹ * ∑ i : Fin n,
            ∫ ω, ‖localTheta (θ t) g t η_l i 1 ω - θ t ω‖ ^ 2 ∂P ≤
            η_l ^ 2 * σ ^ 2 + 2 * η_l ^ 2 * σ_g ^ 2 +
              2 * η_l ^ 2 * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P := by
          nlinarith
        simp only [Nat.cast_one, mul_one, one_pow]
        have hp1 : 0 ≤ η_l ^ 2 * σ ^ 2 := by positivity
        have hp2 : 0 ≤ η_l ^ 2 * σ_g ^ 2 := by positivity
        have hp3 : 0 ≤ η_l ^ 2 * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P := by positivity
        linarith
  · have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
    have hK_real : (2 : ℝ) ≤ K := by exact_mod_cast hK2
    let u : ℕ → ℝ := fun j ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖localTheta (θ t) g t η_l i j ω - θ t ω‖ ^ 2 ∂P
    let β : ℝ := η_l ^ 2 * σ ^ 2 + 6 * (K : ℝ) * η_l ^ 2 * σ_g ^ 2 +
      6 * (K : ℝ) * η_l ^ 2 * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P
    have hβ_nonneg : 0 ≤ β := by positivity
    have hcontr_le : 1 + 1 / (2 * (K : ℝ) - 1) + 6 * (K : ℝ) * η_l ^ 2 * L ^ 2 ≤
        1 + 1 / (K : ℝ) := by
      have h1 : 1 / (2 * (K : ℝ) - 1) ≤ 2 / (3 * (K : ℝ)) := by
        rw [div_le_div_iff₀ (by linarith) (by positivity)]
        nlinarith
      have h2 : 6 * (K : ℝ) * η_l ^ 2 * L ^ 2 ≤ 1 / (6 * (K : ℝ)) := by
        have hsq : (6 * (K : ℝ) * L * η_l) ^ 2 ≤ 1 ^ 2 :=
          pow_le_pow_left₀ (by positivity) hη_l 2
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have h3 : 2 / (3 * (K : ℝ)) + 1 / (6 * (K : ℝ)) ≤ 1 / (K : ℝ) := by
        field_simp [hK_pos.ne']
        linarith
      linarith
    have hu_step : ∀ j < k, u (j + 1) ≤ (1 + 1 / (K : ℝ)) * u j + β := by
      intro j hj
      have hjK : j < K := lt_of_lt_of_le hj hk
      have h1 := consensus_one_step_le hsmooth hvar hK2 hη_l_nonneg ht hjK
      have hu_nonneg : 0 ≤ u j := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      have hrew : (1 + 1 / (K : ℝ)) * u j + β =
          (1 + 1 / (K : ℝ)) * u j + η_l ^ 2 * σ ^ 2 + 6 * (K : ℝ) * η_l ^ 2 * σ_g ^ 2 +
            6 * (K : ℝ) * η_l ^ 2 * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P := by
        dsimp only [β]
        ring
      rw [hrew]
      exact h1.trans (add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right hcontr_le hu_nonneg) le_rfl) le_rfl) le_rfl)
    have hα_nonneg : 0 ≤ 1 + 1 / (K : ℝ) := by positivity
    have hα_ne : (1 + 1 / (K : ℝ)) ≠ 1 := by
      have : 0 < 1 / (K : ℝ) := div_pos one_pos hK_pos
      linarith
    have hgeom := le_geom_sum_of_step_le hα_nonneg hα_ne k hu_step
    have hu0 : u 0 = 0 := by simp [u]
    rw [hu0, mul_zero, add_zero] at hgeom
    have hpow_le : (1 + 1 / (K : ℝ)) ^ k ≤ Real.exp 1 := by
      have h1 : (1 + 1 / (K : ℝ)) ^ k ≤ (1 + 1 / (K : ℝ)) ^ K :=
        pow_le_pow_right₀ (by linarith [div_nonneg zero_le_one hK_pos.le]) hk
      have h2 : (1 + 1 / (K : ℝ)) ^ K ≤ Real.exp 1 := by
        have hexp := Real.add_one_le_exp (1 / (K : ℝ))
        rw [add_comm (1 / (K : ℝ)) 1] at hexp
        calc (1 + 1 / (K : ℝ)) ^ K
            ≤ (Real.exp (1 / (K : ℝ))) ^ K := pow_le_pow_left₀ (by positivity) hexp K
          _ = Real.exp ((K : ℝ) * (1 / (K : ℝ))) := by rw [← Real.exp_nat_mul]
          _ = Real.exp 1 := by rw [mul_one_div_cancel hK_pos.ne']
      exact h1.trans h2
    have hexp_le : Real.exp 1 - 1 ≤ (11 / 6 : ℝ) := by
      linarith [Real.exp_one_lt_d9]
    have hcoeff_le : (1 - (1 + 1 / (K : ℝ)) ^ k) * (β / (1 - (1 + 1 / (K : ℝ)))) ≤
        (11 / 6 : ℝ) * (K : ℝ) * β := by
      have hid : (1 - (1 + 1 / (K : ℝ)) ^ k) * (β / (1 - (1 + 1 / (K : ℝ)))) =
          (K : ℝ) * ((1 + 1 / (K : ℝ)) ^ k - 1) * β := by
        field_simp [hK_pos.ne']
        ring
      rw [hid, mul_comm (11 / 6 : ℝ) (K : ℝ)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hK_pos.le) hβ_nonneg
    have hfinal : (11 / 6 : ℝ) * (K : ℝ) * β =
        (11 / 6 : ℝ) * η_l ^ 2 * (K : ℝ) * σ ^ 2 +
          11 * η_l ^ 2 * (K : ℝ) ^ 2 * σ_g ^ 2 +
          11 * η_l ^ 2 * (K : ℝ) ^ 2 * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P := by
      dsimp only [β]
      ring
    exact hgeom.trans (hcoeff_le.trans_eq hfinal)

/-- **Lemma 1**: client-averaged consensus error bound for
$\eta_l \le \frac{1}{8 K L}$. -/
theorem consensus_error_bound {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T K : ℕ} {η_l σ σ_g : ℝ}
    (hsmooth : IsSmoothClients L f gradF)
    (hvar : HasBoundedVariance P ℱ gradF g θ T K η_l σ σ_g)
    (hη_l_nonneg : 0 ≤ η_l) (hη_l : 8 * (K : ℝ) * L * η_l ≤ 1)
    {t : ℕ} (ht : t < T) {k : ℕ} (hk : k ≤ K) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2 ∂P ≤
      5 * η_l ^ 2 * (K : ℝ) * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
        30 * η_l ^ 2 * (K : ℝ) ^ 2 * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P := by
  have h6 : 6 * (K : ℝ) * L * η_l ≤ 1 := by
    have hnonneg : 0 ≤ (K : ℝ) * L * η_l := mul_nonneg (mul_nonneg (Nat.cast_nonneg K) hsmooth.1)
      hη_l_nonneg
    linarith
  have hsharp := consensus_error_bound_sharp hsmooth hvar hη_l_nonneg h6 ht hk
  have hσ := hvar.1
  have hσg := hvar.2.1
  have hg_nonneg : 0 ≤ ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hpos1 : 0 ≤ η_l ^ 2 * (K : ℝ) * σ ^ 2 := by positivity
  have hpos2 : 0 ≤ η_l ^ 2 * (K : ℝ) ^ 2 * σ_g ^ 2 := by positivity
  have hpos3 : 0 ≤ η_l ^ 2 * (K : ℝ) ^ 2 * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P := by
    positivity
  linarith

/-- Counterexample demonstrating that Lemma 1 fails for an individual
client $i \in [n]$ under Assumption 2's client-averaged heterogeneity bound: with $n = 1000$,
$K = 2$, $L = 0$, $\sigma = 0$, $\sigma_g = 1$, $f_0(\theta) = \sqrt{500}\,\theta$,
$f_1(\theta) = -\sqrt{500}\,\theta$, and $f_2 = \dots = f_{999} = 0$, client $0$ has
$\|\theta_{0,0}^{(2)} - \theta_0\|^2 = 2000\,\eta_l^2 > 120\,\eta_l^2 =
5\eta_l^2 K(\sigma^2 + 6K\sigma_g^2) + 30\eta_l^2 K^2\|\nabla f(\theta_0)\|^2$. -/
theorem exists_per_client_consensus_counterexample :
    let n : ℕ := 1000
    let K : ℕ := 2
    let f : Fin n → EuclideanSpace ℝ (Fin 1) → ℝ := fun i θ ↦
      if i.1 = 0 then Real.sqrt 500 * θ 0
      else if i.1 = 1 then -(Real.sqrt 500 * θ 0)
      else 0
    let gradF : Fin n → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun i _ ↦
      if i.1 = 0 then EuclideanSpace.single 0 (Real.sqrt 500)
      else if i.1 = 1 then EuclideanSpace.single 0 (-Real.sqrt 500)
      else 0
    let g : ℕ → Fin n → ℕ → Unit → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ i _ _ θ ↦ gradF i θ
    let θ : ℕ → Unit → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    IsSmoothClients 0 f gradF ∧
      (∀ η_l : ℝ, HasBoundedVariance (Measure.dirac ())
        (⊤ : Filtration ℕ (inferInstance : MeasurableSpace Unit)) gradF g θ 1 K η_l 0 1) ∧
      ∀ η_l : ℝ, 0 < η_l →
        5 * η_l ^ 2 * (K : ℝ) * ((0 : ℝ) ^ 2 + 6 * (K : ℝ) * (1 : ℝ) ^ 2) +
          30 * η_l ^ 2 * (K : ℝ) ^ 2 *
            ∫ ω, ‖clientAvgGrad gradF (θ 0 ω)‖ ^ 2 ∂(Measure.dirac ()) <
        ∫ ω, ‖localTheta (θ 0) g 0 η_l ⟨0, by decide⟩ K ω - θ 0 ω‖ ^ 2 ∂(Measure.dirac ()) := by
  intro n K f gradF g θ
  have hf_apply (i : Fin n) (z : EuclideanSpace ℝ (Fin 1)) : f i z =
      if i.1 = 0 then Real.sqrt 500 * z 0
      else if i.1 = 1 then -(Real.sqrt 500 * z 0)
      else 0 := rfl
  have hgrad_apply (i : Fin n) (z : EuclideanSpace ℝ (Fin 1)) : gradF i z =
      if i.1 = 0 then EuclideanSpace.single 0 (Real.sqrt 500)
      else if i.1 = 1 then EuclideanSpace.single 0 (-Real.sqrt 500)
      else 0 := rfl
  have hsmooth : IsSmoothClients 0 f gradF := by
    refine ⟨le_rfl, fun i ↦ ⟨le_rfl, fun x ↦ ?_, fun x y ↦ ?_⟩⟩
    · have hcoord : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
          (innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) x := by
        have hproj : HasFDerivAt (EuclideanSpace.proj (0 : Fin 1))
            (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) x :=
          ContinuousLinearMap.hasFDerivAt _
        refine hproj.congr_fderiv ?_
        ext v
        rw [innerSL_apply_apply, PiLp.inner_apply]
        simp [EuclideanSpace.proj]
      rcases eq_or_ne i.1 0 with hi0 | hi0
      · have hf_eq : f i = fun z : EuclideanSpace ℝ (Fin 1) ↦ Real.sqrt 500 * z 0 := by
          funext z; rw [hf_apply i z]; simp only [hi0, ↓reduceIte]
        have hg_eq : gradF i = fun _ ↦ EuclideanSpace.single (0 : Fin 1) (Real.sqrt 500) := by
          funext z; rw [hgrad_apply i z]; simp only [hi0, ↓reduceIte]
        rw [hf_eq, hg_eq]
        refine (hcoord.const_mul (Real.sqrt 500)).congr_fderiv ?_
        ext v
        rw [smul_apply, smul_eq_mul, innerSL_apply_apply,
          innerSL_apply_apply, PiLp.inner_apply, PiLp.inner_apply]
        simp [mul_comm]
      · rcases eq_or_ne i.1 1 with hi1 | hi1
        · have h10 : (1 : ℕ) ≠ 0 := by decide
          have hf_eq : f i = fun z : EuclideanSpace ℝ (Fin 1) ↦ -(Real.sqrt 500 * z 0) := by
            funext z; rw [hf_apply i z]; simp only [hi1, h10, ↓reduceIte]
          have hg_eq : gradF i = fun _ ↦ EuclideanSpace.single (0 : Fin 1) (-Real.sqrt 500) := by
            funext z; rw [hgrad_apply i z]; simp only [hi1, h10, ↓reduceIte]
          rw [hf_eq, hg_eq]
          refine (hcoord.const_mul (Real.sqrt 500)).neg.congr_fderiv ?_
          ext v
          rw [neg_apply, smul_apply, smul_eq_mul,
            innerSL_apply_apply, innerSL_apply_apply, PiLp.inner_apply, PiLp.inner_apply]
          simp [mul_comm]
        · have hf_eq : f i = fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ) := by
            funext z; rw [hf_apply i z]; simp only [hi0, hi1, ↓reduceIte]
          have hg_eq : gradF i = fun _ ↦ 0 := by
            funext z; rw [hgrad_apply i z]; simp only [hi0, hi1, ↓reduceIte]
          rw [hf_eq, hg_eq]
          simpa using hasFDerivAt_const (0 : ℝ) x
    · change ‖gradF i x - gradF i y‖ ≤ 0 * ‖x - y‖
      dsimp only [gradF]
      simp
  let i0 : Fin n := ⟨0, by norm_num [n]⟩
  let i1 : Fin n := ⟨1, by norm_num [n]⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1]
  have havg0 : ∀ x, clientAvgGrad gradF x = 0 := by
    intro x
    ext j
    have hpi : ∀ s : Finset (Fin n), ∀ F : Fin n → EuclideanSpace ℝ (Fin 1),
        (∑ i ∈ s, F i) j = ∑ i ∈ s, F i j := by
      intro s F
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [clientAvgGrad_def, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, hpi]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1, gradF i x j = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
      have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hv0 : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      have hv1 : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext h)
      rw [hgrad_apply i x]
      simp only [hv0, hv1, ↓reduceIte, PiLp.zero_apply]
    fin_cases j
    rw [hrest, add_zero, hgrad_apply i0 x, hgrad_apply i1 x]
    simp [i0, i1]
  refine ⟨hsmooth, fun η_l ↦ ?_, fun η_l hη_l ↦ ?_⟩
  · refine ⟨le_rfl, zero_le_one, fun t _ ↦ ?_, fun t _ i k _ ↦ ?_,
      fun t _ k _ i j _ ↦ ?_, fun t _ ↦ ?_⟩
    · refine ⟨stronglyMeasurable_const, memLp_const _⟩
    · refine ⟨stronglyMeasurable_const, memLp_const _, ?_, ?_⟩
      · have hconst : localGrad (θ t) g t η_l i k =
            fun ω ↦ gradF i (localTheta (θ t) g t η_l i k ω) := by
          ext ω; simp [localGrad_def, g]
        rw [hconst]
        have hm_le : (⊤ : MeasurableSpace Unit) ≤ (inferInstance : MeasurableSpace Unit) :=
          fun s _ ↦ Subsingleton.set_cases MeasurableSet.empty MeasurableSet.univ s
        exact ae_of_all _ (congrFun (condExp_of_stronglyMeasurable (m := ⊤)
          (m₀ := (inferInstance : MeasurableSpace Unit)) (μ := Measure.dirac ()) hm_le
          stronglyMeasurable_const (integrable_const _)))
      · simp [localGrad_def, g]
    · simp [localGrad_def, g]
    · simp only [integral_dirac, havg0, sub_zero]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1, ‖gradF i (θ t ())‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
        have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hv0 : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        have hv1 : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext h)
        rw [hgrad_apply i (θ t ())]
        simp only [hv0, hv1, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow]
      rw [hrest, add_zero]
      have h0_eq : ‖gradF i0 (θ t ())‖ ^ 2 = 500 := by
        rw [hgrad_apply i0 (θ t ())]
        simp only [i0, ↓reduceIte]
        have hnorm : ‖EuclideanSpace.single (0 : Fin 1) (Real.sqrt 500)‖ = Real.sqrt 500 := by
          simp
        rw [hnorm, Real.sq_sqrt (by norm_num)]
      have h1_eq : ‖gradF i1 (θ t ())‖ ^ 2 = 500 := by
        have h10 : (1 : ℕ) ≠ 0 := by decide
        rw [hgrad_apply i1 (θ t ())]
        simp only [i1, h10, ↓reduceIte]
        have hnorm : ‖EuclideanSpace.single (0 : Fin 1) (-Real.sqrt 500)‖ = Real.sqrt 500 := by
          simp [abs_of_nonneg (Real.sqrt_nonneg _)]
        rw [hnorm, Real.sq_sqrt (by norm_num)]
      rw [h0_eq, h1_eq]
      norm_num [n]
  · simp only [integral_dirac, havg0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero]
    have hloc : localTheta (θ 0) g 0 η_l i0 K () - θ 0 () =
        (-2 * η_l) • EuclideanSpace.single (0 : Fin 1) (Real.sqrt 500) := by
      simp only [K, localTheta_succ, localTheta_zero, g, hgrad_apply i0 _, i0, ↓reduceIte,
        θ, sub_zero, zero_sub]
      module
    have hlhs : ‖localTheta (θ 0) g 0 η_l ⟨0, by decide⟩ K () - θ 0 ()‖ ^ 2 =
        2000 * η_l ^ 2 := by
      change ‖localTheta (θ 0) g 0 η_l i0 K () - θ 0 ()‖ ^ 2 = 2000 * η_l ^ 2
      rw [hloc, norm_smul]
      have hnorm1 : ‖EuclideanSpace.single (0 : Fin 1) (Real.sqrt 500)‖ = Real.sqrt 500 := by
        simp
      rw [hnorm1, mul_pow, Real.sq_sqrt (by norm_num), Real.norm_of_nonpos (by linarith)]
      ring
    rw [hlhs]
    have hη2 : 0 < η_l ^ 2 := sq_pos_of_pos hη_l
    have hK2 : (K : ℝ) = 2 := by norm_num [K]
    rw [hK2]
    linarith

end Lemma1Consensus

end Papers.arxiv_2211_14292
