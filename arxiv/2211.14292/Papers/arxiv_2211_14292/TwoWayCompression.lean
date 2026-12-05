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

public import Papers.arxiv_2211_14292.ConvergenceSGD

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Convergence Rate of Two-Way Compressed Fed-EF-SGD (Appendix `\ref{app sec:two-way}`)

Formalization of the convergence analysis of Fed-EF-SGD with two-way compression (uplink
client-to-server compression and downlink server-to-client error-compensated compression,
Algorithm `\ref{alg:Fed-EF-two-way}`, Appendix `\ref{app sec:two-way}`) from Xiaoyun Li and
Ping Li (*Analysis of Error Feedback in Federated Non-Convex Optimization with Biased
Compression*, `arXiv:2211.14292v1`):

- **Non-asymptotic convergence bound**: `fedEfTwoWaySgd_convergence`, proving the same
  convergence bound structure as Theorem 2 with cascaded two-way error constant
  $C_1 = 2 + \frac{32 q^2 (1 + 4 q^2 + q^4)}{(1 - q^2)^4}$ via the two-way virtual iterate
  $x_t = \theta_t - \eta \phi_t - \eta \overline{e}_t$.
- **Tuned step-size asymptotic rate**: `fedEfTwoWaySgd_coro_rate`, showing that under
  $\eta = \sqrt{K n}$ and $\eta_l = \frac{1}{2 K L \sqrt{T} \max\{4, C_1 + 1\}}$ ($T \ge K n$),
  two-way compression preserves the $O(1 / \sqrt{T K n})$ linear speedup in $n$ and
  $O(1 / (T K) + \sqrt{n} / (T^{3/2}\sqrt{K}))$ heterogeneity decay.
- **Errata witnesses**: `exists_twoWay_download_update_mismatch` (`arxiv.tex:721` download sign and
  missing $\eta$), `exists_twoWay_phi_update_mismatch` (`arxiv.tex:742` server error update),
  `exists_twoWay_missing_drift_counterexample` (`arxiv.tex:750` missing local-drift term), and
  `exists_twoWay_pointwise_server_err_counterexample` (`arxiv.tex:778` pointwise error claim).

## Main declarations

- **Two-way compressed Fed-EF-SGD**: `fedEfTwoWaySgd_convergence`, `fedEfTwoWaySgd_coro_rate`.
- **Two-way errata counterexamples**: `exists_twoWay_download_update_mismatch`,
  `exists_twoWay_phi_update_mismatch`, `exists_twoWay_missing_drift_counterexample`,
  `exists_twoWay_pointwise_server_err_counterexample`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2211.14292v1`):
- `\label{app sec:two-way}` & `\label{alg:Fed-EF-two-way}`: `fedEfTwoWaySgd_convergence`,
  `fedEfTwoWaySgd_coro_rate`, `exists_twoWay_download_update_mismatch`,
  `exists_twoWay_phi_update_mismatch`, `exists_twoWay_missing_drift_counterexample`,
  `exists_twoWay_pointwise_server_err_counterexample`.

## Formalization Notes

- **Download sign and missing $\eta$ (`arxiv.tex:721`) and $\phi_{t+1}$ typo (`arxiv.tex:742`)**:
  Line `721` writes $\theta_{t,i}^{(1)} = \theta_{t-1,i}^{(1)} + \tilde H_t$, flipping the sign of
  $\theta_{t+1} = \theta_t - \eta \tilde H_t$ (`arxiv.tex:743`) and omitting $\eta$, so
  $\theta_{t,i}^{(1)} \neq \theta_t$ whenever $\eta > 0$ and iterates diverge
  (`exists_twoWay_download_update_mismatch`). Line `742` writes
  $\phi_{t+1} = \phi_t + (\theta_{t+1} - \theta_t) - \tilde H_t$ instead of
  $\phi_{t+1} = \phi_t + \overline{\widetilde{\Delta}}_t - \tilde H_t$ (`arxiv.tex:753,756`),
  breaking the error-feedback conservation law (`exists_twoWay_phi_update_mismatch`).
- **Cascaded error constant and inherited local-drift term (`arxiv.tex:750`)**: Because Appendix
  `\ref{app sec:two-way}` reduces to the Fed-EF-SGD descent analysis, it
  inherits the `+(5/2) η_l^2 K L^2 (σ^2 + 6 K σ_g^2)` local-drift term from Lemma 3; without it,
  Theorem 2's literal bound fails even at $q = 0$ (`exists_twoWay_missing_drift_counterexample`).
  Moreover, cascading the server downlink error accumulator
  $\phi_{t+1} = \phi_t + \overline{\widetilde{\Delta}}_t - \mathcal{C}(\phi_t +
  \overline{\widetilde{\Delta}}_t)$ with the client uplink accumulators gives an
  error-accumulation multiplier of order $q^2 / (1 - q^2)^4$ rather than Theorem 2's
  $(1 - q^2)^{-2}$ (`C₁ = 2 + 32 * q^2 * (1 + 4 * q^2 + q^4) / (1 - q^2)^4`).
- **Pointwise server vs. client error claim (`arxiv.tex:778`)**: Line `778` asserts pointwise
  $\mathbb{E}[\|\phi_t\|^2] = \Theta(\mathbb{E}[\|\bar e_t\|]^2)$. Even with Top-1 compression,
  1-sparse client updates can satisfy $\bar e_1 = 0$ identically while their aggregated vector
  has nonzero server residual $\|\phi_1\|^2 > 0$
  (`exists_twoWay_pointwise_server_err_counterexample`);
  only the round-summed bound in terms of $\sum_t \mathbb{E}[\|\bar\Delta_t\|^2]$ holds.
-/

@[expose] public section

open Filter Finset MeasureTheory Optimization ProbabilityTheory
open scoped ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2211_14292

section TwoWayCompression

private lemma norm_add_sub_sq_le_three {E : Type*} [NormedAddCommGroup E] (a b c : E) :
    ‖a + b - c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have h1 : ‖a + b - c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
    calc ‖a + b - c‖
        ≤ ‖a + b‖ + ‖c‖ := norm_sub_le _ _
      _ ≤ ‖a‖ + ‖b‖ + ‖c‖ := add_le_add (norm_add_le _ _) le_rfl
  have h2 : ‖a + b - c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : 0 ≤ (‖a‖ - ‖b‖) ^ 2 + (‖b‖ - ‖c‖) ^ 2 + (‖c‖ - ‖a‖) ^ 2 := by positivity
  linarith

private lemma memLp_fedEfTwoWaySgdSeq {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_C : ℝ}
    (hC_meas : Measurable C) (hC : IsDeviateCompressor C q_C)
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {T K : ℕ} {η η_l σ σ_g : ℝ}
    (hvar : HasBoundedVariance P ℱ gradF g
      (fun t ω ↦ (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).theta) T K η_l σ σ_g)
    (hT : 1 ≤ T) :
    ∀ t ≤ T,
      MemLp (fun ω ↦ (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).theta) 2 P ∧
        (∀ i : Fin n,
          MemLp (fun ω ↦ (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).clientErr i) 2 P) ∧
        MemLp (fun ω ↦ (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).serverErr) 2 P := by
  intro t ht
  induction t with
  | zero =>
    refine ⟨?_, fun i ↦ ?_, ?_⟩
    · simp only [fedEfTwoWaySgdSeq_zero]
      exact (hvar.2.2.1 0 hT).2
    · simp [fedEfTwoWaySgdSeq_zero]
    · simp [fedEfTwoWaySgdSeq_zero]
  | succ t ih =>
    have ht_lt : t < T := Nat.lt_of_succ_le ht
    obtain ⟨hth_t, hclient_t, hserver_t⟩ := ih ht_lt.le
    have hΔ : ∀ i : Fin n, MemLp (localDelta (fun ω' ↦
        (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i) 2 P :=
      fun i ↦ memLp_localDelta hvar ht_lt i
    have hΔtilde : ∀ i : Fin n, MemLp (fun ω ↦
        C (localDelta (fun ω' ↦ (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i ω +
          (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).clientErr i)) 2 P :=
      fun i ↦ memLp_comp_deviate_of_memLp hC_meas hC ((hΔ i).add (hclient_t i))
    have havgComp : MemLp (fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n,
        C (localDelta (fun ω' ↦ (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i ω +
          (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).clientErr i)) 2 P :=
      (memLp_finsetSum'' Finset.univ fun i _ ↦ hΔtilde i).const_smul (n : ℝ)⁻¹
    have hHtilde : MemLp (fun ω ↦
        C (((n : ℝ)⁻¹ • ∑ i : Fin n,
          C (localDelta (fun ω' ↦ (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i ω +
            (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).clientErr i)) +
          (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).serverErr)) 2 P :=
      memLp_comp_deviate_of_memLp hC_meas hC (havgComp.add hserver_t)
    refine ⟨?_, fun i ↦ ?_, ?_⟩
    · have hfun : (fun ω ↦ (fedEfTwoWaySgdSeq θ₀ C g K η η_l (t + 1) ω).theta) =
          fun ω ↦ (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).theta -
            η • C (((n : ℝ)⁻¹ • ∑ i : Fin n,
              C (localDelta (fun ω' ↦
                (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i ω +
                (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).clientErr i)) +
              (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).serverErr) := by
        ext ω
        rw [fedEfTwoWaySgdSeq_succ]
      rw [hfun]
      exact hth_t.sub (hHtilde.const_smul η)
    · have hfun : (fun ω ↦ (fedEfTwoWaySgdSeq θ₀ C g K η η_l (t + 1) ω).clientErr i) =
          fun ω ↦ (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).clientErr i +
            localDelta (fun ω' ↦ (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i ω -
            C (localDelta (fun ω' ↦ (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i ω +
              (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).clientErr i) := by
        ext ω
        rw [fedEfTwoWaySgdSeq_succ]
      rw [hfun]
      exact ((hclient_t i).add (hΔ i)).sub (hΔtilde i)
    · have hfun : (fun ω ↦ (fedEfTwoWaySgdSeq θ₀ C g K η η_l (t + 1) ω).serverErr) =
          fun ω ↦ (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).serverErr +
            ((n : ℝ)⁻¹ • ∑ i : Fin n,
              C (localDelta (fun ω' ↦
                (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i ω +
                (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).clientErr i)) -
            C (((n : ℝ)⁻¹ • ∑ i : Fin n,
              C (localDelta (fun ω' ↦
                (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i ω +
                (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).clientErr i)) +
              (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).serverErr) := by
        ext ω
        rw [fedEfTwoWaySgdSeq_succ]
      rw [hfun]
      exact (hserver_t.add havgComp).sub hHtilde

private lemma sum_twoWay_virtual_diff_sq_le {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_C q_A q : ℝ}
    (hC_meas : Measurable C) (hC : IsDeviateCompressor C q_C)
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {T K : ℕ} (hT : 1 ≤ T) {η η_l σ σ_g : ℝ}
    (hvar : HasBoundedVariance P ℱ gradF g
      (fun t ω ↦ (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).theta) T K η_l σ σ_g)
    (hdisc : HasCompressionDiscrepancy P C
      (fun t i ω ↦
        localDelta (fun ω' ↦ (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i ω)
      (fun t i ω ↦ (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).clientErr i) T q_A)
    (hqC : q_C ≤ q) (hqA : q_A ≤ q) (hq1 : q < 1) :
    let θ : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦
      (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).theta
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fedEfTwoWayVirtual θ₀ C g K η η_l
    ∑ t ∈ Finset.range T, ∫ ω, ‖θ t ω - x t ω‖ ^ 2 ∂P ≤
      η ^ 2 * (32 * q ^ 2 * (1 + 4 * q ^ 2 + q ^ 4) / (1 - q ^ 2) ^ 4) *
        ∑ t ∈ Finset.range T, ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P := by
  intro θ x
  have hq0 : 0 ≤ q := hC.nonneg.trans hqC
  have h1q2 : 0 < 1 - q ^ 2 := sub_pos.mpr (by nlinarith)
  let avgClient : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun s ω ↦
    (n : ℝ)⁻¹ • ∑ i : Fin n, (fedEfTwoWaySgdSeq θ₀ C g K η η_l s ω).clientErr i
  let srvErr : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun s ω ↦
    (fedEfTwoWaySgdSeq θ₀ C g K η η_l s ω).serverErr
  let avgComp : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun s ω ↦
    (n : ℝ)⁻¹ • ∑ i : Fin n,
      C (localDelta (θ s) g s η_l K i ω +
        (fedEfTwoWaySgdSeq θ₀ C g K η η_l s ω).clientErr i)
  have hclient_rec :
      ∑ t ∈ Finset.range T, ∫ ω, ‖avgClient (t + 1) ω‖ ^ 2 ∂P ≤
        (4 * q ^ 2 / (1 - q ^ 2) ^ 2) *
          ∑ t ∈ Finset.range T, ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P :=
    sum_avgErr_norm_sq_le_avgDelta hC_meas hC hvar
      (fun s ω' ↦ (fedEfTwoWaySgdSeq θ₀ C g K η η_l s ω').clientErr)
      (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) hdisc hqA hq1
  have hclient_shift :
      ∑ t ∈ Finset.range T, ∫ ω, ‖avgClient t ω‖ ^ 2 ∂P ≤
        ∑ t ∈ Finset.range T, ∫ ω, ‖avgClient (t + 1) ω‖ ^ 2 ∂P := by
    have h0 : ∫ ω, ‖avgClient 0 ω‖ ^ 2 ∂P = 0 := by simp [avgClient, fedEfTwoWaySgdSeq_zero]
    have hT_nn : 0 ≤ ∫ ω, ‖avgClient T ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have h1 : ∑ t ∈ Finset.range T, ∫ ω, ‖avgClient t ω‖ ^ 2 ∂P +
          ∫ ω, ‖avgClient T ω‖ ^ 2 ∂P =
        ∫ ω, ‖avgClient 0 ω‖ ^ 2 ∂P +
          ∑ t ∈ Finset.range T, ∫ ω, ‖avgClient (t + 1) ω‖ ^ 2 ∂P := by
      rw [← Finset.sum_range_succ, Finset.sum_range_succ']
      ring
    linarith
  have hclient_le :
      ∑ t ∈ Finset.range T, ∫ ω, ‖avgClient t ω‖ ^ 2 ∂P ≤
        (4 * q ^ 2 / (1 - q ^ 2) ^ 2) *
          ∑ t ∈ Finset.range T, ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P :=
    hclient_shift.trans hclient_rec
  have hmem_client : ∀ s ≤ T, MemLp (avgClient s) 2 P := fun s hs ↦
    (memLp_finsetSum'' Finset.univ fun i _ ↦
      (memLp_fedEfTwoWaySgdSeq θ₀ hC_meas hC g hvar hT s hs).2.1 i).const_smul (n : ℝ)⁻¹
  have hmem_srv : ∀ s ≤ T, MemLp (srvErr s) 2 P := fun s hs ↦
    (memLp_fedEfTwoWaySgdSeq θ₀ hC_meas hC g hvar hT s hs).2.2
  have hmem_comp : ∀ t < T, MemLp (avgComp t) 2 P := by
    intro t ht
    have hclient_t := (memLp_fedEfTwoWaySgdSeq θ₀ hC_meas hC g hvar hT t ht.le).2.1
    refine (memLp_finsetSum'' Finset.univ fun i _ ↦
      memLp_comp_deviate_of_memLp hC_meas hC
        ((memLp_localDelta hvar ht i).add (hclient_t i))).const_smul (n : ℝ)⁻¹
  have havgComp_sum :
      ∑ t ∈ Finset.range T, ∫ ω, ‖avgComp t ω‖ ^ 2 ∂P ≤
        3 * (1 + 8 * q ^ 2 / (1 - q ^ 2) ^ 2) *
          ∑ t ∈ Finset.range T, ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P := by
    have hround : ∀ t < T,
        ∫ ω, ‖avgComp t ω‖ ^ 2 ∂P ≤
          3 * ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P +
            3 * ∫ ω, ‖avgClient t ω‖ ^ 2 ∂P +
            3 * ∫ ω, ‖avgClient (t + 1) ω‖ ^ 2 ∂P := by
      intro t ht
      have heq_pt : ∀ ω, avgComp t ω =
          avgDelta (θ t) g t η_l K ω + avgClient t ω - avgClient (t + 1) ω := by
        intro ω
        simp only [avgComp, avgDelta_def, avgClient, fedEfTwoWaySgdSeq_succ]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_sub, smul_add]
        abel
      have hint_l : Integrable (fun ω ↦ ‖avgComp t ω‖ ^ 2) P :=
        integrable_norm_sq_of_memLp'' (hmem_comp t ht)
      have hint_1 : Integrable (fun ω ↦ 3 * ‖avgDelta (θ t) g t η_l K ω‖ ^ 2) P :=
        (integrable_norm_sq_of_memLp'' (memLp_avgDelta hvar ht)).const_mul 3
      have hint_2 : Integrable (fun ω ↦ 3 * ‖avgClient t ω‖ ^ 2) P :=
        (integrable_norm_sq_of_memLp'' (hmem_client t ht.le)).const_mul 3
      have hint_3 : Integrable (fun ω ↦ 3 * ‖avgClient (t + 1) ω‖ ^ 2) P :=
        (integrable_norm_sq_of_memLp'' (hmem_client (t + 1) ht)).const_mul 3
      have hint_r : Integrable (fun ω ↦
          3 * ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 +
            3 * ‖avgClient t ω‖ ^ 2 +
            3 * ‖avgClient (t + 1) ω‖ ^ 2) P :=
        (hint_1.add hint_2).add hint_3
      refine (integral_mono hint_l hint_r fun ω ↦ ?_).trans_eq ?_
      · rw [heq_pt ω]
        exact norm_add_sub_sq_le_three _ _ _
      · have h12 := integral_add hint_1 hint_2
        have h123 := integral_add (hint_1.add hint_2) hint_3
        simp only [Pi.add_apply, integral_const_mul] at h12 h123
        linarith
    have hsum1 :
        ∑ t ∈ Finset.range T, ∫ ω, ‖avgComp t ω‖ ^ 2 ∂P ≤
          3 * ∑ t ∈ Finset.range T, ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P +
            3 * ∑ t ∈ Finset.range T, ∫ ω, ‖avgClient t ω‖ ^ 2 ∂P +
            3 * ∑ t ∈ Finset.range T, ∫ ω, ‖avgClient (t + 1) ω‖ ^ 2 ∂P := by
      have hs := Finset.sum_le_sum fun t ht ↦ hround t (Finset.mem_range.mp ht)
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
      exact hs
    calc ∑ t ∈ Finset.range T, ∫ ω, ‖avgComp t ω‖ ^ 2 ∂P
        ≤ 3 * ∑ t ∈ Finset.range T, ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P +
            3 * ((4 * q ^ 2 / (1 - q ^ 2) ^ 2) *
              ∑ t ∈ Finset.range T, ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P) +
            3 * ((4 * q ^ 2 / (1 - q ^ 2) ^ 2) *
              ∑ t ∈ Finset.range T, ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P) := by
            linarith
      _ = 3 * (1 + 8 * q ^ 2 / (1 - q ^ 2) ^ 2) *
            ∑ t ∈ Finset.range T, ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P := by
            ring
  have hsrv_rec :
      ∑ t ∈ Finset.range T, ∫ ω, ‖srvErr (t + 1) ω‖ ^ 2 ∂P ≤
        (4 * q ^ 2 / (1 - q ^ 2) ^ 2) *
          ∑ t ∈ Finset.range T, ∫ ω, ‖avgComp t ω‖ ^ 2 ∂P := by
    let u : ℕ → ℝ := fun s ↦ ∫ ω, ‖srvErr s ω‖ ^ 2 ∂P
    let b : ℕ → ℝ := fun s ↦
      (4 * q ^ 2 / (1 - q ^ 2) ^ 2) * ∫ ω, ‖avgComp s ω‖ ^ 2 ∂P
    have hu0 : u 0 = 0 := by simp [u, srvErr, fedEfTwoWaySgdSeq_zero]
    have hu_nn : ∀ t, 0 ≤ u t := fun t ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hstep : ∀ t < T, u (t + 1) ≤ ((1 + q ^ 2) / 2) * u t + (1 - (1 + q ^ 2) / 2) * b t := by
      intro t ht
      have hcomp_pt : ∀ ω, ‖srvErr (t + 1) ω‖ ^ 2 ≤
          q ^ 2 * ‖avgComp t ω + srvErr t ω‖ ^ 2 := by
        intro ω
        have hsrv_eq : srvErr (t + 1) ω =
            -(C (avgComp t ω + srvErr t ω) - (avgComp t ω + srvErr t ω)) := by
          simp only [srvErr, avgComp, fedEfTwoWaySgdSeq_succ]
          abel
        rw [hsrv_eq, norm_neg]
        have hqC_sq : q_C ^ 2 ≤ q ^ 2 := sq_le_sq' (by linarith [hC.nonneg]) hqC
        exact (hC.norm_sub_sq_le _).trans (mul_le_mul_of_nonneg_right hqC_sq (sq_nonneg _))
      have hcomp_int :
          ∫ ω, ‖srvErr (t + 1) ω‖ ^ 2 ∂P ≤
            q ^ 2 * ∫ ω, ‖avgComp t ω + srvErr t ω‖ ^ 2 ∂P := by
        have hl_int : Integrable (fun ω ↦ ‖srvErr (t + 1) ω‖ ^ 2) P :=
          integrable_norm_sq_of_memLp'' (hmem_srv (t + 1) ht)
        have hr_int : Integrable (fun ω ↦ q ^ 2 * ‖avgComp t ω + srvErr t ω‖ ^ 2) P :=
          (integrable_norm_sq_of_memLp''
            ((hmem_comp t ht).add (hmem_srv t ht.le))).const_mul (q ^ 2)
        exact (integral_mono hl_int hr_int hcomp_pt).trans_eq (integral_const_mul _ _)
      have hcoeff_b : (1 - (1 + q ^ 2) / 2) * b t =
          (2 * q ^ 2 / (1 - q ^ 2)) * ∫ ω, ‖avgComp t ω‖ ^ 2 ∂P := by
        dsimp only [b]
        field_simp [h1q2.ne']
        ring
      rw [hcoeff_b]
      rcases hq0.eq_or_lt with hq_zero | hq_pos
      · have hut_nn : 0 ≤ u t := hu_nn t
        have hc_nn : 0 ≤ ∫ ω, ‖avgComp t ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
        rw [← hq_zero] at hcomp_int
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hcomp_int
        have hc1 : 0 ≤ ((1 + q ^ 2) / 2) * u t := by positivity
        have hc2 : 0 ≤ (2 * q ^ 2 / (1 - q ^ 2)) * ∫ ω, ‖avgComp t ω‖ ^ 2 ∂P := by positivity
        linarith
      · have hq2_pos : 0 < q ^ 2 := sq_pos_of_pos hq_pos
        set γ : ℝ := (1 - q ^ 2) / (2 * q ^ 2)
        have hγ : 0 < γ := by positivity
        have hu_int : Integrable (fun ω ↦ ‖srvErr t ω‖ ^ 2) P :=
          integrable_norm_sq_of_memLp'' (hmem_srv t ht.le)
        have hd_int : Integrable (fun ω ↦ ‖avgComp t ω‖ ^ 2) P :=
          integrable_norm_sq_of_memLp'' (hmem_comp t ht)
        have hsum_int : Integrable (fun ω ↦ ‖avgComp t ω + srvErr t ω‖ ^ 2) P :=
          integrable_norm_sq_of_memLp'' ((hmem_comp t ht).add (hmem_srv t ht.le))
        have hrhs_int : Integrable (fun ω ↦
            (1 + γ) * ‖srvErr t ω‖ ^ 2 + (1 + γ⁻¹) * ‖avgComp t ω‖ ^ 2) P :=
          (hu_int.const_mul (1 + γ)).add (hd_int.const_mul (1 + γ⁻¹))
        have hy_int : ∫ ω, ‖avgComp t ω + srvErr t ω‖ ^ 2 ∂P ≤
            (1 + γ) * u t + (1 + γ⁻¹) * ∫ ω, ‖avgComp t ω‖ ^ 2 ∂P := by
          refine (integral_mono hsum_int hrhs_int fun ω ↦ ?_).trans_eq ?_
          · rw [add_comm (avgComp t ω) (srvErr t ω)]
            exact norm_add_smul_sq_le'' (srvErr t ω) (avgComp t ω) hγ
          · rw [integral_add (hu_int.const_mul (1 + γ)) (hd_int.const_mul (1 + γ⁻¹)),
              integral_const_mul, integral_const_mul]
        have hmul := mul_le_mul_of_nonneg_left hy_int hq2_pos.le
        have hc1 : q ^ 2 * (1 + γ) = (1 + q ^ 2) / 2 := by
          dsimp only [γ]
          field_simp [hq2_pos.ne']
          ring
        have hc2 : q ^ 2 * (1 + γ⁻¹) ≤ 2 * q ^ 2 / (1 - q ^ 2) := by
          have hid : q ^ 2 * (1 + γ⁻¹) = q ^ 2 * (1 + q ^ 2) / (1 - q ^ 2) := by
            dsimp only [γ]
            field_simp [hq2_pos.ne', h1q2.ne']
            ring
          rw [hid, div_le_div_iff_of_pos_right h1q2]
          nlinarith
        have hd_nn : 0 ≤ ∫ ω, ‖avgComp t ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
        have hut_nn : 0 ≤ u t := hu_nn t
        nlinarith
    have hβ0 : 0 ≤ (1 + q ^ 2) / 2 := by positivity
    have hβ1 : (1 + q ^ 2) / 2 < 1 := by linarith [show q ^ 2 < 1 by nlinarith]
    have hsum_rec := sum_convex_recurrence_le hβ0 hβ1 hu0 hu_nn T hstep
    refine hsum_rec.trans_eq ?_
    dsimp only [b]
    rw [← Finset.mul_sum]
  have hsrv_shift :
      ∑ t ∈ Finset.range T, ∫ ω, ‖srvErr t ω‖ ^ 2 ∂P ≤
        ∑ t ∈ Finset.range T, ∫ ω, ‖srvErr (t + 1) ω‖ ^ 2 ∂P := by
    have h0 : ∫ ω, ‖srvErr 0 ω‖ ^ 2 ∂P = 0 := by simp [srvErr, fedEfTwoWaySgdSeq_zero]
    have hT_nn : 0 ≤ ∫ ω, ‖srvErr T ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have h1 : ∑ t ∈ Finset.range T, ∫ ω, ‖srvErr t ω‖ ^ 2 ∂P +
          ∫ ω, ‖srvErr T ω‖ ^ 2 ∂P =
        ∫ ω, ‖srvErr 0 ω‖ ^ 2 ∂P +
          ∑ t ∈ Finset.range T, ∫ ω, ‖srvErr (t + 1) ω‖ ^ 2 ∂P := by
      rw [← Finset.sum_range_succ, Finset.sum_range_succ']
      ring
    linarith
  have hsrv_le :
      ∑ t ∈ Finset.range T, ∫ ω, ‖srvErr t ω‖ ^ 2 ∂P ≤
        (12 * q ^ 2 / (1 - q ^ 2) ^ 2) * (1 + 8 * q ^ 2 / (1 - q ^ 2) ^ 2) *
          ∑ t ∈ Finset.range T, ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P := by
    have hc_nn : 0 ≤ 4 * q ^ 2 / (1 - q ^ 2) ^ 2 := by positivity
    refine (hsrv_shift.trans (hsrv_rec.trans
      (mul_le_mul_of_nonneg_left havgComp_sum hc_nn))).trans_eq ?_
    ring
  have hdiff_round : ∀ t < T,
      ∫ ω, ‖θ t ω - x t ω‖ ^ 2 ∂P ≤
        2 * η ^ 2 * ∫ ω, ‖srvErr t ω‖ ^ 2 ∂P +
          2 * η ^ 2 * ∫ ω, ‖avgClient t ω‖ ^ 2 ∂P := by
    intro t ht
    have hsub_eq : ∀ ω, θ t ω - x t ω = η • (srvErr t ω + avgClient t ω) := by
      intro ω
      dsimp only [θ, x, srvErr, avgClient]
      rw [fedEfTwoWayVirtual_def, fedEfTwoWayTilde_def]
      module
    have hpt_le : ∀ ω, ‖θ t ω - x t ω‖ ^ 2 ≤
        2 * η ^ 2 * ‖srvErr t ω‖ ^ 2 + 2 * η ^ 2 * ‖avgClient t ω‖ ^ 2 := by
      intro ω
      rw [hsub_eq ω, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have h2 := norm_add_sq_le_two_conv (srvErr t ω) (avgClient t ω)
      nlinarith [sq_nonneg η]
    have hth_lp := (memLp_fedEfTwoWaySgdSeq θ₀ hC_meas hC g hvar hT t ht.le).1
    have hx_lp : MemLp (x t) 2 P := by
      have hfun : x t = fun ω ↦
          ((fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).theta - η • srvErr t ω) -
            η • avgClient t ω := by
        ext ω
        dsimp only [x, srvErr, avgClient]
        rw [fedEfTwoWayVirtual_def, fedEfTwoWayTilde_def]
      rw [hfun]
      exact (hth_lp.sub ((hmem_srv t ht.le).const_smul η)).sub ((hmem_client t ht.le).const_smul η)
    have hint_l : Integrable (fun ω ↦ ‖θ t ω - x t ω‖ ^ 2) P :=
      integrable_norm_sq_of_memLp'' (hth_lp.sub hx_lp)
    have hint_1 : Integrable (fun ω ↦ 2 * η ^ 2 * ‖srvErr t ω‖ ^ 2) P :=
      (integrable_norm_sq_of_memLp'' (hmem_srv t ht.le)).const_mul _
    have hint_2 : Integrable (fun ω ↦ 2 * η ^ 2 * ‖avgClient t ω‖ ^ 2) P :=
      (integrable_norm_sq_of_memLp'' (hmem_client t ht.le)).const_mul _
    have h12 := integral_add hint_1 hint_2
    simp only [integral_const_mul] at h12
    exact (integral_mono hint_l (hint_1.add hint_2) hpt_le).trans_eq h12
  have hsum_diff := Finset.sum_le_sum fun t ht ↦ hdiff_round t (Finset.mem_range.mp ht)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_diff
  have hcomb :
      2 * η ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, ‖srvErr t ω‖ ^ 2 ∂P +
        2 * η ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, ‖avgClient t ω‖ ^ 2 ∂P ≤
      η ^ 2 * (32 * q ^ 2 * (1 + 4 * q ^ 2 + q ^ 4) / (1 - q ^ 2) ^ 4) *
        ∑ t ∈ Finset.range T, ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P := by
    have h2η : 0 ≤ 2 * η ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hsrv_le h2η
    have h2 := mul_le_mul_of_nonneg_left hclient_le h2η
    have hid :
        2 * η ^ 2 * ((12 * q ^ 2 / (1 - q ^ 2) ^ 2) * (1 + 8 * q ^ 2 / (1 - q ^ 2) ^ 2) *
            ∑ t ∈ Finset.range T, ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P) +
          2 * η ^ 2 * ((4 * q ^ 2 / (1 - q ^ 2) ^ 2) *
            ∑ t ∈ Finset.range T, ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P) =
        η ^ 2 * (32 * q ^ 2 * (1 + 4 * q ^ 2 + q ^ 4) / (1 - q ^ 2) ^ 4) *
          ∑ t ∈ Finset.range T, ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P := by
      field_simp [h1q2.ne']
      ring
    linarith
  exact hsum_diff.trans hcomb

/-- **Appendix `\ref{app sec:two-way}` (Non-asymptotic convergence of two-way compressed
Fed-EF-SGD)**: Under smoothness, bounded variance, compression discrepancy, and step size
$\eta_l \le \frac{1}{2 K L \max\{4, \eta (C_1 + 1)\}}$ where
$C_1 = 2 + \frac{32 q^2 (1 + 4 q^2 + q^4)}{(1 - q^2)^4}$, two-way compressed Fed-EF-SGD
(`fedEfTwoWaySgdSeq`) satisfies the same convergence bound structure as Theorem 2. -/
theorem fedEfTwoWaySgd_convergence {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_C q_A q : ℝ}
    (hC_meas : Measurable C) (hC : IsDeviateCompressor C q_C)
    (hsmooth : IsSmoothClients L f gradF)
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {T K : ℕ} (hT : 1 ≤ T) (hK : 1 ≤ K) (hn : 1 ≤ n) {η η_l σ σ_g : ℝ}
    (hvar : HasBoundedVariance P ℱ gradF g
      (fun t ω ↦ (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).theta) T K η_l σ σ_g)
    (hη_pos : 0 < η) (hη_l_pos : 0 < η_l)
    (hdisc : HasCompressionDiscrepancy P C
      (fun t i ω ↦
        localDelta (fun ω' ↦ (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i ω)
      (fun t i ω ↦ (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).clientErr i) T q_A)
    (hqC : q_C ≤ q) (hqA : q_A ≤ q) (hq1 : q < 1)
    (hstep : 2 * (K : ℝ) * L *
      max 4 (η * (2 + 32 * q ^ 2 * (1 + 4 * q ^ 2 + q ^ 4) / (1 - q ^ 2) ^ 4 + 1)) * η_l ≤ 1)
    {θStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (clientAvgObj f) Set.univ θStar) :
    let C₁ : ℝ := 2 + 32 * q ^ 2 * (1 + 4 * q ^ 2 + q ^ 4) / (1 - q ^ 2) ^ 4
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖clientAvgGrad gradF ((fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).theta)‖ ^ 2 ∂P ≤
      16 * ((∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar) /
          (η * η_l * (T : ℝ) * (K : ℝ)) +
        (2 * η * η_l * C₁ * L / (n : ℝ)) * σ ^ 2 +
        10 * η * η_l ^ 3 * C₁ * (K : ℝ) ^ 2 * L ^ 3 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
        (5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)) := by
  intro C₁
  have h1q2 : 0 < 1 - q ^ 2 := sub_pos.mpr (by nlinarith [hC.nonneg.trans hqC])
  let θ : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦
    (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).theta
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fedEfTwoWayVirtual θ₀ C g K η η_l
  let u : ℝ := Real.sqrt (32 * q ^ 2 * (1 + 4 * q ^ 2 + q ^ 4)) / (1 - q ^ 2) ^ 2
  have hu_nonneg : 0 ≤ u := by positivity
  have hu_sq : u ^ 2 = 32 * q ^ 2 * (1 + 4 * q ^ 2 + q ^ 4) / (1 - q ^ 2) ^ 4 := by
    dsimp only [u]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    ring
  have hx_lp : ∀ t ≤ T, MemLp (x t) 2 P := by
    intro t ht
    obtain ⟨hth, hclient, hserver⟩ := memLp_fedEfTwoWaySgdSeq θ₀ hC_meas hC g hvar hT t ht
    have hfun : x t = fun ω ↦
        (θ t ω - η • (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).serverErr) -
          η • ((n : ℝ)⁻¹ • ∑ i : Fin n,
            (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).clientErr i) := by
      funext ω
      dsimp only [x]
      rw [fedEfTwoWayVirtual_def, fedEfTwoWayTilde_def]
    rw [hfun]
    exact (hth.sub (hserver.const_smul η)).sub
      ((memLp_finsetSum'' Finset.univ fun i _ ↦ hclient i).const_smul (n : ℝ)⁻¹ |>.const_smul η)
  have herr_sum : ∑ t ∈ Finset.range T, ∫ ω, ‖θ t ω - x t ω‖ ^ 2 ∂P ≤
      η ^ 2 * u ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P := by
    rw [hu_sq]
    exact sum_twoWay_virtual_diff_sq_le θ₀ hC_meas hC g hT hvar hdisc hqC hqA hq1
  have hstep' : 2 * (K : ℝ) * L * max 4 (η * (2 + u ^ 2 + 1)) * η_l ≤ 1 := by
    simpa only [hu_sq] using hstep
  have hvirt := virtual_sgd_convergence θ x g hT hK hn hvar hsmooth hη_pos hη_l_pos hu_nonneg
    (fun ω ↦ fedEfTwoWayVirtual_zero θ₀ C g K η η_l ω)
    (fun t _ ω ↦ fedEfTwoWayVirtual_succ θ₀ C g K η η_l t ω)
    hx_lp herr_sum hstep' hmin
  simpa only [θ, fedEfTwoWaySgdSeq_zero, hu_sq] using hvirt

/-- **Appendix `\ref{app sec:two-way}` (Tuned step-size asymptotic rate of two-way compressed
Fed-EF-SGD)**: Choosing $\eta = \sqrt{K n}$ and
$\eta_l = \frac{1}{2 K L \sqrt{T} \max\{4, C_1 + 1\}}$
with $C_1 = 2 + \frac{32 q^2 (1 + 4 q^2 + q^4)}{(1 - q^2)^4}$ in the linear-speedup regime
$T \ge K n$ yields the exact same $O(1 / \sqrt{T K n})$ linear speedup in $n$ and
$O(1 / (T K) + \sqrt{n} / (T^{3/2} \sqrt{K}))$ heterogeneity/drift rate as one-way
Fed-EF-SGD (`fedEfSgd_coro_rate`). -/
theorem fedEfTwoWaySgd_coro_rate {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_C q_A q : ℝ}
    (hC_meas : Measurable C) (hC : IsDeviateCompressor C q_C)
    (hsmooth : IsSmoothClients L f gradF) (hL_pos : 0 < L)
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {T K : ℕ} (hT : 1 ≤ T) (hK : 1 ≤ K) (hn : 1 ≤ n) (hKn_T : K * n ≤ T) {σ σ_g : ℝ}
    (hqC : q_C ≤ q) (hqA : q_A ≤ q) (hq1 : q < 1)
    {θStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (clientAvgObj f) Set.univ θStar)
    (hvar : let C₁ : ℝ := 2 + 32 * q ^ 2 * (1 + 4 * q ^ 2 + q ^ 4) / (1 - q ^ 2) ^ 4
      let η : ℝ := Real.sqrt ((K : ℝ) * (n : ℝ))
      let η_l : ℝ :=
        1 / (2 * (K : ℝ) * L * Real.sqrt T * max 4 (C₁ + 1))
      HasBoundedVariance P ℱ gradF g
        (fun t ω ↦ (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).theta) T K η_l σ σ_g)
    (hdisc : let C₁ : ℝ := 2 + 32 * q ^ 2 * (1 + 4 * q ^ 2 + q ^ 4) / (1 - q ^ 2) ^ 4
      let η : ℝ := Real.sqrt ((K : ℝ) * (n : ℝ))
      let η_l : ℝ :=
        1 / (2 * (K : ℝ) * L * Real.sqrt T * max 4 (C₁ + 1))
      HasCompressionDiscrepancy P C
        (fun t i ω ↦
          localDelta (fun ω' ↦ (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i ω)
        (fun t i ω ↦ (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).clientErr i) T q_A) :
    let C₁ : ℝ := 2 + 32 * q ^ 2 * (1 + 4 * q ^ 2 + q ^ 4) / (1 - q ^ 2) ^ 4
    let η : ℝ := Real.sqrt ((K : ℝ) * (n : ℝ))
    let η_l : ℝ :=
      1 / (2 * (K : ℝ) * L * Real.sqrt T * max 4 (C₁ + 1))
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖clientAvgGrad gradF ((fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).theta)‖ ^ 2 ∂P ≤
      16 * ((2 * L * max 4 (C₁ + 1) *
          (∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar)) /
            Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ)) +
          (1 / Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ))) * σ ^ 2 +
          (1 / ((T : ℝ) * (K : ℝ)) + Real.sqrt n / ((T : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt K)) *
            (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)) := by
  intro C₁ η η_l
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hT_ge1 : (1 : ℝ) ≤ Real.sqrt T := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hT)
  have hC1_nn : 0 ≤ C₁ := by positivity
  have hmax_pos : 0 < max 4 (C₁ + 1) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (mul_pos hK_pos hn_pos)
  have hη_l_pos : 0 < η_l := by positivity
  have hη_le_T : η ≤ Real.sqrt T := Real.sqrt_le_sqrt (by exact_mod_cast hKn_T)
  have hstep : 2 * (K : ℝ) * L * max 4 (η * (C₁ + 1)) * η_l ≤ 1 := by
    rcases le_total 4 (η * (C₁ + 1)) with h4 | h4
    · rw [max_eq_right h4]
      have heq : 2 * (K : ℝ) * L * (η * (C₁ + 1)) * η_l =
          (η / Real.sqrt T) * ((C₁ + 1) / max 4 (C₁ + 1)) := by
        dsimp only [η_l]
        field_simp [hK_pos.ne', hL_pos.ne', (Real.sqrt_pos.mpr hT_pos).ne', hmax_pos.ne']
      rw [heq]
      have h1 : η / Real.sqrt T ≤ 1 := (div_le_one (Real.sqrt_pos.mpr hT_pos)).mpr hη_le_T
      have h2 : (C₁ + 1) / max 4 (C₁ + 1) ≤ 1 := (div_le_one hmax_pos).mpr (le_max_right _ _)
      nlinarith only [h1, h2, show 0 ≤ η / Real.sqrt T by positivity,
        show 0 ≤ (C₁ + 1) / max 4 (C₁ + 1) by positivity]
    · rw [max_eq_left h4]
      have heq : 2 * (K : ℝ) * L * 4 * η_l = (1 / Real.sqrt T) * (4 / max 4 (C₁ + 1)) := by
        dsimp only [η_l]
        field_simp [hK_pos.ne', hL_pos.ne', (Real.sqrt_pos.mpr hT_pos).ne', hmax_pos.ne']
      rw [heq]
      have h1 : 1 / Real.sqrt T ≤ 1 := div_le_one_of_le₀ hT_ge1 (Real.sqrt_nonneg _)
      have h2 : 4 / max 4 (C₁ + 1) ≤ 1 := (div_le_one hmax_pos).mpr (le_max_left _ _)
      nlinarith only [h1, h2, show 0 ≤ 1 / Real.sqrt T by positivity,
        show 0 ≤ 4 / max 4 (C₁ + 1) by positivity]
  have hthm := fedEfTwoWaySgd_convergence θ₀ hC_meas hC hsmooth g hT hK hn hvar hη_pos hη_l_pos
    hdisc hqC hqA hq1 hstep hmin
  have hσ := hvar.1
  have hσg := hvar.2.1
  have hinit : (∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar) /
      (η * η_l * (T : ℝ) * (K : ℝ)) =
      (2 * L * max 4 (C₁ + 1) *
        (∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar)) /
          Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ)) := by
    have hsqrt_T : (T : ℝ) = Real.sqrt T * Real.sqrt T := (Real.mul_self_sqrt hT_pos.le).symm
    have hsqrt_TKn : Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ)) = Real.sqrt T * η := by
      dsimp only [η]
      rw [mul_assoc, Real.sqrt_mul hT_pos.le]
    dsimp only [η_l]
    rw [hsqrt_TKn]
    nth_rw 2 [hsqrt_T]
    field_simp [hK_pos.ne', hL_pos.ne', (Real.sqrt_pos.mpr hT_pos).ne', hmax_pos.ne', hη_pos.ne']
  have hvar_term : (2 * η * η_l * C₁ * L / (n : ℝ)) * σ ^ 2 ≤
      (1 / Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ))) * σ ^ 2 := by
    have hC1_le : C₁ ≤ max 4 (C₁ + 1) :=
      (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
    have hsqrt_Kn : η = Real.sqrt K * Real.sqrt n := Real.sqrt_mul hK_pos.le (n : ℝ)
    have hsqrt_TKn : Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ)) =
        Real.sqrt T * Real.sqrt K * Real.sqrt n := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hT_pos.le]
    have hsqn : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_pos.le
    have hsqK : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK_pos.le
    have heq : 2 * η * η_l * C₁ * L / (n : ℝ) =
        (C₁ / max 4 (C₁ + 1)) / Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ)) := by
      dsimp only [η_l]
      rw [hsqrt_TKn, hsqrt_Kn]
      field_simp [hK_pos.ne', hL_pos.ne', (Real.sqrt_pos.mpr hT_pos).ne',
        (Real.sqrt_pos.mpr hK_pos).ne', (Real.sqrt_pos.mpr hn_pos).ne', hmax_pos.ne']
      rw [hsqK, hsqn]
      ring
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg σ)
    rw [heq]
    exact div_le_div_of_nonneg_right ((div_le_one hmax_pos).mpr hC1_le) (Real.sqrt_nonneg _)
  have hη_l_8 : η_l ≤ 1 / (8 * (K : ℝ) * L * Real.sqrt T) := by
    dsimp only [η_l]
    have hden : 8 * (K : ℝ) * L * Real.sqrt T ≤
        2 * (K : ℝ) * L * Real.sqrt T * max 4 (C₁ + 1) := by
      calc 8 * (K : ℝ) * L * Real.sqrt T
          = (2 * (K : ℝ) * L * Real.sqrt T) * 4 := by ring
        _ ≤ (2 * (K : ℝ) * L * Real.sqrt T) * max 4 (C₁ + 1) :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    exact one_div_le_one_div_of_le (by positivity) hden
  have hsq_ηl : η_l ^ 2 ≤ (1 / (8 * (K : ℝ) * L * Real.sqrt T)) ^ 2 :=
    pow_le_pow_left₀ hη_l_pos.le hη_l_8 2
  have hdrift1 : (5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 ≤ 1 / ((T : ℝ) * (K : ℝ)) := by
    have hcalc : (5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 ≤
        (5 / 2 : ℝ) * (1 / (8 * (K : ℝ) * L * Real.sqrt T)) ^ 2 * (K : ℝ) * L ^ 2 := by
      gcongr
    have heq : (5 / 2 : ℝ) * (1 / (8 * (K : ℝ) * L * Real.sqrt T)) ^ 2 * (K : ℝ) * L ^ 2 =
        (5 / 128 : ℝ) * (1 / ((T : ℝ) * (K : ℝ))) := by
      have hsqT : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT_pos.le
      field_simp [hK_pos.ne', hL_pos.ne', (Real.sqrt_pos.mpr hT_pos).ne']
      rw [hsqT]
      ring
    calc (5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2
        ≤ (5 / 2 : ℝ) * (1 / (8 * (K : ℝ) * L * Real.sqrt T)) ^ 2 * (K : ℝ) * L ^ 2 := hcalc
      _ = (5 / 128 : ℝ) * (1 / ((T : ℝ) * (K : ℝ))) := heq
      _ ≤ 1 * (1 / ((T : ℝ) * (K : ℝ))) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 1 / ((T : ℝ) * (K : ℝ)) := one_mul _
  have hdrift2 : 10 * η * η_l ^ 3 * C₁ * (K : ℝ) ^ 2 * L ^ 3 ≤
      Real.sqrt n / ((T : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt K) := by
    have h1 : η * η_l * C₁ * L ≤ η / (2 * (K : ℝ) * Real.sqrt T) := by
      dsimp only [η_l]
      have heq : η * (1 / (2 * (K : ℝ) * L * Real.sqrt T * max 4 (C₁ + 1))) * C₁ * L =
          (C₁ / max 4 (C₁ + 1)) * (η / (2 * (K : ℝ) * Real.sqrt T)) := by
        field_simp [hK_pos.ne', hL_pos.ne', (Real.sqrt_pos.mpr hT_pos).ne', hmax_pos.ne']
      have hle : C₁ / max 4 (C₁ + 1) ≤ 1 :=
        (div_le_one hmax_pos).mpr ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))
      calc η * η_l * C₁ * L
          = (C₁ / max 4 (C₁ + 1)) * (η / (2 * (K : ℝ) * Real.sqrt T)) := heq
        _ ≤ 1 * (η / (2 * (K : ℝ) * Real.sqrt T)) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = η / (2 * (K : ℝ) * Real.sqrt T) := one_mul _
    have hmul : 10 * η * η_l ^ 3 * C₁ * (K : ℝ) ^ 2 * L ^ 3 ≤
        10 * (η / (2 * (K : ℝ) * Real.sqrt T)) *
          (1 / (8 * (K : ℝ) * L * Real.sqrt T)) ^ 2 * (K : ℝ) ^ 2 * L ^ 2 := by
      have hid : 10 * η * η_l ^ 3 * C₁ * (K : ℝ) ^ 2 * L ^ 3 =
          10 * (η * η_l * C₁ * L) * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 := by ring
      rw [hid]
      gcongr
    have hT32 : (T : ℝ) ^ (3 / 2 : ℝ) = (T : ℝ) * Real.sqrt T := by
      have hsplit : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
      rw [hsplit, Real.rpow_add hT_pos, Real.rpow_one, Real.sqrt_eq_rpow]
    have heq : 10 * (η / (2 * (K : ℝ) * Real.sqrt T)) *
        (1 / (8 * (K : ℝ) * L * Real.sqrt T)) ^ 2 * (K : ℝ) ^ 2 * L ^ 2 =
        (5 / 64 : ℝ) * (Real.sqrt n / ((T : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt K)) := by
      have hsqrt_Kn : η = Real.sqrt K * Real.sqrt n := Real.sqrt_mul hK_pos.le (n : ℝ)
      have hsqK : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK_pos.le
      have hsqT : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT_pos.le
      rw [hT32, hsqrt_Kn]
      field_simp [hK_pos.ne', hL_pos.ne', (Real.sqrt_pos.mpr hT_pos).ne',
        (Real.sqrt_pos.mpr hK_pos).ne']
      rw [hsqT, hsqK]
      ring
    calc 10 * η * η_l ^ 3 * C₁ * (K : ℝ) ^ 2 * L ^ 3
        ≤ _ := hmul
      _ = (5 / 64 : ℝ) * (Real.sqrt n / ((T : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt K)) := heq
      _ ≤ 1 * (Real.sqrt n / ((T : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt K)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = Real.sqrt n / ((T : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt K) := one_mul _
  have hdrift_sum :
      10 * η * η_l ^ 3 * C₁ * (K : ℝ) ^ 2 * L ^ 3 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
        (5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) ≤
      (1 / ((T : ℝ) * (K : ℝ)) + Real.sqrt n / ((T : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt K)) *
        (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) := by
    have hid :
        10 * η * η_l ^ 3 * C₁ * (K : ℝ) ^ 2 * L ^ 3 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
          (5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) =
        ((5 / 2 : ℝ) * η_l ^ 2 * (K : ℝ) * L ^ 2 +
          10 * η * η_l ^ 3 * C₁ * (K : ℝ) ^ 2 * L ^ 3) *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) := by
      ring
    rw [hid]
    exact mul_le_mul_of_nonneg_right (add_le_add hdrift1 hdrift2) (by positivity)
  refine hthm.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [hinit]
  linarith [hvar_term, hdrift_sum]

end TwoWayCompression

/-! ### Two-way compression errata witnesses -/

section TwoWayErrataWitnesses

private noncomputable def twVec1 (a : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ a

private lemma norm_twVec1 (a : ℝ) : ‖twVec1 a‖ = |a| := by
  rw [EuclideanSpace.norm_eq]
  simp [twVec1, Real.sqrt_sq_eq_abs]

private noncomputable def twDriftObj (S : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun i θ ↦ if i = 0 then S * θ 0 + (min (θ 0) 0) ^ 2 / 2 else -(S - 2) * θ 0

private noncomputable def twDriftGrad (S : ℝ) :
    Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun i θ ↦ if i = 0 then twVec1 (S + min (θ 0) 0) else twVec1 (-(S - 2))

private noncomputable def twDriftOracle (S : ℝ) :
    ℕ → Fin 2 → ℕ → Unit → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun _ i _ _ θ ↦ twDriftGrad S i θ

private lemma avg_twDriftGrad_zero (S : ℝ) : clientAvgGrad (twDriftGrad S) 0 = twVec1 1 := by
  ext j
  fin_cases j
  simp only [clientAvgGrad_def, Fin.sum_univ_two, Fin.isValue, twDriftGrad, ↓reduceIte,
    show (1 : Fin 2) ≠ 0 by decide, PiLp.zero_apply, min_self, add_zero, twVec1,
    PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

private lemma tw_min_zero_sq_half_hasDerivAt (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (min y 0) ^ 2 / 2) (min x 0) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hfun : (fun y : ℝ ↦ (min y 0) ^ 2 / 2) =ᶠ[𝓝 x] fun y : ℝ ↦ y ^ 2 / 2 := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [min_eq_left (le_of_lt hy)]
    have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
      simpa using (hasDerivAt_pow 2 x).div_const (2 : ℝ)
    rw [min_eq_left hx.le]
    exact hd.congr_of_eventuallyEq hfun
  · rw [min_self, hasDerivAt_iff_tendsto_slope]
    have hbound : ∀ t : ℝ, ‖slope (fun y : ℝ ↦ (min y 0) ^ 2 / 2) 0 t‖ ≤ |t| / 2 := by
      intro t
      rw [slope_def_field, min_self, zero_pow two_ne_zero, zero_div, sub_zero,
        div_div, Real.norm_eq_abs, abs_div, abs_sq, abs_mul, abs_two]
      rcases le_total t 0 with ht | ht
      · by_cases h0 : t = 0
        · simp [h0]
        · have ht_neg : t < 0 := lt_of_le_of_ne ht h0
          rw [min_eq_left ht, sub_zero, abs_of_neg ht_neg]
          have heq : t ^ 2 / (2 * -t) = -t / 2 := by field_simp [h0]
          exact heq.le
      · rw [min_eq_right ht, zero_pow two_ne_zero, zero_div]
        positivity
    have hzero : Tendsto (fun t : ℝ ↦ |t| / 2) (𝓝[≠] 0) (𝓝 0) := by
      simpa using
        ((continuous_abs.div_const 2).continuousWithinAt (s := {0}ᶜ) (x := (0 : ℝ))).tendsto
    exact squeeze_zero_norm hbound hzero
  · have hfun : (fun y : ℝ ↦ (min y 0) ^ 2 / 2) =ᶠ[𝓝 x] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [min_eq_right (le_of_lt hy), zero_pow two_ne_zero, zero_div]
    rw [min_eq_right hx.le]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hfun

private lemma tw_hinge_quad_hasLipschitzGrad (S : ℝ) :
    TauCeti.HasLipschitzGrad 1
      (fun θ : EuclideanSpace ℝ (Fin 1) ↦ S * θ 0 + (min (θ 0) 0) ^ 2 / 2)
      (fun θ : EuclideanSpace ℝ (Fin 1) ↦ twVec1 (S + min (θ 0) 0)) := by
  refine ⟨zero_le_one, fun θ ↦ ?_, fun θ₁ θ₂ ↦ ?_⟩
  · have hcoord : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) θ :=
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
    have hd1 := hcoord.const_smul S
    have hd2 := HasDerivAt.comp_hasFDerivAt θ (tw_min_zero_sq_half_hasDerivAt (θ 0)) hcoord
    refine (hd1.add hd2).congr_fderiv ?_
    ext v
    simp [innerSL_apply_apply, PiLp.inner_apply, twVec1, mul_comm, add_mul]
  · have hsub :
        twVec1 (S + min (θ₁ 0) 0) - twVec1 (S + min (θ₂ 0) 0) =
          twVec1 (min (θ₁ 0) 0 - min (θ₂ 0) 0) := by
      ext j
      fin_cases j
      simp [twVec1]
    rw [hsub, norm_twVec1, one_mul]
    have hmin_lip : |min (θ₁ 0) 0 - min (θ₂ 0) 0| ≤ |θ₁ 0 - θ₂ 0| := by
      rcases le_total (θ₁ 0) 0 with h1 | h1 <;> rcases le_total (θ₂ 0) 0 with h2 | h2
      · rw [min_eq_left h1, min_eq_left h2]
      · rw [min_eq_left h1, min_eq_right h2, sub_zero, abs_of_nonpos h1,
          abs_of_nonpos (by linarith)]
        linarith
      · rw [min_eq_right h1, min_eq_left h2, zero_sub, abs_neg, abs_of_nonpos h2,
          abs_of_nonneg (by linarith)]
        linarith
      · rw [min_eq_right h1, min_eq_right h2, sub_self, abs_zero]
        exact abs_nonneg _
    exact hmin_lip.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (θ₁ - θ₂) 0)

private lemma tw_linear_hasLipschitzGrad (a : ℝ) :
    TauCeti.HasLipschitzGrad 1
      (fun θ : EuclideanSpace ℝ (Fin 1) ↦ a * θ 0)
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ twVec1 a) := by
  refine ⟨zero_le_one, fun θ ↦ ?_, fun _ _ ↦ by simp⟩
  have hcoord : HasFDerivAt (EuclideanSpace.proj (0 : Fin 1))
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) θ :=
    ContinuousLinearMap.hasFDerivAt _
  refine (hcoord.const_smul a).congr_fderiv ?_
  ext v
  simp [innerSL_apply_apply, PiLp.inner_apply, twVec1, mul_comm]

private lemma tw_stationary_drift_setup {S η_l : ℝ} (hS : S = 4 / η_l)
    (hη_l_pos : 0 < η_l) (hη_l_lt : η_l < 4) :
    let θ₀ : Unit → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let θStar : EuclideanSpace ℝ (Fin 1) := twVec1 (-2)
    let P : Measure Unit := Measure.dirac ()
    let ℱ : Filtration ℕ (⊤ : MeasurableSpace Unit) :=
      { seq := fun _ ↦ ⊤, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ le_rfl }
    IsSmoothClients 1 (twDriftObj S) (twDriftGrad S) ∧
      IsMinOn (clientAvgObj (twDriftObj S)) Set.univ θStar ∧
      clientAvgObj (twDriftObj S) (θ₀ ()) - clientAvgObj (twDriftObj S) θStar = 1 ∧
      ∀ η : ℝ,
        (∀ t : ℕ, fedEfTwoWaySgdSeq θ₀ id (twDriftOracle S) 2 η η_l t () =
          ⟨0, fun _ ↦ 0, 0⟩) ∧
        (∀ T : ℕ, HasBoundedVariance P ℱ (twDriftGrad S) (twDriftOracle S)
          (fun t ω ↦ (fedEfTwoWaySgdSeq θ₀ id (twDriftOracle S) 2 η η_l t ω).theta)
          T 2 η_l 0 (S - 1)) ∧
        (∀ T : ℕ, HasCompressionDiscrepancy P id
          (fun t i ω ↦
            localDelta (fun ω' ↦
              (fedEfTwoWaySgdSeq θ₀ id (twDriftOracle S) 2 η η_l t ω').theta)
              (twDriftOracle S) t η_l 2 i ω)
          (fun t i ω ↦
            (fedEfTwoWaySgdSeq θ₀ id (twDriftOracle S) 2 η η_l t ω).clientErr i) T 0) := by
  intro θ₀ θStar P ℱ
  have hS_ge1 : 1 ≤ S := by rw [hS]; exact (one_le_div hη_l_pos).mpr hη_l_lt.le
  have hsmooth : IsSmoothClients 1 (twDriftObj S) (twDriftGrad S) := by
    refine ⟨zero_le_one, fun i ↦ ?_⟩
    fin_cases i
    · exact tw_hinge_quad_hasLipschitzGrad S
    · exact tw_linear_hasLipschitzGrad (-(S - 2))
  have hstar_val : clientAvgObj (twDriftObj S) θStar = -1 := by
    simp only [clientAvgObj_def, Fin.sum_univ_two, Fin.isValue, twDriftObj, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, θStar, twVec1]
    rw [min_eq_left (by norm_num : (-2 : ℝ) ≤ 0)]
    ring
  have hmin : IsMinOn (clientAvgObj (twDriftObj S)) Set.univ θStar := by
    intro x _
    change clientAvgObj (twDriftObj S) θStar ≤ clientAvgObj (twDriftObj S) x
    have hx_val : clientAvgObj (twDriftObj S) x = x 0 + (min (x 0) 0) ^ 2 / 4 := by
      simp only [clientAvgObj_def, Fin.sum_univ_two, Fin.isValue, twDriftObj, ↓reduceIte,
        show (1 : Fin 2) ≠ 0 by decide]
      ring
    rw [hstar_val, hx_val]
    rcases le_total (x 0) 0 with hx0 | hx0
    · rw [min_eq_left hx0]; nlinarith [sq_nonneg (x 0 + 2)]
    · rw [min_eq_right hx0]; linarith
  have hgap : clientAvgObj (twDriftObj S) (θ₀ ()) - clientAvgObj (twDriftObj S) θStar = 1 := by
    have h0 : clientAvgObj (twDriftObj S) (θ₀ ()) = 0 := by
      simp [clientAvgObj_def, twDriftObj, θ₀]
    linarith
  refine ⟨hsmooth, hmin, hgap, fun η ↦ ?_⟩
  have htraj : ∀ t : ℕ, fedEfTwoWaySgdSeq θ₀ id (twDriftOracle S) 2 η η_l t () =
      ⟨0, fun _ ↦ 0, 0⟩ := by
    intro t
    induction t with
    | zero => simp [fedEfTwoWaySgdSeq_zero, θ₀]
    | succ t ih =>
      have hth_eq :
          (fun ω' : Unit ↦ (fedEfTwoWaySgdSeq θ₀ id (twDriftOracle S) 2 η η_l t ω').theta) =
            fun _ ↦ 0 := by
        ext ω'; cases ω'; rw [ih]
      have hclient_eq : ∀ i : Fin 2,
          (fedEfTwoWaySgdSeq θ₀ id (twDriftOracle S) 2 η η_l t ()).clientErr i = 0 :=
        fun i ↦ by rw [ih]
      have hsrv_eq :
          (fedEfTwoWaySgdSeq θ₀ id (twDriftOracle S) 2 η η_l t ()).serverErr = 0 := by
        rw [ih]
      have hΔ0 : localDelta (fun ω' ↦
          (fedEfTwoWaySgdSeq θ₀ id (twDriftOracle S) 2 η η_l t ω').theta)
          (twDriftOracle S) t η_l 2 0 () = twVec1 (η_l * (2 * S - 4)) := by
        rw [hth_eq]
        have hloc1 : localTheta (fun _ : Unit ↦ (0 : EuclideanSpace ℝ (Fin 1)))
            (twDriftOracle S) t η_l 0 1 () = twVec1 (-4) := by
          ext j; fin_cases j
          simp only [localTheta_succ, localTheta_zero, twDriftOracle, twDriftGrad, ↓reduceIte,
            PiLp.zero_apply, min_self, add_zero, PiLp.neg_apply, PiLp.smul_apply, twVec1,
            smul_eq_mul, zero_sub]
          rw [hS]; field_simp [hη_l_pos.ne']
        ext j; fin_cases j
        simp only [localDelta_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          zero_add, localGrad_def, hloc1, twDriftOracle, twDriftGrad, ↓reduceIte, localTheta_zero,
          PiLp.zero_apply, min_self, add_zero, twVec1, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
        rw [min_eq_left (by norm_num : (-4 : ℝ) ≤ 0)]
        ring
      have hΔ1 : localDelta (fun ω' ↦
          (fedEfTwoWaySgdSeq θ₀ id (twDriftOracle S) 2 η η_l t ω').theta)
          (twDriftOracle S) t η_l 2 1 () = twVec1 (-(η_l * (2 * S - 4))) := by
        rw [hth_eq]
        ext j; fin_cases j
        simp only [localDelta_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          zero_add, localGrad_def, twDriftOracle, twDriftGrad, show (1 : Fin 2) ≠ 0 by decide,
          ↓reduceIte, twVec1, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
        ring
      have hsumΔ : (∑ i : Fin 2, localDelta (fun ω' ↦
          (fedEfTwoWaySgdSeq θ₀ id (twDriftOracle S) 2 η η_l t ω').theta)
          (twDriftOracle S) t η_l 2 i ()) = 0 := by
        rw [Fin.sum_univ_two, hΔ0, hΔ1]
        ext j; fin_cases j; simp [twVec1]
      rw [fedEfTwoWaySgdSeq_succ]
      dsimp only [id_eq]
      simp_rw [hclient_eq, add_zero]
      rw [hsumΔ, smul_zero, hsrv_eq, add_zero, smul_zero]
      refine FedEfTwoWayState.ext ?_ (funext fun i ↦ ?_) ?_
      · rw [ih]; simp
      · fin_cases i <;> simp [ih]
      · simp
  have hvarT : ∀ T : ℕ, HasBoundedVariance P ℱ (twDriftGrad S) (twDriftOracle S)
      (fun t ω ↦ (fedEfTwoWaySgdSeq θ₀ id (twDriftOracle S) 2 η η_l t ω).theta)
      T 2 η_l 0 (S - 1) := by
    intro T
    refine ⟨le_rfl, by linarith, fun t _ ↦ ⟨StronglyMeasurable.of_discrete, ?_⟩,
      fun t _ i k _ ↦ ⟨StronglyMeasurable.of_discrete, ?_, ?_, ?_⟩,
      fun t _ k _ i j _ ↦ ?_, fun t _ ↦ ?_⟩
    · have hc : (fun ω ↦ (fedEfTwoWaySgdSeq θ₀ id (twDriftOracle S) 2 η η_l t ω).theta) =
          fun _ ↦ (fedEfTwoWaySgdSeq θ₀ id (twDriftOracle S) 2 η η_l t ()).theta := by
        ext ω; cases ω; rfl
      change MemLp (fun ω ↦
        (fedEfTwoWaySgdSeq θ₀ id (twDriftOracle S) 2 η η_l t ω).theta) 2 P
      rw [hc]; exact memLp_const _
    · have hc : localGrad (fun ω ↦
          (fedEfTwoWaySgdSeq θ₀ id (twDriftOracle S) 2 η η_l t ω).theta)
          (twDriftOracle S) t η_l i k = fun _ ↦ localGrad (fun ω ↦
          (fedEfTwoWaySgdSeq θ₀ id (twDriftOracle S) 2 η η_l t ω).theta)
          (twDriftOracle S) t η_l i k () := by
        ext ω; cases ω; rfl
      rw [hc]; exact memLp_const _
    · have hfn : localGrad (fun ω ↦
          (fedEfTwoWaySgdSeq θ₀ id (twDriftOracle S) 2 η η_l t ω).theta)
          (twDriftOracle S) t η_l i k =
          fun _ ↦ twDriftGrad S i (localTheta (fun ω' ↦
            (fedEfTwoWaySgdSeq θ₀ id (twDriftOracle S) 2 η η_l t ω').theta)
            (twDriftOracle S) t η_l i k ()) := by
        ext ω; cases ω; rfl
      rw [hfn]; exact Filter.EventuallyEq.of_eq (condExp_const le_rfl _)
    · simp [P, twDriftOracle]
    · simp [P, twDriftOracle]
    · have hth0 : (fedEfTwoWaySgdSeq θ₀ id (twDriftOracle S) 2 η η_l t ()).theta = 0 := by
        rw [htraj t]
      have hg0 : ‖twDriftGrad S 0 0 - clientAvgGrad (twDriftGrad S) 0‖ ^ 2 = (S - 1) ^ 2 := by
        rw [avg_twDriftGrad_zero]
        have hsub : twDriftGrad S 0 0 - twVec1 1 = twVec1 (S - 1) := by
          ext j; fin_cases j; simp [twDriftGrad, twVec1]
        rw [hsub, norm_twVec1, abs_of_nonneg (by linarith)]
      have hg1 : ‖twDriftGrad S 1 0 - clientAvgGrad (twDriftGrad S) 0‖ ^ 2 = (S - 1) ^ 2 := by
        rw [avg_twDriftGrad_zero]
        have hsub : twDriftGrad S 1 0 - twVec1 1 = twVec1 (-(S - 1)) := by
          ext j; fin_cases j; simp [twDriftGrad, twVec1]; ring
        rw [hsub, norm_twVec1, abs_neg, abs_of_nonneg (by linarith)]
      simp only [P, integral_dirac, hth0, Fin.sum_univ_two, hg0, hg1]
      ring_nf
      exact le_rfl
  have hdiscT : ∀ T : ℕ, HasCompressionDiscrepancy P id
      (fun t i ω ↦ localDelta (fun ω' ↦
        (fedEfTwoWaySgdSeq θ₀ id (twDriftOracle S) 2 η η_l t ω').theta)
        (twDriftOracle S) t η_l 2 i ω)
      (fun t i ω ↦ (fedEfTwoWaySgdSeq θ₀ id (twDriftOracle S) 2 η η_l t ω).clientErr i) T 0 :=
    fun T ↦ ⟨le_rfl, zero_lt_one, fun _ _ ↦ by simp⟩
  exact ⟨htraj, hvarT, hdiscT⟩

/-- Counterexample witnessing the download update erratum at `arxiv.tex:721`:
$\theta_{t,i}^{(1)} = \theta_{t-1,i}^{(1)} + \tilde H_t$ flips the sign of
$\theta_{t+1} = \theta_t - \eta \tilde H_t$ (`arxiv.tex:743`) and omits $\eta$. Even on the
$1$-smooth convex quadratic $f(\theta) = \frac{1}{2}\|\theta\|^2$ with $C = \mathrm{id}$,
$K = n = 1$, and exact gradients, the literal download rule violates the proof invariant
$\theta_{1,0}^{(1)} = \theta_1$ for all $\eta, \eta_l > 0$ and diverges exponentially as
$(1 + \eta_l)^t e_0$. -/
theorem exists_twoWay_download_update_mismatch :
    let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ θ ↦ ‖θ‖ ^ 2 / 2
    let gradF : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ θ ↦ θ
    let g : ℕ → Fin 1 → ℕ → Unit → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ _ _ θ ↦ θ
    let θ₀ : Unit → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 1
    let litDownloadTheta : ℝ → ℕ → EuclideanSpace ℝ (Fin 1) := fun η_l ↦
      Nat.rec (θ₀ ()) fun t prev ↦
        let Htilde := prev - localTheta (fun _ ↦ prev) g t η_l 0 1 ()
        prev + Htilde
    IsSmoothClients 1 f gradF ∧
      ∀ η η_l : ℝ, 0 < η → 0 < η_l →
        litDownloadTheta η_l 1 ≠ (fedEfTwoWaySgdSeq θ₀ id g 1 η η_l 1 ()).theta ∧
        ∀ T : ℕ, 1 ≤ T →
          (1 : ℝ) ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
            ‖clientAvgGrad gradF (litDownloadTheta η_l t)‖ ^ 2 := by
  intro f gradF g θ₀ litDownloadTheta
  refine ⟨⟨zero_le_one, fun _ ↦ TauCeti.hasLipschitzGrad_half_norm_sq⟩,
    fun η η_l hη hη_l ↦ ?_⟩
  have hformula : ∀ t : ℕ, litDownloadTheta η_l t = (1 + η_l) ^ t • θ₀ () := by
    intro t
    induction t with
    | zero => simp [litDownloadTheta]
    | succ t ih =>
      have hstep : litDownloadTheta η_l (t + 1) = (1 + η_l) • litDownloadTheta η_l t := by
        change (let Htilde := litDownloadTheta η_l t -
            localTheta (fun _ ↦ litDownloadTheta η_l t) g t η_l 0 1 ()
          litDownloadTheta η_l t + Htilde) = (1 + η_l) • litDownloadTheta η_l t
        simp only [localTheta_succ, localTheta_zero, g, sub_sub_cancel, add_smul, one_smul]
      rw [hstep, ih, smul_smul, pow_succ']
  have htrue1 : (fedEfTwoWaySgdSeq θ₀ id g 1 η η_l 1 ()).theta = (1 - η * η_l) • θ₀ () := by
    simp only [fedEfTwoWaySgdSeq_succ, fedEfTwoWaySgdSeq_zero, id_eq, localDelta_def,
      Finset.range_one, Finset.sum_singleton, localGrad_def, localTheta_zero, g,
      Fin.sum_univ_one, Nat.cast_one, inv_one, add_zero, smul_smul]
    module
  have hθ0 : ‖θ₀ ()‖ = 1 := by simp [θ₀]
  have hθ0_ne : θ₀ () ≠ 0 := by
    intro h
    rw [h, norm_zero] at hθ0
    norm_num at hθ0
  have hne : litDownloadTheta η_l 1 ≠ (fedEfTwoWaySgdSeq θ₀ id g 1 η η_l 1 ()).theta := by
    intro heq
    rw [hformula 1, htrue1, pow_one] at heq
    have hsub : (1 + η_l - (1 - η * η_l)) • θ₀ () = 0 := by
      rw [sub_smul, heq, sub_self]
    rcases smul_eq_zero.mp hsub with hc | hv
    · linarith [mul_pos hη hη_l]
    · exact hθ0_ne hv
  refine ⟨hne, fun T hT ↦ ?_⟩
  have hterm : ∀ t : ℕ, 1 ≤ ‖clientAvgGrad gradF (litDownloadTheta η_l t)‖ ^ 2 := by
    intro t
    have hgrad : clientAvgGrad gradF (litDownloadTheta η_l t) = litDownloadTheta η_l t := by
      simp [clientAvgGrad_def, gradF]
    rw [hgrad, hformula t, norm_smul, hθ0, mul_one,
      Real.norm_of_nonneg (pow_nonneg (by positivity) t), ← pow_mul]
    exact one_le_pow₀ (by linarith)
  have hsum : (T : ℝ) ≤
      ∑ t ∈ Finset.range T, ‖clientAvgGrad gradF (litDownloadTheta η_l t)‖ ^ 2 := by
    calc (T : ℝ) = ∑ _t ∈ Finset.range T, (1 : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun t _ ↦ hterm t
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  rw [← div_eq_inv_mul, le_div_iff₀ hT_pos, one_mul]
  exact hsum

/-- Witness of the server error-accumulator typo at `arxiv.tex:742`: literal
$\phi_{t+1} = \phi_t + (\theta_{t+1} - \theta_t) - \tilde H_t$ paired with
$\theta_{t+1} = \theta_t - \eta \tilde H_t$ (`arxiv.tex:743`) breaks the proof's error-feedback
identity $\phi_{t+1} + \tilde H_t = \phi_t + \overline{\widetilde{\Delta}}_t$ (`arxiv.tex:753,756`)
for every $\eta > 0$ and nonzero $\tilde H_t$. -/
theorem exists_twoWay_phi_update_mismatch :
    ∀ {d : ℕ} {η : ℝ}, 0 < η → ∀ (φ_t avgComp Htilde θ_t : EuclideanSpace ℝ (Fin d)),
      avgComp = Htilde → Htilde ≠ 0 →
      let θ_next := θ_t - η • Htilde
      let φ_next_lit := φ_t + (θ_next - θ_t) - Htilde
      φ_next_lit + Htilde ≠ φ_t + avgComp := by
  intro d η hη φ_t avgComp Htilde θ_t havg hH
  dsimp only
  intro h_eq
  rw [havg] at h_eq
  have h1 : θ_t - η • Htilde - θ_t = -(η • Htilde) := by abel
  rw [h1] at h_eq
  have h2 : φ_t + -(η • Htilde) - Htilde + Htilde = φ_t - η • Htilde := by abel
  rw [h2] at h_eq
  have hsub := congrArg (fun v ↦ v - φ_t) h_eq
  have h3 : -(η • Htilde) = Htilde := by
    simpa [sub_eq_add_neg, add_assoc] using hsub
  have h4 : (1 + η) • Htilde = 0 := by
    rw [add_smul, one_smul]
    nth_rw 1 [← h3]
    exact neg_add_cancel (η • Htilde)
  rcases smul_eq_zero.mp h4 with h1η | h0
  · linarith
  · exact hH h0

/-- Counterexample witnessing the missing local-drift term `+(5/2) η_l^2 K L^2 (σ^2 + 6 K σ_g^2)`
if Appendix `\ref{app sec:two-way}` (`arxiv.tex:750`) literally asserted Theorem 2's un-repaired
bound (`arxiv.tex:394`) for `fedEfTwoWaySgdSeq`: even at $q = 0$ ($\mathcal{C} = \mathrm{id}$),
every Theorem 2 hypothesis holds while $M$ times Theorem 2's un-repaired right-hand side is
strictly less than $1$ for every candidate constant $M \in \mathbb{R}$. -/
theorem exists_twoWay_missing_drift_counterexample (M : ℝ) :
    ∃ (n d : ℕ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
      (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (θ₀ : Unit → EuclideanSpace ℝ (Fin d))
      (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (g : ℕ → Fin n → ℕ → Unit → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (T K : ℕ) (L q η η_l σ σ_g : ℝ) (θStar : EuclideanSpace ℝ (Fin d)),
      1 ≤ T ∧ 1 ≤ K ∧ 1 ≤ n ∧ Measurable C ∧ IsDeviateCompressor C q ∧
      IsSmoothClients L f gradF ∧
      HasBoundedVariance (Measure.dirac ())
        { seq := fun _ ↦ ⊤, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ le_rfl }
        gradF g (fun t ω ↦ (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).theta) T K η_l σ σ_g ∧
      0 < η ∧ 0 < η_l ∧
      HasCompressionDiscrepancy (Measure.dirac ()) C
        (fun t i ω ↦
          localDelta (fun ω' ↦ (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i ω)
        (fun t i ω ↦ (fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).clientErr i) T q ∧
      2 * (K : ℝ) * L * max 4 (η * (2 + 4 * q ^ 2 / (1 - q ^ 2) ^ 2 + 1)) * η_l ≤ 1 ∧
      IsMinOn (clientAvgObj f) Set.univ θStar ∧
      M * ((∫ ω, clientAvgObj f (θ₀ ω) ∂(Measure.dirac ()) - clientAvgObj f θStar) /
          (η * η_l * (T : ℝ) * (K : ℝ)) +
        (2 * η * η_l * (2 + 4 * q ^ 2 / (1 - q ^ 2) ^ 2) * L / (n : ℝ)) * σ ^ 2 +
        10 * η * η_l ^ 3 * (2 + 4 * q ^ 2 / (1 - q ^ 2) ^ 2) * (K : ℝ) ^ 2 * L ^ 3 *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)) <
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          ∫ ω, ‖clientAvgGrad gradF ((fedEfTwoWaySgdSeq θ₀ C g K η η_l t ω).theta)‖ ^ 2
            ∂(Measure.dirac ()) := by
  let η_l : ℝ := 1 / 16
  let S : ℝ := 64
  have hS : S = 4 / η_l := by norm_num [S, η_l]
  obtain ⟨hsmooth, hmin, hgap, hrest⟩ :=
    tw_stationary_drift_setup hS (by norm_num [η_l]) (by norm_num [η_l])
  let M' : ℝ := max M 0
  let B : ℝ := 10 * η_l ^ 3 * 2 * 4 * 1 * (12 * (S - 1) ^ 2)
  have hB_pos : 0 < B := by norm_num [B, η_l, S]
  let η : ℝ := min 1 (1 / (4 * (M' + 1) * B))
  have hη_pos : 0 < η := lt_min one_pos (by positivity)
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_leB : η ≤ 1 / (4 * (M' + 1) * B) := min_le_right _ _
  let T : ℕ := Nat.floor (32 * M' / η) + 1
  have hT : 1 ≤ T := Nat.le_add_left 1 _
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hT_gt : 32 * M' / η < (T : ℝ) := by
    simpa [T, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (32 * M' / η)
  obtain ⟨htraj, hvarT, hdiscT⟩ := hrest η
  let θ₀ : Unit → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  have hC : IsDeviateCompressor (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) 0 :=
    isDeviateCompressor_id
  have hstep : 2 * (2 : ℝ) * 1 *
      max 4 (η * (2 + 4 * (0 : ℝ) ^ 2 / (1 - (0 : ℝ) ^ 2) ^ 2 + 1)) * η_l ≤ 1 := by
    have hmax : max 4 (η * (2 + 4 * (0 : ℝ) ^ 2 / (1 - (0 : ℝ) ^ 2) ^ 2 + 1)) = 4 := by
      rw [max_eq_left]; nlinarith
    rw [hmax]; norm_num [η_l]
  have hlhs : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖clientAvgGrad (twDriftGrad S)
      ((fedEfTwoWaySgdSeq θ₀ id (twDriftOracle S) 2 η η_l t ω).theta)‖ ^ 2
        ∂(Measure.dirac ()) = 1 := by
    have hterm : ∀ t : ℕ, ‖clientAvgGrad (twDriftGrad S)
        ((fedEfTwoWaySgdSeq θ₀ id (twDriftOracle S) 2 η η_l t ()).theta)‖ ^ 2 = 1 := fun t ↦ by
      rw [htraj t, avg_twDriftGrad_zero, norm_twVec1, abs_one, one_pow]
    simp only [integral_dirac, hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ hT_pos.ne']
  have hrhs_eval :
      (∫ ω, clientAvgObj (twDriftObj S) (θ₀ ω) ∂(Measure.dirac ()) -
          clientAvgObj (twDriftObj S) (twVec1 (-2))) / (η * η_l * (T : ℝ) * (2 : ℝ)) +
        (2 * η * η_l * (2 + 4 * (0 : ℝ) ^ 2 / (1 - (0 : ℝ) ^ 2) ^ 2) * 1 / (2 : ℝ)) *
          (0 : ℝ) ^ 2 +
        10 * η * η_l ^ 3 * (2 + 4 * (0 : ℝ) ^ 2 / (1 - (0 : ℝ) ^ 2) ^ 2) * (2 : ℝ) ^ 2 *
          (1 : ℝ) ^ 3 * ((0 : ℝ) ^ 2 + 6 * (2 : ℝ) * (S - 1) ^ 2) =
      8 / (η * (T : ℝ)) + η * B := by
    rw [integral_dirac, hgap]; dsimp only [B, η_l]; ring
  have h1 : M' * (8 / (η * (T : ℝ))) < 1 / 4 := by
    have hmul : 32 * M' < (T : ℝ) * η := (div_lt_iff₀ hη_pos).mp hT_gt
    have heq : M' * (8 / (η * (T : ℝ))) = (8 * M') / (η * (T : ℝ)) := by ring
    rw [heq, div_lt_div_iff₀ (mul_pos hη_pos hT_pos) (by norm_num)]; linarith
  have h2 : M' * (η * B) < 1 / 4 := by
    have hmul : η * B ≤ 1 / (4 * (M' + 1)) :=
      (mul_le_mul_of_nonneg_right hη_leB hB_pos.le).trans_eq (by field_simp [hB_pos.ne'])
    calc M' * (η * B)
        ≤ M' * (1 / (4 * (M' + 1))) := mul_le_mul_of_nonneg_left hmul (le_max_right M 0)
      _ = M' / (4 * (M' + 1)) := by ring
      _ < 1 / 4 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hrhs_nn : 0 ≤ 8 / (η * (T : ℝ)) + η * B := by positivity
  have hM_lt : M * (8 / (η * (T : ℝ)) + η * B) < 1 := by
    have hMM' : M * (8 / (η * (T : ℝ)) + η * B) ≤ M' * (8 / (η * (T : ℝ)) + η * B) :=
      mul_le_mul_of_nonneg_right (le_max_left M 0) hrhs_nn
    linarith
  refine ⟨2, 1, twDriftObj S, twDriftGrad S, θ₀, id, twDriftOracle S, T, 2, 1, 0, η, η_l,
    0, S - 1, twVec1 (-2), hT, by decide, by decide, measurable_id, hC, hsmooth, hvarT T,
    hη_pos, by norm_num [η_l], hdiscT T, hstep, hmin, ?_⟩
  push_cast; rw [hlhs, hrhs_eval]; exact hM_lt

/-- Counterexample refuting the pointwise claim $\mathbb{E}[\|\phi_t\|^2] =
\Theta(\mathbb{E}[\|\bar e_t\|]^2)$ at `arxiv.tex:778`: with $n = 2$ clients in $\mathbb{R}^2$,
$K = 1$, $L = 1$-smooth quadratic objectives $f_i(\theta) = \frac{1}{2}\|\theta - e_i\|^2$,
$C = \mathrm{Top}_1$ ($q = 1/\sqrt{2}$), and $\theta_0 = 0$, every client update at round $0$ is
$1$-sparse so $\bar e_1 = 0$ identically, whereas the aggregated update $\frac{1}{2}(-e_0 - e_1)$
has nonzero server compression residual
$\|\phi_1\|^2 \ge 1/4 > M \cdot (\mathbb{E}[\|\bar e_1\|])^2$
for every candidate constant $M \in \mathbb{R}$. -/
theorem exists_twoWay_pointwise_server_err_counterexample (M : ℝ) :
    let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i 1
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i θ ↦ ‖θ - e i‖ ^ 2 / 2
    let gradF : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun i θ ↦ θ - e i
    let g : ℕ → Fin 2 → ℕ → Unit → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ i _ _ θ ↦ gradF i θ
    let θ₀ : Unit → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let C : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := topKApply (Fin 2) 1
    let P : Measure Unit := Measure.dirac ()
    let ℱ : Filtration ℕ (⊤ : MeasurableSpace Unit) :=
      { seq := fun _ ↦ ⊤, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ le_rfl }
    let st := fedEfTwoWaySgdSeq θ₀ C g 1 1 1
    Measurable C ∧ IsDeviateCompressor C (Real.sqrt (1 - 1 / 2)) ∧
      IsSmoothClients 1 f gradF ∧
      HasBoundedVariance P ℱ gradF g (fun t ω ↦ (st t ω).theta) 1 1 1 0 (1 / Real.sqrt 2) ∧
      HasCompressionDiscrepancy P C
        (fun t i ω ↦ localDelta (fun ω' ↦ (st t ω').theta) g t 1 1 i ω)
        (fun t i ω ↦ (st t ω).clientErr i) 1 0 ∧
      M * (∫ ω, ‖(2 : ℝ)⁻¹ • ∑ i : Fin 2, (st 1 ω).clientErr i‖ ∂P) ^ 2 <
        ∫ ω, ‖(st 1 ω).serverErr‖ ^ 2 ∂P := by
  intro e f gradF g θ₀ C P ℱ st
  have hC_meas : Measurable C := measurable_topKApply (Fin 2) 1
  have hC_dev : IsDeviateCompressor C (Real.sqrt (1 - 1 / 2)) := by
    have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
    simpa [C, hcard] using isDeviateCompressor_topK (ι := Fin 2) (r := 1) (by decide) (by decide)
  have hsmooth : IsSmoothClients 1 f gradF := by
    refine ⟨zero_le_one, fun i ↦ ⟨zero_le_one, fun θ ↦ ?_, fun θ₁ θ₂ ↦ ?_⟩⟩
    · have hbase :=
        TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 2)) |>.hasFDerivAt
          (θ - e i)
      have htrans : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x - e i)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) θ :=
        (hasFDerivAt_id θ).sub_const (e i)
      simpa [f, gradF, Function.comp_def, ContinuousLinearMap.comp_id] using hbase.comp θ htrans
    · dsimp only [gradF]; rw [sub_sub_sub_cancel_right, one_mul]
  have hnorm_e : ∀ i : Fin 2, ‖e i‖ = 1 := fun i ↦ by simp [e]
  have htop_neg : ∀ i : Fin 2, C (-e i) = -e i := by
    intro i
    have himem : i ∈ topKSupport (Fin 2) 1 (-e i) := by
      by_contra hni
      have hcard : (topKSupport (Fin 2) 1 (-e i)).card = 1 :=
        card_topKSupport_of_le (by decide) (-e i)
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (topKSupport (Fin 2) 1 (-e i)).card)
      have hij : j ≠ i := fun h ↦ hni (h ▸ hj)
      have habs := abs_le_abs_of_mem_topKSupport hj hni
      simp [e, hij] at habs
      norm_num at habs
    ext k
    rw [show C = topKApply (Fin 2) 1 from rfl, topKApply_apply]
    by_cases hki : k = i
    · subst hki; simp [himem]
    · simp [e, hki]
  have hΔ0 : ∀ i : Fin 2, localDelta (fun ω' ↦ (st 0 ω').theta) g 0 1 1 i () = -e i := by
    intro i
    simp [st, fedEfTwoWaySgdSeq_zero, θ₀, localDelta_def, localTheta_zero, g, gradF]
  have havg_grad0 : clientAvgGrad gradF 0 = -((2 : ℝ)⁻¹ • (e 0 + e 1)) := by
    ext j
    simp [clientAvgGrad_def, gradF, Fin.sum_univ_two, smul_add]
  have hvar : HasBoundedVariance P ℱ gradF g (fun t ω ↦ (st t ω).theta) 1 1 1 0
      (1 / Real.sqrt 2) := by
    refine ⟨le_rfl, by positivity, fun t _ ↦ ⟨StronglyMeasurable.of_discrete, ?_⟩,
      fun t _ i k _ ↦ ⟨StronglyMeasurable.of_discrete, ?_, ?_, ?_⟩,
      fun t _ k _ i j _ ↦ ?_, fun t ht ↦ ?_⟩
    · have hc : (fun ω ↦ (st t ω).theta) = fun _ ↦ (st t ()).theta := by
        ext ω; cases ω; rfl
      change MemLp (fun ω ↦ (st t ω).theta) 2 P
      rw [hc]; exact memLp_const _
    · have hc : localGrad (fun ω ↦ (st t ω).theta) g t 1 i k =
          fun _ ↦ localGrad (fun ω ↦ (st t ω).theta) g t 1 i k () := by
        ext ω; cases ω; rfl
      rw [hc]; exact memLp_const _
    · have hfn : localGrad (fun ω ↦ (st t ω).theta) g t 1 i k =
          fun _ ↦ gradF i (localTheta (fun ω' ↦ (st t ω').theta) g t 1 i k ()) := by
        ext ω; cases ω; rfl
      rw [hfn]; exact Filter.EventuallyEq.of_eq (condExp_const le_rfl _)
    · simp [P, g]
    · simp [P, g]
    · have ht0 : t = 0 := Nat.lt_one_iff.mp ht; subst ht0
      have hθ : (st 0 ()).theta = 0 := rfl
      have hg0 : gradF 0 0 - clientAvgGrad gradF 0 = (2 : ℝ)⁻¹ • (e 1 - e 0) := by
        rw [havg_grad0]
        simp only [gradF, zero_sub]
        module
      have hg1 : gradF 1 0 - clientAvgGrad gradF 0 = (2 : ℝ)⁻¹ • (e 0 - e 1) := by
        rw [havg_grad0]
        simp only [gradF, zero_sub]
        module
      have hdiff_sq : ‖(2 : ℝ)⁻¹ • (e 1 - e 0)‖ ^ 2 = 1 / 2 := by
        have hid : ‖e 1 - e 0‖ ^ 2 = 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          simp [e]
          norm_num
        rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), hid]
        norm_num
      have hdiff_sq' : ‖(2 : ℝ)⁻¹ • (e 0 - e 1)‖ ^ 2 = 1 / 2 := by
        rw [← norm_neg, ← smul_neg, neg_sub]
        exact hdiff_sq
      have hrhs_eq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      simp only [P, integral_dirac, hθ, Fin.sum_univ_two, hg0, hg1, hdiff_sq, hdiff_sq', hrhs_eq]
      norm_num
  have hdisc : HasCompressionDiscrepancy P C
      (fun t i ω ↦ localDelta (fun ω' ↦ (st t ω').theta) g t 1 1 i ω)
      (fun t i ω ↦ (st t ω).clientErr i) 1 0 := by
    refine ⟨le_rfl, zero_lt_one, fun t ht ↦ ?_⟩
    have ht0 : t = 0 := Nat.lt_one_iff.mp ht; subst ht0
    have hce : ∀ i : Fin 2, (st 0 ()).clientErr i = 0 := fun _ ↦ rfl
    have hΔ0' : ∀ i : Fin 2, localDelta (fun ω' ↦ (st 0 ω').theta) g 0 1 1 i () = -e i := hΔ0
    have hsum_eq :
        (∑ i : Fin 2, C (localDelta (fun ω' ↦ (st 0 ω').theta) g 0 1 1 i () +
            (st 0 ()).clientErr i)) =
          ∑ i : Fin 2, (localDelta (fun ω' ↦ (st 0 ω').theta) g 0 1 1 i () +
            (st 0 ()).clientErr i) := by
      simp only [Fin.sum_univ_two, hce, add_zero, hΔ0', htop_neg]
    simp only [P, integral_dirac, hsum_eq, sub_self, norm_zero, zero_pow two_ne_zero, zero_mul,
      le_rfl]
  have hΔ0' : ∀ i : Fin 2, localDelta θ₀ g 0 1 1 i () = -e i := hΔ0
  have hclient1 : ∀ i : Fin 2, (st 1 ()).clientErr i = 0 := by
    intro i
    simp only [st, fedEfTwoWaySgdSeq_succ, fedEfTwoWaySgdSeq_zero, add_zero]
    rw [hΔ0' i, zero_add, htop_neg i, sub_self]
  have havg1 : ∫ ω, ‖(2 : ℝ)⁻¹ • ∑ i : Fin 2, (st 1 ω).clientErr i‖ ∂P = 0 := by
    simp [P, hclient1]
  have hsrv1 : (1 : ℝ) / 4 ≤ ∫ ω, ‖(st 1 ω).serverErr‖ ^ 2 ∂P := by
    simp only [P, integral_dirac]
    let z : EuclideanSpace ℝ (Fin 2) := (2 : ℝ)⁻¹ • (-e 0 + -e 1)
    have hsrv_eq : (st 1 ()).serverErr = z - C z := by
      simp only [st, fedEfTwoWaySgdSeq_succ, fedEfTwoWaySgdSeq_zero, add_zero, zero_add,
        Fin.sum_univ_two]
      rw [hΔ0' 0, hΔ0' 1, htop_neg 0, htop_neg 1, show ((2 : ℕ) : ℝ) = 2 by norm_num]
    have hlt : (topKSupport (Fin 2) 1 z).card < Fintype.card (Fin 2) := by
      rw [card_topKSupport_of_le (by decide) z, Fintype.card_fin]
      decide
    have hne_univ : topKSupport (Fin 2) 1 z ≠ Finset.univ := by
      intro heq
      rw [heq, Finset.card_univ] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 2, j₀ ∉ topKSupport (Fin 2) 1 z :=
      not_forall.mp fun hall ↦ hne_univ (Finset.eq_univ_iff_forall.mpr hall)
    have hj₀_val : |(st 1 ()).serverErr j₀| = 1 / 2 := by
      rw [hsrv_eq, PiLp.sub_apply, show C = topKApply (Fin 2) 1 from rfl, topKApply_apply]
      simp only [hj₀, ↓reduceIte, sub_zero, z, PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply,
        smul_eq_mul]
      fin_cases j₀ <;> simp [e]
    have hle_norm : (1 : ℝ) / 2 ≤ ‖(st 1 ()).serverErr‖ := by
      rw [← hj₀_val, ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le _ j₀
    calc (1 : ℝ) / 4 = ((1 : ℝ) / 2) ^ 2 := by norm_num
      _ ≤ ‖(st 1 ()).serverErr‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hle_norm 2
  refine ⟨hC_meas, hC_dev, hsmooth, hvar, hdisc, ?_⟩
  rw [havg1, zero_pow two_ne_zero, mul_zero]
  linarith

end TwoWayErrataWitnesses

end Papers.arxiv_2211_14292
