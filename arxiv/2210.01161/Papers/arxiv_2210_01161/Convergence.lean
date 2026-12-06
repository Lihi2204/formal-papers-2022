module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Taha Toghani, César A. Uribe,
   "Unbounded Gradients in Federated Learning with Buffered Asynchronous Aggregation",
   arXiv:2210.01161 (v1), https://arxiv.org/abs/2210.01161v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Papers.arxiv_2210_01161.Algorithm
public import Papers.arxiv_2210_01161.Descent

import PaperLib.Optimization.FirstOrder.Smoothness
import Mathlib.Analysis.Real.Sqrt
import Papers.arxiv_2210_01161.Coupling
import Papers.arxiv_2210_01161.Integrability
import Papers.arxiv_2210_01161.Preliminaries
import Papers.arxiv_2210_01161.TowerExpectations
import Papers.arxiv_2210_01161.Trajectory

/-!
# FedBuff Staleness Coupling and Non-Convex Convergence Rate

Formalization of Equations `(20)` and `(26)`–`(38)` and Theorem `1`,
together with Remarks `1` and `2`, in Section `3` of Toghani and Uribe (*Unbounded Gradients in
Federated Learning with Buffered Asynchronous Aggregation*, `arXiv:2210.01161v1`), establishing
sublinear convergence `O(1 / √T) + O(τ² / T)` of FedBuff without bounded gradient assumptions.

## Main declarations

- `Papers.arxiv_2210_01161.expected_serverStep_diff_norm_sq_le` (Equations `(26)`–`(27)`):
  second-moment bound on `‖w^{s+1} - w^s‖^2`.
- `Papers.arxiv_2210_01161.sum_expected_delayed_drift_le` (Equations `(20)` and `(28)`–`(32)`):
  aggregated delayed client drift bound across `i ∈ [n]` and `q ∈ [Q]`.
- `Papers.arxiv_2210_01161.fedBuff_master_convergence_le` (Equations `(33)`–`(36)`):
  telescoping master convergence recurrence over `T` server rounds.
- `Papers.arxiv_2210_01161.fedBuff_convergence_of_general_server_stepsize` (Remark `1`):
  convergence bound for general server stepsizes `β` with `c_lo ≤ β * K ≤ c_hi`.
- `Papers.arxiv_2210_01161.fedBuff_convergence` (Theorem `1`, Equations
  `(37)`–`(38)`): explicit `O(1 / √T) + O(τ² / T)` stationarity bound under `β = 1 / K` and
  `η = 1 / (Q √(L T))`.
- `Papers.arxiv_2210_01161.fedBuff_convergence_of_uniform_heterogeneity` (Remark `2`):
  improved `n`-free third-term coefficient under uniform bounded heterogeneity.

## Source correspondence

Corresponds to Equations `(20)` and `(26)`–`(38)`, Theorem `1`, Remark `1`,
and Remark `2` in Sections `2` and `3` of Toghani and Uribe, *Unbounded Gradients in Federated
Learning with Buffered Asynchronous Aggregation* (`arXiv:2210.01161v1`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Topology ENNReal

namespace Papers.arxiv_2210_01161

section Convergence

private noncomputable def histServerIterate {n d Q K : ℕ} {S : Fin n → Type*}
    (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ) (b : Fin n → ℕ)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (N : ℕ)
    (h : (Fin N → Fin K → Fin n) × (Fin (N + 1) → Fin n → ℕ) ×
      (Fin (N + 1) → ∀ i : Fin n, Fin Q → Fin (b i) → S i)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => w₀
  | r + 1 =>
    if hr : r < N then
      histServerIterate ℓ b η β w₀ N h r -
        β • ∑ k : Fin K,
          let i := h.1 ⟨r, hr⟩ k
          let u := min (h.2.1 ⟨r, Nat.lt_succ_of_lt hr⟩ i) r
          clientUpdate (ℓ i) η (b i)
            (histServerIterate ℓ b η β w₀ N h u)
            (fun q' r' ↦ h.2.2 ⟨r, Nat.lt_succ_of_lt hr⟩ i q' r')
    else w₀

private lemma measurable_histServerIterate {n d Q K : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ) (b : Fin n → ℕ) (η β : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (N r : ℕ) :
    Measurable (fun h : (Fin N → Fin K → Fin n) × (Fin (N + 1) → Fin n → ℕ) ×
        (Fin (N + 1) → ∀ i : Fin n, Fin Q → Fin (b i) → S i) ↦
      histServerIterate ℓ b η β w₀ N h r) := by
  let cu : ∀ i : Fin n,
      EuclideanSpace ℝ (Fin d) × (Fin Q → Fin (b i) → S i) → EuclideanSpace ℝ (Fin d) :=
    fun i z ↦ clientUpdate (ℓ i) η (b i) z.1 z.2
  have hcu : ∀ i : Fin n, Measurable (cu i) :=
    fun i ↦ measurable_clientUpdate_uncurry hreg i η
  induction r using Nat.strongRecOn with
  | ind r ih =>
    cases r with
    | zero =>
      simp only [histServerIterate]
      exact measurable_const
    | succ r =>
      by_cases hr : r < N
      · have hr_ih := ih r (Nat.lt_succ_self r)
        have hsum_meas : Measurable (fun h : (Fin N → Fin K → Fin n) ×
            (Fin (N + 1) → Fin n → ℕ) ×
            (Fin (N + 1) → ∀ i : Fin n, Fin Q → Fin (b i) → S i) ↦
            ∑ k : Fin K,
              let i := h.1 ⟨r, hr⟩ k
              let u := min (h.2.1 ⟨r, Nat.lt_succ_of_lt hr⟩ i) r
              clientUpdate (ℓ i) η (b i)
                (histServerIterate ℓ b η β w₀ N h u)
                (fun q' r' ↦ h.2.2 ⟨r, Nat.lt_succ_of_lt hr⟩ i q' r')) := by
          have heq : (fun h : (Fin N → Fin K → Fin n) ×
              (Fin (N + 1) → Fin n → ℕ) ×
              (Fin (N + 1) → ∀ i : Fin n, Fin Q → Fin (b i) → S i) ↦
              ∑ k : Fin K,
                let i := h.1 ⟨r, hr⟩ k
                let u := min (h.2.1 ⟨r, Nat.lt_succ_of_lt hr⟩ i) r
                clientUpdate (ℓ i) η (b i)
                  (histServerIterate ℓ b η β w₀ N h u)
                  (fun q' r' ↦ h.2.2 ⟨r, Nat.lt_succ_of_lt hr⟩ i q' r')) =
              fun h ↦ ∑ k : Fin K, ∑ i : Fin n, ∑ u : Fin (r + 1),
                if h.1 ⟨r, hr⟩ k = i ∧
                    min (h.2.1 ⟨r, Nat.lt_succ_of_lt hr⟩ i) r = u.1 then
                  cu i (histServerIterate ℓ b η β w₀ N h u.1,
                    h.2.2 ⟨r, Nat.lt_succ_of_lt hr⟩ i)
                else (0 : EuclideanSpace ℝ (Fin d)) := by
            funext h
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            set ik := h.1 ⟨r, hr⟩ k
            set uk : Fin (r + 1) := ⟨min (h.2.1 ⟨r, Nat.lt_succ_of_lt hr⟩ ik) r,
              Nat.lt_succ_of_le (min_le_right _ _)⟩
            rw [Finset.sum_eq_single ik]
            · rw [Finset.sum_eq_single uk]
              · dsimp only [ik, uk, cu]
                rw [ite_eq_left ⟨rfl, rfl⟩]
              · intro u _ huk
                dsimp only [ik, uk]
                exact ite_eq_right fun ⟨_, hu⟩ ↦ huk (Fin.ext hu.symm)
              · intro huk
                exact absurd (Finset.mem_univ uk) huk
            · intro i _ hik
              refine Finset.sum_eq_zero fun u _ ↦ ?_
              exact ite_eq_right fun ⟨hi, _⟩ ↦ hik hi.symm
            · intro hik
              exact absurd (Finset.mem_univ ik) hik
          rw [heq]
          refine Finset.measurable_sum Finset.univ fun k _ ↦
            Finset.measurable_sum Finset.univ fun i _ ↦
            Finset.measurable_sum Finset.univ fun u _ ↦ ?_
          have hsel : Measurable (fun h : (Fin N → Fin K → Fin n) ×
              (Fin (N + 1) → Fin n → ℕ) ×
              (Fin (N + 1) → ∀ i : Fin n, Fin Q → Fin (b i) → S i) ↦
              h.1 ⟨r, hr⟩ k) :=
            (measurable_pi_apply k).comp
              ((measurable_pi_apply (⟨r, hr⟩ : Fin N)).comp measurable_fst)
          have hdel_i : Measurable (fun h : (Fin N → Fin K → Fin n) ×
              (Fin (N + 1) → Fin n → ℕ) ×
              (Fin (N + 1) → ∀ i : Fin n, Fin Q → Fin (b i) → S i) ↦
              min (h.2.1 ⟨r, Nat.lt_succ_of_lt hr⟩ i) r) :=
            ((measurable_pi_apply i).comp
              ((measurable_pi_apply (⟨r, Nat.lt_succ_of_lt hr⟩ : Fin (N + 1))).comp
                (measurable_fst.comp measurable_snd))).min measurable_const
          have hcond : MeasurableSet {h : (Fin N → Fin K → Fin n) ×
              (Fin (N + 1) → Fin n → ℕ) ×
              (Fin (N + 1) → ∀ i : Fin n, Fin Q → Fin (b i) → S i) |
              h.1 ⟨r, hr⟩ k = i ∧ min (h.2.1 ⟨r, Nat.lt_succ_of_lt hr⟩ i) r = u.1} :=
            (hsel (measurableSet_singleton i)).inter (hdel_i (measurableSet_singleton u.1))
          have hbat_r : Measurable (fun h : (Fin N → Fin K → Fin n) ×
              (Fin (N + 1) → Fin n → ℕ) ×
              (Fin (N + 1) → ∀ i : Fin n, Fin Q → Fin (b i) → S i) ↦
              h.2.2 ⟨r, Nat.lt_succ_of_lt hr⟩ i) :=
            (measurable_pi_apply i).comp
              ((measurable_pi_apply (⟨r, Nat.lt_succ_of_lt hr⟩ : Fin (N + 1))).comp
                (measurable_snd.comp measurable_snd))
          exact Measurable.ite hcond
            ((hcu i).comp ((ih u.1 u.2).prodMk hbat_r)) measurable_const
        have hstep_eq : (fun h : (Fin N → Fin K → Fin n) ×
            (Fin (N + 1) → Fin n → ℕ) ×
            (Fin (N + 1) → ∀ i : Fin n, Fin Q → Fin (b i) → S i) ↦
            histServerIterate ℓ b η β w₀ N h (r + 1)) =
            fun h ↦ histServerIterate ℓ b η β w₀ N h r -
              β • ∑ k : Fin K,
                let i := h.1 ⟨r, hr⟩ k
                let u := min (h.2.1 ⟨r, Nat.lt_succ_of_lt hr⟩ i) r
                clientUpdate (ℓ i) η (b i)
                  (histServerIterate ℓ b η β w₀ N h u)
                  (fun q' r' ↦ h.2.2 ⟨r, Nat.lt_succ_of_lt hr⟩ i q' r') := by
          funext h
          rw [histServerIterate]
          split_ifs
          rfl
        rw [hstep_eq]
        exact hr_ih.sub (hsum_meas.const_smul β)
      · have hstep_eq : (fun h : (Fin N → Fin K → Fin n) ×
            (Fin (N + 1) → Fin n → ℕ) ×
            (Fin (N + 1) → ∀ i : Fin n, Fin Q → Fin (b i) → S i) ↦
            histServerIterate ℓ b η β w₀ N h (r + 1)) = fun _ ↦ w₀ := by
          funext h
          rw [histServerIterate]
          split_ifs
          rfl
        rw [hstep_eq]
        exact measurable_const

private lemma histServerIterate_eq_serverIterate {n d Q K : ℕ} {S : Fin n → Type*} {Ω : Type*}
    (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ) (b : Fin n → ℕ)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (clientSel : ℕ → Fin K → Ω → Fin n) (delay : ℕ → Fin n → Ω → ℕ)
    (batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i)
    (N : ℕ) (ω : Ω) :
    ∀ r ≤ N, histServerIterate ℓ b η β w₀ N
      (fun t : Fin N ↦ fun k ↦ clientSel t.1 k ω,
       fun t : Fin (N + 1) ↦ fun i ↦ delay t.1 i ω,
       fun s : Fin (N + 1) ↦ fun i q' r' ↦ batches s.1 i q' r' ω) r =
      serverIterate ℓ b η β w₀ clientSel delay batches ω r := by
  intro r hr
  induction r using Nat.strongRecOn with
  | ind r ih =>
    cases r with
    | zero => simp [histServerIterate, serverIterate_zero]
    | succ r =>
      have hrN : r < N := hr
      rw [histServerIterate]
      split_ifs
      rw [serverIterate_succ, ih r (Nat.lt_succ_self r) hrN.le]
      congr 2
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only
      have hu_le : min (delay r (clientSel r k ω) ω) r ≤ N :=
        (min_le_right _ _).trans hrN.le
      rw [ih (min (delay r (clientSel r k ω) ω) r)
        (Nat.lt_succ_of_le (min_le_right _ _)) hu_le]

/-- Second-moment bound on the one-step server increment `𝔼‖w^{s+1} - w^s‖^2`. -/
theorem expected_serverStep_diff_norm_sq_le {n d Q K bmin : ℕ} (hn : 0 < n) {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {L f_star : ℝ} (hsmooth : SmoothObjectives p ℓ L f_star)
    {σ : ℝ} (hvar : BoundedVariance p ℓ σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [∀ i, IsProbabilityMeasure (p i)]
    {b : Fin n → ℕ} (hQ : 0 < Q) (hbmin : 0 < bmin) (hb : ∀ i, bmin ≤ b i)
    {τ : ℕ} {clientSel : ℕ → Fin K → Ω → Fin n} {delay : ℕ → Fin n → Ω → ℕ}
    (hstale : BoundedStaleness μ τ clientSel delay)
    {batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i}
    (hsamp : IndependentFedBuffSampling p μ b clientSel delay batches)
    {η : ℝ} (hstep : 4 * (1 + 2 * (Q : ℝ)) * η ^ 2 * L ^ 2 ≤ (2 * (Q : ℝ))⁻¹)
    (β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (s : ℕ) :
    Integrable (fun ω ↦
      ‖serverIterate ℓ b η β w₀ clientSel delay batches ω (s + 1) -
        serverIterate ℓ b η β w₀ clientSel delay batches ω s‖ ^ 2) μ ∧
    (∫ ω, ‖serverIterate ℓ b η β w₀ clientSel delay batches ω (s + 1) -
        serverIterate ℓ b η β w₀ clientSel delay batches ω s‖ ^ 2 ∂μ) ≤
      8 * (Q : ℝ) * (1 + 2 * (Q : ℝ)) * η ^ 2 * β ^ 2 * (K : ℝ) ^ 2 *
        (σ ^ 2 / bmin +
          (n : ℝ)⁻¹ * ∑ j : Fin n,
            (∫ ω, ‖gradient (localObjective p ℓ j)
                (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s j ω)) -
              gradient (globalObjective n p ℓ)
                (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s j ω))‖ ^ 2 ∂μ) +
          (n : ℝ)⁻¹ * ∑ j : Fin n,
            (∫ ω, ‖gradient (globalObjective n p ℓ)
                (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s j ω))‖ ^ 2 ∂μ)) := by
  have hsamp' := hsamp; rw [independentFedBuffSampling_iff] at hsamp'
  have hstale' := hstale; rw [boundedStaleness_iff] at hstale'
  have hcs := hsamp'.1
  have hdel := hsamp'.2.1
  have hbat := hsamp'.2.2.1
  have hint_s := integrable_norm_sq_serverIterate hreg hsmooth hvar hQ hbmin hb hsamp η β w₀ s
  have hint_s1 := integrable_norm_sq_serverIterate hreg hsmooth hvar hQ hbmin hb hsamp
    η β w₀ (s + 1)
  have hmeas_diff : Measurable (fun ω ↦
      ‖serverIterate ℓ b η β w₀ clientSel delay batches ω (s + 1) -
        serverIterate ℓ b η β w₀ clientSel delay batches ω s‖ ^ 2) :=
    ((measurable_serverIterate hreg b η β w₀ hcs hdel hbat (s + 1)).sub
      (measurable_serverIterate hreg b η β w₀ hcs hdel hbat s)).norm.pow_const 2
  have hint_diff : Integrable (fun ω ↦
      ‖serverIterate ℓ b η β w₀ clientSel delay batches ω (s + 1) -
        serverIterate ℓ b η β w₀ clientSel delay batches ω s‖ ^ 2) μ := by
    have hrhs : Integrable (fun ω ↦
        2 * ‖serverIterate ℓ b η β w₀ clientSel delay batches ω (s + 1)‖ ^ 2 +
        2 * ‖serverIterate ℓ b η β w₀ clientSel delay batches ω s‖ ^ 2) μ :=
      (hint_s1.const_mul 2).add (hint_s.const_mul 2)
    refine hrhs.mono' hmeas_diff.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sub_eq_add_neg]
    have h2 := norm_add_sq_le_of_pos
      (serverIterate ℓ b η β w₀ clientSel delay batches ω (s + 1))
      (-serverIterate ℓ b η β w₀ clientSel delay batches ω s) zero_lt_one
    norm_num at h2
    simpa [norm_neg] using h2
  refine ⟨hint_diff, ?_⟩
  let F : Fin n → Ω → ℝ := fun j ω ↦
    ‖delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω s j Q -
      serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s j ω)‖ ^ 2
  have hdrift : ∀ j : Fin n, Integrable (F j) μ ∧
      (∫ ω, F j ω ∂μ) ≤ 8 * (Q : ℝ) * (1 + 2 * (Q : ℝ)) * η ^ 2 *
        (σ ^ 2 / bmin +
          (∫ ω, ‖gradient (localObjective p ℓ j)
              (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s j ω)) -
            gradient (globalObjective n p ℓ)
              (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s j ω))‖ ^ 2 ∂μ) +
          (∫ ω, ‖gradient (globalObjective n p ℓ)
              (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s j ω))‖ ^ 2 ∂μ)) :=
    fun j ↦ by
      simpa only [F, delayedLocalIterate_apply] using
        delayed_localIterate_drift_le hn hreg hsmooth hvar hQ hbmin hb hstale hsamp hstep
          β w₀ s j Q le_rfl
  let H : Ω → (Fin s → Fin K → Fin n) × (Fin (s + 1) → Fin n → ℕ) ×
      (Fin (s + 1) → ∀ i : Fin n, Fin Q → Fin (b i) → S i) := fun ω ↦
    (fun t : Fin s ↦ fun k ↦ clientSel t.1 k ω,
     fun t : Fin (s + 1) ↦ fun i ↦ delay t.1 i ω,
     fun u : Fin (s + 1) ↦ fun i q' r' ↦ batches u.1 i q' r' ω)
  have hF_indep : ∀ (k : Fin K) (j : Fin n), IndepFun (clientSel s k) (F j) μ := by
    intro k j
    let loc : EuclideanSpace ℝ (Fin d) × (Fin Q → Fin (b j) → S j) → EuclideanSpace ℝ (Fin d) :=
      fun z ↦ localIterate (ℓ j) η (b j) z.1 z.2 Q
    have hloc : Measurable loc := measurable_localIterate_uncurry hreg j η Q
    let φ : (Fin s → Fin K → Fin n) × (Fin (s + 1) → Fin n → ℕ) ×
        (Fin (s + 1) → ∀ i : Fin n, Fin Q → Fin (b i) → S i) → ℝ := fun h ↦
      ∑ u : Fin (s + 1),
        if min (h.2.1 ⟨s, Nat.lt_succ_self s⟩ j) s = u.1 then
          ‖loc (histServerIterate ℓ b η β w₀ s h u.1, h.2.2 ⟨s, Nat.lt_succ_self s⟩ j) -
            histServerIterate ℓ b η β w₀ s h u.1‖ ^ 2
        else 0
    have hφ_meas : Measurable φ := by
      refine Finset.measurable_sum Finset.univ fun u _ ↦ ?_
      have hdel_j : Measurable (fun h : (Fin s → Fin K → Fin n) ×
          (Fin (s + 1) → Fin n → ℕ) ×
          (Fin (s + 1) → ∀ i : Fin n, Fin Q → Fin (b i) → S i) ↦
          min (h.2.1 (⟨s, Nat.lt_succ_self s⟩ : Fin (s + 1)) j) s) :=
        ((measurable_pi_apply j).comp
          ((measurable_pi_apply (⟨s, Nat.lt_succ_self s⟩ : Fin (s + 1))).comp
            (measurable_fst.comp measurable_snd))).min measurable_const
      have hhw : Measurable (fun h : (Fin s → Fin K → Fin n) ×
          (Fin (s + 1) → Fin n → ℕ) ×
          (Fin (s + 1) → ∀ i : Fin n, Fin Q → Fin (b i) → S i) ↦
          histServerIterate ℓ b η β w₀ s h u.1) :=
        measurable_histServerIterate hreg b η β w₀ s u.1
      have hbat_j : Measurable (fun h : (Fin s → Fin K → Fin n) ×
          (Fin (s + 1) → Fin n → ℕ) ×
          (Fin (s + 1) → ∀ i : Fin n, Fin Q → Fin (b i) → S i) ↦
          h.2.2 ⟨s, Nat.lt_succ_self s⟩ j) :=
        (measurable_pi_apply j).comp
          ((measurable_pi_apply (⟨s, Nat.lt_succ_self s⟩ : Fin (s + 1))).comp
            (measurable_snd.comp measurable_snd))
      have hterm : Measurable (fun h : (Fin s → Fin K → Fin n) ×
          (Fin (s + 1) → Fin n → ℕ) ×
          (Fin (s + 1) → ∀ i : Fin n, Fin Q → Fin (b i) → S i) ↦
          ‖loc (histServerIterate ℓ b η β w₀ s h u.1, h.2.2 ⟨s, Nat.lt_succ_self s⟩ j) -
            histServerIterate ℓ b η β w₀ s h u.1‖ ^ 2) :=
        ((hloc.comp (hhw.prodMk hbat_j)).sub hhw).norm.pow_const 2
      exact Measurable.ite (hdel_j (measurableSet_singleton u.1)) hterm measurable_const
    have hcomp : φ ∘ H = F j := by
      ext ω
      dsimp only [Function.comp_apply, φ]
      have hle : delay s j ω ≤ s := hstale'.1 s j ω
      have hlt : delay s j ω < s + 1 := Nat.lt_succ_of_le hle
      let u₀ : Fin (s + 1) := ⟨delay s j ω, hlt⟩
      have hmin : min (delay s j ω) s = u₀.1 := min_eq_left hle
      rw [hmin, Finset.sum_eq_single u₀
        (fun u _ hu ↦ ite_eq_right (fun h ↦ absurd (Fin.ext h.symm) hu))
        (fun h ↦ absurd (Finset.mem_univ u₀) h)]
      rw [ite_eq_left rfl]
      dsimp only [loc, u₀]
      rw [histServerIterate_eq_serverIterate ℓ b η β w₀ clientSel delay batches s ω
        (delay s j ω) hle]
      simp only [F, delayedLocalIterate_apply, H]
    rw [← hcomp]
    exact (hsamp'.2.2.2.2.2.2 s k).comp measurable_id hφ_meas
  have hk_eval : ∀ k : Fin K,
      Integrable (fun ω ↦ F (clientSel s k ω) ω) μ ∧
      (∫ ω, F (clientSel s k ω) ω ∂μ) = (n : ℝ)⁻¹ * ∑ j : Fin n, ∫ ω, F j ω ∂μ :=
    fun k ↦ integral_clientSel_eval hstale hcs s k (fun j ↦ (hdrift j).1) (hF_indep k)
  have hint_rhs : Integrable (fun ω ↦
      β ^ 2 * (K : ℝ) * ∑ k : Fin K, F (clientSel s k ω) ω) μ :=
    (integrable_finsetSum Finset.univ fun k _ ↦ (hk_eval k).1).const_mul _
  have hpt : ∀ ω,
      ‖serverIterate ℓ b η β w₀ clientSel delay batches ω (s + 1) -
        serverIterate ℓ b η β w₀ clientSel delay batches ω s‖ ^ 2 ≤
      β ^ 2 * (K : ℝ) * ∑ k : Fin K, F (clientSel s k ω) ω := by
    intro ω
    have hsucc : serverIterate ℓ b η β w₀ clientSel delay batches ω (s + 1) -
        serverIterate ℓ b η β w₀ clientSel delay batches ω s =
        β • ∑ k : Fin K,
          (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω s (clientSel s k ω) Q -
            serverIterate ℓ b η β w₀ clientSel delay batches ω
              (delay s (clientSel s k ω) ω)) := by
      rw [serverIterate_succ_of_delay_le ℓ b η β w₀ clientSel delay batches ω s
        (fun i ↦ hstale'.1 s i ω)]
      have hcu : ∀ k : Fin K,
          clientUpdate (ℓ (clientSel s k ω)) η (b (clientSel s k ω))
            (serverIterate ℓ b η β w₀ clientSel delay batches ω
              (delay s (clientSel s k ω) ω))
            (fun q r ↦ batches s (clientSel s k ω) q r ω) =
          -(delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω s (clientSel s k ω) Q -
            serverIterate ℓ b η β w₀ clientSel delay batches ω
              (delay s (clientSel s k ω) ω)) := by
        intro k
        rw [clientUpdate_apply, delayedLocalIterate_apply]
        abel
      simp_rw [hcu, Finset.sum_neg_distrib, smul_neg]
      abel
    rw [hsucc, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hcs_k := norm_sum_sq_le_card_mul_sum_norm_sq (Finset.univ : Finset (Fin K))
      (fun k ↦ delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω s (clientSel s k ω) Q -
        serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s (clientSel s k ω) ω))
    simp only [Finset.card_univ, Fintype.card_fin] at hcs_k
    have hmul := mul_le_mul_of_nonneg_left hcs_k (sq_nonneg β)
    simpa [F, mul_assoc] using hmul
  have hmono := integral_mono hint_diff hint_rhs hpt
  rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ (hk_eval k).1] at hmono
  simp_rw [(hk_eval _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    at hmono
  set C : ℝ := 8 * (Q : ℝ) * (1 + 2 * (Q : ℝ)) * η ^ 2
  set Het := ∑ j : Fin n,
    ∫ ω, ‖gradient (localObjective p ℓ j)
        (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s j ω)) -
      gradient (globalObjective n p ℓ)
        (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s j ω))‖ ^ 2 ∂μ
  set Grd := ∑ j : Fin n,
    ∫ ω, ‖gradient (globalObjective n p ℓ)
        (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s j ω))‖ ^ 2 ∂μ
  have hF_sum : (∑ j : Fin n, ∫ ω, F j ω ∂μ) ≤
      C * ((n : ℝ) * (σ ^ 2 / bmin) + Het + Grd) := by
    calc
      (∑ j : Fin n, ∫ ω, F j ω ∂μ)
        ≤ ∑ j : Fin n, C * (σ ^ 2 / bmin +
            (∫ ω, ‖gradient (localObjective p ℓ j)
                (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s j ω)) -
              gradient (globalObjective n p ℓ)
                (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s j ω))‖ ^ 2 ∂μ) +
            (∫ ω, ‖gradient (globalObjective n p ℓ)
                (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s j ω))‖ ^ 2 ∂μ)) :=
          Finset.sum_le_sum fun j _ ↦ (hdrift j).2
      _ = C * ((n : ℝ) * (σ ^ 2 / bmin) + Het + Grd) := by
          simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hc_nn : 0 ≤ β ^ 2 * (K : ℝ) * (K : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hF_sum (inv_nonneg.mpr (Nat.cast_nonneg n))) hc_nn
  rw [← mul_assoc] at hmono
  have h1 := hmono.trans hmul
  have heq : β ^ 2 * (K : ℝ) * (K : ℝ) *
      ((n : ℝ)⁻¹ * (C * ((n : ℝ) * (σ ^ 2 / bmin) + Het + Grd))) =
      8 * (Q : ℝ) * (1 + 2 * (Q : ℝ)) * η ^ 2 * β ^ 2 * (K : ℝ) ^ 2 *
        (σ ^ 2 / bmin + (n : ℝ)⁻¹ * Het + (n : ℝ)⁻¹ * Grd) := by
    dsimp only [C]
    field_simp
  exact h1.trans_eq heq

private lemma sub_eq_sum_Ico_succ_sub {H : Type*} [AddCommGroup H] (x : ℕ → H)
    {a m : ℕ} (ham : a ≤ m) :
    x m - x a = ∑ s ∈ Finset.Ico a m, (x (s + 1) - x s) := by
  induction m with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero ham
    subst ha0
    simp
  | succ m ih =>
    rcases eq_or_lt_of_le ham with rfl | hlt
    · simp
    · have ham' : a ≤ m := Nat.lt_succ_iff.mp hlt
      rw [Finset.sum_Ico_succ_top ham', ← ih ham']
      abel

private lemma integrable_delayed_eval {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (delay : ℕ → Fin n → Ω → ℕ) (hdel : ∀ t i, Measurable (delay t i))
    (hle : ∀ t i ω, delay t i ω ≤ t) (F : ℕ → Ω → ℝ) (hF : ∀ u, Integrable (F u) μ)
    (s : ℕ) (j : Fin n) :
    Integrable (fun ω ↦ F (delay s j ω) ω) μ := by
  have hsum_eq : (fun ω ↦ F (delay s j ω) ω) =
      fun ω ↦ ∑ u₀ : Fin (s + 1), if delay s j ω = u₀.1 then F u₀.1 ω else 0 :=
    funext (sum_fin_succ_ite_delay_eq delay s j (hle s j) F)
  rw [hsum_eq]
  refine integrable_finsetSum Finset.univ fun u₀ _ ↦ ?_
  have h := (hF u₀.1).indicator (@hdel s j {u₀.1} (measurableSet_singleton u₀.1))
  have heq : (delay s j ⁻¹' {u₀.1}).indicator (F u₀.1) =
      fun ω ↦ if delay s j ω = u₀.1 then F u₀.1 ω else 0 :=
    funext fun ω ↦ by by_cases hω : delay s j ω = u₀.1 <;> simp [hω]
  exact heq ▸ h

private lemma integral_delayed_norm_sq_grad_global_le {n d Q K bmin : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {L f_star : ℝ} (hsmooth : SmoothObjectives p ℓ L f_star)
    {σ : ℝ} (hvar : BoundedVariance p ℓ σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [∀ i, IsProbabilityMeasure (p i)]
    {b : Fin n → ℕ} (hQ : 0 < Q) (hbmin : 0 < bmin) (hb : ∀ i, bmin ≤ b i)
    {τ : ℕ} {clientSel : ℕ → Fin K → Ω → Fin n} {delay : ℕ → Fin n → Ω → ℕ}
    (hstale : BoundedStaleness μ τ clientSel delay)
    {batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i}
    (hsamp : IndependentFedBuffSampling p μ b clientSel delay batches)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (s : ℕ) (j : Fin n) :
    (∫ ω, ‖gradient (globalObjective n p ℓ)
        (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s j ω))‖ ^ 2 ∂μ) ≤
      ∑ u ∈ Finset.Ico (s - τ) (s + 1),
        ∫ ω, ‖gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω u)‖ ^ 2 ∂μ := by
  let Gf : ℕ → Ω → ℝ := fun u ω ↦ ‖gradient (globalObjective n p ℓ)
    (serverIterate ℓ b η β w₀ clientSel delay batches ω u)‖ ^ 2
  have hGf_int : ∀ u, Integrable (Gf u) μ := fun u ↦
    integrable_norm_sq_grad_globalObjective (Nat.pos_of_ne_zero (Fin.pos j).ne')
      hreg hsmooth hvar hQ hbmin hb hsamp η β w₀ u
  have hsamp' := hsamp; rw [independentFedBuffSampling_iff] at hsamp'
  have hstale' := hstale; rw [boundedStaleness_iff] at hstale'
  have hint_del := integrable_delayed_eval delay hsamp'.2.1 hstale'.1 Gf hGf_int s j
  have hint_rhs : Integrable (fun ω ↦ ∑ u ∈ Finset.Ico (s - τ) (s + 1), Gf u ω) μ :=
    integrable_finsetSum _ fun u _ ↦ hGf_int u
  have hpt : ∀ ω, Gf (delay s j ω) ω ≤ ∑ u ∈ Finset.Ico (s - τ) (s + 1), Gf u ω := by
    intro ω
    have hmem : delay s j ω ∈ Finset.Ico (s - τ) (s + 1) := by
      have h1 : delay s j ω ≤ s := hstale'.1 s j ω
      have h2 : s - delay s j ω ≤ τ := hstale'.2.1 s j ω
      rw [Finset.mem_Ico]
      omega
    exact Finset.single_le_sum (f := fun u ↦ Gf u ω) (fun _ _ ↦ sq_nonneg _) hmem
  exact (integral_mono hint_del hint_rhs hpt).trans_eq
    (integral_finsetSum _ fun u _ ↦ hGf_int u)

private lemma integral_delayed_norm_sq_het_le {n d Q K bmin : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {L f_star : ℝ} (hsmooth : SmoothObjectives p ℓ L f_star)
    {σ : ℝ} (hvar : BoundedVariance p ℓ σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [∀ i, IsProbabilityMeasure (p i)]
    {b : Fin n → ℕ} (hQ : 0 < Q) (hbmin : 0 < bmin) (hb : ∀ i, bmin ≤ b i)
    {τ : ℕ} {clientSel : ℕ → Fin K → Ω → Fin n} {delay : ℕ → Fin n → Ω → ℕ}
    (hstale : BoundedStaleness μ τ clientSel delay)
    {batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i}
    (hsamp : IndependentFedBuffSampling p μ b clientSel delay batches)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    {Γ_het : ℝ} (hhet : ∀ i w,
      ‖gradient (localObjective p ℓ i) w - gradient (globalObjective n p ℓ) w‖ ^ 2 ≤ Γ_het)
    (s : ℕ) (j : Fin n) :
    (∫ ω, ‖gradient (localObjective p ℓ j)
        (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s j ω)) -
      gradient (globalObjective n p ℓ)
        (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s j ω))‖ ^ 2 ∂μ) ≤
      Γ_het := by
  have hn : 0 < n := Nat.pos_of_ne_zero (Fin.pos j).ne'
  have hglob := hasLipschitzGrad_globalObjective hn hsmooth
  have hsmooth' := hsmooth; rw [smoothObjectives_iff] at hsmooth'
  have hstale' := hstale; rw [boundedStaleness_iff] at hstale'
  have hsamp' := hsamp; rw [independentFedBuffSampling_iff] at hsamp'
  let H : ℕ → Ω → ℝ := fun u ω ↦ ‖gradient (localObjective p ℓ j)
      (serverIterate ℓ b η β w₀ clientSel delay batches ω u) -
    gradient (globalObjective n p ℓ)
      (serverIterate ℓ b η β w₀ clientSel delay batches ω u)‖ ^ 2
  have hH_int : ∀ u, Integrable (H u) μ := by
    intro u
    have hw_meas := measurable_serverIterate hreg b η β w₀ hsamp'.1 hsamp'.2.1 hsamp'.2.2.1 u
    have hm : Measurable (H u) :=
      (((hsmooth'.2.1 j).continuous_grad.measurable.comp hw_meas).sub
        (hglob.continuous_grad.measurable.comp hw_meas)).norm.pow_const 2
    have hg := integrable_norm_sq_grad_globalObjective hn hreg hsmooth hvar hQ hbmin hb hsamp
      η β w₀ u
    have hl := integrable_norm_sq_grad_localObjective hreg hsmooth hvar hQ hbmin hb hsamp
      η β w₀ j u
    have hrhs : Integrable (fun ω ↦
        2 * ‖gradient (localObjective p ℓ j)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω u)‖ ^ 2 +
        2 * ‖gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω u)‖ ^ 2) μ :=
      (hl.const_mul 2).add (hg.const_mul 2)
    refine hrhs.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sub_eq_add_neg]
    have h2 := norm_add_sq_le_of_pos
      (gradient (localObjective p ℓ j) (serverIterate ℓ b η β w₀ clientSel delay batches ω u))
      (-gradient (globalObjective n p ℓ) (serverIterate ℓ b η β w₀ clientSel delay batches ω u))
      zero_lt_one
    norm_num at h2
    simpa [H, norm_neg] using h2
  have hint_del := integrable_delayed_eval delay hsamp'.2.1 hstale'.1 H hH_int s j
  have hmono := integral_mono hint_del (integrable_const (μ := μ) Γ_het)
    fun ω ↦ hhet j (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s j ω))
  simpa [H, measureReal_def] using hmono

/-- Aggregated delayed client iterate drift bound across all clients `i ∈ [n]` and local steps
`q ∈ [Q]`. -/
theorem sum_expected_delayed_drift_le {n d Q K bmin : ℕ} (hn : 0 < n) {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {L f_star : ℝ} (hsmooth : SmoothObjectives p ℓ L f_star)
    {σ : ℝ} (hvar : BoundedVariance p ℓ σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [∀ i, IsProbabilityMeasure (p i)]
    {b : Fin n → ℕ} (hQ : 0 < Q) (hK : 0 < K) (hbmin : 0 < bmin) (hb : ∀ i, bmin ≤ b i)
    {τ : ℕ} {clientSel : ℕ → Fin K → Ω → Fin n} {delay : ℕ → Fin n → Ω → ℕ}
    (hstale : BoundedStaleness μ τ clientSel delay)
    {batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i}
    (hsamp : IndependentFedBuffSampling p μ b clientSel delay batches)
    {η β : ℝ} (hβ : 0 < β)
    (hstep : 4 * (1 + 2 * (Q : ℝ)) * η ^ 2 * L ^ 2 ≤ (2 * (Q : ℝ))⁻¹)
    (w₀ : EuclideanSpace ℝ (Fin d))
    {Γ_het : ℝ} (hhet : ∀ i w,
      ‖gradient (localObjective p ℓ i) w - gradient (globalObjective n p ℓ) w‖ ^ 2 ≤ Γ_het)
    (t : ℕ) :
    (n : ℝ)⁻¹ * (∑ i : Fin n, ∑ q : Fin Q, ∫ ω,
      ‖delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1 -
        serverIterate ℓ b η β w₀ clientSel delay batches ω t‖ ^ 2 ∂μ) ≤
      (8 * η ^ 2 * (Q : ℝ) ^ 2 * (1 + 2 * (Q : ℝ)) * (1 + β ^ 2 * (K : ℝ) ^ 2)) *
        (((τ : ℝ) ^ 2 + 1) * (σ ^ 2 / bmin + Γ_het +
          ∫ ω, ‖gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ∂μ) +
        ((τ : ℝ) + 1) * ∑ s ∈ Finset.Ico (t - τ) t, ∑ u ∈ Finset.Ico (s - τ) (s + 1),
          ∫ ω, ‖gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω u)‖ ^ 2 ∂μ) := by
  have hsamp' := hsamp; rw [independentFedBuffSampling_iff] at hsamp'
  have hstale' := hstale; rw [boundedStaleness_iff] at hstale'
  have hcs := hsamp'.1
  have hdel := hsamp'.2.1
  have hbat := hsamp'.2.2.1
  let Gf : ℕ → ℝ := fun u ↦ ∫ ω, ‖gradient (globalObjective n p ℓ)
    (serverIterate ℓ b η β w₀ clientSel delay batches ω u)‖ ^ 2 ∂μ
  have hGf_nn : ∀ u, 0 ≤ Gf u := fun u ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hstep_bd : ∀ s : ℕ,
      Integrable (fun ω ↦
        ‖serverIterate ℓ b η β w₀ clientSel delay batches ω (s + 1) -
          serverIterate ℓ b η β w₀ clientSel delay batches ω s‖ ^ 2) μ ∧
      (∫ ω, ‖serverIterate ℓ b η β w₀ clientSel delay batches ω (s + 1) -
          serverIterate ℓ b η β w₀ clientSel delay batches ω s‖ ^ 2 ∂μ) ≤
        8 * (Q : ℝ) * (1 + 2 * (Q : ℝ)) * η ^ 2 * β ^ 2 * (K : ℝ) ^ 2 *
          (σ ^ 2 / bmin + Γ_het + ∑ u ∈ Finset.Ico (s - τ) (s + 1), Gf u) := by
    intro s
    obtain ⟨hint_s, hle_s⟩ := expected_serverStep_diff_norm_sq_le hn hreg hsmooth hvar
      hQ hbmin hb hstale hsamp hstep β w₀ s
    refine ⟨hint_s, ?_⟩
    have hhet_avg : ((n : ℝ)⁻¹ * ∑ j : Fin n,
        ∫ ω, ‖gradient (localObjective p ℓ j)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s j ω)) -
          gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s j ω))‖ ^ 2 ∂μ) ≤
        Γ_het := by
      have hsum_le : (∑ j : Fin n, ∫ ω, ‖gradient (localObjective p ℓ j)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s j ω)) -
          gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s j ω))‖ ^ 2 ∂μ) ≤
          (n : ℝ) * Γ_het :=
        (Finset.sum_le_sum fun j _ ↦ integral_delayed_norm_sq_het_le hreg hsmooth hvar
          hQ hbmin hb hstale hsamp η β w₀ hhet s j).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul])
      calc
        (n : ℝ)⁻¹ * ∑ j : Fin n, _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * Γ_het) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg n))
        _ = Γ_het := by
          rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]
    have hgrad_avg : ((n : ℝ)⁻¹ * ∑ j : Fin n,
        ∫ ω, ‖gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s j ω))‖ ^ 2 ∂μ) ≤
        ∑ u ∈ Finset.Ico (s - τ) (s + 1), Gf u := by
      have hsum_le : (∑ j : Fin n, ∫ ω, ‖gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay s j ω))‖ ^ 2 ∂μ) ≤
          (n : ℝ) * ∑ u ∈ Finset.Ico (s - τ) (s + 1), Gf u := by
        calc
          (∑ j : Fin n, _) ≤ ∑ _j : Fin n, ∑ u ∈ Finset.Ico (s - τ) (s + 1), Gf u :=
            Finset.sum_le_sum fun j _ ↦ integral_delayed_norm_sq_grad_global_le hreg hsmooth hvar
              hQ hbmin hb hstale hsamp η β w₀ s j
          _ = (n : ℝ) * ∑ u ∈ Finset.Ico (s - τ) (s + 1), Gf u := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc
        (n : ℝ)⁻¹ * ∑ j : Fin n, _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * _) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg n))
        _ = ∑ u ∈ Finset.Ico (s - τ) (s + 1), Gf u := by
          rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]
    have hc0 : 0 ≤ 8 * (Q : ℝ) * (1 + 2 * (Q : ℝ)) * η ^ 2 * β ^ 2 * (K : ℝ) ^ 2 := by
      positivity
    exact hle_s.trans (mul_le_mul_of_nonneg_left (by linarith) hc0)
  let S7 : ℕ → Ω → ℝ := fun s ω ↦
    ‖serverIterate ℓ b η β w₀ clientSel delay batches ω (s + 1) -
      serverIterate ℓ b η β w₀ clientSel delay batches ω s‖ ^ 2
  have hS7_int : Integrable (fun ω ↦ ∑ s ∈ Finset.Ico (t - τ) t, S7 s ω) μ :=
    integrable_finsetSum _ fun s _ ↦ (hstep_bd s).1
  have hα : 0 < β ^ 2 * (K : ℝ) ^ 2 := by
    have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    positivity
  have hiq_bound : ∀ (i : Fin n) (q : Fin Q),
      (∫ ω, ‖delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1 -
          serverIterate ℓ b η β w₀ clientSel delay batches ω t‖ ^ 2 ∂μ) ≤
        (1 + (β ^ 2 * (K : ℝ) ^ 2)⁻¹) * (τ : ℝ) *
          (∑ s ∈ Finset.Ico (t - τ) t, ∫ ω, S7 s ω ∂μ) +
        (1 + β ^ 2 * (K : ℝ) ^ 2) * (8 * (Q : ℝ) * (1 + 2 * (Q : ℝ)) * η ^ 2) *
          (σ ^ 2 / bmin + Γ_het + ∑ u ∈ Finset.Ico (t - τ) (t + 1), Gf u) := by
    intro i q
    have hmeas_lhs : Measurable (fun ω ↦
        ‖delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1 -
          serverIterate ℓ b η β w₀ clientSel delay batches ω t‖ ^ 2) := by
      simp only [delayedLocalIterate_apply]
      exact ((measurable_localIterate_delayed hreg b η β w₀ hcs hdel hbat t hstale'.1 i q.1).sub
        (measurable_serverIterate hreg b η β w₀ hcs hdel hbat t)).norm.pow_const 2
    obtain ⟨hint_s6, hbd_s6⟩ := delayed_localIterate_drift_le hn hreg hsmooth hvar
      hQ hbmin hb hstale hsamp hstep β w₀ t i q.1 q.2.le
    have hint_s6 : Integrable (fun ω ↦
        ‖delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1 -
          serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω)‖ ^ 2) μ := by
      simpa only [delayedLocalIterate_apply] using hint_s6
    have hint_rhs : Integrable (fun ω ↦
        (1 + (β ^ 2 * (K : ℝ) ^ 2)⁻¹) * (τ : ℝ) * (∑ s ∈ Finset.Ico (t - τ) t, S7 s ω) +
        (1 + β ^ 2 * (K : ℝ) ^ 2) *
          ‖delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1 -
            serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω)‖ ^ 2) μ :=
      (hS7_int.const_mul _).add (hint_s6.const_mul _)
    have hpt : ∀ ω,
        ‖delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1 -
          serverIterate ℓ b η β w₀ clientSel delay batches ω t‖ ^ 2 ≤
        (1 + (β ^ 2 * (K : ℝ) ^ 2)⁻¹) * (τ : ℝ) * (∑ s ∈ Finset.Ico (t - τ) t, S7 s ω) +
        (1 + β ^ 2 * (K : ℝ) ^ 2) *
          ‖delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1 -
            serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω)‖ ^ 2 := by
      intro ω
      set wt := serverIterate ℓ b η β w₀ clientSel delay batches ω t
      set wdel := serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω)
      set wloc := delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1
      have hsp : wloc - wt = -(wt - wdel) + (wloc - wdel) := by abel
      have hy := norm_add_sq_le_of_pos (-(wt - wdel)) (wloc - wdel) (inv_pos.mpr hα)
      rw [← hsp, norm_neg, inv_inv] at hy
      have htele : wt - wdel = ∑ s ∈ Finset.Ico (delay t i ω) t,
          (serverIterate ℓ b η β w₀ clientSel delay batches ω (s + 1) -
            serverIterate ℓ b η β w₀ clientSel delay batches ω s) :=
        sub_eq_sum_Ico_succ_sub
          (fun r ↦ serverIterate ℓ b η β w₀ clientSel delay batches ω r) (hstale'.1 t i ω)
      have hcs_s := norm_sum_sq_le_card_mul_sum_norm_sq (Finset.Ico (delay t i ω) t)
        (fun s ↦ serverIterate ℓ b η β w₀ clientSel delay batches ω (s + 1) -
          serverIterate ℓ b η β w₀ clientSel delay batches ω s)
      rw [← htele, Nat.card_Ico] at hcs_s
      have hcard_le : ((t - delay t i ω : ℕ) : ℝ) ≤ (τ : ℝ) :=
        Nat.cast_le.mpr (hstale'.2.1 t i ω)
      have hsub : Finset.Ico (delay t i ω) t ⊆ Finset.Ico (t - τ) t := by
        intro s hs
        rw [Finset.mem_Ico] at hs ⊢
        have hdel_bd := hstale'.2.1 t i ω
        omega
      have hsum_le : (∑ s ∈ Finset.Ico (delay t i ω) t, S7 s ω) ≤
          ∑ s ∈ Finset.Ico (t - τ) t, S7 s ω :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
      have hwt_le : ‖wt - wdel‖ ^ 2 ≤ (τ : ℝ) * ∑ s ∈ Finset.Ico (t - τ) t, S7 s ω :=
        hcs_s.trans (mul_le_mul hcard_le hsum_le
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg τ))
      have hc1 : 0 ≤ 1 + (β ^ 2 * (K : ℝ) ^ 2)⁻¹ := by positivity
      have hmul1 := mul_le_mul_of_nonneg_left hwt_le hc1
      linarith
    have hint_lhs : Integrable (fun ω ↦
        ‖delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1 -
          serverIterate ℓ b η β w₀ clientSel delay batches ω t‖ ^ 2) μ := by
      refine hint_rhs.mono' hmeas_lhs.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpt ω
    have hmono := integral_mono hint_lhs hint_rhs hpt
    rw [integral_add (hS7_int.const_mul _) (hint_s6.const_mul _), integral_const_mul,
      integral_const_mul, integral_finsetSum _ fun s _ ↦ (hstep_bd s).1] at hmono
    have hhet_j := integral_delayed_norm_sq_het_le hreg hsmooth hvar hQ hbmin hb
      hstale hsamp η β w₀ hhet t i
    have hgrad_j := integral_delayed_norm_sq_grad_global_le hreg hsmooth hvar hQ hbmin hb
      hstale hsamp η β w₀ t i
    have hc6 : 0 ≤ 8 * (Q : ℝ) * (1 + 2 * (Q : ℝ)) * η ^ 2 := by positivity
    have hs6' : (∫ ω, ‖delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1 -
        serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω)‖ ^ 2 ∂μ) ≤
        8 * (Q : ℝ) * (1 + 2 * (Q : ℝ)) * η ^ 2 *
          (σ ^ 2 / bmin + Γ_het + ∑ u ∈ Finset.Ico (t - τ) (t + 1), Gf u) := by
      simpa only [delayedLocalIterate_apply] using
        hbd_s6.trans (mul_le_mul_of_nonneg_left (by linarith) hc6)
    have hc2 : 0 ≤ 1 + β ^ 2 * (K : ℝ) ^ 2 := by positivity
    have hmul2 := mul_le_mul_of_nonneg_left hs6' hc2
    linarith
  let φ : ℝ := 8 * η ^ 2 * (Q : ℝ) ^ 2 * (1 + 2 * (Q : ℝ)) * (1 + β ^ 2 * (K : ℝ) ^ 2)
  have hβK_ne : β ^ 2 * (K : ℝ) ^ 2 ≠ 0 := hα.ne'
  have hcoef1 : (1 + (β ^ 2 * (K : ℝ) ^ 2)⁻¹) * (Q : ℝ) *
      (8 * (Q : ℝ) * (1 + 2 * (Q : ℝ)) * η ^ 2 * β ^ 2 * (K : ℝ) ^ 2) = φ := by
    dsimp only [φ]; field_simp; ring
  have hcoef2 : (Q : ℝ) * ((1 + β ^ 2 * (K : ℝ) ^ 2) *
      (8 * (Q : ℝ) * (1 + 2 * (Q : ℝ)) * η ^ 2)) = φ := by
    dsimp only [φ]; ring
  have hsum_s : (∑ s ∈ Finset.Ico (t - τ) t, ∫ ω, S7 s ω ∂μ) ≤
      8 * (Q : ℝ) * (1 + 2 * (Q : ℝ)) * η ^ 2 * β ^ 2 * (K : ℝ) ^ 2 *
        ((τ : ℝ) * (σ ^ 2 / bmin + Γ_het) +
          ∑ s ∈ Finset.Ico (t - τ) t, ∑ u ∈ Finset.Ico (s - τ) (s + 1), Gf u) := by
    calc
      (∑ s ∈ Finset.Ico (t - τ) t, ∫ ω, S7 s ω ∂μ)
        ≤ ∑ s ∈ Finset.Ico (t - τ) t,
            8 * (Q : ℝ) * (1 + 2 * (Q : ℝ)) * η ^ 2 * β ^ 2 * (K : ℝ) ^ 2 *
              (σ ^ 2 / bmin + Γ_het + ∑ u ∈ Finset.Ico (s - τ) (s + 1), Gf u) :=
          Finset.sum_le_sum fun s _ ↦ (hstep_bd s).2
      _ = 8 * (Q : ℝ) * (1 + 2 * (Q : ℝ)) * η ^ 2 * β ^ 2 * (K : ℝ) ^ 2 *
            (((Finset.Ico (t - τ) t).card : ℝ) * (σ ^ 2 / bmin + Γ_het) +
              ∑ s ∈ Finset.Ico (t - τ) t, ∑ u ∈ Finset.Ico (s - τ) (s + 1), Gf u) := by
          simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ 8 * (Q : ℝ) * (1 + 2 * (Q : ℝ)) * η ^ 2 * β ^ 2 * (K : ℝ) ^ 2 *
            ((τ : ℝ) * (σ ^ 2 / bmin + Γ_het) +
              ∑ s ∈ Finset.Ico (t - τ) t, ∑ u ∈ Finset.Ico (s - τ) (s + 1), Gf u) := by
          have hc0 : 0 ≤ 8 * (Q : ℝ) * (1 + 2 * (Q : ℝ)) * η ^ 2 * β ^ 2 * (K : ℝ) ^ 2 := by
            positivity
          refine mul_le_mul_of_nonneg_left ?_ hc0
          have hcard : ((Finset.Ico (t - τ) t).card : ℝ) ≤ (τ : ℝ) := by
            rw [Nat.card_Ico]
            exact Nat.cast_le.mpr (by omega)
          have hsg_nn : 0 ≤ σ ^ 2 / bmin + Γ_het := by
            have h0 := hhet ⟨0, hn⟩ (0 : EuclideanSpace ℝ (Fin d))
            have h1 := sq_nonneg ‖gradient (localObjective p ℓ ⟨0, hn⟩) 0 -
              gradient (globalObjective n p ℓ) 0‖
            have hΓ : 0 ≤ Γ_het := h1.trans h0
            positivity
          nlinarith
  have hsum_u : (∑ u ∈ Finset.Ico (t - τ) (t + 1), Gf u) ≤
      Gf t + ∑ s ∈ Finset.Ico (t - τ) t, ∑ u ∈ Finset.Ico (s - τ) (s + 1), Gf u := by
    rw [Finset.sum_Ico_succ_top (Nat.sub_le t τ)]
    have hle : (∑ s ∈ Finset.Ico (t - τ) t, Gf s) ≤
        ∑ s ∈ Finset.Ico (t - τ) t, ∑ u ∈ Finset.Ico (s - τ) (s + 1), Gf u := by
      refine Finset.sum_le_sum fun s _ ↦ ?_
      have hs_mem : s ∈ Finset.Ico (s - τ) (s + 1) := by
        rw [Finset.mem_Ico]
        omega
      exact Finset.single_le_sum (fun u _ ↦ hGf_nn u) hs_mem
    linarith
  have hi_bd : ∀ i : Fin n, (∑ q : Fin Q, ∫ ω,
      ‖delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1 -
        serverIterate ℓ b η β w₀ clientSel delay batches ω t‖ ^ 2 ∂μ) ≤
      φ * (((τ : ℝ) ^ 2 + 1) * (σ ^ 2 / bmin + Γ_het + Gf t) +
        ((τ : ℝ) + 1) * ∑ s ∈ Finset.Ico (t - τ) t,
          ∑ u ∈ Finset.Ico (s - τ) (s + 1), Gf u) := by
    intro i
    have hsum_u' : σ ^ 2 / bmin + Γ_het + ∑ u ∈ Finset.Ico (t - τ) (t + 1), Gf u ≤
        σ ^ 2 / bmin + Γ_het +
          (Gf t + ∑ s ∈ Finset.Ico (t - τ) t, ∑ u ∈ Finset.Ico (s - τ) (s + 1), Gf u) := by
      linarith
    calc
      (∑ q : Fin Q, ∫ ω,
          ‖delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1 -
            serverIterate ℓ b η β w₀ clientSel delay batches ω t‖ ^ 2 ∂μ)
        ≤ ∑ _q : Fin Q, (
            (1 + (β ^ 2 * (K : ℝ) ^ 2)⁻¹) * (τ : ℝ) *
              (∑ s ∈ Finset.Ico (t - τ) t, ∫ ω, S7 s ω ∂μ) +
            (1 + β ^ 2 * (K : ℝ) ^ 2) * (8 * (Q : ℝ) * (1 + 2 * (Q : ℝ)) * η ^ 2) *
              (σ ^ 2 / bmin + Γ_het + ∑ u ∈ Finset.Ico (t - τ) (t + 1), Gf u)) :=
          Finset.sum_le_sum fun q _ ↦ hiq_bound i q
      _ = ((1 + (β ^ 2 * (K : ℝ) ^ 2)⁻¹) * (Q : ℝ)) * (τ : ℝ) *
            (∑ s ∈ Finset.Ico (t - τ) t, ∫ ω, S7 s ω ∂μ) +
          ((Q : ℝ) * ((1 + β ^ 2 * (K : ℝ) ^ 2) * (8 * (Q : ℝ) * (1 + 2 * (Q : ℝ)) * η ^ 2))) *
            (σ ^ 2 / bmin + Γ_het + ∑ u ∈ Finset.Ico (t - τ) (t + 1), Gf u) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ ((1 + (β ^ 2 * (K : ℝ) ^ 2)⁻¹) * (Q : ℝ)) * (τ : ℝ) *
            (8 * (Q : ℝ) * (1 + 2 * (Q : ℝ)) * η ^ 2 * β ^ 2 * (K : ℝ) ^ 2 *
              ((τ : ℝ) * (σ ^ 2 / bmin + Γ_het) +
                ∑ s ∈ Finset.Ico (t - τ) t, ∑ u ∈ Finset.Ico (s - τ) (s + 1), Gf u)) +
          φ * (σ ^ 2 / bmin + Γ_het +
            (Gf t + ∑ s ∈ Finset.Ico (t - τ) t, ∑ u ∈ Finset.Ico (s - τ) (s + 1), Gf u)) := by
          have hc1 : 0 ≤ ((1 + (β ^ 2 * (K : ℝ) ^ 2)⁻¹) * (Q : ℝ)) * (τ : ℝ) := by positivity
          have hφ0 : 0 ≤ φ := by positivity
          have hm1 := mul_le_mul_of_nonneg_left hsum_s hc1
          have hm2 := mul_le_mul_of_nonneg_left hsum_u' hφ0
          rw [hcoef2]
          linarith
      _ = φ * ((τ : ℝ) * ((τ : ℝ) * (σ ^ 2 / bmin + Γ_het) +
            ∑ s ∈ Finset.Ico (t - τ) t, ∑ u ∈ Finset.Ico (s - τ) (s + 1), Gf u) +
          (σ ^ 2 / bmin + Γ_het +
            (Gf t + ∑ s ∈ Finset.Ico (t - τ) t, ∑ u ∈ Finset.Ico (s - τ) (s + 1), Gf u))) := by
          rw [← hcoef1]
          ring
      _ ≤ φ * (((τ : ℝ) ^ 2 + 1) * (σ ^ 2 / bmin + Γ_het + Gf t) +
            ((τ : ℝ) + 1) * ∑ s ∈ Finset.Ico (t - τ) t,
              ∑ u ∈ Finset.Ico (s - τ) (s + 1), Gf u) := by
          have hφ0 : 0 ≤ φ := by positivity
          refine mul_le_mul_of_nonneg_left ?_ hφ0
          have hGt0 : 0 ≤ Gf t := hGf_nn t
          nlinarith [sq_nonneg (τ : ℝ)]
  calc
    (n : ℝ)⁻¹ * (∑ i : Fin n, ∑ q : Fin Q, ∫ ω,
        ‖delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1 -
          serverIterate ℓ b η β w₀ clientSel delay batches ω t‖ ^ 2 ∂μ)
      ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, φ * (((τ : ℝ) ^ 2 + 1) * (σ ^ 2 / bmin + Γ_het + Gf t) +
          ((τ : ℝ) + 1) * ∑ s ∈ Finset.Ico (t - τ) t,
            ∑ u ∈ Finset.Ico (s - τ) (s + 1), Gf u) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hi_bd i)
          (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = φ * (((τ : ℝ) ^ 2 + 1) * (σ ^ 2 / bmin + Γ_het + Gf t) +
          ((τ : ℝ) + 1) * ∑ s ∈ Finset.Ico (t - τ) t,
            ∑ u ∈ Finset.Ico (s - τ) (s + 1), Gf u) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]

/-- Master telescoping convergence bound for FedBuff across `T` server updates for any positive
stepsizes `0 < η`, `0 < β` satisfying the local step condition and any per-client heterogeneity
bound `Γ_het`. -/
theorem fedBuff_master_convergence_le {n d Q K bmin : ℕ} (hn : 0 < n) {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {L f_star : ℝ} (hsmooth : SmoothObjectives p ℓ L f_star)
    {σ : ℝ} (hvar : BoundedVariance p ℓ σ)
    {γ : ℝ} (hhet : BoundedPopulationDiversity p ℓ γ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [∀ i, IsProbabilityMeasure (p i)]
    {b : Fin n → ℕ} (hQ : 0 < Q) (hK : 0 < K) (hbmin : 0 < bmin) (hb : ∀ i, bmin ≤ b i)
    {τ : ℕ} {clientSel : ℕ → Fin K → Ω → Fin n} {delay : ℕ → Fin n → Ω → ℕ}
    (hstale : BoundedStaleness μ τ clientSel delay)
    {batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i}
    (hsamp : IndependentFedBuffSampling p μ b clientSel delay batches)
    {η β : ℝ} (hη : 0 < η) (hβ : 0 < β)
    (hstep : 4 * (1 + 2 * (Q : ℝ)) * η ^ 2 * L ^ 2 ≤ (2 * (Q : ℝ))⁻¹)
    (w₀ : EuclideanSpace ℝ (Fin d))
    {Γ_het : ℝ} (hhet_del : ∀ i w,
      ‖gradient (localObjective p ℓ i) w - gradient (globalObjective n p ℓ) w‖ ^ 2 ≤ Γ_het)
    (T : ℕ) :
    let φ : ℝ := 8 * η ^ 2 * (Q : ℝ) ^ 2 * (1 + 2 * (Q : ℝ)) * (1 + β ^ 2 * (K : ℝ) ^ 2)
    let α : ℝ := L ^ 2 * (1 + 4 * η * β * (K : ℝ) * L) * φ
    (1 - 4 * η * L * β * (K : ℝ) * (Q : ℝ) - ((τ : ℝ) ^ 2 + 1) * α -
        (τ : ℝ) * ((τ : ℝ) + 1) ^ 2 * α) *
      (∑ t ∈ Finset.range T, ∫ ω, ‖gradient (globalObjective n p ℓ)
        (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ∂μ) ≤
      2 * (globalObjective n p ℓ w₀ - f_star) / (η * β * (K : ℝ) * (Q : ℝ)) +
      4 * η * β * (K : ℝ) * (Q : ℝ) * L * (σ ^ 2 / bmin + γ ^ 2) * (T : ℝ) +
      2 * ((τ : ℝ) ^ 2 + 1) * α * (σ ^ 2 / bmin + Γ_het) * (T : ℝ) := by
  intro φ α
  have hsmooth' := hsmooth; rw [smoothObjectives_iff] at hsmooth'
  have hL : 0 < L := hsmooth'.1
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let F : ℕ → ℝ := fun t ↦ ∫ ω, globalObjective n p ℓ
    (serverIterate ℓ b η β w₀ clientSel delay batches ω t) ∂μ
  let Gf : ℕ → ℝ := fun t ↦ ∫ ω, ‖gradient (globalObjective n p ℓ)
    (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ∂μ
  have hGf_nn : ∀ t, 0 ≤ Gf t := fun t ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have h_one : ∀ t : ℕ,
      (η * β * (K : ℝ) * (Q : ℝ) / 2) * (1 - 4 * η * L * β * (K : ℝ) * (Q : ℝ) -
        ((τ : ℝ) ^ 2 + 1) * α) * Gf t ≤
      (F t - F (t + 1)) +
      (η * β * (K : ℝ) * (Q : ℝ) / 2) * α * ((τ : ℝ) + 1) *
        (∑ s ∈ Finset.Ico (t - τ) t, ∑ u ∈ Finset.Ico (s - τ) (s + 1), Gf u) +
      2 * η ^ 2 * L * β ^ 2 * (K : ℝ) ^ 2 * (Q : ℝ) ^ 2 * (σ ^ 2 / bmin + γ ^ 2) +
      (η * β * (K : ℝ) * (Q : ℝ) / 2) * α * ((τ : ℝ) ^ 2 + 1) * (σ ^ 2 / bmin + Γ_het) := by
    intro t
    have hdesc := one_step_expected_descent_le hn hreg hsmooth hvar hhet hQ hbmin hb
      hstale hsamp hη.le hβ.le w₀ t
    have hdrift := sum_expected_delayed_drift_le hn hreg hsmooth hvar hQ hK hbmin hb
      hstale hsamp hβ hstep w₀ hhet_del t
    have h2Q : (Q : ℝ) ≤ 2 * (Q : ℝ) - 1 := by
      have hQ1 : (1 : ℝ) ≤ Q := Nat.one_le_cast.mpr hQ
      linarith
    have hcoefG : (η * β * (K : ℝ) * (Q : ℝ) / 2 -
        2 * η ^ 2 * L * β ^ 2 * (K : ℝ) ^ 2 * (Q : ℝ) ^ 2) * Gf t ≤
        (η * β * (K : ℝ) * (2 * (Q : ℝ) - 1) / 2 -
        2 * η ^ 2 * L * β ^ 2 * (K : ℝ) ^ 2 * (Q : ℝ) ^ 2) * Gf t := by
      refine mul_le_mul_of_nonneg_right ?_ (hGf_nn t)
      have hc : 0 ≤ η * β * (K : ℝ) / 2 := by positivity
      have hm := mul_le_mul_of_nonneg_left h2Q hc
      linarith
    have hcoefD : 0 ≤ η * β * (K : ℝ) * (Q : ℝ) * L ^ 2 * (1 + 4 * η * β * (K : ℝ) * L) / 2 := by
      positivity
    have hD_rew : (η * β * (K : ℝ) * (Q : ℝ) * L ^ 2 *
        (1 + 4 * η * β * (K : ℝ) * L) / (2 * (n : ℝ))) *
        (∑ i : Fin n, ∑ q : Fin Q, ∫ ω,
          ‖delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1 -
            serverIterate ℓ b η β w₀ clientSel delay batches ω t‖ ^ 2 ∂μ) =
        (η * β * (K : ℝ) * (Q : ℝ) * L ^ 2 * (1 + 4 * η * β * (K : ℝ) * L) / 2) *
        ((n : ℝ)⁻¹ * (∑ i : Fin n, ∑ q : Fin Q, ∫ ω,
          ‖delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1 -
            serverIterate ℓ b η β w₀ clientSel delay batches ω t‖ ^ 2 ∂μ)) := by
      ring
    have hD_bd := mul_le_mul_of_nonneg_left hdrift hcoefD
    rw [← hD_rew] at hD_bd
    have halg1 : (η * β * (K : ℝ) * (Q : ℝ) * L ^ 2 * (1 + 4 * η * β * (K : ℝ) * L) / 2) *
        (φ * (((τ : ℝ) ^ 2 + 1) * (σ ^ 2 / bmin + Γ_het + Gf t) +
          ((τ : ℝ) + 1) * ∑ s ∈ Finset.Ico (t - τ) t,
            ∑ u ∈ Finset.Ico (s - τ) (s + 1), Gf u)) =
        (η * β * (K : ℝ) * (Q : ℝ) / 2) * α * ((τ : ℝ) ^ 2 + 1) * (σ ^ 2 / bmin + Γ_het) +
        (η * β * (K : ℝ) * (Q : ℝ) / 2) * (((τ : ℝ) ^ 2 + 1) * α) * Gf t +
        (η * β * (K : ℝ) * (Q : ℝ) / 2) * α * ((τ : ℝ) + 1) *
          (∑ s ∈ Finset.Ico (t - τ) t, ∑ u ∈ Finset.Ico (s - τ) (s + 1), Gf u) := by
      dsimp only [α]
      ring
    have halg2 : (η * β * (K : ℝ) * (Q : ℝ) / 2) * (1 - 4 * η * L * β * (K : ℝ) * (Q : ℝ) -
        ((τ : ℝ) ^ 2 + 1) * α) * Gf t =
        (η * β * (K : ℝ) * (Q : ℝ) / 2 -
          2 * η ^ 2 * L * β ^ 2 * (K : ℝ) ^ 2 * (Q : ℝ) ^ 2) * Gf t -
        (η * β * (K : ℝ) * (Q : ℝ) / 2) * (((τ : ℝ) ^ 2 + 1) * α) * Gf t := by
      ring
    linarith
  have hsum_step := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ h_one t
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum_step
  have htele : (∑ t ∈ Finset.range T, (F t - F (t + 1))) = F 0 - F T := by
    clear hsum_step
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hF0 : F 0 = globalObjective n p ℓ w₀ := by
    dsimp only [F]
    simp [serverIterate_zero, measureReal_def]
  have hFT : f_star ≤ F T := by
    have hfT_int := integrable_globalObjective_serverIterate hn hreg hsmooth hvar hQ hbmin hb
      hsamp η β w₀ T
    have hmono := integral_mono (integrable_const (μ := μ) f_star) hfT_int
      fun ω ↦ hsmooth'.2.2 (serverIterate ℓ b η β w₀ clientSel delay batches ω T)
    simpa [F, measureReal_def] using hmono
  have hIco_bd := sum_Ico_sum_Ico_le T τ Gf hGf_nn
  have hc_ico : 0 ≤ (η * β * (K : ℝ) * (Q : ℝ) / 2) * α * ((τ : ℝ) + 1) := by positivity
  have hico_mul := mul_le_mul_of_nonneg_left hIco_bd hc_ico
  have halg_ico : (η * β * (K : ℝ) * (Q : ℝ) / 2) * α * ((τ : ℝ) + 1) *
      ((τ : ℝ) * ((τ : ℝ) + 1) * ∑ u ∈ Finset.range T, Gf u) =
      (η * β * (K : ℝ) * (Q : ℝ) / 2) * ((τ : ℝ) * ((τ : ℝ) + 1) ^ 2 * α) *
        ∑ t ∈ Finset.range T, Gf t := by
    ring
  have hcomb : (η * β * (K : ℝ) * (Q : ℝ) / 2) *
      (1 - 4 * η * L * β * (K : ℝ) * (Q : ℝ) - ((τ : ℝ) ^ 2 + 1) * α -
        (τ : ℝ) * ((τ : ℝ) + 1) ^ 2 * α) *
      (∑ t ∈ Finset.range T, Gf t) ≤
      (globalObjective n p ℓ w₀ - f_star) +
      2 * η ^ 2 * L * β ^ 2 * (K : ℝ) ^ 2 * (Q : ℝ) ^ 2 * (σ ^ 2 / bmin + γ ^ 2) * (T : ℝ) +
      (η * β * (K : ℝ) * (Q : ℝ) / 2) * α * ((τ : ℝ) ^ 2 + 1) *
        (σ ^ 2 / bmin + Γ_het) * (T : ℝ) := by
    have hleft_eq : (η * β * (K : ℝ) * (Q : ℝ) / 2) *
        (1 - 4 * η * L * β * (K : ℝ) * (Q : ℝ) - ((τ : ℝ) ^ 2 + 1) * α -
          (τ : ℝ) * ((τ : ℝ) + 1) ^ 2 * α) *
        (∑ t ∈ Finset.range T, Gf t) =
        (η * β * (K : ℝ) * (Q : ℝ) / 2) *
          (1 - 4 * η * L * β * (K : ℝ) * (Q : ℝ) - ((τ : ℝ) ^ 2 + 1) * α) *
          (∑ t ∈ Finset.range T, Gf t) -
        (η * β * (K : ℝ) * (Q : ℝ) / 2) * ((τ : ℝ) * ((τ : ℝ) + 1) ^ 2 * α) *
          (∑ t ∈ Finset.range T, Gf t) := by
      ring
    linarith
  have hscale_pos : 0 < 2 / (η * β * (K : ℝ) * (Q : ℝ)) := by positivity
  have hmul_scale := mul_le_mul_of_nonneg_left hcomb hscale_pos.le
  have hΓ_nn : 0 ≤ Γ_het := by
    have h0 := hhet_del ⟨0, hn⟩ (0 : EuclideanSpace ℝ (Fin d))
    have h1 := sq_nonneg ‖gradient (localObjective p ℓ ⟨0, hn⟩) 0 -
      gradient (globalObjective n p ℓ) 0‖
    linarith
  have hterm3_le : ((τ : ℝ) ^ 2 + 1) * α * (σ ^ 2 / bmin + Γ_het) * (T : ℝ) ≤
      2 * ((τ : ℝ) ^ 2 + 1) * α * (σ ^ 2 / bmin + Γ_het) * (T : ℝ) := by
    have hpos_term : 0 ≤ ((τ : ℝ) ^ 2 + 1) * α * (σ ^ 2 / bmin + Γ_het) * (T : ℝ) := by
      positivity
    linarith
  calc
    (1 - 4 * η * L * β * (K : ℝ) * (Q : ℝ) - ((τ : ℝ) ^ 2 + 1) * α -
        (τ : ℝ) * ((τ : ℝ) + 1) ^ 2 * α) *
      (∑ t ∈ Finset.range T, ∫ ω, ‖gradient (globalObjective n p ℓ)
        (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ∂μ)
      = (2 / (η * β * (K : ℝ) * (Q : ℝ))) * ((η * β * (K : ℝ) * (Q : ℝ) / 2) *
          (1 - 4 * η * L * β * (K : ℝ) * (Q : ℝ) - ((τ : ℝ) ^ 2 + 1) * α -
            (τ : ℝ) * ((τ : ℝ) + 1) ^ 2 * α) *
          (∑ t ∈ Finset.range T, Gf t)) := by
          field_simp
          ring
    _ ≤ (2 / (η * β * (K : ℝ) * (Q : ℝ))) * ((globalObjective n p ℓ w₀ - f_star) +
          2 * η ^ 2 * L * β ^ 2 * (K : ℝ) ^ 2 * (Q : ℝ) ^ 2 * (σ ^ 2 / bmin + γ ^ 2) * (T : ℝ) +
          (η * β * (K : ℝ) * (Q : ℝ) / 2) * α * ((τ : ℝ) ^ 2 + 1) *
            (σ ^ 2 / bmin + Γ_het) * (T : ℝ)) := hmul_scale
    _ = 2 * (globalObjective n p ℓ w₀ - f_star) / (η * β * (K : ℝ) * (Q : ℝ)) +
          4 * η * β * (K : ℝ) * (Q : ℝ) * L * (σ ^ 2 / bmin + γ ^ 2) * (T : ℝ) +
          ((τ : ℝ) ^ 2 + 1) * α * (σ ^ 2 / bmin + Γ_het) * (T : ℝ) := by
          field_simp
          ring
    _ ≤ 2 * (globalObjective n p ℓ w₀ - f_star) / (η * β * (K : ℝ) * (Q : ℝ)) +
          4 * η * β * (K : ℝ) * (Q : ℝ) * L * (σ ^ 2 / bmin + γ ^ 2) * (T : ℝ) +
          2 * ((τ : ℝ) ^ 2 + 1) * α * (σ ^ 2 / bmin + Γ_het) * (T : ℝ) := by
          linarith

private lemma one_le_add_one_pow_three (τ : ℕ) : (1 : ℝ) ≤ ((τ : ℝ) + 1) ^ 3 := by
  have h0 : (0 : ℝ) ≤ τ := Nat.cast_nonneg τ
  have h1 : (1 : ℝ) ≤ (τ : ℝ) + 1 := by linarith
  have h2 : (1 : ℝ) ≤ ((τ : ℝ) + 1) * ((τ : ℝ) + 1) := by nlinarith
  calc
    (1 : ℝ) ≤ ((τ : ℝ) + 1) * ((τ : ℝ) + 1) * ((τ : ℝ) + 1) := by nlinarith
    _ = ((τ : ℝ) + 1) ^ 3 := by ring

private lemma fedBuff_convergence_general {n d Q K bmin T : ℕ} (hn : 0 < n) {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {L f_star : ℝ} (hsmooth : SmoothObjectives p ℓ L f_star)
    {σ : ℝ} (hvar : BoundedVariance p ℓ σ)
    {γ : ℝ} (hhet : BoundedPopulationDiversity p ℓ γ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [∀ i, IsProbabilityMeasure (p i)]
    {b : Fin n → ℕ} (hQ : 0 < Q) (hK : 0 < K) (hbmin : 0 < bmin) (hb : ∀ i, bmin ≤ b i)
    {τ : ℕ} {clientSel : ℕ → Fin K → Ω → Fin n} {delay : ℕ → Fin n → Ω → ℕ}
    (hstale : BoundedStaleness μ τ clientSel delay)
    {batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i}
    (hsamp : IndependentFedBuffSampling p μ b clientSel delay batches)
    {β c_lo c_hi : ℝ} (hc_lo : 0 < c_lo) (hβK_lo : c_lo ≤ β * (K : ℝ))
    (hβK_hi : β * (K : ℝ) ≤ c_hi)
    (w₀ : EuclideanSpace ℝ (Fin d))
    {Γ_het : ℝ} (hhet_del : ∀ i w,
      ‖gradient (localObjective p ℓ i) w - gradient (globalObjective n p ℓ) w‖ ^ 2 ≤ Γ_het)
    (hT₁ : (256 : ℝ) * L * c_hi ^ 2 ≤ T)
    (hT₂ : (160 : ℝ) * L * ((Q : ℝ) + 7) * ((τ : ℝ) + 1) ^ 3 * ((1 + c_hi ^ 2) / 2) ≤ T) :
    let η : ℝ := ((Q : ℝ) * Real.sqrt (L * (T : ℝ)))⁻¹
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient (globalObjective n p ℓ)
        (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ∂μ) ≤
      8 * Real.sqrt L * (globalObjective n p ℓ w₀ - f_star) / (c_lo * Real.sqrt T) +
      16 * c_hi * Real.sqrt L * (σ ^ 2 / bmin + γ ^ 2) / Real.sqrt T +
      160 * (1 + c_hi ^ 2) * L * ((Q : ℝ) + 1) * ((τ : ℝ) ^ 2 + 1) *
        (σ ^ 2 / bmin + Γ_het) / T := by
  intro η
  have hsmooth' := hsmooth; rw [smoothObjectives_iff] at hsmooth'
  have hL : 0 < L := hsmooth'.1
  have hc_hi : 0 < c_hi := lt_of_lt_of_le hc_lo (hβK_lo.trans hβK_hi)
  have hT_pos : (0 : ℝ) < T := by
    have h0 : (0 : ℝ) < 256 * L * c_hi ^ 2 := by positivity
    exact lt_of_lt_of_le h0 hT₁
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hβ_pos : 0 < β := by nlinarith
  have hη_pos : 0 < η := by positivity
  have hQ_ge : (1 : ℝ) ≤ Q := Nat.one_le_cast.mpr hQ
  have hτ_nn : (0 : ℝ) ≤ τ := Nat.cast_nonneg τ
  have h640L : 640 * L ≤ (T : ℝ) := by
    have h1 : (1 : ℝ) ≤ (1 + c_hi ^ 2) / 2 * 2 := by nlinarith [sq_nonneg c_hi]
    have h2 : (8 : ℝ) ≤ (Q : ℝ) + 7 := by linarith
    have h3 : (1 : ℝ) ≤ ((τ : ℝ) + 1) ^ 3 := one_le_add_one_pow_three τ
    have h4 : 640 * L ≤ 160 * L * ((Q : ℝ) + 7) * ((τ : ℝ) + 1) ^ 3 * ((1 + c_hi ^ 2) / 2) := by
      have hc0 : (1 / 2 : ℝ) ≤ (1 + c_hi ^ 2) / 2 := by nlinarith [sq_nonneg c_hi]
      calc
        640 * L = 160 * L * 8 * 1 * (1 / 2) := by ring
        _ ≤ 160 * L * ((Q : ℝ) + 7) * ((τ : ℝ) + 1) ^ 3 * ((1 + c_hi ^ 2) / 2) := by gcongr
    exact h4.trans hT₂
  have hstep : 4 * (1 + 2 * (Q : ℝ)) * η ^ 2 * L ^ 2 ≤ (2 * (Q : ℝ))⁻¹ := by
    have hnum : 8 * (1 + 2 * (Q : ℝ)) * L ≤ (Q : ℝ) * (T : ℝ) := by
      have h1 : 8 * (1 + 2 * (Q : ℝ)) * L ≤ 24 * (Q : ℝ) * L := by nlinarith
      have h2 : 24 * (Q : ℝ) * L ≤ (Q : ℝ) * (640 * L) := by nlinarith
      have h3 : (Q : ℝ) * (640 * L) ≤ (Q : ℝ) * (T : ℝ) :=
        mul_le_mul_of_nonneg_left h640L (by positivity)
      linarith
    have hη_sq : η ^ 2 = ((Q : ℝ) ^ 2 * (L * (T : ℝ)))⁻¹ := by
      dsimp only [η]
      rw [inv_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hQne : (Q : ℝ) ≠ 0 := by positivity
    have hLne : L ≠ 0 := hL.ne'
    have hTne : (T : ℝ) ≠ 0 := hT_pos.ne'
    calc
      4 * (1 + 2 * (Q : ℝ)) * η ^ 2 * L ^ 2
        = (4 * (1 + 2 * (Q : ℝ)) * L ^ 2) / ((Q : ℝ) ^ 2 * (L * (T : ℝ))) := by
          rw [hη_sq, div_eq_inv_mul]; ring
      _ ≤ (2 * (Q : ℝ))⁻¹ := by
          rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hmul := mul_le_mul_of_nonneg_right hnum (by positivity : 0 ≤ (Q : ℝ) * L)
          linarith
  have hmaster := fedBuff_master_convergence_le hn hreg hsmooth hvar hhet hQ hK hbmin hb
    hstale hsamp hη_pos hβ_pos hstep w₀ hhet_del T
  dsimp only at hmaster
  set φ : ℝ := 8 * η ^ 2 * (Q : ℝ) ^ 2 * (1 + 2 * (Q : ℝ)) * (1 + β ^ 2 * (K : ℝ) ^ 2)
  set α : ℝ := L ^ 2 * (1 + 4 * η * β * (K : ℝ) * L) * φ
  set Gsum := ∑ t ∈ Finset.range T, ∫ ω, ‖gradient (globalObjective n p ℓ)
    (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ∂μ
  have hGsum_nn : 0 ≤ Gsum :=
    Finset.sum_nonneg fun t _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have h16sqrt : 16 * c_hi * Real.sqrt L ≤ Real.sqrt T := by
    refine Real.le_sqrt_of_sq_le ?_
    have hsq : (16 * c_hi * Real.sqrt L) ^ 2 = 256 * L * c_hi ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hL.le]
      ring
    linarith
  have hsqrtLT_pos : 0 < Real.sqrt (L * (T : ℝ)) := by positivity
  have hηQ_eq : η * (Q : ℝ) = (Real.sqrt (L * (T : ℝ)))⁻¹ := by
    dsimp only [η]
    have hQne : (Q : ℝ) ≠ 0 := by positivity
    field_simp
  have hsqrt_div : L / Real.sqrt (L * (T : ℝ)) = Real.sqrt L / Real.sqrt T := by
    rw [Real.sqrt_mul hL.le]
    have hsL : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
    calc
      L / (Real.sqrt L * Real.sqrt T) =
          (Real.sqrt L * Real.sqrt L) / (Real.sqrt L * Real.sqrt T) := by
        rw [Real.mul_self_sqrt hL.le]
      _ = Real.sqrt L / Real.sqrt T := mul_div_mul_left _ _ hsL
  have hsqrt_div_le : L / Real.sqrt (L * (T : ℝ)) ≤ (16 * c_hi)⁻¹ := by
    have hsL : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
    calc
      L / Real.sqrt (L * (T : ℝ)) = Real.sqrt L / Real.sqrt T := hsqrt_div
      _ ≤ Real.sqrt L / (16 * c_hi * Real.sqrt L) :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg L) (by positivity) h16sqrt
      _ = (16 * c_hi)⁻¹ := by field_simp
  have hterm1 : 4 * η * L * β * (K : ℝ) * (Q : ℝ) ≤ 1 / 4 := by
    calc
      4 * η * L * β * (K : ℝ) * (Q : ℝ)
        = 4 * (β * (K : ℝ)) * (η * (Q : ℝ) * L) := by ring
      _ ≤ 4 * c_hi * ((Real.sqrt (L * (T : ℝ)))⁻¹ * L) := by
          rw [hηQ_eq]
          gcongr
      _ = 4 * c_hi * (L / Real.sqrt (L * (T : ℝ))) := by rw [div_eq_inv_mul, mul_comm L _]
      _ ≤ 4 * c_hi * (16 * c_hi)⁻¹ := mul_le_mul_of_nonneg_left hsqrt_div_le (by positivity)
      _ = 1 / 4 := by field_simp; ring
  have hηβKL_le : 1 + 4 * η * β * (K : ℝ) * L ≤ 5 / 4 := by
    have hle : 4 * η * β * (K : ℝ) * L ≤ 4 * η * L * β * (K : ℝ) * (Q : ℝ) := by
      have h0 : 0 ≤ 4 * η * β * (K : ℝ) * L := by positivity
      calc
        4 * η * β * (K : ℝ) * L = (4 * η * β * (K : ℝ) * L) * 1 := by ring
        _ ≤ (4 * η * β * (K : ℝ) * L) * (Q : ℝ) := mul_le_mul_of_nonneg_left hQ_ge h0
        _ = 4 * η * L * β * (K : ℝ) * (Q : ℝ) := by ring
    linarith
  have hφ_eq : φ = 8 * (1 + 2 * (Q : ℝ)) * (1 + β ^ 2 * (K : ℝ) ^ 2) / (L * (T : ℝ)) := by
    have hηQ_sq : (η * (Q : ℝ)) ^ 2 = (L * (T : ℝ))⁻¹ := by
      rw [hηQ_eq, inv_pow, Real.sq_sqrt (by positivity)]
    calc
      φ = 8 * (η * (Q : ℝ)) ^ 2 * (1 + 2 * (Q : ℝ)) * (1 + β ^ 2 * (K : ℝ) ^ 2) := by
          dsimp only [φ]; ring
      _ = 8 * (1 + 2 * (Q : ℝ)) * (1 + β ^ 2 * (K : ℝ) ^ 2) / (L * (T : ℝ)) := by
          rw [hηQ_sq, div_eq_inv_mul]; ring
  have hβK_sq : 1 + β ^ 2 * (K : ℝ) ^ 2 ≤ 1 + c_hi ^ 2 := by
    have hsq : (β * (K : ℝ)) ^ 2 ≤ c_hi ^ 2 :=
      pow_le_pow_left₀ (by positivity) hβK_hi 2
    linarith
  have hφ_bd : φ ≤ 8 * (1 + 2 * (Q : ℝ)) * (1 + c_hi ^ 2) / (L * (T : ℝ)) := by
    rw [hφ_eq]
    have h8 : 0 ≤ 8 * (1 + 2 * (Q : ℝ)) := by positivity
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hβK_sq h8) (by positivity)
  have hα_bd : α ≤ 10 * (1 + 2 * (Q : ℝ)) * (1 + c_hi ^ 2) * L / (T : ℝ) := by
    calc
      α = L ^ 2 * (1 + 4 * η * β * (K : ℝ) * L) * φ := rfl
      _ ≤ L ^ 2 * (5 / 4) * (8 * (1 + 2 * (Q : ℝ)) * (1 + c_hi ^ 2) / (L * (T : ℝ))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hηβKL_le (sq_nonneg L))
            hφ_bd (by positivity) (by positivity)
      _ = 10 * (1 + 2 * (Q : ℝ)) * (1 + c_hi ^ 2) * L / (T : ℝ) := by
          have hLne : L ≠ 0 := hL.ne'
          field_simp
          ring
  have hτ_poly : ((τ : ℝ) ^ 2 + 1) + (τ : ℝ) * ((τ : ℝ) + 1) ^ 2 ≤ ((τ : ℝ) + 1) ^ 3 := by
    have hnn : (0 : ℝ) ≤ 2 * (τ : ℝ) ^ 2 + 2 * (τ : ℝ) := by positivity
    linarith
  have hterm23 : ((τ : ℝ) ^ 2 + 1) * α + (τ : ℝ) * ((τ : ℝ) + 1) ^ 2 * α ≤ 1 / 4 := by
    have hQ7 : 1 + 2 * (Q : ℝ) ≤ 2 * ((Q : ℝ) + 7) := by linarith
    calc
      ((τ : ℝ) ^ 2 + 1) * α + (τ : ℝ) * ((τ : ℝ) + 1) ^ 2 * α
        = (((τ : ℝ) ^ 2 + 1) + (τ : ℝ) * ((τ : ℝ) + 1) ^ 2) * α := by ring
      _ ≤ ((τ : ℝ) + 1) ^ 3 * (10 * (1 + 2 * (Q : ℝ)) * (1 + c_hi ^ 2) * L / (T : ℝ)) :=
          mul_le_mul hτ_poly hα_bd (by positivity) (by positivity)
      _ ≤ ((τ : ℝ) + 1) ^ 3 * (10 * (2 * ((Q : ℝ) + 7)) * (1 + c_hi ^ 2) * L / (T : ℝ)) := by
          gcongr
      _ = (40 * L * ((Q : ℝ) + 7) * ((τ : ℝ) + 1) ^ 3 * ((1 + c_hi ^ 2) / 2)) / (T : ℝ) := by
          ring
      _ ≤ (T : ℝ) / (4 * (T : ℝ)) := by
          rw [div_le_div_iff₀ hT_pos (by positivity)]
          have hmul := mul_le_mul_of_nonneg_right hT₂ (by positivity : (0 : ℝ) ≤ T)
          linarith
      _ = 1 / 4 := by
          have hTne : (T : ℝ) ≠ 0 := hT_pos.ne'
          field_simp
  have hM_ge : (1 / 4 : ℝ) ≤ 1 - 4 * η * L * β * (K : ℝ) * (Q : ℝ) -
      ((τ : ℝ) ^ 2 + 1) * α - (τ : ℝ) * ((τ : ℝ) + 1) ^ 2 * α := by
    linarith
  have hGsum_4 : (1 / 4 : ℝ) * Gsum ≤
      2 * (globalObjective n p ℓ w₀ - f_star) / (η * β * (K : ℝ) * (Q : ℝ)) +
      4 * η * β * (K : ℝ) * (Q : ℝ) * L * (σ ^ 2 / bmin + γ ^ 2) * (T : ℝ) +
      2 * ((τ : ℝ) ^ 2 + 1) * α * (σ ^ 2 / bmin + Γ_het) * (T : ℝ) :=
    (mul_le_mul_of_nonneg_right hM_ge hGsum_nn).trans hmaster
  have h_gap_nn : 0 ≤ globalObjective n p ℓ w₀ - f_star :=
    sub_nonneg.mpr (hsmooth'.2.2 w₀)
  have h_var_het_nn : 0 ≤ σ ^ 2 / bmin + γ ^ 2 := by positivity
  have h_var_del_nn : 0 ≤ σ ^ 2 / bmin + Γ_het := by
    have h0 := hhet_del ⟨0, hn⟩ (0 : EuclideanSpace ℝ (Fin d))
    have h1 := sq_nonneg ‖gradient (localObjective p ℓ ⟨0, hn⟩) 0 -
      gradient (globalObjective n p ℓ) 0‖
    have hΓ : 0 ≤ Γ_het := h1.trans h0
    positivity
  have h_rhs1 : 2 * (globalObjective n p ℓ w₀ - f_star) / (η * β * (K : ℝ) * (Q : ℝ)) ≤
      2 * Real.sqrt L * (globalObjective n p ℓ w₀ - f_star) * (T : ℝ) /
        (c_lo * Real.sqrt T) := by
    have hden_ge : (η * (Q : ℝ)) * c_lo ≤ η * β * (K : ℝ) * (Q : ℝ) := by
      have h1 : (η * (Q : ℝ)) * c_lo ≤ (η * (Q : ℝ)) * (β * (K : ℝ)) :=
        mul_le_mul_of_nonneg_left hβK_lo (by positivity)
      linarith
    have hdiv := div_le_div_of_nonneg_left
      (mul_nonneg zero_le_two h_gap_nn) (by positivity) hden_ge
    refine hdiv.trans_eq ?_
    rw [hηQ_eq, Real.sqrt_mul hL.le]
    have hTne : (T : ℝ) ≠ 0 := hT_pos.ne'
    have hsL : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
    have hsT : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
    have hTsq : Real.sqrt T * Real.sqrt T = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
    calc
      2 * (globalObjective n p ℓ w₀ - f_star) / ((Real.sqrt L * Real.sqrt T)⁻¹ * c_lo)
        = 2 * (globalObjective n p ℓ w₀ - f_star) * Real.sqrt L * (Real.sqrt T * Real.sqrt T) /
            (c_lo * Real.sqrt T) := by
          field_simp
      _ = 2 * Real.sqrt L * (globalObjective n p ℓ w₀ - f_star) * (T : ℝ) /
            (c_lo * Real.sqrt T) := by
          rw [hTsq]
          ring
  have h_rhs2 : 4 * η * β * (K : ℝ) * (Q : ℝ) * L * (σ ^ 2 / bmin + γ ^ 2) * (T : ℝ) ≤
      4 * c_hi * Real.sqrt L * (σ ^ 2 / bmin + γ ^ 2) * (T : ℝ) / Real.sqrt T := by
    have hηQL : η * (Q : ℝ) * L = Real.sqrt L / Real.sqrt T := by
      rw [hηQ_eq, ← hsqrt_div, div_eq_inv_mul, mul_comm]
    have hfac : 0 ≤ 4 * (Real.sqrt L / Real.sqrt T) * (σ ^ 2 / bmin + γ ^ 2) * (T : ℝ) := by
      positivity
    calc
      4 * η * β * (K : ℝ) * (Q : ℝ) * L * (σ ^ 2 / bmin + γ ^ 2) * (T : ℝ)
        = (β * (K : ℝ)) * (4 * (η * (Q : ℝ) * L) * (σ ^ 2 / bmin + γ ^ 2) * (T : ℝ)) := by ring
      _ = (β * (K : ℝ)) * (4 * (Real.sqrt L / Real.sqrt T) * (σ ^ 2 / bmin + γ ^ 2) * (T : ℝ)) := by
          rw [hηQL]
      _ ≤ c_hi * (4 * (Real.sqrt L / Real.sqrt T) * (σ ^ 2 / bmin + γ ^ 2) * (T : ℝ)) :=
          mul_le_mul_of_nonneg_right hβK_hi hfac
      _ = 4 * c_hi * Real.sqrt L * (σ ^ 2 / bmin + γ ^ 2) * (T : ℝ) / Real.sqrt T := by ring
  have h_rhs3 : 2 * ((τ : ℝ) ^ 2 + 1) * α * (σ ^ 2 / bmin + Γ_het) * (T : ℝ) ≤
      40 * (1 + c_hi ^ 2) * L * ((Q : ℝ) + 1) * ((τ : ℝ) ^ 2 + 1) * (σ ^ 2 / bmin + Γ_het) := by
    have hQ1 : 1 + 2 * (Q : ℝ) ≤ 2 * ((Q : ℝ) + 1) := by linarith
    have hc_pre : 0 ≤ 2 * ((τ : ℝ) ^ 2 + 1) := by positivity
    have hc_post : 0 ≤ (σ ^ 2 / bmin + Γ_het) * (T : ℝ) :=
      mul_nonneg h_var_del_nn hT_pos.le
    calc
      2 * ((τ : ℝ) ^ 2 + 1) * α * (σ ^ 2 / bmin + Γ_het) * (T : ℝ)
        = (2 * ((τ : ℝ) ^ 2 + 1) * α) * ((σ ^ 2 / bmin + Γ_het) * (T : ℝ)) := by ring
      _ ≤ (2 * ((τ : ℝ) ^ 2 + 1) * (10 * (1 + 2 * (Q : ℝ)) * (1 + c_hi ^ 2) * L / (T : ℝ))) *
            ((σ ^ 2 / bmin + Γ_het) * (T : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα_bd hc_pre) hc_post
      _ ≤ (2 * ((τ : ℝ) ^ 2 + 1) * (10 * (2 * ((Q : ℝ) + 1)) * (1 + c_hi ^ 2) * L / (T : ℝ))) *
            ((σ ^ 2 / bmin + Γ_het) * (T : ℝ)) := by
          gcongr
      _ = 40 * (1 + c_hi ^ 2) * L * ((Q : ℝ) + 1) * ((τ : ℝ) ^ 2 + 1) *
            (σ ^ 2 / bmin + Γ_het) := by
          have hTne : (T : ℝ) ≠ 0 := hT_pos.ne'
          field_simp
          ring
  calc
    (T : ℝ)⁻¹ * Gsum = (4 / (T : ℝ)) * ((1 / 4 : ℝ) * Gsum) := by
      rw [div_eq_inv_mul]
      ring
    _ ≤ (4 / (T : ℝ)) * (
          2 * (globalObjective n p ℓ w₀ - f_star) / (η * β * (K : ℝ) * (Q : ℝ)) +
          4 * η * β * (K : ℝ) * (Q : ℝ) * L * (σ ^ 2 / bmin + γ ^ 2) * (T : ℝ) +
          2 * ((τ : ℝ) ^ 2 + 1) * α * (σ ^ 2 / bmin + Γ_het) * (T : ℝ)) :=
        mul_le_mul_of_nonneg_left hGsum_4 (by positivity)
    _ ≤ (4 / (T : ℝ)) * (
          2 * Real.sqrt L * (globalObjective n p ℓ w₀ - f_star) * (T : ℝ) /
            (c_lo * Real.sqrt T) +
          4 * c_hi * Real.sqrt L * (σ ^ 2 / bmin + γ ^ 2) * (T : ℝ) / Real.sqrt T +
          40 * (1 + c_hi ^ 2) * L * ((Q : ℝ) + 1) * ((τ : ℝ) ^ 2 + 1) *
            (σ ^ 2 / bmin + Γ_het)) := by
        gcongr
    _ = 8 * Real.sqrt L * (globalObjective n p ℓ w₀ - f_star) / (c_lo * Real.sqrt T) +
          16 * c_hi * Real.sqrt L * (σ ^ 2 / bmin + γ ^ 2) / Real.sqrt T +
          160 * (1 + c_hi ^ 2) * L * ((Q : ℝ) + 1) * ((τ : ℝ) ^ 2 + 1) *
            (σ ^ 2 / bmin + Γ_het) / (T : ℝ) := by
        have hTne : (T : ℝ) ≠ 0 := hT_pos.ne'
        field_simp
        ring

private lemma het_sq_le_n_mul_gamma_sq {n d : ℕ} (hn : 0 < n) {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    {γ : ℝ} (hhet : BoundedPopulationDiversity p ℓ γ)
    (i : Fin n) (w : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (localObjective p ℓ i) w - gradient (globalObjective n p ℓ) w‖ ^ 2 ≤
      (n : ℝ) * γ ^ 2 := by
  rw [boundedPopulationDiversity_iff] at hhet
  have hdiv := hhet.2 w
  have hsingle : ‖gradient (localObjective p ℓ i) w - gradient (globalObjective n p ℓ) w‖ ^ 2 ≤
      ∑ j : Fin n,
        ‖gradient (localObjective p ℓ j) w - gradient (globalObjective n p ℓ) w‖ ^ 2 :=
    Finset.single_le_sum
      (f := fun j ↦ ‖gradient (localObjective p ℓ j) w - gradient (globalObjective n p ℓ) w‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc
    ‖gradient (localObjective p ℓ i) w - gradient (globalObjective n p ℓ) w‖ ^ 2
      ≤ (n : ℝ) * ((n : ℝ)⁻¹ * ∑ j : Fin n,
          ‖gradient (localObjective p ℓ j) w - gradient (globalObjective n p ℓ) w‖ ^ 2) := by
        rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
        exact hsingle
    _ ≤ (n : ℝ) * γ ^ 2 := mul_le_mul_of_nonneg_left hdiv hn_pos.le

/-- Convergence rate of FedBuff for any general server stepsize `β` satisfying `c_lo ≤ β * K ≤ c_hi`
with `0 < c_lo`. -/
theorem fedBuff_convergence_of_general_server_stepsize {n d Q K bmin T : ℕ} (hn : 0 < n)
    {S : Fin n → Type*} [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {L f_star : ℝ} (hsmooth : SmoothObjectives p ℓ L f_star)
    {σ : ℝ} (hvar : BoundedVariance p ℓ σ)
    {γ : ℝ} (hhet : BoundedPopulationDiversity p ℓ γ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [∀ i, IsProbabilityMeasure (p i)]
    {b : Fin n → ℕ} (hQ : 0 < Q) (hK : 0 < K) (hbmin : 0 < bmin) (hb : ∀ i, bmin ≤ b i)
    {τ : ℕ} {clientSel : ℕ → Fin K → Ω → Fin n} {delay : ℕ → Fin n → Ω → ℕ}
    (hstale : BoundedStaleness μ τ clientSel delay)
    {batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i}
    (hsamp : IndependentFedBuffSampling p μ b clientSel delay batches)
    {β c_lo c_hi : ℝ} (hc_lo : 0 < c_lo) (hβK_lo : c_lo ≤ β * (K : ℝ))
    (hβK_hi : β * (K : ℝ) ≤ c_hi)
    (w₀ : EuclideanSpace ℝ (Fin d))
    (hT₁ : (256 : ℝ) * L * c_hi ^ 2 ≤ T)
    (hT₂ : (160 : ℝ) * L * ((Q : ℝ) + 7) * ((τ : ℝ) + 1) ^ 3 * ((1 + c_hi ^ 2) / 2) ≤ T) :
    let η : ℝ := ((Q : ℝ) * Real.sqrt (L * (T : ℝ)))⁻¹
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient (globalObjective n p ℓ)
        (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ∂μ) ≤
      8 * Real.sqrt L * (globalObjective n p ℓ w₀ - f_star) / (c_lo * Real.sqrt T) +
      16 * c_hi * Real.sqrt L * (σ ^ 2 / bmin + γ ^ 2) / Real.sqrt T +
      160 * (1 + c_hi ^ 2) * L * ((Q : ℝ) + 1) * ((τ : ℝ) ^ 2 + 1) *
        (σ ^ 2 / bmin + n * γ ^ 2) / T :=
  fedBuff_convergence_general hn hreg hsmooth hvar hhet hQ hK hbmin hb hstale hsamp
    hc_lo hβK_lo hβK_hi w₀ (het_sq_le_n_mul_gamma_sq hn hhet) hT₁ hT₂

private lemma fedBuff_standard_stepsize_T_bounds {Q τ : ℕ} {L : ℝ} (hL : 0 < L) (hQ : 0 < Q)
    {T : ℕ} (hT : (160 : ℝ) * L * ((Q : ℝ) + 7) * ((τ : ℝ) + 1) ^ 3 ≤ T) :
    (256 : ℝ) * L * (1 : ℝ) ^ 2 ≤ T ∧
    (160 : ℝ) * L * ((Q : ℝ) + 7) * ((τ : ℝ) + 1) ^ 3 * ((1 + (1 : ℝ) ^ 2) / 2) ≤ T := by
  have hQ_ge : (1 : ℝ) ≤ Q := Nat.one_le_cast.mpr hQ
  have h1 : (8 : ℝ) ≤ (Q : ℝ) + 7 := by linarith
  have h2 : (1 : ℝ) ≤ ((τ : ℝ) + 1) ^ 3 := one_le_add_one_pow_three τ
  have h3 : (256 : ℝ) * L ≤ 160 * L * ((Q : ℝ) + 7) * ((τ : ℝ) + 1) ^ 3 := by
    calc
      (256 : ℝ) * L ≤ 160 * L * 8 * 1 := by linarith
      _ ≤ 160 * L * ((Q : ℝ) + 7) * ((τ : ℝ) + 1) ^ 3 := by gcongr
  exact ⟨by linarith, by simpa using hT⟩

/-- Non-convex first-order stationary convergence rate of FedBuff with unbounded gradients under
`β = 1 / K` and `η = 1 / (Q √(L T))` for any `T ≥ 160 L (Q + 7) (τ + 1)^3`. -/
theorem fedBuff_convergence {n d Q K bmin T : ℕ} (hn : 0 < n) {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {L f_star : ℝ} (hsmooth : SmoothObjectives p ℓ L f_star)
    {σ : ℝ} (hvar : BoundedVariance p ℓ σ)
    {γ : ℝ} (hhet : BoundedPopulationDiversity p ℓ γ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [∀ i, IsProbabilityMeasure (p i)]
    {b : Fin n → ℕ} (hQ : 0 < Q) (hK : 0 < K) (hbmin : 0 < bmin) (hb : ∀ i, bmin ≤ b i)
    {τ : ℕ} {clientSel : ℕ → Fin K → Ω → Fin n} {delay : ℕ → Fin n → Ω → ℕ}
    (hstale : BoundedStaleness μ τ clientSel delay)
    {batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i}
    (hsamp : IndependentFedBuffSampling p μ b clientSel delay batches)
    (w₀ : EuclideanSpace ℝ (Fin d))
    (hT : (160 : ℝ) * L * ((Q : ℝ) + 7) * ((τ : ℝ) + 1) ^ 3 ≤ T) :
    let β : ℝ := (K : ℝ)⁻¹
    let η : ℝ := ((Q : ℝ) * Real.sqrt (L * (T : ℝ)))⁻¹
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient (globalObjective n p ℓ)
        (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ∂μ) ≤
      8 * Real.sqrt L * (globalObjective n p ℓ w₀ - f_star) / Real.sqrt T +
      16 * Real.sqrt L * (σ ^ 2 / bmin + γ ^ 2) / Real.sqrt T +
      320 * L * ((Q : ℝ) + 1) * ((τ : ℝ) ^ 2 + 1) * (σ ^ 2 / bmin + n * γ ^ 2) / T := by
  have hβK : (K : ℝ)⁻¹ * (K : ℝ) = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hK.ne')
  have hsmooth' := hsmooth; rw [smoothObjectives_iff] at hsmooth'
  obtain ⟨hT₁, hT₂⟩ := fedBuff_standard_stepsize_T_bounds hsmooth'.1 hQ hT
  have hgen := fedBuff_convergence_general hn hreg hsmooth hvar hhet hQ hK hbmin hb
    hstale hsamp zero_lt_one hβK.ge hβK.le w₀ (het_sq_le_n_mul_gamma_sq hn hhet) hT₁ hT₂
  refine hgen.trans_eq ?_
  ring

/-- Sharpened non-convex convergence rate of FedBuff under uniform bounded heterogeneity
`‖∇ f_i(w) - ∇ f(w)‖^2 ≤ γ^2`, replacing `n * γ^2` with `γ^2` in the third term. -/
theorem fedBuff_convergence_of_uniform_heterogeneity {n d Q K bmin T : ℕ} (hn : 0 < n)
    {S : Fin n → Type*} [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {L f_star : ℝ} (hsmooth : SmoothObjectives p ℓ L f_star)
    {σ : ℝ} (hvar : BoundedVariance p ℓ σ)
    {γ : ℝ} (hunif : UniformBoundedHeterogeneity p ℓ γ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [∀ i, IsProbabilityMeasure (p i)]
    {b : Fin n → ℕ} (hQ : 0 < Q) (hK : 0 < K) (hbmin : 0 < bmin) (hb : ∀ i, bmin ≤ b i)
    {τ : ℕ} {clientSel : ℕ → Fin K → Ω → Fin n} {delay : ℕ → Fin n → Ω → ℕ}
    (hstale : BoundedStaleness μ τ clientSel delay)
    {batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i}
    (hsamp : IndependentFedBuffSampling p μ b clientSel delay batches)
    (w₀ : EuclideanSpace ℝ (Fin d))
    (hT : (160 : ℝ) * L * ((Q : ℝ) + 7) * ((τ : ℝ) + 1) ^ 3 ≤ T) :
    let β : ℝ := (K : ℝ)⁻¹
    let η : ℝ := ((Q : ℝ) * Real.sqrt (L * (T : ℝ)))⁻¹
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient (globalObjective n p ℓ)
        (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ∂μ) ≤
      8 * Real.sqrt L * (globalObjective n p ℓ w₀ - f_star) / Real.sqrt T +
      16 * Real.sqrt L * (σ ^ 2 / bmin + γ ^ 2) / Real.sqrt T +
      320 * L * ((Q : ℝ) + 1) * ((τ : ℝ) ^ 2 + 1) * (σ ^ 2 / bmin + γ ^ 2) / T := by
  have hhet := boundedPopulationDiversity_of_uniform hn hunif
  have hβK : (K : ℝ)⁻¹ * (K : ℝ) = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hK.ne')
  have hsmooth' := hsmooth; rw [smoothObjectives_iff] at hsmooth'
  have hunif' := hunif; rw [uniformBoundedHeterogeneity_iff] at hunif'
  obtain ⟨hT₁, hT₂⟩ := fedBuff_standard_stepsize_T_bounds hsmooth'.1 hQ hT
  have hgen := fedBuff_convergence_general hn hreg hsmooth hvar hhet hQ hK hbmin hb
    hstale hsamp zero_lt_one hβK.ge hβK.le w₀ hunif'.2 hT₁ hT₂
  refine hgen.trans_eq ?_
  ring

end Convergence

end Papers.arxiv_2210_01161
