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

import PaperLib.Optimization.FirstOrder.Smoothness
import Papers.arxiv_2210_01161.Coupling
import Papers.arxiv_2210_01161.Integrability
import Papers.arxiv_2210_01161.Preliminaries
import Papers.arxiv_2210_01161.TowerExpectations
import Papers.arxiv_2210_01161.Trajectory

/-!
# One-Step Expected Descent Inequality for FedBuff

Formalization of Equations `(11)`–`(19)` in Section 3 of Toghani and Uribe (*Unbounded
Gradients in Federated Learning with Buffered Asynchronous Aggregation*, `arXiv:2210.01161v1`),
establishing the conditional expectation identities for client selection, Cauchy–Schwarz bounds
on aggregated stochastic gradients, and the one-step expected descent recurrence.

## Main declarations

- `Papers.arxiv_2210_01161.delayedLocalIterate`
- `Papers.arxiv_2210_01161.delayedBatchGrad`
- `Papers.arxiv_2210_01161.clientBatchGradSum`
- `Papers.arxiv_2210_01161.clientLocalGradSum`
- `Papers.arxiv_2210_01161.avgClientLocalGradSum`
- `Papers.arxiv_2210_01161.expected_inner_grad_clientSum_ge`
- `Papers.arxiv_2210_01161.expected_norm_sq_clientSum_le`
- `Papers.arxiv_2210_01161.expected_grad_avg_sub_norm_sq_le`
- `Papers.arxiv_2210_01161.sum_expected_norm_sq_batchSum_le`
- `Papers.arxiv_2210_01161.one_step_expected_descent_le`

## Source correspondence

- Equations `(11)`–`(12)`:
  `serverIterate_succ_eq_sub_smul_sum` and `one_step_expected_descent_le`.
- Equation `(13)`: `expected_inner_grad_clientSum_ge`.
- Equation `(14)`: `expected_norm_sq_clientSum_le`.
- Equation `(16)`: `expected_grad_avg_sub_norm_sq_le`.
- Equations `(17)`–`(18)`:
  `sum_expected_norm_sq_batchSum_le`.
- Equations `(15)` and `(19)`:
  `one_step_expected_descent_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Topology ENNReal

namespace Papers.arxiv_2210_01161

section Descent

/-- Delayed local iterate `w_{i, q}^{\tau_i^t}` along a FedBuff trajectory. -/
noncomputable def delayedLocalIterate {n d Q K : ℕ} {S : Fin n → Type*} {Ω : Type*}
    (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ) (b : Fin n → ℕ)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (clientSel : ℕ → Fin K → Ω → Fin n) (delay : ℕ → Fin n → Ω → ℕ)
    (batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i)
    (ω : Ω) (t : ℕ) (i : Fin n) (q : ℕ) : EuclideanSpace ℝ (Fin d) :=
  localIterate (ℓ i) η (b i)
    (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω))
    (fun q' r ↦ batches t i q' r ω) q

/-- Evaluation lemma for `delayedLocalIterate`. -/
theorem delayedLocalIterate_apply {n d Q K : ℕ} {S : Fin n → Type*} {Ω : Type*}
    (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ) (b : Fin n → ℕ)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (clientSel : ℕ → Fin K → Ω → Fin n) (delay : ℕ → Fin n → Ω → ℕ)
    (batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i)
    (ω : Ω) (t : ℕ) (i : Fin n) (q : ℕ) :
    delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q =
      localIterate (ℓ i) η (b i)
        (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω))
        (fun q' r ↦ batches t i q' r ω) q := by rfl

/-- Delayed mini-batch stochastic gradient `∇ f̃_i(w_{i, q}^{\tau_i^t}, D_{i, q}^t)`. -/
noncomputable def delayedBatchGrad {n d Q K : ℕ} {S : Fin n → Type*} {Ω : Type*}
    (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ) (b : Fin n → ℕ)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (clientSel : ℕ → Fin K → Ω → Fin n) (delay : ℕ → Fin n → Ω → ℕ)
    (batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i)
    (ω : Ω) (t : ℕ) (i : Fin n) (q : Fin Q) : EuclideanSpace ℝ (Fin d) :=
  gradient (fun x ↦ batchObjective (ℓ i) (b i) x (fun r ↦ batches t i q r ω))
    (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1)

/-- Evaluation lemma for `delayedBatchGrad`. -/
theorem delayedBatchGrad_apply {n d Q K : ℕ} {S : Fin n → Type*} {Ω : Type*}
    (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ) (b : Fin n → ℕ)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (clientSel : ℕ → Fin K → Ω → Fin n) (delay : ℕ → Fin n → Ω → ℕ)
    (batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i)
    (ω : Ω) (t : ℕ) (i : Fin n) (q : Fin Q) :
    delayedBatchGrad ℓ b η β w₀ clientSel delay batches ω t i q =
      gradient (fun x ↦ batchObjective (ℓ i) (b i) x (fun r ↦ batches t i q r ω))
        (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1) := by rfl

/-- Sum of `Q` delayed mini-batch gradients `g̃_i^t = ∑ q, ∇ f̃_i(w_{i, q}^{\tau_i^t})`. -/
noncomputable def clientBatchGradSum {n d Q K : ℕ} {S : Fin n → Type*} {Ω : Type*}
    (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ) (b : Fin n → ℕ)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (clientSel : ℕ → Fin K → Ω → Fin n) (delay : ℕ → Fin n → Ω → ℕ)
    (batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i)
    (ω : Ω) (t : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  ∑ q : Fin Q, delayedBatchGrad ℓ b η β w₀ clientSel delay batches ω t i q

/-- Evaluation lemma for `clientBatchGradSum`. -/
theorem clientBatchGradSum_apply {n d Q K : ℕ} {S : Fin n → Type*} {Ω : Type*}
    (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ) (b : Fin n → ℕ)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (clientSel : ℕ → Fin K → Ω → Fin n) (delay : ℕ → Fin n → Ω → ℕ)
    (batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i)
    (ω : Ω) (t : ℕ) (i : Fin n) :
    clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t i =
      ∑ q : Fin Q, delayedBatchGrad ℓ b η β w₀ clientSel delay batches ω t i q := by rfl

/-- Sum of `Q` delayed full local gradients `g_i^t = ∑ q, ∇ f_i(w_{i, q}^{\tau_i^t})`. -/
noncomputable def clientLocalGradSum {n d Q K : ℕ} {S : Fin n → Type*} {Ω : Type*}
    [∀ i, MeasurableSpace (S i)] (p : ∀ i, Measure (S i))
    (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ) (b : Fin n → ℕ)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (clientSel : ℕ → Fin K → Ω → Fin n) (delay : ℕ → Fin n → Ω → ℕ)
    (batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i)
    (ω : Ω) (t : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  ∑ q : Fin Q, gradient (localObjective p ℓ i)
    (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1)

/-- Evaluation lemma for `clientLocalGradSum`. -/
theorem clientLocalGradSum_apply {n d Q K : ℕ} {S : Fin n → Type*} {Ω : Type*}
    [∀ i, MeasurableSpace (S i)] (p : ∀ i, Measure (S i))
    (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ) (b : Fin n → ℕ)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (clientSel : ℕ → Fin K → Ω → Fin n) (delay : ℕ → Fin n → Ω → ℕ)
    (batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i)
    (ω : Ω) (t : ℕ) (i : Fin n) :
    clientLocalGradSum p ℓ b η β w₀ clientSel delay batches ω t i =
      ∑ q : Fin Q, gradient (localObjective p ℓ i)
        (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1) := by rfl

/-- Average delayed full local gradient `g^t = (1 / n) • ∑ i, g_i^t`. -/
noncomputable def avgClientLocalGradSum (n : ℕ) {d Q K : ℕ} {S : Fin n → Type*} {Ω : Type*}
    [∀ i, MeasurableSpace (S i)] (p : ∀ i, Measure (S i))
    (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ) (b : Fin n → ℕ)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (clientSel : ℕ → Fin K → Ω → Fin n) (delay : ℕ → Fin n → Ω → ℕ)
    (batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i)
    (ω : Ω) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (n : ℝ)⁻¹ • ∑ i : Fin n,
    clientLocalGradSum p ℓ b η β w₀ clientSel delay batches ω t i

/-- Evaluation lemma for `avgClientLocalGradSum`. -/
theorem avgClientLocalGradSum_apply (n : ℕ) {d Q K : ℕ} {S : Fin n → Type*} {Ω : Type*}
    [∀ i, MeasurableSpace (S i)] (p : ∀ i, Measure (S i))
    (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ) (b : Fin n → ℕ)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (clientSel : ℕ → Fin K → Ω → Fin n) (delay : ℕ → Fin n → Ω → ℕ)
    (batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i)
    (ω : Ω) (t : ℕ) :
    avgClientLocalGradSum n p ℓ b η β w₀ clientSel delay batches ω t =
      (n : ℝ)⁻¹ • ∑ i : Fin n,
        clientLocalGradSum p ℓ b η β w₀ clientSel delay batches ω t i := by rfl

/-- Server iterate update written as `w^{t+1} = w^t - (η * β) • ∑ k, g̃_{i_{t,k}}^t` under causal
download timestamps. -/
theorem serverIterate_succ_eq_sub_smul_sum {n d Q K : ℕ} {S : Fin n → Type*} {Ω : Type*}
    (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ) (b : Fin n → ℕ)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (clientSel : ℕ → Fin K → Ω → Fin n) (delay : ℕ → Fin n → Ω → ℕ)
    (batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i)
    (ω : Ω) (t : ℕ) (hdelay : ∀ i, delay t i ω ≤ t) :
    serverIterate ℓ b η β w₀ clientSel delay batches ω (t + 1) =
      serverIterate ℓ b η β w₀ clientSel delay batches ω t -
        (η * β) • ∑ k : Fin K,
          clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t (clientSel t k ω) := by
  rw [serverIterate_succ_of_delay_le ℓ b η β w₀ clientSel delay batches ω t hdelay]
  congr 1
  have hterm : ∀ k : Fin K,
      clientUpdate (ℓ (clientSel t k ω)) η (b (clientSel t k ω))
        (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t (clientSel t k ω) ω))
        (fun q r ↦ batches t (clientSel t k ω) q r ω) =
      η • clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t (clientSel t k ω) := by
    intro k
    rw [clientUpdate_eq_sum]
    rfl
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.smul_sum, smul_smul, mul_comm β η]

private lemma measurable_histBatchGradSum {n d Q : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ) (b : Fin n → ℕ) (η : ℝ) (i : Fin n) :
    Measurable (fun h : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) ×
        (∀ j : Fin n, Fin Q → Fin (b j) → S j) ↦
      ∑ q : Fin Q, gradient (fun x ↦ batchObjective (ℓ i) (b i) x (h.2.2 i q))
        (localIterate (ℓ i) η (b i) (h.2.1 i) (h.2.2 i) q.1)) := by
  have hreg' := hreg; rw [differentiableStochasticLoss_iff] at hreg'
  let bg : EuclideanSpace ℝ (Fin d) × (Fin (b i) → S i) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ gradient (fun x ↦ batchObjective (ℓ i) (b i) x z.2) z.1
  have hbg : Measurable bg :=
    measurable_batchGradient_single (m := b i) (hreg'.1 i) (hreg'.2.1 i) (hreg'.2.2.1 i)
  let w_i : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) ×
      (∀ j : Fin n, Fin Q → Fin (b j) → S j) → EuclideanSpace ℝ (Fin d) := fun h ↦ h.2.1 i
  let bat_i : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) ×
      (∀ j : Fin n, Fin Q → Fin (b j) → S j) → Fin Q → Fin (b i) → S i := fun h ↦ h.2.2 i
  have hw_i : Measurable w_i :=
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  have hbat_i : Measurable bat_i :=
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
  let term (q : Fin Q) (h : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) ×
      (∀ j : Fin n, Fin Q → Fin (b j) → S j)) : EuclideanSpace ℝ (Fin d) :=
    bg (localIterate (ℓ i) η (b i) (w_i h) (bat_i h) q.1, bat_i h q)
  have hterm : ∀ q : Fin Q, Measurable (term q) := fun q ↦
    hbg.comp (((measurable_localIterate_uncurry hreg i η q.1).comp
      (hw_i.prodMk hbat_i)).prodMk ((measurable_pi_apply q).comp hbat_i))
  exact Finset.measurable_sum Finset.univ fun q _ ↦ hterm q

private lemma measurable_clientBatchGradSum {n d Q K : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ) (b : Fin n → ℕ) (η β : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d))
    {Ω : Type*} [MeasurableSpace Ω]
    {clientSel : ℕ → Fin K → Ω → Fin n} (hcs : ∀ t k, Measurable (clientSel t k))
    {delay : ℕ → Fin n → Ω → ℕ} (hdel : ∀ t i, Measurable (delay t i))
    (hdel_le : ∀ t i ω, delay t i ω ≤ t)
    {batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i}
    (hbat : ∀ s i q r, Measurable (batches s i q r))
    (t : ℕ) (i : Fin n) :
    Measurable (fun ω ↦ clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t i) := by
  have hreg' := hreg; rw [differentiableStochasticLoss_iff] at hreg'
  let bg : EuclideanSpace ℝ (Fin d) × (Fin (b i) → S i) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ gradient (fun x ↦ batchObjective (ℓ i) (b i) x z.2) z.1
  have hbg : Measurable bg :=
    measurable_batchGradient_single (m := b i) (hreg'.1 i) (hreg'.2.1 i) (hreg'.2.2.1 i)
  let term (q : Fin Q) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
    bg (localIterate (ℓ i) η (b i)
      (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω))
      (fun q' r ↦ batches t i q' r ω) q.1,
      fun r ↦ batches t i q r ω)
  have hterm : ∀ q : Fin Q, Measurable (term q) := fun q ↦
    hbg.comp ((measurable_localIterate_delayed hreg b η β w₀ hcs hdel hbat t hdel_le i q.1).prodMk
      (measurable_pi_iff.mpr fun r ↦ hbat t i q r))
  exact Finset.measurable_sum Finset.univ fun q _ ↦ hterm q

private lemma integrable_norm_sq_clientBatchGradSum {n d Q K bmin : ℕ} {S : Fin n → Type*}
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
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin n) :
    Integrable (fun ω ↦
      ‖clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t i‖ ^ 2) μ := by
  have hstale' := hstale; rw [boundedStaleness_iff] at hstale'
  have hsamp' := hsamp; rw [independentFedBuffSampling_iff] at hsamp'
  have hmeas : Measurable (fun ω ↦
      ‖clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t i‖ ^ 2) :=
    (measurable_clientBatchGradSum hreg b η β w₀ hsamp'.1 hsamp'.2.1 hstale'.1 hsamp'.2.2.1
      t i).norm.pow_const 2
  have hsum : Integrable (fun ω ↦ (Q : ℝ) * ∑ q : Fin Q,
      ‖delayedBatchGrad ℓ b η β w₀ clientSel delay batches ω t i q‖ ^ 2) μ :=
    (integrable_finsetSum Finset.univ fun q _ ↦
      integrable_norm_sq_batchGrad_delayed hreg hsmooth hvar hQ hbmin hb hstale hsamp
        η β w₀ t i q).const_mul (Q : ℝ)
  refine hsum.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hcs := norm_sum_sq_le_card_mul_sum_norm_sq (Finset.univ : Finset (Fin Q))
    (fun q ↦ delayedBatchGrad ℓ b η β w₀ clientSel delay batches ω t i q)
  simpa [clientBatchGradSum] using hcs

private lemma integrable_norm_sq_grad_diff_delayed {n d Q K bmin : ℕ} {S : Fin n → Type*}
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
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin n) (q : ℕ) :
    Integrable (fun ω ↦
      ‖gradient (localObjective p ℓ i)
          (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q) -
        gradient (localObjective p ℓ i)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2) μ := by
  have hsmooth' := hsmooth; rw [smoothObjectives_iff] at hsmooth'
  have hstale' := hstale; rw [boundedStaleness_iff] at hstale'
  have hsamp' := hsamp; rw [independentFedBuffSampling_iff] at hsamp'
  rcases hsamp' with ⟨hcs, hdel, hbat, _⟩
  have hloc_meas := measurable_localIterate_delayed hreg b η β w₀ hcs hdel hbat t hstale'.1 i q
  have hw_meas := measurable_serverIterate hreg b η β w₀ hcs hdel hbat t
  have hmeas : Measurable (fun ω ↦
      ‖gradient (localObjective p ℓ i)
          (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q) -
        gradient (localObjective p ℓ i)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2) :=
    (((hsmooth'.2.1 i).continuous_grad.measurable.comp hloc_meas).sub
      ((hsmooth'.2.1 i).continuous_grad.measurable.comp hw_meas)).norm.pow_const 2
  have hl1 := integrable_norm_sq_grad_localObjective_delayed hreg hsmooth hvar hQ hbmin hb
    hstale hsamp η β w₀ t i q
  have hl2 := integrable_norm_sq_grad_localObjective hreg hsmooth hvar hQ hbmin hb hsamp
    η β w₀ i t
  have hrhs : Integrable (fun ω ↦
      2 * ‖gradient (localObjective p ℓ i)
          (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q)‖ ^ 2 +
      2 * ‖gradient (localObjective p ℓ i)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2) μ :=
    (hl1.const_mul 2).add (hl2.const_mul 2)
  refine hrhs.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sub_eq_add_neg]
  have h2 := norm_add_sq_le_of_pos
    (gradient (localObjective p ℓ i)
      (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q))
    (-gradient (localObjective p ℓ i)
      (serverIterate ℓ b η β w₀ clientSel delay batches ω t)) zero_lt_one
  norm_num at h2
  simpa [norm_neg] using h2

/-- Unbiasedness and lower bound for the expected inner product between `∇ f(w^t)` and the
buffered sum of delayed mini-batch gradients. -/
theorem expected_inner_grad_clientSum_ge {n d Q K bmin : ℕ} (hn : 0 < n) {S : Fin n → Type*}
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
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Integrable (fun ω ↦
      ⟪gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t),
        ∑ k : Fin K, clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t
          (clientSel t k ω)⟫_ℝ) μ ∧
    Integrable (fun ω ↦
      ‖avgClientLocalGradSum n p ℓ b η β w₀ clientSel delay batches ω t -
        (Q : ℝ) • gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2) μ ∧
    ((K : ℝ) * (2 * (Q : ℝ) - 1) / 2) * (∫ ω,
        ‖gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ∂μ) -
      ((K : ℝ) / 2) * (∫ ω,
        ‖avgClientLocalGradSum n p ℓ b η β w₀ clientSel delay batches ω t -
          (Q : ℝ) • gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ∂μ) ≤
      ∫ ω, ⟪gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t),
        ∑ k : Fin K, clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t
          (clientSel t k ω)⟫_ℝ ∂μ := by
  have hb_pos : ∀ j, 0 < b j := fun j ↦ lt_of_lt_of_le hbmin (hb j)
  have hsmooth' := hsmooth; rw [smoothObjectives_iff] at hsmooth'
  have hstale' := hstale; rw [boundedStaleness_iff] at hstale'
  have hsamp' := hsamp; rw [independentFedBuffSampling_iff] at hsamp'
  rcases hsamp' with ⟨hcs, hdel, hbat, _⟩
  have hglob := hasLipschitzGrad_globalObjective hn hsmooth
  let F : Fin n → Ω → ℝ := fun i ω ↦
    ⟪gradient (globalObjective n p ℓ)
        (serverIterate ℓ b η β w₀ clientSel delay batches ω t),
      clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t i⟫_ℝ
  let G : Fin n → Ω → ℝ := fun i ω ↦
    ⟪gradient (globalObjective n p ℓ)
        (serverIterate ℓ b η β w₀ clientSel delay batches ω t),
      clientLocalGradSum p ℓ b η β w₀ clientSel delay batches ω t i⟫_ℝ
  have hFG : ∀ i, Integrable (F i) μ ∧ Integrable (G i) μ ∧
      (∫ ω, F i ω ∂μ) = ∫ ω, G i ω ∂μ := by
    intro i
    have hF_eq : F i = fun ω ↦ ∑ q : Fin Q,
        ⟪gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t),
          delayedBatchGrad ℓ b η β w₀ clientSel delay batches ω t i q⟫_ℝ := by
      ext ω
      simp [F, clientBatchGradSum, inner_sum]
    have hG_eq : G i = fun ω ↦ ∑ q : Fin Q,
        ⟪gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t),
          gradient (localObjective p ℓ i)
            (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1)⟫_ℝ := by
      ext ω
      simp [G, clientLocalGradSum, inner_sum]
    have hq_unb : ∀ q : Fin Q,
        Integrable (fun ω ↦
          ⟪gradient (globalObjective n p ℓ)
              (serverIterate ℓ b η β w₀ clientSel delay batches ω t),
            delayedBatchGrad ℓ b η β w₀ clientSel delay batches ω t i q⟫_ℝ) μ ∧
        (∫ ω, ⟪gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t),
          delayedBatchGrad ℓ b η β w₀ clientSel delay batches ω t i q⟫_ℝ ∂μ) =
        ∫ ω, ⟪gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t),
          gradient (localObjective p ℓ i)
            (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1)⟫_ℝ ∂μ :=
      fun q ↦ integral_inner_grad_batchGrad_eq hn hreg hsmooth hvar hQ hbmin hb hstale hsamp
        η β w₀ t i q
    have hG_q : ∀ q : Fin Q, Integrable (fun ω ↦
        ⟪gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t),
          gradient (localObjective p ℓ i)
            (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1)⟫_ℝ) μ :=
      fun q ↦ integrable_inner_grad_localGrad_delayed hn hreg hsmooth hvar hQ hbmin hb
        hstale hsamp η β w₀ t i q.1
    rw [hF_eq, hG_eq]
    refine ⟨integrable_finsetSum Finset.univ fun q _ ↦ (hq_unb q).1,
      integrable_finsetSum Finset.univ fun q _ ↦ hG_q q, ?_⟩
    rw [integral_finsetSum Finset.univ fun q _ ↦ (hq_unb q).1,
      integral_finsetSum Finset.univ fun q _ ↦ hG_q q]
    exact Finset.sum_congr rfl fun q _ ↦ (hq_unb q).2
  have hF_indep : ∀ k : Fin K, ∀ i : Fin n, IndepFun (clientSel t k) (F i) μ := by
    intro k i
    have hind := indepFun_clientSel_of_boundedStaleness hreg hQ hb_pos hsamp hstale'.1
      η β w₀ t k
    let φ : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) ×
        (∀ j : Fin n, Fin Q → Fin (b j) → S j) → ℝ := fun h ↦
      ⟪gradient (globalObjective n p ℓ) h.1,
        ∑ q : Fin Q, gradient (fun x ↦ batchObjective (ℓ i) (b i) x (h.2.2 i q))
          (localIterate (ℓ i) η (b i) (h.2.1 i) (h.2.2 i) q.1)⟫_ℝ
    have hφ_meas : Measurable φ :=
      continuous_inner.measurable.comp
        ((hglob.continuous_grad.measurable.comp measurable_fst).prodMk
          (measurable_histBatchGradSum hreg b η i))
    exact hind.comp measurable_id hφ_meas
  have hk_eval : ∀ k : Fin K,
      Integrable (fun ω ↦ F (clientSel t k ω) ω) μ ∧
      (∫ ω, F (clientSel t k ω) ω ∂μ) = (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, G i ω ∂μ := by
    intro k
    obtain ⟨hint_k, heq_k⟩ :=
      integral_clientSel_eval hstale hcs t k (fun i ↦ (hFG i).1) (hF_indep k)
    refine ⟨hint_k, heq_k.trans ?_⟩
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ (hFG i).2.2
  have hsum_eq : (fun ω ↦ ⟪gradient (globalObjective n p ℓ)
        (serverIterate ℓ b η β w₀ clientSel delay batches ω t),
      ∑ k : Fin K, clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t
        (clientSel t k ω)⟫_ℝ) =
      fun ω ↦ ∑ k : Fin K, F (clientSel t k ω) ω := by
    ext ω
    simp [F, inner_sum]
  have hint_main : Integrable (fun ω ↦
      ⟪gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t),
        ∑ k : Fin K, clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t
          (clientSel t k ω)⟫_ℝ) μ := by
    rw [hsum_eq]
    exact integrable_finsetSum Finset.univ fun k _ ↦ (hk_eval k).1
  have hG_avg_eq : (fun ω ↦ ⟪gradient (globalObjective n p ℓ)
        (serverIterate ℓ b η β w₀ clientSel delay batches ω t),
      avgClientLocalGradSum n p ℓ b η β w₀ clientSel delay batches ω t⟫_ℝ) =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, G i ω := by
    ext ω
    simp [G, avgClientLocalGradSum, inner_smul_right, inner_sum]
  have hint_G_avg : Integrable (fun ω ↦
      ⟪gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t),
        avgClientLocalGradSum n p ℓ b η β w₀ clientSel delay batches ω t⟫_ℝ) μ := by
    rw [hG_avg_eq]
    exact (integrable_finsetSum Finset.univ fun i _ ↦ (hFG i).2.1).const_mul _
  have hint_G_avg_eq : (∫ ω, ⟪gradient (globalObjective n p ℓ)
        (serverIterate ℓ b η β w₀ clientSel delay batches ω t),
      avgClientLocalGradSum n p ℓ b η β w₀ clientSel delay batches ω t⟫_ℝ ∂μ) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, G i ω ∂μ := by
    rw [hG_avg_eq, integral_const_mul,
      integral_finsetSum Finset.univ fun i _ ↦ (hFG i).2.1]
  have hmain_int : (∫ ω, ⟪gradient (globalObjective n p ℓ)
        (serverIterate ℓ b η β w₀ clientSel delay batches ω t),
      ∑ k : Fin K, clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t
        (clientSel t k ω)⟫_ℝ ∂μ) =
      (K : ℝ) * ∫ ω, ⟪gradient (globalObjective n p ℓ)
        (serverIterate ℓ b η β w₀ clientSel delay batches ω t),
      avgClientLocalGradSum n p ℓ b η β w₀ clientSel delay batches ω t⟫_ℝ ∂μ := by
    rw [hsum_eq, integral_finsetSum Finset.univ fun k _ ↦ (hk_eval k).1]
    simp_rw [(hk_eval _).2, ← hint_G_avg_eq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hint_g_norm : Integrable (fun ω ↦
      ‖gradient (globalObjective n p ℓ)
        (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2) μ :=
    integrable_norm_sq_grad_globalObjective hn hreg hsmooth hvar hQ hbmin hb hsamp η β w₀ t
  have hint_avg_norm : Integrable (fun ω ↦
      ‖avgClientLocalGradSum n p ℓ b η β w₀ clientSel delay batches ω t‖ ^ 2) μ := by
    have hw_meas := measurable_serverIterate hreg b η β w₀ hcs hdel hbat t
    have hmeas_avg : Measurable (fun ω ↦
        ‖avgClientLocalGradSum n p ℓ b η β w₀ clientSel delay batches ω t‖ ^ 2) := by
      refine ((Finset.measurable_sum Finset.univ fun i _ ↦
        Finset.measurable_sum Finset.univ fun q _ ↦ ?_).const_smul
          (n : ℝ)⁻¹).norm.pow_const 2
      have hloc_m := measurable_localIterate_delayed hreg b η β w₀ hcs hdel hbat t hstale'.1 i q.1
      exact (hsmooth'.2.1 i).continuous_grad.measurable.comp hloc_m
    have hsum_loc : Integrable (fun ω ↦ (n : ℝ)⁻¹ * (Q : ℝ) * ∑ i : Fin n, ∑ q : Fin Q,
        ‖gradient (localObjective p ℓ i)
          (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1)‖ ^ 2) μ :=
      (integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun q _ ↦
          integrable_norm_sq_grad_localObjective_delayed hreg hsmooth hvar hQ hbmin hb
            hstale hsamp η β w₀ t i q.1).const_mul _
    refine hsum_loc.mono' hmeas_avg.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    set s := ∑ i : Fin n, clientLocalGradSum p ℓ b η β w₀ clientSel delay batches ω t i
    have h1 : ‖(n : ℝ)⁻¹ • s‖ ^ 2 = ((n : ℝ)⁻¹) ^ 2 * ‖s‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), mul_pow]
    have h2 := norm_sum_sq_le_card_mul_sum_norm_sq (Finset.univ : Finset (Fin n))
      (fun i ↦ clientLocalGradSum p ℓ b η β w₀ clientSel delay batches ω t i)
    have h3 : ∀ i : Fin n,
        ‖clientLocalGradSum p ℓ b η β w₀ clientSel delay batches ω t i‖ ^ 2 ≤
        (Q : ℝ) * ∑ q : Fin Q, ‖gradient (localObjective p ℓ i)
          (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1)‖ ^ 2 :=
      fun i ↦ by
        have hcs_q := norm_sum_sq_le_card_mul_sum_norm_sq (Finset.univ : Finset (Fin Q))
          (fun q ↦ gradient (localObjective p ℓ i)
            (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1))
        simpa [clientLocalGradSum] using hcs_q
    have h4 : ∑ i : Fin n, ‖clientLocalGradSum p ℓ b η β w₀ clientSel delay batches ω t i‖ ^ 2 ≤
        (Q : ℝ) * ∑ i : Fin n, ∑ q : Fin Q, ‖gradient (localObjective p ℓ i)
          (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1)‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ h3 i
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hn_inv : ((n : ℝ)⁻¹) ^ 2 * (n : ℝ) = (n : ℝ)⁻¹ := by
      rw [sq, mul_assoc, inv_mul_cancel₀ hn_ne, mul_one]
    calc
      ‖avgClientLocalGradSum n p ℓ b η β w₀ clientSel delay batches ω t‖ ^ 2
        = ((n : ℝ)⁻¹) ^ 2 * ‖s‖ ^ 2 := h1
      _ ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * ∑ i : Fin n,
            ‖clientLocalGradSum p ℓ b η β w₀ clientSel delay batches ω t i‖ ^ 2) := by
          gcongr
          simpa [s] using h2
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n,
            ‖clientLocalGradSum p ℓ b η β w₀ clientSel delay batches ω t i‖ ^ 2 := by
          rw [← mul_assoc, hn_inv]
      _ ≤ (n : ℝ)⁻¹ * ((Q : ℝ) * ∑ i : Fin n, ∑ q : Fin Q, ‖gradient (localObjective p ℓ i)
            (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1)‖ ^ 2) := by
          gcongr
      _ = (n : ℝ)⁻¹ * (Q : ℝ) * ∑ i : Fin n, ∑ q : Fin Q, ‖gradient (localObjective p ℓ i)
            (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1)‖ ^ 2 := by ring
  have hint_diff : Integrable (fun ω ↦
      ‖avgClientLocalGradSum n p ℓ b η β w₀ clientSel delay batches ω t -
        (Q : ℝ) • gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2) μ := by
    have hw_meas := measurable_serverIterate hreg b η β w₀ hcs hdel hbat t
    have hmeas_avg : Measurable (fun ω ↦
        avgClientLocalGradSum n p ℓ b η β w₀ clientSel delay batches ω t) := by
      refine (Finset.measurable_sum Finset.univ fun i _ ↦
        Finset.measurable_sum Finset.univ fun q _ ↦ ?_).const_smul (n : ℝ)⁻¹
      have hloc_m := measurable_localIterate_delayed hreg b η β w₀ hcs hdel hbat t hstale'.1 i q.1
      exact (hsmooth'.2.1 i).continuous_grad.measurable.comp hloc_m
    have hmeas : Measurable (fun ω ↦
        ‖avgClientLocalGradSum n p ℓ b η β w₀ clientSel delay batches ω t -
          (Q : ℝ) • gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2) :=
      (hmeas_avg.sub ((hglob.continuous_grad.measurable.comp hw_meas).const_smul
        (Q : ℝ))).norm.pow_const 2
    have hrhs : Integrable (fun ω ↦
        2 * ‖avgClientLocalGradSum n p ℓ b η β w₀ clientSel delay batches ω t‖ ^ 2 +
        2 * (Q : ℝ) ^ 2 * ‖gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2) μ :=
      (hint_avg_norm.const_mul 2).add (hint_g_norm.const_mul (2 * (Q : ℝ) ^ 2))
    refine hrhs.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sub_eq_add_neg]
    have h2 := norm_add_sq_le_of_pos
      (avgClientLocalGradSum n p ℓ b η β w₀ clientSel delay batches ω t)
      (-((Q : ℝ) • gradient (globalObjective n p ℓ)
        (serverIterate ℓ b η β w₀ clientSel delay batches ω t))) zero_lt_one
    rw [norm_neg, norm_smul, Real.norm_natCast, mul_pow] at h2
    linarith
  refine ⟨hint_main, hint_diff, ?_⟩
  have hpt : ∀ ω,
      ((2 * (Q : ℝ) - 1) / 2) * ‖gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖avgClientLocalGradSum n p ℓ b η β w₀ clientSel delay batches ω t -
          (Q : ℝ) • gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ≤
        ⟪gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t),
          avgClientLocalGradSum n p ℓ b η β w₀ clientSel delay batches ω t⟫_ℝ := by
    intro ω
    set u := gradient (globalObjective n p ℓ)
      (serverIterate ℓ b η β w₀ clientSel delay batches ω t)
    set v := avgClientLocalGradSum n p ℓ b η β w₀ clientSel delay batches ω t
    have hid : ⟪u, v⟫_ℝ = (Q : ℝ) * ‖u‖ ^ 2 + ⟪u, v - (Q : ℝ) • u⟫_ℝ := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    have hpp := neg_two_mul_inner_le_of_pos u (v - (Q : ℝ) • u) zero_lt_one
    norm_num at hpp
    linarith
  have hint_lhs : Integrable (fun ω ↦
      ((2 * (Q : ℝ) - 1) / 2) * ‖gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖avgClientLocalGradSum n p ℓ b η β w₀ clientSel delay batches ω t -
          (Q : ℝ) • gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2) μ :=
    (hint_g_norm.const_mul _).sub (hint_diff.const_mul _)
  have hmono := integral_mono hint_lhs hint_G_avg hpt
  rw [integral_sub (hint_g_norm.const_mul _) (hint_diff.const_mul _),
    integral_const_mul, integral_const_mul] at hmono
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hmul := mul_le_mul_of_nonneg_left hmono hK0
  rw [hmain_int]
  linarith

/-- Second-moment upper bound on the buffered client mini-batch gradient sum
`‖∑ k, g̃_{i_{t,k}}^t‖ ^ 2`. -/
theorem expected_norm_sq_clientSum_le {n d Q K bmin : ℕ} {S : Fin n → Type*}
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
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Integrable (fun ω ↦
      ‖∑ k : Fin K, clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t
        (clientSel t k ω)‖ ^ 2) μ ∧
    (∫ ω, ‖∑ k : Fin K, clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t
        (clientSel t k ω)‖ ^ 2 ∂μ) ≤
      ((K : ℝ) ^ 2 / (n : ℝ)) * ∑ i : Fin n, ∫ ω,
        ‖clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t i‖ ^ 2 ∂μ := by
  have hb_pos : ∀ j, 0 < b j := fun j ↦ lt_of_lt_of_le hbmin (hb j)
  have hstale' := hstale; rw [boundedStaleness_iff] at hstale'
  have hsamp' := hsamp; rw [independentFedBuffSampling_iff] at hsamp'
  rcases hsamp' with ⟨hcs, hdel, hbat, _⟩
  let F : Fin n → Ω → ℝ := fun i ω ↦
    ‖clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t i‖ ^ 2
  have hF_int : ∀ i, Integrable (F i) μ :=
    fun i ↦ integrable_norm_sq_clientBatchGradSum hreg hsmooth hvar hQ hbmin hb hstale hsamp
      η β w₀ t i
  have hF_indep : ∀ k : Fin K, ∀ i : Fin n, IndepFun (clientSel t k) (F i) μ := by
    intro k i
    have hind := indepFun_clientSel_of_boundedStaleness hreg hQ hb_pos hsamp hstale'.1
      η β w₀ t k
    let φ : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) ×
        (∀ j : Fin n, Fin Q → Fin (b j) → S j) → ℝ := fun h ↦
      ‖∑ q : Fin Q, gradient (fun x ↦ batchObjective (ℓ i) (b i) x (h.2.2 i q))
        (localIterate (ℓ i) η (b i) (h.2.1 i) (h.2.2 i) q.1)‖ ^ 2
    have hφ_meas : Measurable φ := (measurable_histBatchGradSum hreg b η i).norm.pow_const 2
    exact hind.comp measurable_id hφ_meas
  have hk_eval : ∀ k : Fin K,
      Integrable (fun ω ↦ F (clientSel t k ω) ω) μ ∧
      (∫ ω, F (clientSel t k ω) ω ∂μ) = (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, F i ω ∂μ :=
    fun k ↦ integral_clientSel_eval hstale hcs t k hF_int (hF_indep k)
  have hmeas_sum : Measurable (fun ω ↦
      ‖∑ k : Fin K, clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t
        (clientSel t k ω)‖ ^ 2) := by
    have heq_vec : ∀ ω, (∑ k : Fin K, clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t
        (clientSel t k ω)) =
        ∑ k : Fin K, ∑ i : Fin n,
          if clientSel t k ω = i then
            clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t i
          else (0 : EuclideanSpace ℝ (Fin d)) := fun ω ↦
      Finset.sum_congr rfl fun k _ ↦ by
        rw [Finset.sum_ite_eq Finset.univ (clientSel t k ω)]
        simp
    simp_rw [heq_vec]
    refine (Finset.measurable_sum Finset.univ fun k _ ↦
      Finset.measurable_sum Finset.univ fun i _ ↦ ?_).norm.pow_const 2
    exact Measurable.ite ((hcs t k) (measurableSet_singleton i))
      (measurable_clientBatchGradSum hreg b η β w₀ hcs hdel hstale'.1 hbat t i) measurable_const
  have hint_rhs : Integrable (fun ω ↦ (K : ℝ) * ∑ k : Fin K, F (clientSel t k ω) ω) μ :=
    (integrable_finsetSum Finset.univ fun k _ ↦ (hk_eval k).1).const_mul (K : ℝ)
  have hpt : ∀ ω,
      ‖∑ k : Fin K, clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t
        (clientSel t k ω)‖ ^ 2 ≤
      (K : ℝ) * ∑ k : Fin K, F (clientSel t k ω) ω := by
    intro ω
    have hcs_k := norm_sum_sq_le_card_mul_sum_norm_sq (Finset.univ : Finset (Fin K))
      (fun k ↦ clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t (clientSel t k ω))
    simpa [F] using hcs_k
  have hint_lhs : Integrable (fun ω ↦
      ‖∑ k : Fin K, clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t
        (clientSel t k ω)‖ ^ 2) μ := by
    refine hint_rhs.mono' hmeas_sum.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt ω
  refine ⟨hint_lhs, ?_⟩
  have hmono := integral_mono hint_lhs hint_rhs hpt
  rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ (hk_eval k).1] at hmono
  simp_rw [(hk_eval _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    at hmono
  calc
    (∫ ω, ‖∑ k : Fin K, clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t
        (clientSel t k ω)‖ ^ 2 ∂μ)
      ≤ (K : ℝ) * ((K : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, F i ω ∂μ)) := hmono
    _ = ((K : ℝ) ^ 2 / (n : ℝ)) * ∑ i : Fin n, ∫ ω, F i ω ∂μ := by ring

/-- Bound on `𝔼‖g^t - Q • ∇ f(w^t)‖^2` in terms of delayed-to-current local gradient drift
`‖∇ f_i(w_{i, q}^{\tau_i^t}) - ∇ f_i(w^t)‖^2`. -/
theorem expected_grad_avg_sub_norm_sq_le {n d Q K bmin : ℕ} (hn : 0 < n) {S : Fin n → Type*}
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
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (∫ ω, ‖avgClientLocalGradSum n p ℓ b η β w₀ clientSel delay batches ω t -
        (Q : ℝ) • gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ∂μ) ≤
      ((Q : ℝ) / (n : ℝ)) * ∑ i : Fin n, ∑ q : Fin Q, ∫ ω,
        ‖gradient (localObjective p ℓ i)
            (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1) -
          gradient (localObjective p ℓ i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ∂μ := by
  have hsmooth' := hsmooth; rw [smoothObjectives_iff] at hsmooth'
  have hdiff_loc : ∀ i w, DifferentiableAt ℝ (localObjective p ℓ i) w :=
    fun i w ↦ ((hsmooth'.2.1 i).hasFDerivAt w).differentiableAt
  have hint_lhs := (expected_inner_grad_clientSum_ge hn hreg hsmooth hvar hQ hbmin hb
    hstale hsamp η β w₀ t).2.1
  have hint_term : ∀ (i : Fin n) (q : Fin Q), Integrable (fun ω ↦
      ‖gradient (localObjective p ℓ i)
          (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1) -
        gradient (localObjective p ℓ i)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2) μ :=
    fun i q ↦ integrable_norm_sq_grad_diff_delayed hreg hsmooth hvar hQ hbmin hb hstale hsamp
      η β w₀ t i q.1
  have hint_rhs : Integrable (fun ω ↦ ((Q : ℝ) / (n : ℝ)) * ∑ i : Fin n, ∑ q : Fin Q,
      ‖gradient (localObjective p ℓ i)
          (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1) -
        gradient (localObjective p ℓ i)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2) μ :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun q _ ↦ hint_term i q).const_mul _
  have hpt : ∀ ω,
      ‖avgClientLocalGradSum n p ℓ b η β w₀ clientSel delay batches ω t -
        (Q : ℝ) • gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ≤
      ((Q : ℝ) / (n : ℝ)) * ∑ i : Fin n, ∑ q : Fin Q,
        ‖gradient (localObjective p ℓ i)
            (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1) -
          gradient (localObjective p ℓ i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 := by
    intro ω
    set w := serverIterate ℓ b η β w₀ clientSel delay batches ω t
    have hgrad_f : gradient (globalObjective n p ℓ) w =
        (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (localObjective p ℓ i) w :=
      gradient_globalObjective_eq n p ℓ hdiff_loc w
    have hsub_eq : avgClientLocalGradSum n p ℓ b η β w₀ clientSel delay batches ω t -
        (Q : ℝ) • gradient (globalObjective n p ℓ) w =
        (n : ℝ)⁻¹ • ∑ i : Fin n,
          (clientLocalGradSum p ℓ b η β w₀ clientSel delay batches ω t i -
            (Q : ℝ) • gradient (localObjective p ℓ i) w) := by
      rw [hgrad_f, smul_comm (Q : ℝ) (n : ℝ)⁻¹ _]
      dsimp only [avgClientLocalGradSum]
      rw [← smul_sub, Finset.smul_sum, ← Finset.sum_sub_distrib]
    have hnorm_smul : ‖avgClientLocalGradSum n p ℓ b η β w₀ clientSel delay batches ω t -
        (Q : ℝ) • gradient (globalObjective n p ℓ) w‖ ^ 2 =
        ((n : ℝ)⁻¹) ^ 2 * ‖∑ i : Fin n,
          (clientLocalGradSum p ℓ b η β w₀ clientSel delay batches ω t i -
            (Q : ℝ) • gradient (localObjective p ℓ i) w)‖ ^ 2 := by
      rw [hsub_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), mul_pow]
    have hcs_n := norm_sum_sq_le_card_mul_sum_norm_sq (Finset.univ : Finset (Fin n))
      (fun i ↦ clientLocalGradSum p ℓ b η β w₀ clientSel delay batches ω t i -
        (Q : ℝ) • gradient (localObjective p ℓ i) w)
    have hterm_i : ∀ i : Fin n,
        ‖clientLocalGradSum p ℓ b η β w₀ clientSel delay batches ω t i -
          (Q : ℝ) • gradient (localObjective p ℓ i) w‖ ^ 2 ≤
        (Q : ℝ) * ∑ q : Fin Q,
          ‖gradient (localObjective p ℓ i)
              (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1) -
            gradient (localObjective p ℓ i) w‖ ^ 2 := by
      intro i
      have hsub_i : clientLocalGradSum p ℓ b η β w₀ clientSel delay batches ω t i -
          (Q : ℝ) • gradient (localObjective p ℓ i) w =
          ∑ q : Fin Q, (gradient (localObjective p ℓ i)
            (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1) -
            gradient (localObjective p ℓ i) w) := by
        simp [clientLocalGradSum, Finset.sum_sub_distrib, Finset.sum_const,
          Nat.cast_smul_eq_nsmul]
      rw [hsub_i]
      simpa using norm_sum_sq_le_card_mul_sum_norm_sq (Finset.univ : Finset (Fin Q))
        (fun q ↦ gradient (localObjective p ℓ i)
          (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1) -
          gradient (localObjective p ℓ i) w)
    have hsum_i : ∑ i : Fin n, ‖clientLocalGradSum p ℓ b η β w₀ clientSel delay batches ω t i -
        (Q : ℝ) • gradient (localObjective p ℓ i) w‖ ^ 2 ≤
        (Q : ℝ) * ∑ i : Fin n, ∑ q : Fin Q,
          ‖gradient (localObjective p ℓ i)
              (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1) -
            gradient (localObjective p ℓ i) w‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ hterm_i i
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hn_inv : ((n : ℝ)⁻¹) ^ 2 * (n : ℝ) = (n : ℝ)⁻¹ := by
      rw [sq, mul_assoc, inv_mul_cancel₀ hn_ne, mul_one]
    calc
      ‖avgClientLocalGradSum n p ℓ b η β w₀ clientSel delay batches ω t -
          (Q : ℝ) • gradient (globalObjective n p ℓ) w‖ ^ 2
        = ((n : ℝ)⁻¹) ^ 2 * ‖∑ i : Fin n,
            (clientLocalGradSum p ℓ b η β w₀ clientSel delay batches ω t i -
              (Q : ℝ) • gradient (localObjective p ℓ i) w)‖ ^ 2 := hnorm_smul
      _ ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * ∑ i : Fin n,
            ‖clientLocalGradSum p ℓ b η β w₀ clientSel delay batches ω t i -
              (Q : ℝ) • gradient (localObjective p ℓ i) w‖ ^ 2) := by
          gcongr
          simpa using hcs_n
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n,
            ‖clientLocalGradSum p ℓ b η β w₀ clientSel delay batches ω t i -
              (Q : ℝ) • gradient (localObjective p ℓ i) w‖ ^ 2 := by
          rw [← mul_assoc, hn_inv]
      _ ≤ (n : ℝ)⁻¹ * ((Q : ℝ) * ∑ i : Fin n, ∑ q : Fin Q,
            ‖gradient (localObjective p ℓ i)
                (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1) -
              gradient (localObjective p ℓ i) w‖ ^ 2) := by
          gcongr
      _ = ((Q : ℝ) / (n : ℝ)) * ∑ i : Fin n, ∑ q : Fin Q,
            ‖gradient (localObjective p ℓ i)
                (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1) -
              gradient (localObjective p ℓ i) w‖ ^ 2 := by ring
  have hmono := integral_mono hint_lhs hint_rhs hpt
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun q _ ↦ hint_term i q] at hmono
  refine hmono.trans_eq ?_
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦
    integral_finsetSum Finset.univ fun q _ ↦ hint_term i q

/-- Bound on `∑ i, 𝔼‖g̃_i^t‖^2` in terms of batch variance, population heterogeneity, global
gradient norm, and local drift. -/
theorem sum_expected_norm_sq_batchSum_le {n d Q K bmin : ℕ} (hn : 0 < n) {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {L f_star : ℝ} (hsmooth : SmoothObjectives p ℓ L f_star)
    {σ : ℝ} (hvar : BoundedVariance p ℓ σ)
    {γ : ℝ} (hhet : BoundedPopulationDiversity p ℓ γ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [∀ i, IsProbabilityMeasure (p i)]
    {b : Fin n → ℕ} (hQ : 0 < Q) (hbmin : 0 < bmin) (hb : ∀ i, bmin ≤ b i)
    {τ : ℕ} {clientSel : ℕ → Fin K → Ω → Fin n} {delay : ℕ → Fin n → Ω → ℕ}
    (hstale : BoundedStaleness μ τ clientSel delay)
    {batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i}
    (hsamp : IndependentFedBuffSampling p μ b clientSel delay batches)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (∑ i : Fin n, ∫ ω, ‖clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t i‖ ^ 2 ∂μ) ≤
      4 * (n : ℝ) * (Q : ℝ) ^ 2 * (σ ^ 2 / bmin + γ ^ 2 +
        ∫ ω, ‖gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ∂μ) +
      4 * (Q : ℝ) * ∑ i : Fin n, ∑ q : Fin Q, ∫ ω,
        ‖gradient (localObjective p ℓ i)
            (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1) -
          gradient (localObjective p ℓ i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ∂μ := by
  have hsmooth' := hsmooth; rw [smoothObjectives_iff] at hsmooth'
  have hsamp' := hsamp; rw [independentFedBuffSampling_iff] at hsamp'
  have hhet' := hhet; rw [boundedPopulationDiversity_iff] at hhet'
  have hcs := hsamp'.1
  have hdel := hsamp'.2.1
  have hbat := hsamp'.2.2.1
  have hglob := hasLipschitzGrad_globalObjective hn hsmooth
  have hw_meas := measurable_serverIterate hreg b η β w₀ hcs hdel hbat t
  have hint_g := integrable_norm_sq_grad_globalObjective hn hreg hsmooth hvar hQ hbmin hb hsamp
    η β w₀ t
  have hint_l : ∀ i : Fin n, Integrable (fun ω ↦
      ‖gradient (localObjective p ℓ i)
        (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2) μ :=
    fun i ↦ integrable_norm_sq_grad_localObjective hreg hsmooth hvar hQ hbmin hb hsamp η β w₀ i t
  have hint_het : ∀ i : Fin n, Integrable (fun ω ↦
      ‖gradient (localObjective p ℓ i)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t) -
        gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2) μ := by
    intro i
    have hm : Measurable (fun ω ↦
        ‖gradient (localObjective p ℓ i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t) -
          gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2) :=
      (((hsmooth'.2.1 i).continuous_grad.measurable.comp hw_meas).sub
        (hglob.continuous_grad.measurable.comp hw_meas)).norm.pow_const 2
    have hrhs : Integrable (fun ω ↦
        2 * ‖gradient (localObjective p ℓ i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 +
        2 * ‖gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2) μ :=
      ((hint_l i).const_mul 2).add (hint_g.const_mul 2)
    refine hrhs.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sub_eq_add_neg]
    have h2 := norm_add_sq_le_of_pos
      (gradient (localObjective p ℓ i) (serverIterate ℓ b η β w₀ clientSel delay batches ω t))
      (-gradient (globalObjective n p ℓ) (serverIterate ℓ b η β w₀ clientSel delay batches ω t))
      zero_lt_one
    norm_num at h2
    simpa [norm_neg] using h2
  have hint_var : ∀ (i : Fin n) (q : Fin Q),
      Integrable (fun ω ↦
        ‖delayedBatchGrad ℓ b η β w₀ clientSel delay batches ω t i q -
          gradient (localObjective p ℓ i)
            (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1)‖ ^ 2) μ ∧
      (∫ ω, ‖delayedBatchGrad ℓ b η β w₀ clientSel delay batches ω t i q -
          gradient (localObjective p ℓ i)
            (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1)‖ ^ 2 ∂μ) ≤
        σ ^ 2 / bmin := fun i q ↦
    integral_batchGrad_sub_localGrad_norm_sq_le hreg hvar hQ hbmin hb hstale hsamp η β w₀ t i q
  have hint_diff : ∀ (i : Fin n) (q : Fin Q), Integrable (fun ω ↦
      ‖gradient (localObjective p ℓ i)
          (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1) -
        gradient (localObjective p ℓ i)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2) μ :=
    fun i q ↦ integrable_norm_sq_grad_diff_delayed hreg hsmooth hvar hQ hbmin hb hstale hsamp
      η β w₀ t i q.1
  have hint_lhs : ∀ i : Fin n, Integrable (fun ω ↦
      ‖clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t i‖ ^ 2) μ :=
    fun i ↦ integrable_norm_sq_clientBatchGradSum hreg hsmooth hvar hQ hbmin hb hstale hsamp
      η β w₀ t i
  have hterm_i : ∀ i : Fin n,
      (∫ ω, ‖clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t i‖ ^ 2 ∂μ) ≤
      4 * (Q : ℝ) * ∑ q : Fin Q, (
        (∫ ω, ‖delayedBatchGrad ℓ b η β w₀ clientSel delay batches ω t i q -
            gradient (localObjective p ℓ i)
              (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1)‖ ^ 2 ∂μ) +
        (∫ ω, ‖gradient (localObjective p ℓ i)
            (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1) -
          gradient (localObjective p ℓ i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ∂μ) +
        (∫ ω, ‖gradient (localObjective p ℓ i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t) -
          gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ∂μ) +
        (∫ ω, ‖gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ∂μ)) := by
    intro i
    have hinner_int : ∀ q : Fin Q, Integrable (fun ω ↦
        ‖delayedBatchGrad ℓ b η β w₀ clientSel delay batches ω t i q -
          gradient (localObjective p ℓ i)
            (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1)‖ ^ 2 +
        ‖gradient (localObjective p ℓ i)
            (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1) -
          gradient (localObjective p ℓ i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 +
        ‖gradient (localObjective p ℓ i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t) -
          gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 +
        ‖gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2) μ := fun q ↦
      (((hint_var i q).1.add (hint_diff i q)).add (hint_het i)).add hint_g
    have hint_rhs_i : Integrable (fun ω ↦ 4 * (Q : ℝ) * ∑ q : Fin Q, (
        ‖delayedBatchGrad ℓ b η β w₀ clientSel delay batches ω t i q -
          gradient (localObjective p ℓ i)
            (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1)‖ ^ 2 +
        ‖gradient (localObjective p ℓ i)
            (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1) -
          gradient (localObjective p ℓ i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 +
        ‖gradient (localObjective p ℓ i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t) -
          gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 +
        ‖gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2)) μ :=
      (integrable_finsetSum Finset.univ fun q _ ↦ hinner_int q).const_mul _
    have hpt_i : ∀ ω,
        ‖clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t i‖ ^ 2 ≤
        4 * (Q : ℝ) * ∑ q : Fin Q, (
          ‖delayedBatchGrad ℓ b η β w₀ clientSel delay batches ω t i q -
            gradient (localObjective p ℓ i)
              (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1)‖ ^ 2 +
          ‖gradient (localObjective p ℓ i)
              (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1) -
            gradient (localObjective p ℓ i)
              (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 +
          ‖gradient (localObjective p ℓ i)
              (serverIterate ℓ b η β w₀ clientSel delay batches ω t) -
            gradient (globalObjective n p ℓ)
              (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 +
          ‖gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2) := by
      intro ω
      have hcs := norm_sum_sq_le_card_mul_sum_norm_sq (Finset.univ : Finset (Fin Q))
        (fun q ↦ delayedBatchGrad ℓ b η β w₀ clientSel delay batches ω t i q)
      have hq_le : ∀ q : Fin Q,
          ‖delayedBatchGrad ℓ b η β w₀ clientSel delay batches ω t i q‖ ^ 2 ≤
          4 * (
            ‖delayedBatchGrad ℓ b η β w₀ clientSel delay batches ω t i q -
              gradient (localObjective p ℓ i)
                (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1)‖ ^ 2 +
            ‖gradient (localObjective p ℓ i)
                (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1) -
              gradient (localObjective p ℓ i)
                (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 +
            ‖gradient (localObjective p ℓ i)
                (serverIterate ℓ b η β w₀ clientSel delay batches ω t) -
              gradient (globalObjective n p ℓ)
                (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 +
            ‖gradient (globalObjective n p ℓ)
              (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2) := by
        intro q
        set gb := delayedBatchGrad ℓ b η β w₀ clientSel delay batches ω t i q
        set gl_del := gradient (localObjective p ℓ i)
          (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1)
        set gl_w := gradient (localObjective p ℓ i)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t)
        set gg_w := gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t)
        have hsp : gb = (gb - gl_del) + (gl_del - gl_w) + (gl_w - gg_w) + gg_w := by abel
        have h4 := norm_four_add_sq_le (gb - gl_del) (gl_del - gl_w) (gl_w - gg_w) gg_w
        simpa [← hsp] using h4
      have hsum_q : ∑ q : Fin Q,
          ‖delayedBatchGrad ℓ b η β w₀ clientSel delay batches ω t i q‖ ^ 2 ≤
          4 * ∑ q : Fin Q, (
            ‖delayedBatchGrad ℓ b η β w₀ clientSel delay batches ω t i q -
              gradient (localObjective p ℓ i)
                (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1)‖ ^ 2 +
            ‖gradient (localObjective p ℓ i)
                (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1) -
              gradient (localObjective p ℓ i)
                (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 +
            ‖gradient (localObjective p ℓ i)
                (serverIterate ℓ b η β w₀ clientSel delay batches ω t) -
              gradient (globalObjective n p ℓ)
                (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 +
            ‖gradient (globalObjective n p ℓ)
              (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun q _ ↦ hq_le q
      calc
        ‖clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t i‖ ^ 2
          ≤ (Q : ℝ) * ∑ q : Fin Q,
              ‖delayedBatchGrad ℓ b η β w₀ clientSel delay batches ω t i q‖ ^ 2 := by
            simpa [clientBatchGradSum] using hcs
        _ ≤ (Q : ℝ) * (4 * ∑ q : Fin Q, _) := by gcongr
        _ = 4 * (Q : ℝ) * ∑ q : Fin Q, _ := by ring
    have hmono := integral_mono (hint_lhs i) hint_rhs_i hpt_i
    rw [integral_const_mul, integral_finsetSum Finset.univ fun q _ ↦ hinner_int q] at hmono
    refine hmono.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hi12 : Integrable (fun ω ↦
        ‖delayedBatchGrad ℓ b η β w₀ clientSel delay batches ω t i q -
          gradient (localObjective p ℓ i)
            (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1)‖ ^ 2 +
        ‖gradient (localObjective p ℓ i)
            (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1) -
          gradient (localObjective p ℓ i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2) μ :=
      (hint_var i q).1.add (hint_diff i q)
    have hi123 : Integrable (fun ω ↦
        ‖delayedBatchGrad ℓ b η β w₀ clientSel delay batches ω t i q -
          gradient (localObjective p ℓ i)
            (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1)‖ ^ 2 +
        ‖gradient (localObjective p ℓ i)
            (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1) -
          gradient (localObjective p ℓ i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 +
        ‖gradient (localObjective p ℓ i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t) -
          gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2) μ :=
      hi12.add (hint_het i)
    rw [integral_add hi123 hint_g, integral_add hi12 (hint_het i),
      integral_add (hint_var i q).1 (hint_diff i q)]
  have hsum_het_int : (∑ i : Fin n, ∫ ω, ‖gradient (localObjective p ℓ i)
      (serverIterate ℓ b η β w₀ clientSel delay batches ω t) -
      gradient (globalObjective n p ℓ)
        (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ∂μ) ≤
      (n : ℝ) * γ ^ 2 := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_het i]
    have hpt_het : ∀ ω, (∑ i : Fin n, ‖gradient (localObjective p ℓ i)
        (serverIterate ℓ b η β w₀ clientSel delay batches ω t) -
        gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2) ≤ (n : ℝ) * γ ^ 2 := by
      intro ω
      have hdiv := hhet'.2 (serverIterate ℓ b η β w₀ clientSel delay batches ω t)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      calc
        (∑ i : Fin n, _) = (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, _) := by
          rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
        _ ≤ (n : ℝ) * γ ^ 2 := mul_le_mul_of_nonneg_left hdiv hn_pos.le
    have hmono := integral_mono (integrable_finsetSum Finset.univ fun i _ ↦ hint_het i)
      (integrable_const (μ := μ) ((n : ℝ) * γ ^ 2)) hpt_het
    simpa [measureReal_def] using hmono
  have hsum_split : (∑ i : Fin n, ∑ q : Fin Q, (
      (∫ ω, ‖delayedBatchGrad ℓ b η β w₀ clientSel delay batches ω t i q -
          gradient (localObjective p ℓ i)
            (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1)‖ ^ 2 ∂μ) +
      (∫ ω, ‖gradient (localObjective p ℓ i)
          (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1) -
        gradient (localObjective p ℓ i)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ∂μ) +
      (∫ ω, ‖gradient (localObjective p ℓ i)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t) -
        gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ∂μ) +
      (∫ ω, ‖gradient (globalObjective n p ℓ)
        (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ∂μ))) =
      (∑ i : Fin n, ∑ q : Fin Q, ∫ ω,
        ‖delayedBatchGrad ℓ b η β w₀ clientSel delay batches ω t i q -
          gradient (localObjective p ℓ i)
            (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1)‖ ^ 2 ∂μ) +
      (∑ i : Fin n, ∑ q : Fin Q, ∫ ω,
        ‖gradient (localObjective p ℓ i)
            (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1) -
          gradient (localObjective p ℓ i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ∂μ) +
      (Q : ℝ) * (∑ i : Fin n, ∫ ω,
        ‖gradient (localObjective p ℓ i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t) -
          gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ∂μ) +
      (n : ℝ) * (Q : ℝ) * ∫ ω, ‖gradient (globalObjective n p ℓ)
        (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ∂μ := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  calc
    (∑ i : Fin n, ∫ ω, ‖clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t i‖ ^ 2 ∂μ)
      ≤ ∑ i : Fin n, 4 * (Q : ℝ) * ∑ q : Fin Q, _ :=
          Finset.sum_le_sum fun i _ ↦ hterm_i i
    _ = 4 * (Q : ℝ) * (
          (∑ i : Fin n, ∑ q : Fin Q, ∫ ω,
            ‖delayedBatchGrad ℓ b η β w₀ clientSel delay batches ω t i q -
              gradient (localObjective p ℓ i)
                (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1)‖ ^ 2 ∂μ) +
          (∑ i : Fin n, ∑ q : Fin Q, ∫ ω,
            ‖gradient (localObjective p ℓ i)
                (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1) -
              gradient (localObjective p ℓ i)
                (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ∂μ) +
          (Q : ℝ) * (∑ i : Fin n, ∫ ω,
            ‖gradient (localObjective p ℓ i)
                (serverIterate ℓ b η β w₀ clientSel delay batches ω t) -
              gradient (globalObjective n p ℓ)
                (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ∂μ) +
          (n : ℝ) * (Q : ℝ) * ∫ ω, ‖gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ∂μ) := by
          rw [← Finset.mul_sum, hsum_split]
    _ ≤ 4 * (Q : ℝ) * (
          (n : ℝ) * (Q : ℝ) * (σ ^ 2 / bmin) +
          (∑ i : Fin n, ∑ q : Fin Q, ∫ ω,
            ‖gradient (localObjective p ℓ i)
                (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1) -
              gradient (localObjective p ℓ i)
                (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ∂μ) +
          (Q : ℝ) * ((n : ℝ) * γ ^ 2) +
          (n : ℝ) * (Q : ℝ) * ∫ ω, ‖gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ∂μ) := by
          have hvar_sum : (∑ i : Fin n, ∑ q : Fin Q, ∫ ω,
              ‖delayedBatchGrad ℓ b η β w₀ clientSel delay batches ω t i q -
                gradient (localObjective p ℓ i)
                  (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1)‖ ^ 2 ∂μ) ≤
              (n : ℝ) * (Q : ℝ) * (σ ^ 2 / bmin) := by
            calc
              (∑ i : Fin n, ∑ q : Fin Q, _) ≤ ∑ _i : Fin n, ∑ _q : Fin Q, (σ ^ 2 / bmin) :=
                Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun q _ ↦ (hint_var i q).2
              _ = (n : ℝ) * (Q : ℝ) * (σ ^ 2 / bmin) := by
                simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
          gcongr
    _ = 4 * (n : ℝ) * (Q : ℝ) ^ 2 * (σ ^ 2 / bmin + γ ^ 2 +
          ∫ ω, ‖gradient (globalObjective n p ℓ)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ∂μ) +
        4 * (Q : ℝ) * ∑ i : Fin n, ∑ q : Fin Q, ∫ ω,
          ‖gradient (localObjective p ℓ i)
              (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1) -
            gradient (localObjective p ℓ i)
              (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ∂μ := by ring

/-- One-step expected descent inequality for `𝔼[f(w^{t+1})]` for any nonnegative client and server
stepsizes `0 ≤ η`, `0 ≤ β`. -/
theorem one_step_expected_descent_le {n d Q K bmin : ℕ} (hn : 0 < n) {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {L f_star : ℝ} (hsmooth : SmoothObjectives p ℓ L f_star)
    {σ : ℝ} (hvar : BoundedVariance p ℓ σ)
    {γ : ℝ} (hhet : BoundedPopulationDiversity p ℓ γ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [∀ i, IsProbabilityMeasure (p i)]
    {b : Fin n → ℕ} (hQ : 0 < Q) (hbmin : 0 < bmin) (hb : ∀ i, bmin ≤ b i)
    {τ : ℕ} {clientSel : ℕ → Fin K → Ω → Fin n} {delay : ℕ → Fin n → Ω → ℕ}
    (hstale : BoundedStaleness μ τ clientSel delay)
    {batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i}
    (hsamp : IndependentFedBuffSampling p μ b clientSel delay batches)
    {η β : ℝ} (hη : 0 ≤ η) (hβ : 0 ≤ β)
    (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (∫ ω, globalObjective n p ℓ
        (serverIterate ℓ b η β w₀ clientSel delay batches ω (t + 1)) ∂μ) ≤
      (∫ ω, globalObjective n p ℓ
        (serverIterate ℓ b η β w₀ clientSel delay batches ω t) ∂μ) -
      (η * β * (K : ℝ) * (2 * (Q : ℝ) - 1) / 2 -
        2 * η ^ 2 * L * β ^ 2 * (K : ℝ) ^ 2 * (Q : ℝ) ^ 2) *
        (∫ ω, ‖gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ∂μ) +
      (η * β * (K : ℝ) * (Q : ℝ) * L ^ 2 * (1 + 4 * η * β * (K : ℝ) * L) / (2 * (n : ℝ))) *
        (∑ i : Fin n, ∑ q : Fin Q, ∫ ω,
          ‖delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1 -
            serverIterate ℓ b η β w₀ clientSel delay batches ω t‖ ^ 2 ∂μ) +
      2 * η ^ 2 * L * β ^ 2 * (K : ℝ) ^ 2 * (Q : ℝ) ^ 2 * (σ ^ 2 / bmin + γ ^ 2) := by
  have hsmooth' := hsmooth; rw [smoothObjectives_iff] at hsmooth'
  have hstale' := hstale; rw [boundedStaleness_iff] at hstale'
  have hsamp' := hsamp; rw [independentFedBuffSampling_iff] at hsamp'
  have hglob := hasLipschitzGrad_globalObjective hn hsmooth
  have hf_t := integrable_globalObjective_serverIterate hn hreg hsmooth hvar hQ hbmin hb
    hsamp η β w₀ t
  have hf_next := integrable_globalObjective_serverIterate hn hreg hsmooth hvar hQ hbmin hb
    hsamp η β w₀ (t + 1)
  obtain ⟨hS2_int, _, hS2_ge⟩ :=
    expected_inner_grad_clientSum_ge hn hreg hsmooth hvar hQ hbmin hb hstale hsamp η β w₀ t
  obtain ⟨hS1_int, hS1_le⟩ :=
    expected_norm_sq_clientSum_le hreg hsmooth hvar hQ hbmin hb hstale hsamp η β w₀ t
  have hS3_le :=
    expected_grad_avg_sub_norm_sq_le hn hreg hsmooth hvar hQ hbmin hb hstale hsamp η β w₀ t
  have hS4_le :=
    sum_expected_norm_sq_batchSum_le hn hreg hsmooth hvar hhet hQ hbmin hb hstale hsamp η β w₀ t
  have hf_sub : Integrable (fun ω ↦
      globalObjective n p ℓ (serverIterate ℓ b η β w₀ clientSel delay batches ω t) -
      (η * β) * ⟪gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t),
        ∑ k : Fin K, clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t
          (clientSel t k ω)⟫_ℝ) μ :=
    hf_t.sub (hS2_int.const_mul (η * β))
  have hrhs_int : Integrable (fun ω ↦
      globalObjective n p ℓ (serverIterate ℓ b η β w₀ clientSel delay batches ω t) -
      (η * β) * ⟪gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t),
        ∑ k : Fin K, clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t
          (clientSel t k ω)⟫_ℝ +
      (L * η ^ 2 * β ^ 2 / 2) *
        ‖∑ k : Fin K, clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t
          (clientSel t k ω)‖ ^ 2) μ :=
    hf_sub.add (hS1_int.const_mul (L * η ^ 2 * β ^ 2 / 2))
  have hpt : ∀ ω,
      globalObjective n p ℓ (serverIterate ℓ b η β w₀ clientSel delay batches ω (t + 1)) ≤
      globalObjective n p ℓ (serverIterate ℓ b η β w₀ clientSel delay batches ω t) -
      (η * β) * ⟪gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t),
        ∑ k : Fin K, clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t
          (clientSel t k ω)⟫_ℝ +
      (L * η ^ 2 * β ^ 2 / 2) *
        ‖∑ k : Fin K, clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t
          (clientSel t k ω)‖ ^ 2 := by
    intro ω
    set w := serverIterate ℓ b η β w₀ clientSel delay batches ω t
    set U := ∑ k : Fin K, clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t
      (clientSel t k ω)
    have hsucc : serverIterate ℓ b η β w₀ clientSel delay batches ω (t + 1) - w = -(η * β) • U := by
      rw [serverIterate_succ_eq_sub_smul_sum ℓ b η β w₀ clientSel delay batches ω t
        (fun i ↦ hstale'.1 t i ω)]
      change (w - (η * β) • U) - w = -(η * β) • U
      module
    have hdesc := hglob.apply_le_add_inner_add_div_norm_sq w
      (serverIterate ℓ b η β w₀ clientSel delay batches ω (t + 1))
    rw [hsucc, inner_smul_right, norm_smul, norm_neg,
      Real.norm_of_nonneg (mul_nonneg hη hβ), mul_pow] at hdesc
    linarith
  have hmono := integral_mono hf_next hrhs_int hpt
  rw [integral_add hf_sub (hS1_int.const_mul (L * η ^ 2 * β ^ 2 / 2)),
    integral_sub hf_t (hS2_int.const_mul (η * β)),
    integral_const_mul, integral_const_mul] at hmono
  have hL0 : 0 ≤ L := hsmooth'.1.le
  have hi_loc : ∀ (i : Fin n) (q : Fin Q), Integrable (fun ω ↦
      ‖delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1 -
        serverIterate ℓ b η β w₀ clientSel delay batches ω t‖ ^ 2) μ := by
    intro i q
    have hcs := hsamp'.1
    have hdel := hsamp'.2.1
    have hbat := hsamp'.2.2.1
    have hmeas : Measurable (fun ω ↦
        ‖delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1 -
          serverIterate ℓ b η β w₀ clientSel delay batches ω t‖ ^ 2) :=
      ((measurable_localIterate_delayed hreg b η β w₀ hcs hdel hbat t hstale'.1 i q.1).sub
        (measurable_serverIterate hreg b η β w₀ hcs hdel hbat t)).norm.pow_const 2
    have h1 := integrable_norm_sq_localIterate_delayed hreg hsmooth hvar hQ hbmin hb
      hstale hsamp η β w₀ t i q.1
    have h2 := integrable_norm_sq_serverIterate hreg hsmooth hvar hQ hbmin hb hsamp
      η β w₀ t
    have hrhs : Integrable (fun ω ↦
        2 * ‖delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1‖ ^ 2 +
        2 * ‖serverIterate ℓ b η β w₀ clientSel delay batches ω t‖ ^ 2) μ :=
      (h1.const_mul 2).add (h2.const_mul 2)
    refine hrhs.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sub_eq_add_neg]
    have hsq := norm_add_sq_le_of_pos
      (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1)
      (-serverIterate ℓ b η β w₀ clientSel delay batches ω t) zero_lt_one
    norm_num at hsq
    simpa [norm_neg] using hsq
  have hlip_sum : (∑ i : Fin n, ∑ q : Fin Q, ∫ ω,
      ‖gradient (localObjective p ℓ i)
          (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1) -
        gradient (localObjective p ℓ i)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ∂μ) ≤
      L ^ 2 * (∑ i : Fin n, ∑ q : Fin Q, ∫ ω,
        ‖delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1 -
          serverIterate ℓ b η β w₀ clientSel delay batches ω t‖ ^ 2 ∂μ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have hi_diff := integrable_norm_sq_grad_diff_delayed hreg hsmooth hvar hQ hbmin hb
      hstale hsamp η β w₀ t i q.1
    refine (integral_mono hi_diff ((hi_loc i q).const_mul (L ^ 2)) fun ω ↦ ?_).trans_eq
      (integral_const_mul _ _)
    have hlip := (hsmooth'.2.1 i).lipschitz
      (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1)
      (serverIterate ℓ b η β w₀ clientSel delay batches ω t)
    calc
      ‖gradient (localObjective p ℓ i)
          (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1) -
        gradient (localObjective p ℓ i)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2
        ≤ (L * ‖delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1 -
            serverIterate ℓ b η β w₀ clientSel delay batches ω t‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hlip 2
      _ = L ^ 2 * ‖delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1 -
            serverIterate ℓ b η β w₀ clientSel delay batches ω t‖ ^ 2 := by ring
  set ft := ∫ ω, globalObjective n p ℓ
    (serverIterate ℓ b η β w₀ clientSel delay batches ω t) ∂μ
  set ft1 := ∫ ω, globalObjective n p ℓ
    (serverIterate ℓ b η β w₀ clientSel delay batches ω (t + 1)) ∂μ
  set G := ∫ ω, ‖gradient (globalObjective n p ℓ)
    (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ∂μ
  set D := ∑ i : Fin n, ∑ q : Fin Q, ∫ ω,
    ‖delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1 -
      serverIterate ℓ b η β w₀ clientSel delay batches ω t‖ ^ 2 ∂μ
  set Dgrad := ∑ i : Fin n, ∑ q : Fin Q, ∫ ω,
    ‖gradient (localObjective p ℓ i)
        (delayedLocalIterate ℓ b η β w₀ clientSel delay batches ω t i q.1) -
      gradient (localObjective p ℓ i)
        (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ∂μ
  set S1 := ∫ ω, ‖∑ k : Fin K, clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t
    (clientSel t k ω)‖ ^ 2 ∂μ
  set S2 := ∫ ω, ⟪gradient (globalObjective n p ℓ)
      (serverIterate ℓ b η β w₀ clientSel delay batches ω t),
    ∑ k : Fin K, clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t
      (clientSel t k ω)⟫_ℝ ∂μ
  set S3 := ∫ ω, ‖avgClientLocalGradSum n p ℓ b η β w₀ clientSel delay batches ω t -
    (Q : ℝ) • gradient (globalObjective n p ℓ)
      (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 ∂μ
  set S4 := ∑ i : Fin n, ∫ ω,
    ‖clientBatchGradSum ℓ b η β w₀ clientSel delay batches ω t i‖ ^ 2 ∂μ
  have hc1 : 0 ≤ η * β := mul_nonneg hη hβ
  have hc2 : 0 ≤ L * η ^ 2 * β ^ 2 / 2 := by positivity
  have hc3 : 0 ≤ η * β * (K : ℝ) / 2 := by positivity
  have hc4 : 0 ≤ L * η ^ 2 * β ^ 2 * (K : ℝ) ^ 2 / (2 * (n : ℝ)) := by positivity
  have h1 : ft1 ≤ ft - (η * β) * S2 + (L * η ^ 2 * β ^ 2 / 2) * S1 := hmono
  have h2 : -((η * β) * S2) ≤ -((η * β * (K : ℝ) * (2 * (Q : ℝ) - 1) / 2) * G -
      (η * β * (K : ℝ) / 2) * S3) := by
    have hmul := mul_le_mul_of_nonneg_left hS2_ge hc1
    linarith
  have h3 : (L * η ^ 2 * β ^ 2 / 2) * S1 ≤
      (L * η ^ 2 * β ^ 2 * (K : ℝ) ^ 2 / (2 * (n : ℝ))) * S4 := by
    have hmul := mul_le_mul_of_nonneg_left hS1_le hc2
    have heq : (L * η ^ 2 * β ^ 2 / 2) * (((K : ℝ) ^ 2 / (n : ℝ)) * S4) =
        (L * η ^ 2 * β ^ 2 * (K : ℝ) ^ 2 / (2 * (n : ℝ))) * S4 := by ring
    linarith
  have h4 : (η * β * (K : ℝ) / 2) * S3 ≤
      (η * β * (K : ℝ) * (Q : ℝ) / (2 * (n : ℝ))) * Dgrad := by
    have hmul := mul_le_mul_of_nonneg_left hS3_le hc3
    have heq : (η * β * (K : ℝ) / 2) * (((Q : ℝ) / (n : ℝ)) * Dgrad) =
        (η * β * (K : ℝ) * (Q : ℝ) / (2 * (n : ℝ))) * Dgrad := by ring
    linarith
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h5 : (L * η ^ 2 * β ^ 2 * (K : ℝ) ^ 2 / (2 * (n : ℝ))) * S4 ≤
      2 * η ^ 2 * L * β ^ 2 * (K : ℝ) ^ 2 * (Q : ℝ) ^ 2 * (σ ^ 2 / bmin + γ ^ 2 + G) +
      (2 * L * η ^ 2 * β ^ 2 * (K : ℝ) ^ 2 * (Q : ℝ) / (n : ℝ)) * Dgrad := by
    have hmul := mul_le_mul_of_nonneg_left hS4_le hc4
    have heq : (L * η ^ 2 * β ^ 2 * (K : ℝ) ^ 2 / (2 * (n : ℝ))) *
        (4 * (n : ℝ) * (Q : ℝ) ^ 2 * (σ ^ 2 / bmin + γ ^ 2 + G) + 4 * (Q : ℝ) * Dgrad) =
        2 * η ^ 2 * L * β ^ 2 * (K : ℝ) ^ 2 * (Q : ℝ) ^ 2 * (σ ^ 2 / bmin + γ ^ 2 + G) +
        (2 * L * η ^ 2 * β ^ 2 * (K : ℝ) ^ 2 * (Q : ℝ) / (n : ℝ)) * Dgrad := by
      field_simp
      ring
    linarith
  have hc5 : 0 ≤ η * β * (K : ℝ) * (Q : ℝ) * (1 + 4 * η * β * (K : ℝ) * L) / (2 * (n : ℝ)) := by
    positivity
  have h6 : (η * β * (K : ℝ) * (Q : ℝ) / (2 * (n : ℝ))) * Dgrad +
      (2 * L * η ^ 2 * β ^ 2 * (K : ℝ) ^ 2 * (Q : ℝ) / (n : ℝ)) * Dgrad ≤
      (η * β * (K : ℝ) * (Q : ℝ) * L ^ 2 * (1 + 4 * η * β * (K : ℝ) * L) / (2 * (n : ℝ))) * D := by
    have heq1 : (η * β * (K : ℝ) * (Q : ℝ) / (2 * (n : ℝ))) * Dgrad +
        (2 * L * η ^ 2 * β ^ 2 * (K : ℝ) ^ 2 * (Q : ℝ) / (n : ℝ)) * Dgrad =
        (η * β * (K : ℝ) * (Q : ℝ) * (1 + 4 * η * β * (K : ℝ) * L) / (2 * (n : ℝ))) * Dgrad := by
      field_simp
      ring
    have hmul := mul_le_mul_of_nonneg_left hlip_sum hc5
    have heq2 : (η * β * (K : ℝ) * (Q : ℝ) * (1 + 4 * η * β * (K : ℝ) * L) / (2 * (n : ℝ))) *
        (L ^ 2 * D) =
        (η * β * (K : ℝ) * (Q : ℝ) * L ^ 2 * (1 + 4 * η * β * (K : ℝ) * L) / (2 * (n : ℝ))) *
          D := by
      ring
    linarith
  linarith

end Descent

end Papers.arxiv_2210_01161
