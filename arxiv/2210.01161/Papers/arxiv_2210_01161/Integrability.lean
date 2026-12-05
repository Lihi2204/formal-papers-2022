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
public import Papers.arxiv_2210_01161.Coupling
public import Papers.arxiv_2210_01161.Trajectory

import PaperLib.Optimization.FirstOrder.Smoothness
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2210_01161.Preliminaries

/-!
# Second-Moment and Objective Integrability Along FedBuff Trajectories

Second-moment integrability of FedBuff server iterates `w^t`, counterfactual iterates, delayed
local iterates `w_{i, q}^{\tau_i^t}`, client updates `Δ_i^{\tau_i^t}`, full gradients,
mini-batch stochastic gradients, global objectives `f(w^t)`, and conditional delayed mini-batch
variance bounds in Section 3 of Toghani and Uribe (*Unbounded Gradients in Federated Learning
with Buffered Asynchronous Aggregation*, `arXiv:2210.01161v1`).

## Main declarations

- `Papers.arxiv_2210_01161.sum_fin_succ_ite_delay_eq`
- `Papers.arxiv_2210_01161.integrable_norm_sq_serverIterate`
- `Papers.arxiv_2210_01161.integrable_norm_sq_serverIterateWithout`
- `Papers.arxiv_2210_01161.integrable_norm_sq_localIterate_delayed`
- `Papers.arxiv_2210_01161.integrable_norm_sq_clientUpdate_delayed`
- `Papers.arxiv_2210_01161.integrable_norm_sq_grad_localObjective_delayed`
- `Papers.arxiv_2210_01161.integrable_norm_sq_grad_globalObjective`
- `Papers.arxiv_2210_01161.integrable_norm_sq_grad_localObjective`
- `Papers.arxiv_2210_01161.integrable_globalObjective_serverIterate`
- `Papers.arxiv_2210_01161.integrable_norm_sq_serverIterate_sub`
- `Papers.arxiv_2210_01161.integral_batchGrad_sub_localGrad_norm_sq_le`
- `Papers.arxiv_2210_01161.integrable_norm_sq_batchGrad_delayed`
- `Papers.arxiv_2210_01161.integrable_inner_grad_localGrad_delayed`

## Source correspondence

- Delayed mini-batch variance bound:
  `integral_batchGrad_sub_localGrad_norm_sq_le`.
- Moment and Bochner integrability justifying linearity of expectation across Section 3:
  `integrable_norm_sq_serverIterate`, `integrable_globalObjective_serverIterate`,
  `integrable_norm_sq_batchGrad_delayed`, `integrable_inner_grad_localGrad_delayed`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Topology ENNReal

namespace Papers.arxiv_2210_01161

section Integrability

private noncomputable def serverIterateMask {n d Q K : ℕ} {S : Fin n → Type*} {Ω : Type*}
    (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ) (b : Fin n → ℕ)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (clientSel : ℕ → Fin K → Ω → Fin n) (delay : ℕ → Fin n → Ω → ℕ)
    (batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i)
    (mask : Fin n → ℕ → Bool) (ω : Ω) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => w₀
  | t + 1 =>
      let w := serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω t
      w - β • ∑ k : Fin K,
        let i := clientSel t k ω
        let s := min (delay t i ω) t
        if mask i s then 0
        else clientUpdate (ℓ i) η (b i)
          (serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω s)
          (fun q r ↦ batches s i q r ω)

@[simp]
private lemma serverIterateMask_zero {n d Q K : ℕ} {S : Fin n → Type*} {Ω : Type*}
    (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ) (b : Fin n → ℕ)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (clientSel : ℕ → Fin K → Ω → Fin n) (delay : ℕ → Fin n → Ω → ℕ)
    (batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i)
    (mask : Fin n → ℕ → Bool) (ω : Ω) :
    serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω 0 = w₀ := by
  simp [serverIterateMask]

private lemma serverIterateMask_succ {n d Q K : ℕ} {S : Fin n → Type*} {Ω : Type*}
    (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ) (b : Fin n → ℕ)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (clientSel : ℕ → Fin K → Ω → Fin n) (delay : ℕ → Fin n → Ω → ℕ)
    (batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i)
    (mask : Fin n → ℕ → Bool) (ω : Ω) (t : ℕ) :
    serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω (t + 1) =
      serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω t -
        β • ∑ k : Fin K,
          let i := clientSel t k ω
          let s := min (delay t i ω) t
          if mask i s then 0
          else clientUpdate (ℓ i) η (b i)
            (serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω s)
            (fun q r ↦ batches s i q r ω) := by
  rw [serverIterateMask.eq_2]

private lemma serverIterateMask_false_eq {n d Q K : ℕ} {S : Fin n → Type*} {Ω : Type*}
    (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ) (b : Fin n → ℕ)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (clientSel : ℕ → Fin K → Ω → Fin n) (delay : ℕ → Fin n → Ω → ℕ)
    (batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i)
    (ω : Ω) (t : ℕ) :
    serverIterateMask ℓ b η β w₀ clientSel delay batches (fun _ _ ↦ false) ω t =
      serverIterate ℓ b η β w₀ clientSel delay batches ω t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    cases t with
    | zero => simp
    | succ t =>
      rw [serverIterateMask_succ, serverIterate_succ, ih t (Nat.lt_succ_self t)]
      refine congrArg (serverIterate ℓ b η β w₀ clientSel delay batches ω t - ·)
        (congrArg (β • ·) (Finset.sum_congr rfl fun k _ ↦ ?_))
      dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (min (delay t (clientSel t k ω) ω) t) (Nat.lt_succ_of_le (min_le_right _ _))]

private lemma serverIterateMask_without_eq {n d Q K : ℕ} {S : Fin n → Type*} {Ω : Type*}
    (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ) (b : Fin n → ℕ)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (clientSel : ℕ → Fin K → Ω → Fin n) (delay : ℕ → Fin n → Ω → ℕ)
    (batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i)
    (i₀ : Fin n) (s₀ : ℕ) (ω : Ω) (t : ℕ) :
    serverIterateMask ℓ b η β w₀ clientSel delay batches
        (fun i s ↦ decide (i = i₀ ∧ s = s₀)) ω t =
      serverIterateWithout ℓ b η β w₀ clientSel delay batches i₀ s₀ ω t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    cases t with
    | zero => simp
    | succ t =>
      rw [serverIterateMask_succ, serverIterateWithout_succ, ih t (Nat.lt_succ_self t)]
      refine congrArg (serverIterateWithout ℓ b η β w₀ clientSel delay batches i₀ s₀ ω t - ·)
        (congrArg (β • ·) (Finset.sum_congr rfl fun k _ ↦ ?_))
      dsimp only
      simp only [decide_eq_true_eq]
      split_ifs
      · rfl
      · rw [ih (min (delay t (clientSel t k ω) ω) t)
          (Nat.lt_succ_of_le (min_le_right _ _))]

private lemma measurable_serverIterateMask {n d Q K : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ) (b : Fin n → ℕ) (η β : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d))
    {Ω : Type*} [MeasurableSpace Ω]
    {clientSel : ℕ → Fin K → Ω → Fin n} (hcs : ∀ t k, Measurable (clientSel t k))
    {delay : ℕ → Fin n → Ω → ℕ} (hdel : ∀ t i, Measurable (delay t i))
    {batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i}
    (hbat : ∀ s i q r, Measurable (batches s i q r))
    (mask : Fin n → ℕ → Bool) (t : ℕ) :
    Measurable (fun ω ↦ serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω t) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    cases t with
    | zero =>
      simp only [serverIterateMask_zero]
      exact measurable_const
    | succ t =>
      have heq : (fun ω ↦
          serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω (t + 1)) =
          fun ω ↦ serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω t -
            β • ∑ k : Fin K, ∑ i : Fin n,
              if clientSel t k ω = i then
                let s := min (delay t i ω) t
                if mask i s then 0
                else clientUpdate (ℓ i) η (b i)
                  (serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω s)
                  (fun q r ↦ batches s i q r ω)
              else (0 : EuclideanSpace ℝ (Fin d)) := by
        refine funext fun ω ↦ ?_
        rw [serverIterateMask_succ]
        refine congrArg (serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω t - ·)
          (congrArg (β • ·) (Finset.sum_congr rfl fun k _ ↦ ?_))
        simp
      rw [heq]
      refine (ih t (Nat.lt_succ_self t)).sub
        ((Finset.measurable_sum (Finset.univ : Finset (Fin K)) fun k _ ↦
          Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ ↦ ?_).const_smul β)
      refine Measurable.ite ((hcs t k) (measurableSet_singleton i)) ?_ measurable_const
      have hs_meas : Measurable (fun ω ↦ min (delay t i ω) t) :=
        (hdel t i).min measurable_const
      have hw_meas : Measurable (fun ω ↦
          serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω (min (delay t i ω) t)) :=
        measurable_select_nat
          (fun r ω ↦ serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω r) t
          (fun r hr ↦ ih r (Nat.lt_succ_of_le hr)) _ hs_meas (fun ω ↦ min_le_right _ _)
      have hb_meas : Measurable (fun ω q r ↦ batches (min (delay t i ω) t) i q r ω) := by
        rw [measurable_pi_iff]
        intro q
        rw [measurable_pi_iff]
        intro r
        exact measurable_batch_at (fun s ω ↦ batches s i q r ω) (fun s ↦ hbat s i q r) _ hs_meas
      have hupd : Measurable (fun ω ↦ clientUpdate (ℓ i) η (b i)
          (serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω (min (delay t i ω) t))
          (fun q r ↦ batches (min (delay t i ω) t) i q r ω)) :=
        (measurable_clientUpdate_uncurry hreg i η).comp (hw_meas.prodMk hb_meas)
      have hcond : MeasurableSet {ω | mask i (min (delay t i ω) t) = true} :=
        hs_meas (MeasurableSet.of_discrete (s := {s : ℕ | mask i s = true}))
      exact Measurable.ite hcond measurable_const hupd

private lemma indepFun_serverIterateMask_batches_at {n d Q K : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {b : Fin n → ℕ} (hQ : 0 < Q) (hb : ∀ i, 0 < b i)
    {clientSel : ℕ → Fin K → Ω → Fin n} {delay : ℕ → Fin n → Ω → ℕ}
    {batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i}
    (hsamp : IndependentFedBuffSampling p μ b clientSel delay batches)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (mask : Fin n → ℕ → Bool) (i₀ : Fin n) (s₀ : ℕ) :
    IndepFun
      (fun ω ↦ serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω s₀)
      (fun ω (q : Fin Q) (r : Fin (b i₀)) ↦ batches s₀ i₀ q r ω) μ := by
  have hind := indepFun_batches_at_of_le hreg hQ hb hsamp η β w₀ i₀ s₀ s₀ le_rfl
  obtain ⟨hcs, hdel, hbat, h_indep, _, h_sel_ind, _⟩ := hsamp
  have hmask_eq : ∀ ω (r : ℕ), r ≤ s₀ →
      serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω r =
      serverIterateMask ℓ b η β w₀ clientSel delay batches
        (fun i s ↦ mask i s || decide (i = i₀ ∧ s = s₀)) ω r := by
    intro ω r hr
    induction r using Nat.strongRecOn with
    | ind r ih =>
      cases r with
      | zero => simp
      | succ m =>
        have hm_le : m ≤ s₀ := Nat.le_of_succ_le hr
        have hm_lt : m < s₀ := hr
        rw [serverIterateMask_succ, serverIterateMask_succ, ih m (Nat.lt_succ_self m) hm_le]
        refine congrArg
          (serverIterateMask ℓ b η β w₀ clientSel delay batches
            (fun i s ↦ mask i s || decide (i = i₀ ∧ s = s₀)) ω m - ·)
          (congrArg (β • ·) (Finset.sum_congr rfl fun k _ ↦ ?_))
        dsimp only
        have hlt : min (delay m (clientSel m k ω) ω) m < s₀ :=
          lt_of_le_of_lt (min_le_right _ _) hm_lt
        have hne : min (delay m (clientSel m k ω) ω) m ≠ s₀ := hlt.ne
        simp only [hne, and_false, decide_false, Bool.or_false]
        split_ifs
        · rfl
        · rw [ih (min (delay m (clientSel m k ω) ω) m)
            (Nat.lt_succ_of_le (min_le_right _ _)) ((min_le_right _ _).trans hm_le)]
  let mask' : Fin n → ℕ → Bool := fun i s ↦ mask i s || decide (i = i₀ ∧ s = s₀)
  let Idx := ℕ × Σ i : Fin n, Fin Q × Fin (b i)
  let allIdx : Finset Idx :=
    (Finset.range (s₀ + 1)).product
      ((Finset.univ : Finset (Fin n)).sigma fun i ↦
        (Finset.univ : Finset (Fin Q)).product (Finset.univ : Finset (Fin (b i))))
  let T_fin : Finset Idx := allIdx.filter (fun idx ↦ idx.1 = s₀ ∧ idx.2.1 = i₀)
  let S_fin : Finset Idx := allIdx.filter (fun idx ↦ ¬ (idx.1 = s₀ ∧ idx.2.1 = i₀))
  have h_disj : Disjoint S_fin T_fin :=
    Finset.disjoint_left.mpr fun x hxS hxT ↦
      (Finset.mem_filter.mp hxS).2 (Finset.mem_filter.mp hxT).2
  let B_S : Ω → (idx : S_fin) → S idx.1.2.1 :=
    fun ω idx ↦ batches idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2 ω
  let B_T : Ω → (idx : T_fin) → S idx.1.2.1 :=
    fun ω idx ↦ batches idx.1.1 idx.1.2.1 idx.1.2.2.1 idx.1.2.2.2 ω
  have hBS_meas : Measurable B_S := measurable_pi_iff.mpr fun idx ↦ hbat _ _ _ _
  have hBT_meas : Measurable B_T := measurable_pi_iff.mpr fun idx ↦ hbat _ _ _ _
  have h_BT_BS : IndepFun B_T B_S μ :=
    h_indep.indepFun_finset T_fin S_fin h_disj.symm (fun idx ↦ hbat _ _ _ _)
  let φ : ((idx : Idx) → S idx.2.1) →
      ((idx : T_fin) → S idx.1.2.1) × ((idx : S_fin) → S idx.1.2.1) :=
    fun f ↦ (fun idx ↦ f idx.1, fun idx ↦ f idx.1)
  have hφ_meas : Measurable φ :=
    (measurable_pi_iff.mpr fun idx ↦ measurable_pi_apply idx.1).prodMk
      (measurable_pi_iff.mpr fun idx ↦ measurable_pi_apply idx.1)
  have h_sel_BTBS :
      IndepFun (fun ω ↦ (fun t k ↦ clientSel t k ω, fun t i ↦ delay t i ω))
        (fun ω ↦ (B_T ω, B_S ω)) μ :=
    h_sel_ind.comp measurable_id hφ_meas
  have hSelDel_meas :
      Measurable (fun ω ↦ (fun t k ↦ clientSel t k ω, fun t i ↦ delay t i ω)) :=
    (measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun k ↦ hcs t k).prodMk
      (measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun i ↦ hdel t i)
  have h_env_BT :
      IndepFun (fun ω ↦ ((fun t k ↦ clientSel t k ω, fun t i ↦ delay t i ω), B_S ω)) B_T μ :=
    (indepFun_of_indepFun_prod_left hSelDel_meas hBT_meas hBS_meas h_sel_BTBS h_BT_BS).symm
  have hmem_T : ∀ (q : Fin Q) (r : Fin (b i₀)),
      (⟨s₀, ⟨i₀, q, r⟩⟩ : Idx) ∈ T_fin := fun q r ↦ by
    simp only [T_fin, allIdx, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
      Finset.mem_range, Finset.mem_sigma, Finset.mem_univ, and_true]
    exact Nat.lt_succ_self s₀
  let projT : ((idx : T_fin) → S idx.1.2.1) → (Fin Q → Fin (b i₀) → S i₀) :=
    fun f q r ↦ f ⟨⟨s₀, ⟨i₀, q, r⟩⟩, hmem_T q r⟩
  have hprojT_meas : Measurable projT :=
    measurable_pi_iff.mpr fun q ↦ measurable_pi_iff.mpr fun r ↦
      measurable_pi_apply (⟨⟨s₀, ⟨i₀, q, r⟩⟩, hmem_T q r⟩ : T_fin)
  let ω₀ : Ω := Classical.choice (nonempty_of_isProbabilityMeasure μ)
  let fallback : ∀ i : Fin n, S i := fun i ↦ batches 0 i ⟨0, hQ⟩ ⟨0, hb i⟩ ω₀
  let Env := ((ℕ → Fin K → Fin n) × (ℕ → Fin n → ℕ)) × ((idx : S_fin) → S idx.1.2.1)
  let cselEnv : ℕ → Fin K → Env → Fin n := fun r k env ↦ env.1.1 r k
  let delEnv : ℕ → Fin n → Env → ℕ := fun r i env ↦ env.1.2 r i
  let batEnv : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Env → S i := fun s i q r env ↦
    if h : (⟨s, ⟨i, q, r⟩⟩ : Idx) ∈ S_fin then env.2 ⟨⟨s, ⟨i, q, r⟩⟩, h⟩ else fallback i
  have hcsEnv : ∀ r k, Measurable (cselEnv r k) := fun r k ↦
    (measurable_pi_apply k).comp ((measurable_pi_apply r).comp (measurable_fst.comp measurable_fst))
  have hdelEnv : ∀ r i, Measurable (delEnv r i) := fun r i ↦
    (measurable_pi_apply i).comp ((measurable_pi_apply r).comp (measurable_snd.comp measurable_fst))
  have hbatEnv : ∀ s i q r, Measurable (batEnv s i q r) := fun s i q r ↦ by
    by_cases h : (⟨s, ⟨i, q, r⟩⟩ : Idx) ∈ S_fin
    · simp only [batEnv, h, ↓reduceDIte]
      exact (measurable_pi_apply (⟨⟨s, ⟨i, q, r⟩⟩, h⟩ : S_fin)).comp measurable_snd
    · simp only [batEnv, h, ↓reduceDIte]
      exact measurable_const
  let projEnv : Env → EuclideanSpace ℝ (Fin d) := fun env ↦
    serverIterateMask ℓ b η β w₀ cselEnv delEnv batEnv mask' env s₀
  have hprojEnv_meas : Measurable projEnv :=
    measurable_serverIterateMask hreg b η β w₀ hcsEnv hdelEnv hbatEnv mask' s₀
  have hcoinc : ∀ ω (r : ℕ), r ≤ s₀ →
      serverIterateMask ℓ b η β w₀ cselEnv delEnv batEnv mask'
        ((fun t k ↦ clientSel t k ω, fun t i ↦ delay t i ω), B_S ω) r =
      serverIterateMask ℓ b η β w₀ clientSel delay batches mask' ω r := by
    intro ω r hr
    induction r using Nat.strongRecOn with
    | ind r ih =>
      cases r with
      | zero => simp
      | succ m =>
        have hm_le : m ≤ s₀ := Nat.le_of_succ_le hr
        rw [serverIterateMask_succ, serverIterateMask_succ, ih m (Nat.lt_succ_self m) hm_le]
        refine congrArg
          (serverIterateMask ℓ b η β w₀ clientSel delay batches mask' ω m - ·)
          (congrArg (β • ·) (Finset.sum_congr rfl fun k _ ↦ ?_))
        dsimp only [cselEnv, delEnv]
        split_ifs with hcond
        · rfl
        · set i := clientSel m k ω
          set s := min (delay m i ω) m
          have hs_le : s ≤ m := min_le_right _ _
          have hs_lt : s < s₀ + 1 := Nat.lt_succ_of_le (hs_le.trans hm_le)
          have hnot_eq : ¬ (s = s₀ ∧ i = i₀) := fun ⟨hs', hi'⟩ ↦ by
            have ht : mask' i s = true := by simp [mask', hi', hs']
            exact hcond ht
          have hmem_S : ∀ q r', (⟨s, ⟨i, q, r'⟩⟩ : Idx) ∈ S_fin := fun q r' ↦ by
            simp only [S_fin, allIdx, Finset.mem_filter, Finset.product_eq_sprod,
              Finset.mem_product, Finset.mem_range, Finset.mem_sigma, Finset.mem_univ, and_true]
            exact ⟨hs_lt, hnot_eq⟩
          have hbat_eq : (fun q r' ↦ batEnv s i q r'
              ((fun t k ↦ clientSel t k ω, fun t i ↦ delay t i ω), B_S ω)) =
              fun q r' ↦ batches s i q r' ω := by
            ext q r'
            simp only [batEnv, hmem_S q r', ↓reduceDIte, B_S]
          rw [hbat_eq, ih s (Nat.lt_succ_of_le hs_le) (hs_le.trans hm_le)]
  have hcomp_left : projEnv ∘
      (fun ω ↦ ((fun t k ↦ clientSel t k ω, fun t i ↦ delay t i ω), B_S ω)) =
      fun ω ↦ serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω s₀ := by
    ext ω
    simp only [Function.comp_apply, projEnv]
    rw [hcoinc ω s₀ le_rfl, ← hmask_eq ω s₀ le_rfl]
  have hcomp_right : projT ∘ B_T =
      fun ω (q : Fin Q) (r : Fin (b i₀)) ↦ batches s₀ i₀ q r ω := rfl
  rw [← hcomp_left, ← hcomp_right]
  exact h_env_BT.comp hprojEnv_meas hprojT_meas

private lemma sampling_components {n Q K bmin : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {b : Fin n → ℕ} (hbmin : 0 < bmin) (hb : ∀ i, bmin ≤ b i)
    {clientSel : ℕ → Fin K → Ω → Fin n} {delay : ℕ → Fin n → Ω → ℕ}
    {batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i}
    (hsamp : IndependentFedBuffSampling p μ b clientSel delay batches) :
    (∀ i, 0 < b i) ∧ (∀ t k, Measurable (clientSel t k)) ∧ (∀ t i, Measurable (delay t i)) ∧
      (∀ s i q r, Measurable (batches s i q r)) ∧
      iIndepFun (fun idx : (ℕ × Σ i : Fin n, Fin Q × Fin (b i)) ↦
        batches idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) μ ∧
      (∀ s i q r, Measure.map (batches s i q r) μ = p i) :=
  ⟨fun i ↦ lt_of_lt_of_le hbmin (hb i), hsamp.1, hsamp.2.1, hsamp.2.2.1, hsamp.2.2.2.1,
    hsamp.2.2.2.2.1⟩

private lemma integrable_norm_sq_serverIterateMask {n d Q K bmin : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {L f_star : ℝ} (hsmooth : SmoothObjectives p ℓ L f_star)
    {σ : ℝ} (hvar : BoundedVariance p ℓ σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [∀ i, IsProbabilityMeasure (p i)]
    {b : Fin n → ℕ} (hQ : 0 < Q) (hbmin : 0 < bmin) (hb : ∀ i, bmin ≤ b i)
    {clientSel : ℕ → Fin K → Ω → Fin n} {delay : ℕ → Fin n → Ω → ℕ}
    {batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i}
    (hsamp : IndependentFedBuffSampling p μ b clientSel delay batches)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (mask : Fin n → ℕ → Bool) (t : ℕ) :
    Integrable (fun ω ↦
      ‖serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω t‖ ^ 2) μ := by
  obtain ⟨hb_pos, hcs, hdel, hbat, h_indep, h_law⟩ := sampling_components hbmin hb hsamp
  induction t using Nat.strongRecOn with
  | ind t ih =>
    cases t with
    | zero =>
      simp only [serverIterateMask_zero]
      exact integrable_const _
    | succ t =>
      have hcu_int : ∀ (s₀ : Fin (t + 1)) (i : Fin n),
          Integrable (fun ω ↦ ‖clientUpdate (ℓ i) η (b i)
            (serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω s₀.1)
            (fun q r ↦ batches s₀.1 i q r ω)‖ ^ 2) μ := by
        intro s₀ i
        have : IsProbabilityMeasure (batchMeasure (p i) Q (b i)) :=
          isProbabilityMeasure_batchMeasure (p i) Q (b i)
        obtain ⟨A, B, _, _, hbd⟩ :=
          clientUpdate_secondMoment_bound hreg hsmooth hvar i hQ hbmin (hb i) η
        have hind := indepFun_serverIterateMask_batches_at hreg hQ hb_pos hsamp η β w₀
          mask i s₀.1
        have hmap := map_batches_at_eq_batchMeasure hbat h_indep h_law s₀.1 i inferInstance
        have hw_meas : Measurable (fun ω ↦
            serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω s₀.1) :=
          measurable_serverIterateMask hreg b η β w₀ hcs hdel hbat mask s₀.1
        have hbat_meas : Measurable (fun ω (q : Fin Q) (r : Fin (b i)) ↦
            batches s₀.1 i q r ω) :=
          measurable_pi_iff.mpr fun q ↦ measurable_pi_iff.mpr fun r ↦ hbat s₀.1 i q r
        let Φ : EuclideanSpace ℝ (Fin d) → (Fin Q → Fin (b i) → S i) → ℝ :=
          fun v y ↦ ‖clientUpdate (ℓ i) η (b i) v y‖ ^ 2
        have hΦ_meas : StronglyMeasurable (Function.uncurry Φ) :=
          ((measurable_clientUpdate_uncurry hreg i η).norm.pow_const 2).stronglyMeasurable
        have hΦ_norm : StronglyMeasurable (Function.uncurry fun v y ↦ ‖Φ v y‖) :=
          hΦ_meas.norm
        have hint_x : Integrable (fun ω ↦
            ∫ y, ‖Φ (serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω s₀.1) y‖
              ∂(batchMeasure (p i) Q (b i))) μ := by
          have hw_sq := ih s₀.1 (Nat.lt_succ_of_le (Nat.lt_succ_iff.mp s₀.2))
          have hrhs : Integrable (fun ω ↦
              A * ‖serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω s₀.1‖ ^ 2 + B) μ :=
            (hw_sq.const_mul A).add (integrable_const B)
          have hmeas_int : Measurable (fun ω ↦
              ∫ y, ‖Φ (serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω s₀.1) y‖
                ∂(batchMeasure (p i) Q (b i))) :=
            hΦ_norm.integral_prod_right.measurable.comp hw_meas
          refine hrhs.mono' hmeas_int.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
          have hnn : ∀ y, 0 ≤ Φ
              (serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω s₀.1) y :=
            fun _ ↦ sq_nonneg _
          have hle_y := (hbd
            (serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω s₀.1)).2
          have hint_eq : (∫ y, ‖Φ
              (serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω s₀.1) y‖
              ∂(batchMeasure (p i) Q (b i))) =
              ∫ y, Φ (serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω s₀.1) y
              ∂(batchMeasure (p i) Q (b i)) :=
            integral_congr_ae (Eventually.of_forall fun y ↦ Real.norm_of_nonneg (hnn y))
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hint_eq]
          exact hle_y
        exact integrable_comp_indepFun hw_meas hbat_meas hind hmap hΦ_meas
          (fun v ↦ (hbd v).1) hint_x
      have hmeas_next : Measurable (fun ω ↦
          ‖serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω (t + 1)‖ ^ 2) :=
        (measurable_serverIterateMask hreg b η β w₀ hcs hdel hbat mask (t + 1)).norm.pow_const 2
      have hpoint : ∀ ω,
          ‖serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω (t + 1)‖ ^ 2 ≤
            2 * ‖serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω t‖ ^ 2 +
            2 * β ^ 2 * (K : ℝ) ^ 2 * ∑ s₀ : Fin (t + 1), ∑ i : Fin n,
              ‖clientUpdate (ℓ i) η (b i)
                (serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω s₀.1)
                (fun q r ↦ batches s₀.1 i q r ω)‖ ^ 2 := by
        intro ω
        set w := serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω t
        let term : Fin K → EuclideanSpace ℝ (Fin d) := fun k ↦
          let i := clientSel t k ω
          let s := min (delay t i ω) t
          if mask i s then 0
          else clientUpdate (ℓ i) η (b i)
            (serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω s)
            (fun q r ↦ batches s i q r ω)
        have hstep_sq : ‖serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω (t + 1)‖ ^ 2 ≤
            2 * ‖w‖ ^ 2 + 2 * (β ^ 2 * ‖∑ k : Fin K, term k‖ ^ 2) := by
          rw [serverIterateMask_succ, sub_eq_add_neg]
          have h2 := norm_add_sq_le_of_pos w (-(β • ∑ k : Fin K, term k)) zero_lt_one
          norm_num at h2
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h2
          exact h2
        have hcs_k := norm_sum_sq_le_card_mul_sum_norm_sq (Finset.univ : Finset (Fin K)) term
        rw [Finset.card_univ, Fintype.card_fin] at hcs_k
        have hterm_le : ∀ k : Fin K, ‖term k‖ ^ 2 ≤
            ∑ s₀ : Fin (t + 1), ∑ i : Fin n,
              ‖clientUpdate (ℓ i) η (b i)
                (serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω s₀.1)
                (fun q r ↦ batches s₀.1 i q r ω)‖ ^ 2 := by
          intro k
          set i := clientSel t k ω
          set s := min (delay t i ω) t
          let sFin : Fin (t + 1) := ⟨s, Nat.lt_succ_of_le (min_le_right _ _)⟩
          have h1 : ‖term k‖ ^ 2 ≤ ‖clientUpdate (ℓ i) η (b i)
              (serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω sFin.1)
              (fun q r ↦ batches sFin.1 i q r ω)‖ ^ 2 := by
            dsimp only [term, sFin]
            split_ifs
            · simp
            · exact le_rfl
          have h2' : ‖clientUpdate (ℓ i) η (b i)
              (serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω sFin.1)
              (fun q r ↦ batches sFin.1 i q r ω)‖ ^ 2 ≤
              ∑ i' : Fin n, ‖clientUpdate (ℓ i') η (b i')
                (serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω sFin.1)
                (fun q r ↦ batches sFin.1 i' q r ω)‖ ^ 2 :=
            Finset.single_le_sum
              (f := fun i' : Fin n ↦ ‖clientUpdate (ℓ i') η (b i')
                (serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω sFin.1)
                (fun q r ↦ batches sFin.1 i' q r ω)‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
          have h3' : (∑ i' : Fin n, ‖clientUpdate (ℓ i') η (b i')
              (serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω sFin.1)
              (fun q r ↦ batches sFin.1 i' q r ω)‖ ^ 2) ≤
              ∑ s₀ : Fin (t + 1), ∑ i' : Fin n, ‖clientUpdate (ℓ i') η (b i')
                (serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω s₀.1)
                (fun q r ↦ batches s₀.1 i' q r ω)‖ ^ 2 :=
            Finset.single_le_sum
              (f := fun s₀ : Fin (t + 1) ↦ ∑ i' : Fin n, ‖clientUpdate (ℓ i') η (b i')
                (serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω s₀.1)
                (fun q r ↦ batches s₀.1 i' q r ω)‖ ^ 2)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ sFin)
          exact h1.trans (h2'.trans h3')
        have hsum_k : (∑ k : Fin K, ‖term k‖ ^ 2) ≤
            (K : ℝ) * ∑ s₀ : Fin (t + 1), ∑ i : Fin n,
              ‖clientUpdate (ℓ i) η (b i)
                (serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω s₀.1)
                (fun q r ↦ batches s₀.1 i q r ω)‖ ^ 2 := by
          calc
            (∑ k : Fin K, ‖term k‖ ^ 2)
              ≤ ∑ _k : Fin K, ∑ s₀ : Fin (t + 1), ∑ i : Fin n,
                  ‖clientUpdate (ℓ i) η (b i)
                    (serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω s₀.1)
                    (fun q r ↦ batches s₀.1 i q r ω)‖ ^ 2 :=
                Finset.sum_le_sum fun k _ ↦ hterm_le k
            _ = (K : ℝ) * ∑ s₀ : Fin (t + 1), ∑ i : Fin n,
                  ‖clientUpdate (ℓ i) η (b i)
                    (serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω s₀.1)
                    (fun q r ↦ batches s₀.1 i q r ω)‖ ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hβ2 : 0 ≤ 2 * β ^ 2 := by positivity
        have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
        have hnorm_sum : ‖∑ k : Fin K, term k‖ ^ 2 ≤
            (K : ℝ) ^ 2 * ∑ s₀ : Fin (t + 1), ∑ i : Fin n,
              ‖clientUpdate (ℓ i) η (b i)
                (serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω s₀.1)
                (fun q r ↦ batches s₀.1 i q r ω)‖ ^ 2 := by
          calc
            ‖∑ k : Fin K, term k‖ ^ 2
              ≤ (K : ℝ) * ∑ k : Fin K, ‖term k‖ ^ 2 := hcs_k
            _ ≤ (K : ℝ) * ((K : ℝ) * ∑ s₀ : Fin (t + 1), ∑ i : Fin n,
                  ‖clientUpdate (ℓ i) η (b i)
                    (serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω s₀.1)
                    (fun q r ↦ batches s₀.1 i q r ω)‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hsum_k hK0
            _ = (K : ℝ) ^ 2 * ∑ s₀ : Fin (t + 1), ∑ i : Fin n,
                  ‖clientUpdate (ℓ i) η (b i)
                    (serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω s₀.1)
                    (fun q r ↦ batches s₀.1 i q r ω)‖ ^ 2 := by ring
        calc
          ‖serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω (t + 1)‖ ^ 2
            ≤ 2 * ‖w‖ ^ 2 + 2 * (β ^ 2 * ‖∑ k : Fin K, term k‖ ^ 2) := hstep_sq
          _ = 2 * ‖w‖ ^ 2 + (2 * β ^ 2) * ‖∑ k : Fin K, term k‖ ^ 2 := by ring
          _ ≤ 2 * ‖w‖ ^ 2 + (2 * β ^ 2) * ((K : ℝ) ^ 2 * ∑ s₀ : Fin (t + 1), ∑ i : Fin n,
                ‖clientUpdate (ℓ i) η (b i)
                  (serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω s₀.1)
                  (fun q r ↦ batches s₀.1 i q r ω)‖ ^ 2) := by gcongr
          _ = 2 * ‖w‖ ^ 2 + 2 * β ^ 2 * (K : ℝ) ^ 2 * ∑ s₀ : Fin (t + 1), ∑ i : Fin n,
                ‖clientUpdate (ℓ i) η (b i)
                  (serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω s₀.1)
                  (fun q r ↦ batches s₀.1 i q r ω)‖ ^ 2 := by ring
      have hint_sum : Integrable (fun ω ↦ ∑ s₀ : Fin (t + 1), ∑ i : Fin n,
          ‖clientUpdate (ℓ i) η (b i)
            (serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω s₀.1)
            (fun q r ↦ batches s₀.1 i q r ω)‖ ^ 2) μ :=
        integrable_finsetSum Finset.univ fun s₀ _ ↦
          integrable_finsetSum Finset.univ fun i _ ↦ hcu_int s₀ i
      have hint_rhs : Integrable (fun ω ↦
          2 * ‖serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω t‖ ^ 2 +
          2 * β ^ 2 * (K : ℝ) ^ 2 * ∑ s₀ : Fin (t + 1), ∑ i : Fin n,
            ‖clientUpdate (ℓ i) η (b i)
              (serverIterateMask ℓ b η β w₀ clientSel delay batches mask ω s₀.1)
              (fun q r ↦ batches s₀.1 i q r ω)‖ ^ 2) μ :=
        ((ih t (Nat.lt_succ_self t)).const_mul 2).add (hint_sum.const_mul _)
      refine hint_rhs.mono' hmeas_next.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpoint ω

/-- Second-moment integrability of `serverIterate ... ω t` for every server round `t : ℕ`. -/
theorem integrable_norm_sq_serverIterate {n d Q K bmin : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {L f_star : ℝ} (hsmooth : SmoothObjectives p ℓ L f_star)
    {σ : ℝ} (hvar : BoundedVariance p ℓ σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [∀ i, IsProbabilityMeasure (p i)]
    {b : Fin n → ℕ} (hQ : 0 < Q) (hbmin : 0 < bmin) (hb : ∀ i, bmin ≤ b i)
    {clientSel : ℕ → Fin K → Ω → Fin n} {delay : ℕ → Fin n → Ω → ℕ}
    {batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i}
    (hsamp : IndependentFedBuffSampling p μ b clientSel delay batches)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Integrable (fun ω ↦ ‖serverIterate ℓ b η β w₀ clientSel delay batches ω t‖ ^ 2) μ := by
  simpa only [serverIterateMask_false_eq] using
    integrable_norm_sq_serverIterateMask hreg hsmooth hvar hQ hbmin hb hsamp η β w₀
      (fun _ _ ↦ false) t

/-- Second-moment integrability of `serverIterateWithout ... ω t` for every `i₀, s₀, t`. -/
theorem integrable_norm_sq_serverIterateWithout {n d Q K bmin : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {L f_star : ℝ} (hsmooth : SmoothObjectives p ℓ L f_star)
    {σ : ℝ} (hvar : BoundedVariance p ℓ σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [∀ i, IsProbabilityMeasure (p i)]
    {b : Fin n → ℕ} (hQ : 0 < Q) (hbmin : 0 < bmin) (hb : ∀ i, bmin ≤ b i)
    {clientSel : ℕ → Fin K → Ω → Fin n} {delay : ℕ → Fin n → Ω → ℕ}
    {batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i}
    (hsamp : IndependentFedBuffSampling p μ b clientSel delay batches)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (i₀ : Fin n) (s₀ t : ℕ) :
    Integrable (fun ω ↦
      ‖serverIterateWithout ℓ b η β w₀ clientSel delay batches i₀ s₀ ω t‖ ^ 2) μ := by
  simpa only [serverIterateMask_without_eq] using
    integrable_norm_sq_serverIterateMask hreg hsmooth hvar hQ hbmin hb hsamp η β w₀
      (fun i s ↦ decide (i = i₀ ∧ s = s₀)) t

/-- Indicator decomposition of a bounded random index `delay t i ω ≤ t` over `Fin (t + 1)`. -/
theorem sum_fin_succ_ite_delay_eq {n : ℕ} {Ω E : Type*} [AddCommMonoid E]
    (delay : ℕ → Fin n → Ω → ℕ) (t : ℕ) (i : Fin n)
    (hbound : ∀ ω, delay t i ω ≤ t) (f : ℕ → Ω → E) (ω : Ω) :
    f (delay t i ω) ω = ∑ s₀ : Fin (t + 1), if delay t i ω = s₀.1 then f s₀.1 ω else 0 := by
  let sFin : Fin (t + 1) := ⟨delay t i ω, Nat.lt_succ_of_le (hbound ω)⟩
  have hmem : sFin ∈ (Finset.univ : Finset (Fin (t + 1))) := Finset.mem_univ _
  rw [Finset.sum_eq_single sFin
    (fun s₀ _ hs₀ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hs₀ (Fin.ext h.symm)))
    (fun h ↦ False.elim (h hmem))]
  simp [sFin]

/-- Second-moment integrability of the delayed local trajectory iterate `w_{i, q}^{\tau_i^t}`. -/
theorem integrable_norm_sq_localIterate_delayed {n d Q K bmin : ℕ} {S : Fin n → Type*}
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
    Integrable (fun ω ↦ ‖localIterate (ℓ i) η (b i)
      (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω))
      (fun q' r ↦ batches (delay t i ω) i q' r ω) q‖ ^ 2) μ := by
  obtain ⟨hb_pos, hcs, hdel, hbat, h_indep, h_law⟩ := sampling_components hbmin hb hsamp
  have hmeas : Measurable (fun ω ↦ ‖localIterate (ℓ i) η (b i)
      (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω))
      (fun q' r ↦ batches (delay t i ω) i q' r ω) q‖ ^ 2) :=
    (measurable_localIterate_delayed hreg b η β w₀ hcs hdel hbat t hstale.1 i q).norm.pow_const 2
  have hterm : ∀ s₀ : Fin (t + 1), Integrable (fun ω ↦ ‖localIterate (ℓ i) η (b i)
      (serverIterate ℓ b η β w₀ clientSel delay batches ω s₀.1)
      (fun q' r ↦ batches s₀.1 i q' r ω) q‖ ^ 2) μ := by
    intro s₀
    have : IsProbabilityMeasure (batchMeasure (p i) Q (b i)) :=
      isProbabilityMeasure_batchMeasure (p i) Q (b i)
    obtain ⟨A, B, _, _, hbd⟩ :=
      localTrajectory_secondMoment_bound hreg hsmooth hvar i hQ hbmin (hb i) η q
    have hind := indepFun_serverIterate_batches_at hreg hQ hb_pos hsamp η β w₀ i s₀.1
    have hmap := map_batches_at_eq_batchMeasure hbat h_indep h_law s₀.1 i inferInstance
    have hw_meas : Measurable (fun ω ↦
        serverIterate ℓ b η β w₀ clientSel delay batches ω s₀.1) :=
      measurable_serverIterate hreg b η β w₀ hcs hdel hbat s₀.1
    have hbat_meas : Measurable (fun ω (q' : Fin Q) (r : Fin (b i)) ↦
        batches s₀.1 i q' r ω) :=
      measurable_pi_iff.mpr fun q' ↦ measurable_pi_iff.mpr fun r ↦ hbat s₀.1 i q' r
    let Φ : EuclideanSpace ℝ (Fin d) → (Fin Q → Fin (b i) → S i) → ℝ :=
      fun v y ↦ ‖localIterate (ℓ i) η (b i) v y q‖ ^ 2
    have hΦ_meas : StronglyMeasurable (Function.uncurry Φ) :=
      ((measurable_localIterate_uncurry (Q := Q) (m := b i) hreg i η q).norm.pow_const
        2).stronglyMeasurable
    have hΦ_norm : StronglyMeasurable (Function.uncurry fun v y ↦ ‖Φ v y‖) :=
      hΦ_meas.norm
    have hint_x : Integrable (fun ω ↦
        ∫ y, ‖Φ (serverIterate ℓ b η β w₀ clientSel delay batches ω s₀.1) y‖
          ∂(batchMeasure (p i) Q (b i))) μ := by
      have hw_sq := integrable_norm_sq_serverIterate hreg hsmooth hvar hQ hbmin hb hsamp η β w₀ s₀.1
      have hrhs : Integrable (fun ω ↦
          A * ‖serverIterate ℓ b η β w₀ clientSel delay batches ω s₀.1‖ ^ 2 + B) μ :=
        (hw_sq.const_mul A).add (integrable_const B)
      have hmeas_int : Measurable (fun ω ↦
          ∫ y, ‖Φ (serverIterate ℓ b η β w₀ clientSel delay batches ω s₀.1) y‖
            ∂(batchMeasure (p i) Q (b i))) :=
        hΦ_norm.integral_prod_right.measurable.comp hw_meas
      refine hrhs.mono' hmeas_int.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      have hnn : ∀ y, 0 ≤ Φ (serverIterate ℓ b η β w₀ clientSel delay batches ω s₀.1) y :=
        fun _ ↦ sq_nonneg _
      have hint_eq : (∫ y, ‖Φ (serverIterate ℓ b η β w₀ clientSel delay batches ω s₀.1) y‖
          ∂(batchMeasure (p i) Q (b i))) =
          ∫ y, Φ (serverIterate ℓ b η β w₀ clientSel delay batches ω s₀.1) y
          ∂(batchMeasure (p i) Q (b i)) :=
        integral_congr_ae (Eventually.of_forall fun y ↦ Real.norm_of_nonneg (hnn y))
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hint_eq]
      exact (hbd (serverIterate ℓ b η β w₀ clientSel delay batches ω s₀.1)).2
    exact integrable_comp_indepFun hw_meas hbat_meas hind hmap hΦ_meas
      (fun v ↦ (hbd v).1) hint_x
  have hsum : Integrable (fun ω ↦ ∑ s₀ : Fin (t + 1), ‖localIterate (ℓ i) η (b i)
      (serverIterate ℓ b η β w₀ clientSel delay batches ω s₀.1)
      (fun q' r ↦ batches s₀.1 i q' r ω) q‖ ^ 2) μ :=
    integrable_finsetSum Finset.univ fun s₀ _ ↦ hterm s₀
  refine hsum.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  let sFin : Fin (t + 1) := ⟨delay t i ω, Nat.lt_succ_of_le (hstale.1 t i ω)⟩
  have hs_eq : delay t i ω = sFin.1 := rfl
  rw [hs_eq]
  exact Finset.single_le_sum
    (f := fun s₀ : Fin (t + 1) ↦ ‖localIterate (ℓ i) η (b i)
      (serverIterate ℓ b η β w₀ clientSel delay batches ω s₀.1)
      (fun q' r ↦ batches s₀.1 i q' r ω) q‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ sFin)

/-- Second-moment integrability of the delayed client update `Δ_i^{\tau_i^t}`. -/
theorem integrable_norm_sq_clientUpdate_delayed {n d Q K bmin : ℕ} {S : Fin n → Type*}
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
    Integrable (fun ω ↦ ‖clientUpdate (ℓ i) η (b i)
      (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω))
      (fun q' r ↦ batches (delay t i ω) i q' r ω)‖ ^ 2) μ := by
  have hcs := hsamp.1
  have hdel := hsamp.2.1
  have hbat := hsamp.2.2.1
  have hw_meas : Measurable (fun ω ↦
      serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω)) :=
    measurable_select_nat
      (fun r ω ↦ serverIterate ℓ b η β w₀ clientSel delay batches ω r) t
      (fun r _ ↦ measurable_serverIterate hreg b η β w₀ hcs hdel hbat r)
      (delay t i) (hdel t i) (hstale.1 t i)
  have hb_meas : Measurable (fun ω q' r ↦ batches (delay t i ω) i q' r ω) :=
    measurable_pi_iff.mpr fun q' ↦ measurable_pi_iff.mpr fun r ↦
      measurable_batch_at (fun s ω ↦ batches s i q' r ω) (fun s ↦ hbat s i q' r)
        (delay t i) (hdel t i)
  have hmeas : Measurable (fun ω ↦ ‖clientUpdate (ℓ i) η (b i)
      (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω))
      (fun q' r ↦ batches (delay t i ω) i q' r ω)‖ ^ 2) :=
    ((measurable_clientUpdate_uncurry hreg i η).comp (hw_meas.prodMk hb_meas)).norm.pow_const 2
  have hw_term : ∀ s₀ : Fin (t + 1), Integrable (fun ω ↦
      ‖serverIterate ℓ b η β w₀ clientSel delay batches ω s₀.1‖ ^ 2) μ := fun s₀ ↦
    integrable_norm_sq_serverIterate hreg hsmooth hvar hQ hbmin hb hsamp η β w₀ s₀.1
  have hw_del : Integrable (fun ω ↦
      ‖serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω)‖ ^ 2) μ := by
    have hsum := integrable_finsetSum (Finset.univ : Finset (Fin (t + 1))) fun s₀ _ ↦ hw_term s₀
    refine hsum.mono' (hw_meas.norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    let sFin : Fin (t + 1) := ⟨delay t i ω, Nat.lt_succ_of_le (hstale.1 t i ω)⟩
    have hs_eq : delay t i ω = sFin.1 := rfl
    rw [hs_eq]
    exact Finset.single_le_sum
      (f := fun s₀ : Fin (t + 1) ↦ ‖serverIterate ℓ b η β w₀ clientSel delay batches ω s₀.1‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ sFin)
  have hloc := integrable_norm_sq_localIterate_delayed hreg hsmooth hvar hQ hbmin hb hstale hsamp
    η β w₀ t i Q
  have hrhs : Integrable (fun ω ↦
      2 * ‖serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω)‖ ^ 2 +
      2 * ‖localIterate (ℓ i) η (b i)
        (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω))
        (fun q' r ↦ batches (delay t i ω) i q' r ω) Q‖ ^ 2) μ :=
    (hw_del.const_mul 2).add (hloc.const_mul 2)
  refine hrhs.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), clientUpdate_apply, sub_eq_add_neg]
  have h2 := norm_add_sq_le_of_pos
    (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω))
    (-localIterate (ℓ i) η (b i)
      (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω))
      (fun q' r ↦ batches (delay t i ω) i q' r ω) Q) zero_lt_one
  norm_num at h2
  simpa [norm_neg] using h2

/-- Second-moment integrability of `∇ f_i(w_{i, q}^{\tau_i^t})`. -/
theorem integrable_norm_sq_grad_localObjective_delayed {n d Q K bmin : ℕ} {S : Fin n → Type*}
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
    Integrable (fun ω ↦ ‖gradient (localObjective p ℓ i) (localIterate (ℓ i) η (b i)
      (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω))
      (fun q' r ↦ batches (delay t i ω) i q' r ω) q)‖ ^ 2) μ := by
  have hcs := hsamp.1
  have hdel := hsamp.2.1
  have hbat := hsamp.2.2.1
  have hloc_meas := measurable_localIterate_delayed hreg b η β w₀ hcs hdel hbat t hstale.1 i q
  have hmeas : Measurable (fun ω ↦ ‖gradient (localObjective p ℓ i) (localIterate (ℓ i) η (b i)
      (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω))
      (fun q' r ↦ batches (delay t i ω) i q' r ω) q)‖ ^ 2) :=
    ((hsmooth.2.1 i).continuous_grad.measurable.comp hloc_meas).norm.pow_const 2
  have hint_w := integrable_norm_sq_localIterate_delayed hreg hsmooth hvar hQ hbmin hb hstale hsamp
    η β w₀ t i q
  let g₀ := gradient (localObjective p ℓ i) 0
  have hrhs : Integrable (fun ω ↦ 2 * L ^ 2 * ‖localIterate (ℓ i) η (b i)
      (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω))
      (fun q' r ↦ batches (delay t i ω) i q' r ω) q‖ ^ 2 + 2 * ‖g₀‖ ^ 2) μ :=
    (hint_w.const_mul (2 * L ^ 2)).add (integrable_const _)
  refine hrhs.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  set u := localIterate (ℓ i) η (b i)
    (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω))
    (fun q' r ↦ batches (delay t i ω) i q' r ω) q
  have h2 : ‖gradient (localObjective p ℓ i) u‖ ^ 2 ≤
      2 * ‖gradient (localObjective p ℓ i) u - g₀‖ ^ 2 + 2 * ‖g₀‖ ^ 2 := by
    have h := norm_add_sq_le_of_pos (gradient (localObjective p ℓ i) u - g₀) g₀ zero_lt_one
    norm_num at h
    simpa [sub_add_cancel] using h
  have hlip : ‖gradient (localObjective p ℓ i) u - g₀‖ ≤ L * ‖u‖ := by
    simpa [g₀] using (hsmooth.2.1 i).lipschitz u 0
  have hlip_sq : ‖gradient (localObjective p ℓ i) u - g₀‖ ^ 2 ≤ L ^ 2 * ‖u‖ ^ 2 := by
    calc
      ‖gradient (localObjective p ℓ i) u - g₀‖ ^ 2 ≤ (L * ‖u‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hlip 2
      _ = L ^ 2 * ‖u‖ ^ 2 := by ring
  linarith

/-- Second-moment integrability of `∇ f(w^t)` for every server round `t : ℕ`. -/
theorem integrable_norm_sq_grad_globalObjective {n d Q K bmin : ℕ} (hn : 0 < n)
    {S : Fin n → Type*} [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {L f_star : ℝ} (hsmooth : SmoothObjectives p ℓ L f_star)
    {σ : ℝ} (hvar : BoundedVariance p ℓ σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [∀ i, IsProbabilityMeasure (p i)]
    {b : Fin n → ℕ} (hQ : 0 < Q) (hbmin : 0 < bmin) (hb : ∀ i, bmin ≤ b i)
    {clientSel : ℕ → Fin K → Ω → Fin n} {delay : ℕ → Fin n → Ω → ℕ}
    {batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i}
    (hsamp : IndependentFedBuffSampling p μ b clientSel delay batches)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Integrable (fun ω ↦ ‖gradient (globalObjective n p ℓ)
      (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2) μ := by
  obtain ⟨_, hcs, hdel, hbat, _, _⟩ := sampling_components hbmin hb hsamp
  have hglob := hasLipschitzGrad_globalObjective hn hsmooth
  have hw_meas := measurable_serverIterate hreg b η β w₀ hcs hdel hbat t
  have hmeas : Measurable (fun ω ↦ ‖gradient (globalObjective n p ℓ)
      (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2) :=
    (hglob.continuous_grad.measurable.comp hw_meas).norm.pow_const 2
  have hw_sq := integrable_norm_sq_serverIterate hreg hsmooth hvar hQ hbmin hb hsamp η β w₀ t
  let g₀ := gradient (globalObjective n p ℓ) 0
  have hrhs : Integrable (fun ω ↦
      2 * L ^ 2 * ‖serverIterate ℓ b η β w₀ clientSel delay batches ω t‖ ^ 2 +
      2 * ‖g₀‖ ^ 2) μ :=
    (hw_sq.const_mul (2 * L ^ 2)).add (integrable_const _)
  refine hrhs.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  set w := serverIterate ℓ b η β w₀ clientSel delay batches ω t
  have h2 : ‖gradient (globalObjective n p ℓ) w‖ ^ 2 ≤
      2 * ‖gradient (globalObjective n p ℓ) w - g₀‖ ^ 2 + 2 * ‖g₀‖ ^ 2 := by
    have h := norm_add_sq_le_of_pos (gradient (globalObjective n p ℓ) w - g₀) g₀ zero_lt_one
    norm_num at h
    simpa [sub_add_cancel] using h
  have hlip : ‖gradient (globalObjective n p ℓ) w - g₀‖ ≤ L * ‖w‖ := by
    simpa [g₀] using hglob.lipschitz w 0
  have hlip_sq : ‖gradient (globalObjective n p ℓ) w - g₀‖ ^ 2 ≤ L ^ 2 * ‖w‖ ^ 2 := by
    calc
      ‖gradient (globalObjective n p ℓ) w - g₀‖ ^ 2 ≤ (L * ‖w‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hlip 2
      _ = L ^ 2 * ‖w‖ ^ 2 := by ring
  linarith

/-- Second-moment integrability of `∇ f_i(w^t)` for every client `i` and round `t`. -/
theorem integrable_norm_sq_grad_localObjective {n d Q K bmin : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {L f_star : ℝ} (hsmooth : SmoothObjectives p ℓ L f_star)
    {σ : ℝ} (hvar : BoundedVariance p ℓ σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [∀ i, IsProbabilityMeasure (p i)]
    {b : Fin n → ℕ} (hQ : 0 < Q) (hbmin : 0 < bmin) (hb : ∀ i, bmin ≤ b i)
    {clientSel : ℕ → Fin K → Ω → Fin n} {delay : ℕ → Fin n → Ω → ℕ}
    {batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i}
    (hsamp : IndependentFedBuffSampling p μ b clientSel delay batches)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (i : Fin n) (t : ℕ) :
    Integrable (fun ω ↦ ‖gradient (localObjective p ℓ i)
      (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2) μ := by
  have hcs := hsamp.1
  have hdel := hsamp.2.1
  have hbat := hsamp.2.2.1
  have hw_meas := measurable_serverIterate hreg b η β w₀ hcs hdel hbat t
  have hmeas : Measurable (fun ω ↦ ‖gradient (localObjective p ℓ i)
      (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2) :=
    ((hsmooth.2.1 i).continuous_grad.measurable.comp hw_meas).norm.pow_const 2
  have hw_sq := integrable_norm_sq_serverIterate hreg hsmooth hvar hQ hbmin hb hsamp η β w₀ t
  let g₀ := gradient (localObjective p ℓ i) 0
  have hrhs : Integrable (fun ω ↦
      2 * L ^ 2 * ‖serverIterate ℓ b η β w₀ clientSel delay batches ω t‖ ^ 2 +
      2 * ‖g₀‖ ^ 2) μ :=
    (hw_sq.const_mul (2 * L ^ 2)).add (integrable_const _)
  refine hrhs.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  set w := serverIterate ℓ b η β w₀ clientSel delay batches ω t
  have h2 : ‖gradient (localObjective p ℓ i) w‖ ^ 2 ≤
      2 * ‖gradient (localObjective p ℓ i) w - g₀‖ ^ 2 + 2 * ‖g₀‖ ^ 2 := by
    have h := norm_add_sq_le_of_pos (gradient (localObjective p ℓ i) w - g₀) g₀ zero_lt_one
    norm_num at h
    simpa [sub_add_cancel] using h
  have hlip : ‖gradient (localObjective p ℓ i) w - g₀‖ ≤ L * ‖w‖ := by
    simpa [g₀] using (hsmooth.2.1 i).lipschitz w 0
  have hlip_sq : ‖gradient (localObjective p ℓ i) w - g₀‖ ^ 2 ≤ L ^ 2 * ‖w‖ ^ 2 := by
    calc
      ‖gradient (localObjective p ℓ i) w - g₀‖ ^ 2 ≤ (L * ‖w‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hlip 2
      _ = L ^ 2 * ‖w‖ ^ 2 := by ring
  linarith

/-- Integrability of the global objective `f(w^t)` for every server round `t : ℕ`. -/
theorem integrable_globalObjective_serverIterate {n d Q K bmin : ℕ} (hn : 0 < n)
    {S : Fin n → Type*} [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {L f_star : ℝ} (hsmooth : SmoothObjectives p ℓ L f_star)
    {σ : ℝ} (hvar : BoundedVariance p ℓ σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [∀ i, IsProbabilityMeasure (p i)]
    {b : Fin n → ℕ} (hQ : 0 < Q) (hbmin : 0 < bmin) (hb : ∀ i, bmin ≤ b i)
    {clientSel : ℕ → Fin K → Ω → Fin n} {delay : ℕ → Fin n → Ω → ℕ}
    {batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i}
    (hsamp : IndependentFedBuffSampling p μ b clientSel delay batches)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Integrable (fun ω ↦ globalObjective n p ℓ
      (serverIterate ℓ b η β w₀ clientSel delay batches ω t)) μ := by
  obtain ⟨_, hcs, hdel, hbat, _, _⟩ := sampling_components hbmin hb hsamp
  have hglob := hasLipschitzGrad_globalObjective hn hsmooth
  have hw_meas := measurable_serverIterate hreg b η β w₀ hcs hdel hbat t
  have hmeas : Measurable (fun ω ↦ globalObjective n p ℓ
      (serverIterate ℓ b η β w₀ clientSel delay batches ω t)) :=
    hglob.continuous.measurable.comp hw_meas
  have hw_sq := integrable_norm_sq_serverIterate hreg hsmooth hvar hQ hbmin hb hsamp η β w₀ t
  let f₀ := globalObjective n p ℓ 0
  let g₀ := gradient (globalObjective n p ℓ) 0
  have hrhs : Integrable (fun ω ↦
      |f₀| + ‖g₀‖ * (1 + ‖serverIterate ℓ b η β w₀ clientSel delay batches ω t‖ ^ 2) +
      L / 2 * ‖serverIterate ℓ b η β w₀ clientSel delay batches ω t‖ ^ 2) μ :=
    ((integrable_const _).add (((integrable_const (1 : ℝ)).add hw_sq).const_mul ‖g₀‖)).add
      (hw_sq.const_mul (L / 2))
  refine hrhs.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  set w := serverIterate ℓ b η β w₀ clientSel delay batches ω t
  have hquad := hglob.abs_sub_sub_inner_le 0 w
  rw [sub_zero] at hquad
  have h1 : ‖globalObjective n p ℓ w‖ ≤
      |globalObjective n p ℓ w - f₀ - ⟪g₀, w⟫_ℝ| + |f₀| + |⟪g₀, w⟫_ℝ| := by
    rw [Real.norm_eq_abs]
    have htr := abs_add_le (globalObjective n p ℓ w - f₀ - ⟪g₀, w⟫_ℝ) (f₀ + ⟪g₀, w⟫_ℝ)
    have htr2 := abs_add_le f₀ ⟪g₀, w⟫_ℝ
    have heq : (globalObjective n p ℓ w - f₀ - ⟪g₀, w⟫_ℝ) + (f₀ + ⟪g₀, w⟫_ℝ) =
        globalObjective n p ℓ w := by ring
    rw [heq] at htr
    linarith
  have h2 : |⟪g₀, w⟫_ℝ| ≤ ‖g₀‖ * (1 + ‖w‖ ^ 2) := by
    have hcs_in := abs_real_inner_le_norm g₀ w
    have hnw : ‖w‖ ≤ 1 + ‖w‖ ^ 2 := by nlinarith [sq_nonneg (‖w‖ - 1)]
    exact hcs_in.trans (mul_le_mul_of_nonneg_left hnw (norm_nonneg g₀))
  linarith

/-- Second-moment integrability of server step increments `w^{s+1} - w^s`. -/
theorem integrable_norm_sq_serverIterate_sub {n d Q K bmin : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {L f_star : ℝ} (hsmooth : SmoothObjectives p ℓ L f_star)
    {σ : ℝ} (hvar : BoundedVariance p ℓ σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [∀ i, IsProbabilityMeasure (p i)]
    {b : Fin n → ℕ} (hQ : 0 < Q) (hbmin : 0 < bmin) (hb : ∀ i, bmin ≤ b i)
    {clientSel : ℕ → Fin K → Ω → Fin n} {delay : ℕ → Fin n → Ω → ℕ}
    {batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i}
    (hsamp : IndependentFedBuffSampling p μ b clientSel delay batches)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (s : ℕ) :
    Integrable (fun ω ↦
      ‖serverIterate ℓ b η β w₀ clientSel delay batches ω (s + 1) -
        serverIterate ℓ b η β w₀ clientSel delay batches ω s‖ ^ 2) μ := by
  have hcs := hsamp.1
  have hdel := hsamp.2.1
  have hbat := hsamp.2.2.1
  have hw1 := measurable_serverIterate hreg b η β w₀ hcs hdel hbat (s + 1)
  have hw0 := measurable_serverIterate hreg b η β w₀ hcs hdel hbat s
  have hmeas : Measurable (fun ω ↦
      ‖serverIterate ℓ b η β w₀ clientSel delay batches ω (s + 1) -
        serverIterate ℓ b η β w₀ clientSel delay batches ω s‖ ^ 2) :=
    (hw1.sub hw0).norm.pow_const 2
  have hi1 := integrable_norm_sq_serverIterate hreg hsmooth hvar hQ hbmin hb hsamp η β w₀ (s + 1)
  have hi0 := integrable_norm_sq_serverIterate hreg hsmooth hvar hQ hbmin hb hsamp η β w₀ s
  have hrhs : Integrable (fun ω ↦
      2 * ‖serverIterate ℓ b η β w₀ clientSel delay batches ω (s + 1)‖ ^ 2 +
      2 * ‖serverIterate ℓ b η β w₀ clientSel delay batches ω s‖ ^ 2) μ :=
    (hi1.const_mul 2).add (hi0.const_mul 2)
  refine hrhs.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sub_eq_add_neg]
  have h2 := norm_add_sq_le_of_pos
    (serverIterate ℓ b η β w₀ clientSel delay batches ω (s + 1))
    (-serverIterate ℓ b η β w₀ clientSel delay batches ω s) zero_lt_one
  norm_num at h2
  simpa [norm_neg] using h2

private lemma measurable_decide_eq_nat {α : Type*} [MeasurableSpace α]
    (g : α → ℕ) (k : ℕ) (hg : Measurable g) :
    Measurable (fun a ↦ decide (g a = k)) := by
  intro s _
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · have hpre : (fun a ↦ decide (g a = k)) ⁻¹' s = Set.univ := by
      ext a; cases h : decide (g a = k) <;> simp_all
    rw [hpre]; exact MeasurableSet.univ
  · have hpre : (fun a ↦ decide (g a = k)) ⁻¹' s = g ⁻¹' {k} := by
      ext a; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      by_cases ha : g a = k <;> simp [ha, ht, hf]
    rw [hpre]; exact hg (measurableSet_singleton k)
  · have hpre : (fun a ↦ decide (g a = k)) ⁻¹' s = (g ⁻¹' {k})ᶜ := by
      ext a; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
      by_cases ha : g a = k <;> simp [ha, ht, hf]
    rw [hpre]; exact (hg (measurableSet_singleton k)).compl
  · have hpre : (fun a ↦ decide (g a = k)) ⁻¹' s = ∅ := by
      ext a; cases h : decide (g a = k) <;> simp_all
    rw [hpre]; exact MeasurableSet.empty

private lemma slice_batchGrad_sub_localGrad_norm_sq_le {n d Q K bmin : ℕ}
    {S : Fin n → Type*} [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {σ : ℝ} (hvar : BoundedVariance p ℓ σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [∀ i, IsProbabilityMeasure (p i)]
    {b : Fin n → ℕ} (hQ : 0 < Q) (hbmin : 0 < bmin) (hb : ∀ i, bmin ≤ b i)
    {τ : ℕ} {clientSel : ℕ → Fin K → Ω → Fin n} {delay : ℕ → Fin n → Ω → ℕ}
    (hstale : BoundedStaleness μ τ clientSel delay)
    {batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i}
    (hsamp : IndependentFedBuffSampling p μ b clientSel delay batches)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin n) (q : Fin Q)
    (s₀ : Fin (t + 1)) :
    Integrable (fun ω ↦ if delay t i ω = s₀.1 then
      ‖gradient (fun x ↦ batchObjective (ℓ i) (b i) x (fun r ↦ batches s₀.1 i q r ω))
          (localIterate (ℓ i) η (b i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω s₀.1)
            (fun q' r ↦ batches s₀.1 i q' r ω) q.1) -
        gradient (localObjective p ℓ i)
          (localIterate (ℓ i) η (b i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω s₀.1)
            (fun q' r ↦ batches s₀.1 i q' r ω) q.1)‖ ^ 2
      else 0) μ ∧
    (∫ ω, (if delay t i ω = s₀.1 then
      ‖gradient (fun x ↦ batchObjective (ℓ i) (b i) x (fun r ↦ batches s₀.1 i q r ω))
          (localIterate (ℓ i) η (b i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω s₀.1)
            (fun q' r ↦ batches s₀.1 i q' r ω) q.1) -
        gradient (localObjective p ℓ i)
          (localIterate (ℓ i) η (b i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω s₀.1)
            (fun q' r ↦ batches s₀.1 i q' r ω) q.1)‖ ^ 2
      else 0) ∂μ) ≤
      ∫ ω, (if delay t i ω = s₀.1 then (σ ^ 2 / bmin) else 0) ∂μ := by
  obtain ⟨hb_pos, hcs, hdel, hbat, h_indep, h_law⟩ := sampling_components hbmin hb hsamp
  have : IsProbabilityMeasure (batchMeasure (p i) Q (b i)) :=
    isProbabilityMeasure_batchMeasure (p i) Q (b i)
  have hbg := measurable_batchGradient_single (m := b i) (hreg.1 i) (hreg.2.1 i) (hreg.2.2.1 i)
  have hgrad_loc_meas : Measurable (gradient (localObjective p ℓ i)) := by
    have hfun : gradient (localObjective p ℓ i) =
        fun w ↦ ∫ ξ, gradient (fun u ↦ ℓ i u ξ) w ∂(p i) :=
      funext (gradient_localObjective_eq hreg i)
    rw [hfun]
    exact (measurable_uncurry_gradient (hreg.1 i) (hreg.2.1 i)
      (hreg.2.2.1 i)).stronglyMeasurable.integral_prod_right.measurable
  have hind := indepFun_batches_at_of_le hreg hQ hb_pos hsamp η β w₀ i s₀.1 t
    (Nat.lt_succ_iff.mp s₀.2)
  have hmap := map_batches_at_eq_batchMeasure hbat h_indep h_law s₀.1 i inferInstance
  let X : Ω → Bool × EuclideanSpace ℝ (Fin d) := fun ω ↦
    (decide (delay t i ω = s₀.1),
      serverIterateWithout ℓ b η β w₀ clientSel delay batches i s₀.1 ω s₀.1)
  let Y : Ω → (Fin Q → Fin (b i) → S i) := fun ω q' r ↦ batches s₀.1 i q' r ω
  have hX_meas : Measurable X :=
    (measurable_decide_eq_nat (delay t i) s₀.1 (hdel t i)).prodMk
      (measurable_serverIterateWithout hreg b η β w₀ hcs hdel hbat i s₀.1 s₀.1)
  have hY_meas : Measurable Y :=
    measurable_pi_iff.mpr fun q' ↦ measurable_pi_iff.mpr fun r ↦ hbat s₀.1 i q' r
  have hXY : IndepFun X Y μ := by
    let pX : (Fin (t + 1) → EuclideanSpace ℝ (Fin d)) × (ℕ → ℕ) →
        Bool × EuclideanSpace ℝ (Fin d) :=
      fun z ↦ (decide (z.2 t = s₀.1), z.1 s₀)
    have hpX_meas : Measurable pX :=
      (measurable_decide_eq_nat
        (fun z : (Fin (t + 1) → EuclideanSpace ℝ (Fin d)) × (ℕ → ℕ) ↦ z.2 t) s₀.1
        ((measurable_pi_apply t).comp measurable_snd)).prodMk
        ((measurable_pi_apply s₀).comp measurable_fst)
    exact hind.comp hpX_meas measurable_id
  let Φ : Bool × EuclideanSpace ℝ (Fin d) → (Fin Q → Fin (b i) → S i) → ℝ :=
    fun x y ↦ if x.1 then
      ‖gradient (fun z ↦ batchObjective (ℓ i) (b i) z (y q))
          (localIterate (ℓ i) η (b i) x.2 y q.1) -
        gradient (localObjective p ℓ i) (localIterate (ℓ i) η (b i) x.2 y q.1)‖ ^ 2
    else 0
  have hloc_u := measurable_localIterate_uncurry (Q := Q) (m := b i) hreg i η q.1
  have hΦ_meas : StronglyMeasurable (Function.uncurry Φ) := by
    have hfl : MeasurableSet {z : (Bool × EuclideanSpace ℝ (Fin d)) ×
        (Fin Q → Fin (b i) → S i) | z.1.1 = true} :=
      (measurable_fst.comp measurable_fst) (measurableSet_singleton true)
    have hsub : Measurable (fun z : (Bool × EuclideanSpace ℝ (Fin d)) ×
        (Fin Q → Fin (b i) → S i) ↦
        localIterate (ℓ i) η (b i) z.1.2 z.2 q.1) :=
      hloc_u.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have hterm_m : Measurable (fun z : (Bool × EuclideanSpace ℝ (Fin d)) ×
        (Fin Q → Fin (b i) → S i) ↦
        ‖gradient (fun x ↦ batchObjective (ℓ i) (b i) x (z.2 q))
            (localIterate (ℓ i) η (b i) z.1.2 z.2 q.1) -
          gradient (localObjective p ℓ i)
            (localIterate (ℓ i) η (b i) z.1.2 z.2 q.1)‖ ^ 2) :=
      ((hbg.comp (hsub.prodMk ((measurable_pi_apply q).comp measurable_snd))).sub
        (hgrad_loc_meas.comp hsub)).norm.pow_const 2
    exact (Measurable.ite hfl hterm_m measurable_const).stronglyMeasurable
  have hΦ_norm : StronglyMeasurable (Function.uncurry fun x y ↦ ‖Φ x y‖) :=
    hΦ_meas.norm
  have hint_y : ∀ x, Integrable (fun y ↦ Φ x y) (batchMeasure (p i) Q (b i)) := by
    rintro ⟨fl, v⟩
    cases fl
    · simp [Φ]
    · exact (localTrajectory_step_variance_le hreg hvar i hQ hbmin (hb i) η v q).1
  have hbd_y : ∀ x, (∫ y, Φ x y ∂(batchMeasure (p i) Q (b i))) ≤
      if x.1 then (σ ^ 2 / bmin) else 0 := by
    rintro ⟨fl, v⟩
    cases fl
    · simp [Φ]
    · exact (localTrajectory_step_variance_le hreg hvar i hQ hbmin (hb i) η v q).2
  have hint_x : Integrable (fun ω ↦
      ∫ y, ‖Φ (X ω) y‖ ∂(batchMeasure (p i) Q (b i))) μ := by
    have hmeas_int : Measurable (fun ω ↦
        ∫ y, ‖Φ (X ω) y‖ ∂(batchMeasure (p i) Q (b i))) :=
      hΦ_norm.integral_prod_right.measurable.comp hX_meas
    refine Integrable.of_bound hmeas_int.aestronglyMeasurable (max (σ ^ 2 / bmin) 0)
      (Eventually.of_forall fun ω ↦ ?_)
    have hnn : ∀ y, 0 ≤ Φ (X ω) y := fun y ↦ by dsimp [Φ]; split_ifs <;> positivity
    have hint_eq : (∫ y, ‖Φ (X ω) y‖ ∂(batchMeasure (p i) Q (b i))) =
        ∫ y, Φ (X ω) y ∂(batchMeasure (p i) Q (b i)) :=
      integral_congr_ae (Eventually.of_forall fun y ↦ Real.norm_of_nonneg (hnn y))
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hint_eq]
    refine (hbd_y (X ω)).trans ?_
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hcoinc : (fun ω ↦ Φ (X ω) (Y ω)) =
      fun ω ↦ if delay t i ω = s₀.1 then
        ‖gradient (fun x ↦ batchObjective (ℓ i) (b i) x (fun r ↦ batches s₀.1 i q r ω))
            (localIterate (ℓ i) η (b i)
              (serverIterate ℓ b η β w₀ clientSel delay batches ω s₀.1)
              (fun q' r ↦ batches s₀.1 i q' r ω) q.1) -
          gradient (localObjective p ℓ i)
            (localIterate (ℓ i) η (b i)
              (serverIterate ℓ b η β w₀ clientSel delay batches ω s₀.1)
              (fun q' r ↦ batches s₀.1 i q' r ω) q.1)‖ ^ 2
        else 0 := by
    ext ω
    dsimp only [Φ, X, Y]
    by_cases hdel_eq : delay t i ω = s₀.1
    · simp only [hdel_eq, decide_true, ↓reduceIte]
      have hserver := serverIterate_eq_serverIterateWithout_of_boundedStaleness
        ℓ b η β w₀ hstale batches i s₀.1 ω t hdel_eq s₀.1 (Nat.lt_succ_iff.mp s₀.2)
      rw [hserver]
    · simp [hdel_eq]
  have hint_comp := integrable_comp_indepFun hX_meas hY_meas hXY hmap hΦ_meas hint_y hint_x
  have hint_eq := integral_comp_indepFun hX_meas hY_meas hXY hmap hΦ_meas hint_y hint_x
  rw [hcoinc] at hint_comp hint_eq
  refine ⟨hint_comp, ?_⟩
  rw [hint_eq]
  have hint_outer : Integrable (fun ω ↦ ∫ y, Φ (X ω) y ∂(batchMeasure (p i) Q (b i))) μ := by
    have hmeas_int : Measurable (fun ω ↦
        ∫ y, Φ (X ω) y ∂(batchMeasure (p i) Q (b i))) :=
      hΦ_meas.integral_prod_right.measurable.comp hX_meas
    refine Integrable.of_bound hmeas_int.aestronglyMeasurable (max (σ ^ 2 / bmin) 0)
      (Eventually.of_forall fun ω ↦ ?_)
    have hnn : ∀ y, 0 ≤ Φ (X ω) y := fun y ↦ by dsimp [Φ]; split_ifs <;> positivity
    rw [Real.norm_of_nonneg (integral_nonneg hnn)]
    refine (hbd_y (X ω)).trans ?_
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hint_rhs : Integrable (fun ω ↦ if delay t i ω = s₀.1 then (σ ^ 2 / bmin) else 0) μ := by
    have h := (integrable_const (μ := μ) (σ ^ 2 / bmin)).indicator
      (@hdel t i {s₀.1} (measurableSet_singleton s₀.1))
    have heq : (delay t i ⁻¹' {s₀.1}).indicator (fun _ : Ω ↦ σ ^ 2 / bmin) =
        fun ω ↦ if delay t i ω = s₀.1 then (σ ^ 2 / bmin) else 0 :=
      funext fun ω ↦ by by_cases hω : delay t i ω = s₀.1 <;> simp [hω]
    exact heq ▸ h
  refine integral_mono hint_outer hint_rhs fun ω ↦ ?_
  simpa [X] using hbd_y (X ω)

/-- Conditional batch gradient variance bound along delayed client trajectories:
`𝔼[‖∇ f̃_i(w_{i, q}^{\tau_i^t}, D_{i, q}^{\tau_i^t}) - ∇ f_i(w_{i, q}^{\tau_i^t})‖^2]` is at
most `σ^2 / b_min`. -/
theorem integral_batchGrad_sub_localGrad_norm_sq_le {n d Q K bmin : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {σ : ℝ} (hvar : BoundedVariance p ℓ σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [∀ i, IsProbabilityMeasure (p i)]
    {b : Fin n → ℕ} (hQ : 0 < Q) (hbmin : 0 < bmin) (hb : ∀ i, bmin ≤ b i)
    {τ : ℕ} {clientSel : ℕ → Fin K → Ω → Fin n} {delay : ℕ → Fin n → Ω → ℕ}
    (hstale : BoundedStaleness μ τ clientSel delay)
    {batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i}
    (hsamp : IndependentFedBuffSampling p μ b clientSel delay batches)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin n) (q : Fin Q) :
    Integrable (fun ω ↦
      ‖gradient (fun x ↦ batchObjective (ℓ i) (b i) x (fun r ↦ batches (delay t i ω) i q r ω))
          (localIterate (ℓ i) η (b i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω))
            (fun q' r ↦ batches (delay t i ω) i q' r ω) q.1) -
        gradient (localObjective p ℓ i)
          (localIterate (ℓ i) η (b i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω))
            (fun q' r ↦ batches (delay t i ω) i q' r ω) q.1)‖ ^ 2) μ ∧
    (∫ ω,
      ‖gradient (fun x ↦ batchObjective (ℓ i) (b i) x (fun r ↦ batches (delay t i ω) i q r ω))
          (localIterate (ℓ i) η (b i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω))
            (fun q' r ↦ batches (delay t i ω) i q' r ω) q.1) -
        gradient (localObjective p ℓ i)
          (localIterate (ℓ i) η (b i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω))
            (fun q' r ↦ batches (delay t i ω) i q' r ω) q.1)‖ ^ 2 ∂μ) ≤ σ ^ 2 / bmin := by
  have hdel := hsamp.2.1
  let term : ℕ → Ω → ℝ := fun s ω ↦
    ‖gradient (fun x ↦ batchObjective (ℓ i) (b i) x (fun r ↦ batches s i q r ω))
        (localIterate (ℓ i) η (b i)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω s)
          (fun q' r ↦ batches s i q' r ω) q.1) -
      gradient (localObjective p ℓ i)
        (localIterate (ℓ i) η (b i)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω s)
          (fun q' r ↦ batches s i q' r ω) q.1)‖ ^ 2
  have hs_slice : ∀ s₀ : Fin (t + 1),
      Integrable (fun ω ↦ if delay t i ω = s₀.1 then term s₀.1 ω else 0) μ ∧
      (∫ ω, (if delay t i ω = s₀.1 then term s₀.1 ω else 0) ∂μ) ≤
        ∫ ω, (if delay t i ω = s₀.1 then (σ ^ 2 / bmin) else 0) ∂μ :=
    fun s₀ ↦ slice_batchGrad_sub_localGrad_norm_sq_le hreg hvar hQ hbmin hb hstale hsamp
      η β w₀ t i q s₀
  have hsum_eq : (fun ω ↦ term (delay t i ω) ω) =
      fun ω ↦ ∑ s₀ : Fin (t + 1), if delay t i ω = s₀.1 then term s₀.1 ω else 0 :=
    funext (sum_fin_succ_ite_delay_eq delay t i (hstale.1 t i) term)
  have hint_all : Integrable (fun ω ↦ term (delay t i ω) ω) μ := by
    rw [hsum_eq]
    exact integrable_finsetSum Finset.univ fun s₀ _ ↦ (hs_slice s₀).1
  refine ⟨hint_all, ?_⟩
  rw [hsum_eq, integral_finsetSum Finset.univ fun s₀ _ ↦ (hs_slice s₀).1]
  have hconst_sum : (fun _ : Ω ↦ (σ ^ 2 / bmin : ℝ)) =
      fun ω ↦ ∑ s₀ : Fin (t + 1), if delay t i ω = s₀.1 then (σ ^ 2 / bmin) else 0 :=
    funext (sum_fin_succ_ite_delay_eq delay t i (hstale.1 t i) (fun _ _ ↦ σ ^ 2 / bmin))
  have hint_const_slice : ∀ s₀ : Fin (t + 1),
      Integrable (fun ω ↦ if delay t i ω = s₀.1 then (σ ^ 2 / bmin) else 0) μ := fun s₀ ↦ by
    have h := (integrable_const (μ := μ) (σ ^ 2 / bmin)).indicator
      (@hdel t i {s₀.1} (measurableSet_singleton s₀.1))
    have heq : (delay t i ⁻¹' {s₀.1}).indicator (fun _ : Ω ↦ σ ^ 2 / bmin) =
        fun ω ↦ if delay t i ω = s₀.1 then (σ ^ 2 / bmin) else 0 :=
      funext fun ω ↦ by by_cases hω : delay t i ω = s₀.1 <;> simp [hω]
    exact heq ▸ h
  calc
    (∑ s₀ : Fin (t + 1), ∫ ω, (if delay t i ω = s₀.1 then term s₀.1 ω else 0) ∂μ)
      ≤ ∑ s₀ : Fin (t + 1), ∫ ω, (if delay t i ω = s₀.1 then (σ ^ 2 / bmin) else 0) ∂μ :=
        Finset.sum_le_sum fun s₀ _ ↦ (hs_slice s₀).2
    _ = ∫ ω, (∑ s₀ : Fin (t + 1), if delay t i ω = s₀.1 then (σ ^ 2 / bmin) else 0) ∂μ :=
        (integral_finsetSum Finset.univ fun s₀ _ ↦ hint_const_slice s₀).symm
    _ = ∫ _ω, (σ ^ 2 / bmin) ∂μ := by rw [← hconst_sum]
    _ = σ ^ 2 / bmin := by simp [measureReal_def]

/-- Second-moment integrability of the delayed mini-batch stochastic gradient
`∇ f̃_i(w_{i, q}^{\tau_i^t}, D_{i, q}^{\tau_i^t})`. -/
theorem integrable_norm_sq_batchGrad_delayed {n d Q K bmin : ℕ} {S : Fin n → Type*}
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
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin n) (q : Fin Q) :
    Integrable (fun ω ↦ ‖gradient (fun x ↦ batchObjective (ℓ i) (b i) x
      (fun r ↦ batches (delay t i ω) i q r ω)) (localIterate (ℓ i) η (b i)
        (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω))
        (fun q' r ↦ batches (delay t i ω) i q' r ω) q.1)‖ ^ 2) μ := by
  have hcs := hsamp.1
  have hdel := hsamp.2.1
  have hbat := hsamp.2.2.1
  have hbg := measurable_batchGradient_single (m := b i) (hreg.1 i) (hreg.2.1 i) (hreg.2.2.1 i)
  have hloc := measurable_localIterate_delayed hreg b η β w₀ hcs hdel hbat t hstale.1 i q.1
  have hbat_q : Measurable (fun ω r ↦ batches (delay t i ω) i q r ω) :=
    measurable_pi_iff.mpr fun r ↦
      measurable_batch_at (fun s ω ↦ batches s i q r ω) (fun s ↦ hbat s i q r)
        (delay t i) (hdel t i)
  have hmeas : Measurable (fun ω ↦ ‖gradient (fun x ↦ batchObjective (ℓ i) (b i) x
      (fun r ↦ batches (delay t i ω) i q r ω)) (localIterate (ℓ i) η (b i)
        (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω))
        (fun q' r ↦ batches (delay t i ω) i q' r ω) q.1)‖ ^ 2) :=
    (hbg.comp (hloc.prodMk hbat_q)).norm.pow_const 2
  have hvar_int := (integral_batchGrad_sub_localGrad_norm_sq_le hreg hvar hQ hbmin hb hstale hsamp
    η β w₀ t i q).1
  have hloc_int := integrable_norm_sq_grad_localObjective_delayed hreg hsmooth hvar hQ hbmin hb
    hstale hsamp η β w₀ t i q.1
  have hrhs : Integrable (fun ω ↦
      2 * ‖gradient (fun x ↦ batchObjective (ℓ i) (b i) x
          (fun r ↦ batches (delay t i ω) i q r ω)) (localIterate (ℓ i) η (b i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω))
            (fun q' r ↦ batches (delay t i ω) i q' r ω) q.1) -
        gradient (localObjective p ℓ i) (localIterate (ℓ i) η (b i)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω))
          (fun q' r ↦ batches (delay t i ω) i q' r ω) q.1)‖ ^ 2 +
      2 * ‖gradient (localObjective p ℓ i) (localIterate (ℓ i) η (b i)
        (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω))
        (fun q' r ↦ batches (delay t i ω) i q' r ω) q.1)‖ ^ 2) μ :=
    (hvar_int.const_mul 2).add (hloc_int.const_mul 2)
  refine hrhs.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  set u := localIterate (ℓ i) η (b i)
    (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω))
    (fun q' r ↦ batches (delay t i ω) i q' r ω) q.1
  set gb := gradient (fun x ↦ batchObjective (ℓ i) (b i) x
    (fun r ↦ batches (delay t i ω) i q r ω)) u
  set gl := gradient (localObjective p ℓ i) u
  have h := norm_add_sq_le_of_pos (gb - gl) gl zero_lt_one
  norm_num at h
  simpa [sub_add_cancel] using h

/-- Integrability of `⟪∇ f(w^t), ∇ f_i(w_{i, q}^{\tau_i^t})⟫`. -/
theorem integrable_inner_grad_localGrad_delayed {n d Q K bmin : ℕ} (hn : 0 < n)
    {S : Fin n → Type*} [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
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
      ⟪gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t),
        gradient (localObjective p ℓ i)
          (localIterate (ℓ i) η (b i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω))
            (fun q' r ↦ batches (delay t i ω) i q' r ω) q)⟫_ℝ) μ := by
  obtain ⟨_, hcs, hdel, hbat, _, _⟩ := sampling_components hbmin hb hsamp
  have hglob := hasLipschitzGrad_globalObjective hn hsmooth
  have hw_meas := measurable_serverIterate hreg b η β w₀ hcs hdel hbat t
  have hloc_meas := measurable_localIterate_delayed hreg b η β w₀ hcs hdel hbat t hstale.1 i q
  have hmeas : Measurable (fun ω ↦
      ⟪gradient (globalObjective n p ℓ)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω t),
        gradient (localObjective p ℓ i)
          (localIterate (ℓ i) η (b i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω))
            (fun q' r ↦ batches (delay t i ω) i q' r ω) q)⟫_ℝ) :=
    continuous_inner.measurable.comp
      ((hglob.continuous_grad.measurable.comp hw_meas).prodMk
        ((hsmooth.2.1 i).continuous_grad.measurable.comp hloc_meas))
  have hg_int := integrable_norm_sq_grad_globalObjective hn hreg hsmooth hvar hQ hbmin hb hsamp
    η β w₀ t
  have hl_int := integrable_norm_sq_grad_localObjective_delayed hreg hsmooth hvar hQ hbmin hb
    hstale hsamp η β w₀ t i q
  have hrhs : Integrable (fun ω ↦
      (1 / 2 : ℝ) * ‖gradient (globalObjective n p ℓ)
        (serverIterate ℓ b η β w₀ clientSel delay batches ω t)‖ ^ 2 +
      (1 / 2 : ℝ) * ‖gradient (localObjective p ℓ i)
        (localIterate (ℓ i) η (b i)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω))
          (fun q' r ↦ batches (delay t i ω) i q' r ω) q)‖ ^ 2) μ :=
    (hg_int.const_mul (1 / 2 : ℝ)).add (hl_int.const_mul (1 / 2 : ℝ))
  refine hrhs.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  set u := gradient (globalObjective n p ℓ)
    (serverIterate ℓ b η β w₀ clientSel delay batches ω t)
  set v := gradient (localObjective p ℓ i)
    (localIterate (ℓ i) η (b i)
      (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω))
      (fun q' r ↦ batches (delay t i ω) i q' r ω) q)
  rw [Real.norm_eq_abs]
  have hcs_in := abs_real_inner_le_norm u v
  have hsq : 0 ≤ (‖u‖ - ‖v‖) ^ 2 := sq_nonneg _
  nlinarith

end Integrability

end Papers.arxiv_2210_01161
