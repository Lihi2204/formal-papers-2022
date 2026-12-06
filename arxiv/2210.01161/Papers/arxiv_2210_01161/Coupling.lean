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
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2210_01161.Algorithm
public import Papers.arxiv_2210_01161.Trajectory

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Papers.arxiv_2210_01161.Preliminaries

/-!
# Counterfactual Trajectory Coupling and Block Independence for FedBuff

Counterfactual coupling between actual and skip-one FedBuff trajectories (`serverIterate` vs
`serverIterateWithout`) and independence of delayed mini-batch blocks and uniform client
selections from causal server history in Toghani and Uribe (*Unbounded Gradients in Federated
Learning with Buffered Asynchronous Aggregation*, `arXiv:2210.01161v1`).

## Main declarations

- `Papers.arxiv_2210_01161.serverIterate_eq_serverIterateWithout_of_boundedStaleness`
- `Papers.arxiv_2210_01161.serverIterate_eq_serverIterateWithout_of_le`
- `Papers.arxiv_2210_01161.map_batches_at_eq_batchMeasure`
- `Papers.arxiv_2210_01161.indepFun_batches_at_of_le`
- `Papers.arxiv_2210_01161.indepFun_serverIterate_batches_at_of_le`
- `Papers.arxiv_2210_01161.indepFun_serverIterate_batches_at`
- `Papers.arxiv_2210_01161.indepFun_clientSel_of_boundedStaleness`

## Source correspondence

- Counterfactual decoupling of mini-batches and causal client-selection independence
  (`BoundedStaleness`, `IndependentFedBuffSampling`) supporting Equations `(12)`, `(16)`–`(18)`,
  and `(21)`–`(25)` in Section `3` of `arXiv:2210.01161v1`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Topology ENNReal

namespace Papers.arxiv_2210_01161

section Coupling

/-- Unconditionally at any round `t₀`, `serverIterate` and `serverIterateWithout ... i₀ t₀`
coincide at all rounds `r ≤ t₀` because every preceding round satisfies `m < t₀`. -/
theorem serverIterate_eq_serverIterateWithout_of_le {n d Q K : ℕ} {S : Fin n → Type*}
    (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ) (b : Fin n → ℕ)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    {Ω : Type*} (clientSel : ℕ → Fin K → Ω → Fin n) (delay : ℕ → Fin n → Ω → ℕ)
    (batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i)
    (i₀ : Fin n) (t₀ : ℕ) (ω : Ω) :
    ∀ r ≤ t₀, serverIterate ℓ b η β w₀ clientSel delay batches ω r =
      serverIterateWithout ℓ b η β w₀ clientSel delay batches i₀ t₀ ω r := by
  refine serverIterate_eq_serverIterateWithout ℓ b η β w₀ clientSel delay batches i₀ t₀ ω t₀ ?_
  intro r hr _ _
  exact Nat.ne_of_lt hr

/-- Under `BoundedStaleness`, on `{delay t i₀ ω = s₀}`, the download timestamp satisfies
`s₀ ≤ t` and `t - s₀ ≤ τ`, and `serverIterate` coincides with `serverIterateWithout ... i₀ s₀`
at all rounds `r ≤ s₀`. -/
theorem serverIterate_eq_serverIterateWithout_of_boundedStaleness {n d Q K : ℕ} {S : Fin n → Type*}
    (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ) (b : Fin n → ℕ)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {τ : ℕ}
    {clientSel : ℕ → Fin K → Ω → Fin n} {delay : ℕ → Fin n → Ω → ℕ}
    (hstale : BoundedStaleness μ τ clientSel delay)
    (batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i)
    (i₀ : Fin n) (s₀ : ℕ) (ω : Ω) (t : ℕ) (hdel : delay t i₀ ω = s₀) :
    s₀ ≤ t ∧ t - s₀ ≤ τ ∧
      ∀ r ≤ s₀, serverIterate ℓ b η β w₀ clientSel delay batches ω r =
        serverIterateWithout ℓ b η β w₀ clientSel delay batches i₀ s₀ ω r := by
  rw [boundedStaleness_iff] at hstale
  refine ⟨hdel ▸ hstale.1 t i₀ ω, hdel ▸ hstale.2.1 t i₀ ω, ?_⟩
  exact serverIterate_eq_serverIterateWithout_of_le ℓ b η β w₀ clientSel delay batches i₀ s₀ ω

/-- Law of the mini-batch block `batches s i` under `μ` equals `batchMeasure (p i) Q (b i)`. -/
theorem map_batches_at_eq_batchMeasure {n Q : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {b : Fin n → ℕ}
    {batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i}
    (h_meas : ∀ s i q r, Measurable (batches s i q r))
    (h_indep : iIndepFun (fun idx : (ℕ × Σ i : Fin n, Fin Q × Fin (b i)) ↦
      batches idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) μ)
    (h_law : ∀ s i q r, Measure.map (batches s i q r) μ = p i)
    (s : ℕ) (i : Fin n) (hp : IsProbabilityMeasure (p i)) :
    Measure.map (fun ω (q : Fin Q) (r : Fin (b i)) ↦ batches s i q r ω) μ =
      batchMeasure (p i) Q (b i) := by
  have : IsProbabilityMeasure (p i) := hp
  let f_pair : Fin Q × Fin (b i) → ℕ × Σ i' : Fin n, Fin Q × Fin (b i') :=
    fun qr ↦ ⟨s, ⟨i, qr⟩⟩
  have hf_inj : Function.Injective f_pair := by
    intro a c h
    simp only [f_pair, Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
    exact h
  have hind_pair : iIndepFun (fun qr : Fin Q × Fin (b i) ↦ batches s i qr.1 qr.2) μ :=
    h_indep.precomp hf_inj
  have hmeas_pair : ∀ qr : Fin Q × Fin (b i), Measurable (batches s i qr.1 qr.2) :=
    fun qr ↦ h_meas s i qr.1 qr.2
  have hmap1 : Measure.map (fun ω (qr : Fin Q × Fin (b i)) ↦ batches s i qr.1 qr.2 ω) μ =
      Measure.infinitePi (fun _ : Fin Q × Fin (b i) ↦ p i) := by
    rw [hind_pair.map_fun_eq_infinitePi_map hmeas_pair]
    simp_rw [h_law s i]
  let e_cur : (Fin Q × Fin (b i) → S i) ≃ᵐ (Fin Q → Fin (b i) → S i) :=
    MeasurableEquiv.curry (Fin Q) (Fin (b i)) (S i)
  have hcomp : e_cur ∘ (fun ω (qr : Fin Q × Fin (b i)) ↦ batches s i qr.1 qr.2 ω) =
      fun ω (q : Fin Q) (r : Fin (b i)) ↦ batches s i q r ω := rfl
  rw [← hcomp, ← Measure.map_map e_cur.measurable (measurable_pi_iff.mpr hmeas_pair), hmap1,
    Measure.infinitePi_map_curry (fun _ _ ↦ p i)]
  have hpi1 : (fun _ : Fin Q ↦ Measure.infinitePi (fun _ : Fin (b i) ↦ p i)) =
      fun _ : Fin Q ↦ Measure.pi (fun _ : Fin (b i) ↦ p i) :=
    funext fun _ ↦ infinitePi_eq_pi (fun _ : Fin (b i) ↦ p i)
  rw [hpi1, batchMeasure_apply]
  exact infinitePi_eq_pi (fun _ : Fin Q ↦ Measure.pi (fun _ : Fin (b i) ↦ p i))

/-- Independence of `(serverIterateWithout ... i₀ t₀ · r)_{r ≤ N}` and `delay · i₀` from the
mini-batch block `batches t₀ i₀` whenever `t₀ ≤ N`. -/
theorem indepFun_batches_at_of_le {n d Q K : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {b : Fin n → ℕ} (hQ : 0 < Q) (hb : ∀ i, 0 < b i)
    {clientSel : ℕ → Fin K → Ω → Fin n} {delay : ℕ → Fin n → Ω → ℕ}
    {batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i}
    (hsamp : IndependentFedBuffSampling p μ b clientSel delay batches)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (i₀ : Fin n) (t₀ N : ℕ) (ht₀ : t₀ ≤ N) :
    IndepFun
      (fun ω ↦ (fun r : Fin (N + 1) ↦
        serverIterateWithout ℓ b η β w₀ clientSel delay batches i₀ t₀ ω r.1,
        fun t ↦ delay t i₀ ω))
      (fun ω (q : Fin Q) (r : Fin (b i₀)) ↦ batches t₀ i₀ q r ω) μ := by
  have hsamp' := hsamp
  rw [independentFedBuffSampling_iff] at hsamp'
  rcases hsamp' with ⟨hcs, hdel, hbat, h_indep, _, h_sel_ind, _⟩
  let Idx := ℕ × Σ i : Fin n, Fin Q × Fin (b i)
  let allIdx : Finset Idx :=
    (Finset.range (N + 1)).product
      ((Finset.univ : Finset (Fin n)).sigma fun i ↦
        (Finset.univ : Finset (Fin Q)).product (Finset.univ : Finset (Fin (b i))))
  let T_fin : Finset Idx := allIdx.filter (fun idx ↦ idx.1 = t₀ ∧ idx.2.1 = i₀)
  let S_fin : Finset Idx := allIdx.filter (fun idx ↦ ¬ (idx.1 = t₀ ∧ idx.2.1 = i₀))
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
      (⟨t₀, ⟨i₀, q, r⟩⟩ : Idx) ∈ T_fin := by
    intro q r
    simp only [T_fin, allIdx, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
      Finset.mem_range, Finset.mem_sigma, Finset.mem_univ, and_true]
    exact Nat.lt_succ_of_le ht₀
  let projT : ((idx : T_fin) → S idx.1.2.1) → (Fin Q → Fin (b i₀) → S i₀) :=
    fun f q r ↦ f ⟨⟨t₀, ⟨i₀, q, r⟩⟩, hmem_T q r⟩
  have hprojT_meas : Measurable projT :=
    measurable_pi_iff.mpr fun q ↦ measurable_pi_iff.mpr fun r ↦
      measurable_pi_apply (⟨⟨t₀, ⟨i₀, q, r⟩⟩, hmem_T q r⟩ : T_fin)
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
  let projEnv : Env → (Fin (N + 1) → EuclideanSpace ℝ (Fin d)) × (ℕ → ℕ) := fun env ↦
    (fun r : Fin (N + 1) ↦
      serverIterateWithout ℓ b η β w₀ cselEnv delEnv batEnv i₀ t₀ env r.1,
      fun t ↦ env.1.2 t i₀)
  have hprojEnv_meas : Measurable projEnv :=
    (measurable_pi_iff.mpr fun r : Fin (N + 1) ↦
      measurable_serverIterateWithout hreg b η β w₀ hcsEnv hdelEnv hbatEnv i₀ t₀ r.1).prodMk
      (measurable_pi_iff.mpr fun t ↦
        (measurable_pi_apply i₀).comp
          ((measurable_pi_apply t).comp (measurable_snd.comp measurable_fst)))
  have hcoinc : ∀ ω (r : ℕ), r ≤ N →
      serverIterateWithout ℓ b η β w₀ cselEnv delEnv batEnv i₀ t₀
        ((fun t k ↦ clientSel t k ω, fun t i ↦ delay t i ω), B_S ω) r =
      serverIterateWithout ℓ b η β w₀ clientSel delay batches i₀ t₀ ω r := by
    intro ω r hr
    induction r using Nat.strongRecOn with
    | ind r ih =>
      cases r with
      | zero => simp
      | succ m =>
        have hm_le : m ≤ N := Nat.le_of_succ_le hr
        rw [serverIterateWithout_succ, serverIterateWithout_succ,
          ih m (Nat.lt_succ_self m) hm_le]
        refine congrArg
          (serverIterateWithout ℓ b η β w₀ clientSel delay batches i₀ t₀ ω m - ·)
          (congrArg (β • ·) (Finset.sum_congr rfl fun k _ ↦ ?_))
        dsimp only [cselEnv, delEnv]
        split_ifs with hcond
        · rfl
        · set i := clientSel m k ω
          set s := min (delay m i ω) m
          have hs_le : s ≤ m := min_le_right _ _
          have hm_lt : m < N + 1 := Nat.lt_succ_of_le hm_le
          have hnot_eq : ¬ (m = t₀ ∧ i = i₀) := fun ⟨hm', hi'⟩ ↦ hcond ⟨hi', hm'⟩
          have hmem_S : ∀ q r', (⟨m, ⟨i, q, r'⟩⟩ : Idx) ∈ S_fin := fun q r' ↦ by
            simp only [S_fin, allIdx, Finset.mem_filter, Finset.product_eq_sprod,
              Finset.mem_product, Finset.mem_range, Finset.mem_sigma, Finset.mem_univ, and_true]
            exact ⟨hm_lt, hnot_eq⟩
          have hbat_eq : (fun q r' ↦ batEnv m i q r'
              ((fun t k ↦ clientSel t k ω, fun t i ↦ delay t i ω), B_S ω)) =
              fun q r' ↦ batches m i q r' ω := by
            ext q r'
            simp only [batEnv, hmem_S q r', ↓reduceDIte, B_S]
          rw [hbat_eq, ih s (Nat.lt_succ_of_le hs_le) (hs_le.trans hm_le)]
  have hcomp_left : projEnv ∘
      (fun ω ↦ ((fun t k ↦ clientSel t k ω, fun t i ↦ delay t i ω), B_S ω)) =
      fun ω ↦ (fun r : Fin (N + 1) ↦
        serverIterateWithout ℓ b η β w₀ clientSel delay batches i₀ t₀ ω r.1,
        fun t ↦ delay t i₀ ω) := by
    refine funext fun ω ↦ Prod.ext ?_ rfl
    refine funext fun r : Fin (N + 1) ↦ ?_
    exact hcoinc ω r.1 (Nat.lt_succ_iff.mp r.2)
  have hcomp_right : projT ∘ B_T =
      fun ω (q : Fin Q) (r : Fin (b i₀)) ↦ batches t₀ i₀ q r ω := rfl
  rw [← hcomp_left, ← hcomp_right]
  exact h_env_BT.comp hprojEnv_meas hprojT_meas

/-- Independence of `(serverIterate · r)_{r ≤ N}` and `delay · i₀` from the mini-batch block
`batches t₀ i₀` whenever `N ≤ t₀`. -/
theorem indepFun_serverIterate_batches_at_of_le {n d Q K : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {b : Fin n → ℕ} (hQ : 0 < Q) (hb : ∀ i, 0 < b i)
    {clientSel : ℕ → Fin K → Ω → Fin n} {delay : ℕ → Fin n → Ω → ℕ}
    {batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i}
    (hsamp : IndependentFedBuffSampling p μ b clientSel delay batches)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (i₀ : Fin n) (t₀ N : ℕ) (hNt₀ : N ≤ t₀) :
    IndepFun
      (fun ω ↦ (fun r : Fin (N + 1) ↦
        serverIterate ℓ b η β w₀ clientSel delay batches ω r.1,
        fun t ↦ delay t i₀ ω))
      (fun ω (q : Fin Q) (r : Fin (b i₀)) ↦ batches t₀ i₀ q r ω) μ := by
  have hind := indepFun_batches_at_of_le hreg hQ hb hsamp η β w₀ i₀ t₀ t₀ le_rfl
  let proj : (Fin (t₀ + 1) → EuclideanSpace ℝ (Fin d)) × (ℕ → ℕ) →
      (Fin (N + 1) → EuclideanSpace ℝ (Fin d)) × (ℕ → ℕ) :=
    fun z ↦ (fun r : Fin (N + 1) ↦ z.1 ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.succ_le_succ hNt₀)⟩,
      z.2)
  have hproj : Measurable proj :=
    (measurable_pi_iff.mpr fun r : Fin (N + 1) ↦
      (measurable_pi_apply (⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.succ_le_succ hNt₀)⟩ :
        Fin (t₀ + 1))).comp measurable_fst).prodMk measurable_snd
  have hcomp : proj ∘ (fun ω ↦ (fun r : Fin (t₀ + 1) ↦
      serverIterateWithout ℓ b η β w₀ clientSel delay batches i₀ t₀ ω r.1,
      fun t ↦ delay t i₀ ω)) =
      fun ω ↦ (fun r : Fin (N + 1) ↦
        serverIterate ℓ b η β w₀ clientSel delay batches ω r.1,
        fun t ↦ delay t i₀ ω) := by
    refine funext fun ω ↦ Prod.ext ?_ rfl
    refine funext fun r : Fin (N + 1) ↦ ?_
    exact (serverIterate_eq_serverIterateWithout_of_le ℓ b η β w₀ clientSel delay batches
      i₀ t₀ ω r.1 ((Nat.lt_succ_iff.mp r.2).trans hNt₀)).symm
  rw [← hcomp]
  exact hind.comp hproj measurable_id

/-- Unconditional independence of `serverIterate ... ω s₀` from the mini-batch block
`batches s₀ i₀`. -/
theorem indepFun_serverIterate_batches_at {n d Q K : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {b : Fin n → ℕ} (hQ : 0 < Q) (hb : ∀ i, 0 < b i)
    {clientSel : ℕ → Fin K → Ω → Fin n} {delay : ℕ → Fin n → Ω → ℕ}
    {batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i}
    (hsamp : IndependentFedBuffSampling p μ b clientSel delay batches)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (i₀ : Fin n) (s₀ : ℕ) :
    IndepFun
      (fun ω ↦ serverIterate ℓ b η β w₀ clientSel delay batches ω s₀)
      (fun ω (q : Fin Q) (r : Fin (b i₀)) ↦ batches s₀ i₀ q r ω) μ := by
  have hind := indepFun_serverIterate_batches_at_of_le hreg hQ hb hsamp η β w₀ i₀ s₀ s₀ le_rfl
  let proj : (Fin (s₀ + 1) → EuclideanSpace ℝ (Fin d)) × (ℕ → ℕ) →
      EuclideanSpace ℝ (Fin d) :=
    fun z ↦ z.1 ⟨s₀, Nat.lt_succ_self s₀⟩
  have hproj : Measurable proj :=
    (measurable_pi_apply (⟨s₀, Nat.lt_succ_self s₀⟩ : Fin (s₀ + 1))).comp measurable_fst
  exact hind.comp hproj measurable_id

/-- Independence of `clientSel t k` from the current server iterate `w^t`, all current delays
`delay t`, and all round-`t` mini-batch trajectories `(batches t i)`. -/
theorem indepFun_clientSel_of_boundedStaleness {n d Q K : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {b : Fin n → ℕ} (hQ : 0 < Q) (hb : ∀ i, 0 < b i)
    {clientSel : ℕ → Fin K → Ω → Fin n} {delay : ℕ → Fin n → Ω → ℕ}
    {batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i}
    (hsamp : IndependentFedBuffSampling p μ b clientSel delay batches)
    (hdelay_le : ∀ r i ω, delay r i ω ≤ r)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (k : Fin K) :
    IndepFun (clientSel t k)
      (fun ω ↦ (serverIterate ℓ b η β w₀ clientSel delay batches ω t,
        fun i : Fin n ↦ serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω),
        fun (i : Fin n) (q : Fin Q) (r : Fin (b i)) ↦ batches t i q r ω)) μ := by
  have hind := ((independentFedBuffSampling_iff p μ b clientSel delay batches).mp
    hsamp).2.2.2.2.2.2 t k
  let ω₀ : Ω := Classical.choice (nonempty_of_isProbabilityMeasure μ)
  let fallback : ∀ i : Fin n, S i := fun i ↦ batches 0 i ⟨0, hQ⟩ ⟨0, hb i⟩ ω₀
  let EnvHist := (Fin t → Fin K → Fin n) × (Fin (t + 1) → Fin n → ℕ) ×
    (Fin (t + 1) → ∀ i : Fin n, Fin Q → Fin (b i) → S i)
  let cselHist : ℕ → Fin K → EnvHist → Fin n := fun r k' h ↦
    if hr : r < t then h.1 ⟨r, hr⟩ k' else clientSel t k ω₀
  let delHist : ℕ → Fin n → EnvHist → ℕ := fun r i h ↦
    if hr : r < t + 1 then h.2.1 ⟨r, hr⟩ i else 0
  let batHist : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → EnvHist → S i := fun s i q r' h ↦
    if hs : s < t + 1 then h.2.2 ⟨s, hs⟩ i q r' else fallback i
  have hcsH : ∀ r k', Measurable (cselHist r k') := fun r k' ↦ by
    by_cases hr : r < t
    · simp only [cselHist, hr, ↓reduceDIte]
      exact (measurable_pi_apply k').comp
        ((measurable_pi_apply (⟨r, hr⟩ : Fin t)).comp measurable_fst)
    · simp only [cselHist, hr, ↓reduceDIte]
      exact measurable_const
  have hdelH : ∀ r i, Measurable (delHist r i) := fun r i ↦ by
    by_cases hr : r < t + 1
    · simp only [delHist, hr, ↓reduceDIte]
      exact (measurable_pi_apply i).comp
        ((measurable_pi_apply (⟨r, hr⟩ : Fin (t + 1))).comp (measurable_fst.comp measurable_snd))
    · simp only [delHist, hr, ↓reduceDIte]
      exact measurable_const
  have hbatH : ∀ s i q r', Measurable (batHist s i q r') := fun s i q r' ↦ by
    by_cases hs : s < t + 1
    · simp only [batHist, hs, ↓reduceDIte]
      exact (measurable_pi_apply r').comp ((measurable_pi_apply q).comp
        ((measurable_pi_apply i).comp
          ((measurable_pi_apply (⟨s, hs⟩ : Fin (t + 1))).comp
            (measurable_snd.comp measurable_snd))))
    · simp only [batHist, hs, ↓reduceDIte]
      exact measurable_const
  let wHist : ℕ → EnvHist → EuclideanSpace ℝ (Fin d) := fun r h ↦
    serverIterate ℓ b η β w₀ cselHist delHist batHist h r
  have hwH_meas : ∀ r, Measurable (wHist r) := fun r ↦
    measurable_serverIterate hreg b η β w₀ hcsH hdelH hbatH r
  let tauHist : Fin n → EnvHist → ℕ := fun i h ↦ min (delHist t i h) t
  have htauH_meas : ∀ i, Measurable (tauHist i) := fun i ↦
    (hdelH t i).min measurable_const
  let wDelHist : EnvHist → Fin n → EuclideanSpace ℝ (Fin d) := fun h i ↦
    wHist (tauHist i h) h
  have hwDelH_meas : Measurable wDelHist :=
    measurable_pi_iff.mpr fun i ↦
      measurable_select_nat wHist t (fun r _ ↦ hwH_meas r) (tauHist i) (htauH_meas i)
        (fun _ ↦ min_le_right _ _)
  let batDelHist : EnvHist → ∀ i : Fin n, Fin Q → Fin (b i) → S i := fun h i q r' ↦
    h.2.2 ⟨t, Nat.lt_succ_self t⟩ i q r'
  have hbatDelH_meas : Measurable batDelHist :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun q ↦
      measurable_pi_iff.mpr fun r' ↦
        (measurable_pi_apply r').comp ((measurable_pi_apply q).comp
          ((measurable_pi_apply i).comp
            ((measurable_pi_apply (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1))).comp
              (measurable_snd.comp measurable_snd))))
  let projHist : EnvHist → EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) ×
      (∀ i : Fin n, Fin Q → Fin (b i) → S i) :=
    fun h ↦ (wHist t h, wDelHist h, batDelHist h)
  have hprojH_meas : Measurable projHist :=
    (hwH_meas t).prodMk (hwDelH_meas.prodMk hbatDelH_meas)
  let Hist : Ω → EnvHist := fun ω ↦
    (fun r : Fin t ↦ fun k' ↦ clientSel r.1 k' ω,
     fun r : Fin (t + 1) ↦ fun i ↦ delay r.1 i ω,
     fun s : Fin (t + 1) ↦ fun i q r ↦ batches s.1 i q r ω)
  have hw_coinc : ∀ ω r, r ≤ t →
      wHist r (Hist ω) = serverIterate ℓ b η β w₀ clientSel delay batches ω r := by
    intro ω r hr
    induction r using Nat.strongRecOn with
    | ind r ih =>
      cases r with
      | zero => simp [wHist]
      | succ m =>
        have hm_lt : m < t := hr
        have hm_le : m ≤ t := Nat.le_of_succ_le hr
        have hm_succ : m < t + 1 := Nat.lt_succ_of_lt hm_lt
        have ihm : serverIterate ℓ b η β w₀ cselHist delHist batHist (Hist ω) m =
            serverIterate ℓ b η β w₀ clientSel delay batches ω m :=
          ih m (Nat.lt_succ_self m) hm_le
        rw [show wHist (m + 1) (Hist ω) =
            serverIterate ℓ b η β w₀ cselHist delHist batHist (Hist ω) (m + 1) from rfl,
          serverIterate_succ, serverIterate_succ, ihm]
        refine congrArg (serverIterate ℓ b η β w₀ clientSel delay batches ω m - ·)
          (congrArg (β • ·) (Finset.sum_congr rfl fun k' _ ↦ ?_))
        dsimp only
        have hcs_eq : cselHist m k' (Hist ω) = clientSel m k' ω := by
          dsimp only [cselHist, Hist]
          split_ifs
          rfl
        have hdel_eq : delHist m (clientSel m k' ω) (Hist ω) = delay m (clientSel m k' ω) ω := by
          dsimp only [delHist, Hist]
          split_ifs
          rfl
        set i := clientSel m k' ω
        set s := min (delay m i ω) m
        have hbat_eq : (fun q r' ↦ batHist m i q r' (Hist ω)) = fun q r' ↦ batches m i q r' ω := by
          ext q r'
          dsimp only [batHist, Hist]
          split_ifs
          rfl
        have ihs : serverIterate ℓ b η β w₀ cselHist delHist batHist (Hist ω) s =
            serverIterate ℓ b η β w₀ clientSel delay batches ω s :=
          ih s (Nat.lt_succ_of_le (min_le_right _ _)) ((min_le_right _ _).trans hm_le)
        rw [hcs_eq, hdel_eq, hbat_eq, ihs]
  have hcomp : projHist ∘ Hist =
      fun ω ↦ (serverIterate ℓ b η β w₀ clientSel delay batches ω t,
        fun i : Fin n ↦ serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω),
        fun (i : Fin n) (q : Fin Q) (r : Fin (b i)) ↦ batches t i q r ω) := by
    refine funext fun ω ↦ ?_
    have htau_eq : ∀ i, tauHist i (Hist ω) = delay t i ω := fun i ↦ by
      dsimp only [tauHist, delHist, Hist]
      split_ifs
      · exact min_eq_left (hdelay_le t i ω)
      · omega
    have h1 : wHist t (Hist ω) = serverIterate ℓ b η β w₀ clientSel delay batches ω t :=
      hw_coinc ω t le_rfl
    have h2 : wDelHist (Hist ω) =
        fun i : Fin n ↦ serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω) := by
      ext i
      dsimp only [wDelHist]
      rw [htau_eq i, hw_coinc ω (delay t i ω) (hdelay_le t i ω)]
    have h3 : batDelHist (Hist ω) =
        fun (i : Fin n) (q : Fin Q) (r : Fin (b i)) ↦ batches t i q r ω := rfl
    simp only [Function.comp_apply, projHist, h1, h2, h3]
  rw [← hcomp]
  exact hind.comp measurable_id hprojH_meas

end Coupling

end Papers.arxiv_2210_01161
