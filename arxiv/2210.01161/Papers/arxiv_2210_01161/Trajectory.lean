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
import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
import Papers.arxiv_2210_01161.Preliminaries

/-!
# Measurability and Single-Client Local Trajectory Fubini & Moment Bounds

Measurability of local and server FedBuff trajectories along with single-client `Q`-step Fubini
unbiasedness, mini-batch variance reduction, and second-moment growth bounds under the product
trajectory law `batchMeasure`.

## Main declarations

- **Product batch measure & measurability**:
  `Papers.arxiv_2210_01161.batchMeasure`,
  `Papers.arxiv_2210_01161.localIterate_eq_of_lt`,
  `Papers.arxiv_2210_01161.measurable_localIterate_uncurry`,
  `Papers.arxiv_2210_01161.measurable_clientUpdate_uncurry`,
  `Papers.arxiv_2210_01161.measurable_serverIterate`,
  `Papers.arxiv_2210_01161.measurable_serverIterateWithout`,
  `Papers.arxiv_2210_01161.measurable_localIterate_delayed`.
- **Single-client trajectory Fubini & second-moment bounds**:
  `Papers.arxiv_2210_01161.localTrajectory_step_variance_le`,
  `Papers.arxiv_2210_01161.localTrajectory_secondMoment_bound`,
  `Papers.arxiv_2210_01161.clientUpdate_secondMoment_bound`,
  `Papers.arxiv_2210_01161.localTrajectory_step_unbiased`.

## Source correspondence

- Local client trajectory measurability and Fubini identities supporting Equations `(12)`,
  `(16)`–`(18)`, and `(21)`–`(24)` in Section `3` of Toghani and Uribe (*Unbounded Gradients in
  Federated Learning with Buffered Asynchronous Aggregation*, `arXiv:2210.01161v1`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Topology ENNReal

namespace Papers.arxiv_2210_01161

/-! ### Product mini-batch trajectory measure and measurability -/

section Measurability

/-- Product probability measure on `Fin Q → Fin m → S` for a client's `Q`-step local SGD
mini-batch trajectory. -/
noncomputable def batchMeasure {S : Type*} [MeasurableSpace S] (p : Measure S)
    (Q m : ℕ) : Measure (Fin Q → Fin m → S) :=
  Measure.pi (fun _ : Fin Q ↦ Measure.pi (fun _ : Fin m ↦ p))

/-- Evaluation lemma for `batchMeasure`. -/
theorem batchMeasure_apply {S : Type*} [MeasurableSpace S] (p : Measure S) (Q m : ℕ) :
    batchMeasure p Q m = Measure.pi (fun _ : Fin Q ↦ Measure.pi (fun _ : Fin m ↦ p)) := rfl

/-- On a finite index type `ι`, `Measure.infinitePi ν` coincides with `Measure.pi ν`. -/
theorem infinitePi_eq_pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (ν : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (ν i)] :
    Measure.infinitePi ν = Measure.pi ν := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [← Finset.coe_univ, Measure.infinitePi_pi ν (fun i _ ↦ hs i)]

/-- `batchMeasure p Q m` is a probability measure whenever `p` is. -/
theorem isProbabilityMeasure_batchMeasure {S : Type*} [MeasurableSpace S] (p : Measure S)
    [IsProbabilityMeasure p] (Q m : ℕ) : IsProbabilityMeasure (batchMeasure p Q m) := by
  rw [batchMeasure_apply]
  infer_instance

/-- Local iterates at step `r` depend only on mini-batches `j < r`. -/
theorem localIterate_eq_of_lt {d Q m : ℕ} {S : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → S → ℝ) (η : ℝ) (v : EuclideanSpace ℝ (Fin d))
    {y₁ y₂ : Fin Q → Fin m → S} (r : ℕ) (h : ∀ j : Fin Q, j.1 < r → y₁ j = y₂ j) :
    localIterate ℓ η m v y₁ r = localIterate ℓ η m v y₂ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [localIterate_succ, localIterate_succ]
    split_ifs with hr
    · have ih' := ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
      have hj : y₁ ⟨r, hr⟩ = y₂ ⟨r, hr⟩ := h ⟨r, hr⟩ (Nat.lt_succ_self r)
      rw [ih', hj]
    · exact ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)

/-- Joint measurability of `(w, ξ) ↦ ∇ f̃(w, ξ)`. -/
theorem measurable_batchGradient_single {d m : ℕ} {S : Type*} [MeasurableSpace S]
    {ℓ : EuclideanSpace ℝ (Fin d) → S → ℝ}
    (h_diff : ∀ w ξ, DifferentiableAt ℝ (fun u ↦ ℓ u ξ) w)
    (h_cont : ∀ ξ, Continuous (fun w ↦ gradient (fun u ↦ ℓ u ξ) w))
    (h_meas : ∀ w, Measurable (fun ξ ↦ ℓ w ξ)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × (Fin m → S) ↦
      gradient (fun x ↦ batchObjective ℓ m x p.2) p.1) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × (Fin m → S) ↦
      gradient (fun x ↦ batchObjective ℓ m x p.2) p.1) =
      fun p ↦ (m : ℝ)⁻¹ • ∑ r : Fin m,
        Function.uncurry (fun w ξ ↦ gradient (fun u ↦ ℓ u ξ) w) (p.1, p.2 r) :=
    funext fun p ↦ gradient_batchObjective_eq m h_diff p.1 p.2
  rw [heq]
  have hunc := measurable_uncurry_gradient h_diff h_cont h_meas
  have hsum : Measurable (fun p : EuclideanSpace ℝ (Fin d) × (Fin m → S) ↦
      ∑ r : Fin m, Function.uncurry (fun w ξ ↦ gradient (fun u ↦ ℓ u ξ) w) (p.1, p.2 r)) :=
    Finset.measurable_sum Finset.univ fun r _ ↦
      hunc.comp (measurable_fst.prodMk ((measurable_pi_apply r).comp measurable_snd))
  exact hsum.const_smul ((m : ℝ)⁻¹)

/-- Joint measurability of `(v, batches) ↦ localIterate (ℓ i) η m v batches q`. -/
theorem measurable_localIterate_uncurry {n d Q m : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ) (i : Fin n) (η : ℝ) (q : ℕ) :
    Measurable (fun z : EuclideanSpace ℝ (Fin d) × (Fin Q → Fin m → S i) ↦
      localIterate (ℓ i) η m z.1 z.2 q) := by
  have hbg := measurable_batchGradient_single (m := m) (hreg.1 i) (hreg.2.1 i) (hreg.2.2.1 i)
  induction q with
  | zero =>
    have h0 : (fun z : EuclideanSpace ℝ (Fin d) × (Fin Q → Fin m → S i) ↦
        localIterate (ℓ i) η m z.1 z.2 0) = Prod.fst :=
      funext fun z ↦ localIterate_zero (ℓ i) η m z.1 z.2
    rw [h0]
    exact measurable_fst
  | succ q ih =>
    by_cases hq : q < Q
    · have hcomp : Measurable (fun z : EuclideanSpace ℝ (Fin d) × (Fin Q → Fin m → S i) ↦
          (fun p : EuclideanSpace ℝ (Fin d) × (Fin m → S i) ↦
            gradient (fun x ↦ batchObjective (ℓ i) m x p.2) p.1)
            (localIterate (ℓ i) η m z.1 z.2 q, z.2 (⟨q, hq⟩ : Fin Q))) :=
        hbg.comp (ih.prodMk ((measurable_pi_apply (⟨q, hq⟩ : Fin Q)).comp measurable_snd))
      have heq : (fun z : EuclideanSpace ℝ (Fin d) × (Fin Q → Fin m → S i) ↦
          localIterate (ℓ i) η m z.1 z.2 (q + 1)) =
          fun z ↦ localIterate (ℓ i) η m z.1 z.2 q -
            η • (fun p : EuclideanSpace ℝ (Fin d) × (Fin m → S i) ↦
              gradient (fun x ↦ batchObjective (ℓ i) m x p.2) p.1)
              (localIterate (ℓ i) η m z.1 z.2 q, z.2 (⟨q, hq⟩ : Fin Q)) :=
        funext fun z ↦ by simp only [localIterate_succ, hq, ↓reduceDIte]
      rw [heq]
      exact ih.sub (hcomp.const_smul η)
    · have heq : (fun z : EuclideanSpace ℝ (Fin d) × (Fin Q → Fin m → S i) ↦
          localIterate (ℓ i) η m z.1 z.2 (q + 1)) =
          fun z ↦ localIterate (ℓ i) η m z.1 z.2 q :=
        funext fun z ↦ by simp only [localIterate_succ, hq, ↓reduceDIte]
      rw [heq]
      exact ih

/-- Joint measurability of `(v, batches) ↦ clientUpdate (ℓ i) η m v batches`. -/
theorem measurable_clientUpdate_uncurry {n d Q m : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ) (i : Fin n) (η : ℝ) :
    Measurable (fun z : EuclideanSpace ℝ (Fin d) × (Fin Q → Fin m → S i) ↦
      clientUpdate (ℓ i) η m z.1 z.2) := by
  have heq : (fun z : EuclideanSpace ℝ (Fin d) × (Fin Q → Fin m → S i) ↦
      clientUpdate (ℓ i) η m z.1 z.2) =
      fun z ↦ z.1 - localIterate (ℓ i) η m z.1 z.2 Q :=
    funext fun z ↦ clientUpdate_apply (ℓ i) η m z.1 z.2
  rw [heq]
  exact measurable_fst.sub (measurable_localIterate_uncurry hreg i η Q)

/-- Measurability of `ω ↦ X (idx ω) ω` into a normed group when `idx ω ≤ N` everywhere. -/
theorem measurable_select_nat {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    (X : ℕ → Ω → E) (N : ℕ) (hX : ∀ r ≤ N, Measurable (X r))
    (idx : Ω → ℕ) (hidx : Measurable idx) (hbound : ∀ ω, idx ω ≤ N) :
    Measurable (fun ω ↦ X (idx ω) ω) := by
  have heq : (fun ω ↦ X (idx ω) ω) =
      fun ω ↦ ∑ t : Fin (N + 1), if idx ω = t.1 then X t.1 ω else 0 := by
    ext ω
    let idxFin : Fin (N + 1) := ⟨idx ω, Nat.lt_succ_of_le (hbound ω)⟩
    have hmem : idxFin ∈ (Finset.univ : Finset (Fin (N + 1))) := Finset.mem_univ _
    rw [Finset.sum_eq_single idxFin
      (fun t _ ht ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (ht (Fin.ext h.symm)))
      (fun h ↦ False.elim (h hmem))]
    simp [idxFin]
  rw [heq]
  refine Finset.measurable_sum (Finset.univ : Finset (Fin (N + 1))) fun t _ ↦ ?_
  exact Measurable.ite (hidx (measurableSet_singleton t.1))
    (hX t.1 (Nat.lt_succ_iff.mp t.2)) measurable_const

/-- Measurability of `ω ↦ B (idx ω) ω` for a sequence of measurable maps `B : ℕ → Ω → α`. -/
theorem measurable_batch_at {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (B : ℕ → Ω → α) (hB : ∀ s, Measurable (B s))
    (idx : Ω → ℕ) (hidx : Measurable idx) :
    Measurable (fun ω ↦ B (idx ω) ω) := by
  intro A hA
  have hpre : (fun ω ↦ B (idx ω) ω) ⁻¹' A =
      ⋃ s : ℕ, (idx ⁻¹' {s}) ∩ (B s ⁻¹' A) := by
    ext ω
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun s ↦
    (hidx (measurableSet_singleton s)).inter (hB s hA)

/-- Measurability of `serverIterate ... ω t` for every server round `t : ℕ`. -/
theorem measurable_serverIterate {n d Q K : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ) (b : Fin n → ℕ) (η β : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d))
    {Ω : Type*} [MeasurableSpace Ω]
    {clientSel : ℕ → Fin K → Ω → Fin n} (hcs : ∀ t k, Measurable (clientSel t k))
    {delay : ℕ → Fin n → Ω → ℕ} (hdel : ∀ t i, Measurable (delay t i))
    {batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i}
    (hbat : ∀ s i q r, Measurable (batches s i q r)) (t : ℕ) :
    Measurable (fun ω ↦ serverIterate ℓ b η β w₀ clientSel delay batches ω t) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    cases t with
    | zero =>
      simp only [serverIterate_zero]
      exact measurable_const
    | succ t =>
      have heq : (fun ω ↦ serverIterate ℓ b η β w₀ clientSel delay batches ω (t + 1)) =
          fun ω ↦ serverIterate ℓ b η β w₀ clientSel delay batches ω t -
            β • ∑ k : Fin K, ∑ i : Fin n,
              if clientSel t k ω = i then
                let s := min (delay t i ω) t
                clientUpdate (ℓ i) η (b i)
                  (serverIterate ℓ b η β w₀ clientSel delay batches ω s)
                  (fun q r ↦ batches s i q r ω)
              else (0 : EuclideanSpace ℝ (Fin d)) := by
        refine funext fun ω ↦ ?_
        rw [serverIterate_succ]
        refine congrArg (serverIterate ℓ b η β w₀ clientSel delay batches ω t - ·)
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
          serverIterate ℓ b η β w₀ clientSel delay batches ω (min (delay t i ω) t)) :=
        measurable_select_nat
          (fun r ω ↦ serverIterate ℓ b η β w₀ clientSel delay batches ω r) t
          (fun r hr ↦ ih r (Nat.lt_succ_of_le hr)) _ hs_meas (fun ω ↦ min_le_right _ _)
      have hb_meas : Measurable (fun ω q r ↦ batches (min (delay t i ω) t) i q r ω) := by
        rw [measurable_pi_iff]
        intro q
        rw [measurable_pi_iff]
        intro r
        exact measurable_batch_at (fun s ω ↦ batches s i q r ω) (fun s ↦ hbat s i q r) _ hs_meas
      exact (measurable_clientUpdate_uncurry hreg i η).comp (hw_meas.prodMk hb_meas)

/-- Measurability of `serverIterateWithout ... ω t` for every server round `t : ℕ`. -/
theorem measurable_serverIterateWithout {n d Q K : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ) (b : Fin n → ℕ) (η β : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d))
    {Ω : Type*} [MeasurableSpace Ω]
    {clientSel : ℕ → Fin K → Ω → Fin n} (hcs : ∀ t k, Measurable (clientSel t k))
    {delay : ℕ → Fin n → Ω → ℕ} (hdel : ∀ t i, Measurable (delay t i))
    {batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i}
    (hbat : ∀ s i q r, Measurable (batches s i q r)) (i₀ : Fin n) (s₀ t : ℕ) :
    Measurable (fun ω ↦
      serverIterateWithout ℓ b η β w₀ clientSel delay batches i₀ s₀ ω t) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    cases t with
    | zero =>
      simp only [serverIterateWithout_zero]
      exact measurable_const
    | succ t =>
      have heq : (fun ω ↦
          serverIterateWithout ℓ b η β w₀ clientSel delay batches i₀ s₀ ω (t + 1)) =
          fun ω ↦ serverIterateWithout ℓ b η β w₀ clientSel delay batches i₀ s₀ ω t -
            β • ∑ k : Fin K, ∑ i : Fin n,
              if clientSel t k ω = i then
                let s := min (delay t i ω) t
                if i = i₀ ∧ s = s₀ then 0
                else clientUpdate (ℓ i) η (b i)
                  (serverIterateWithout ℓ b η β w₀ clientSel delay batches i₀ s₀ ω s)
                  (fun q r ↦ batches s i q r ω)
              else (0 : EuclideanSpace ℝ (Fin d)) := by
        refine funext fun ω ↦ ?_
        rw [serverIterateWithout_succ]
        refine congrArg
          (serverIterateWithout ℓ b η β w₀ clientSel delay batches i₀ s₀ ω t - ·)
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
          serverIterateWithout ℓ b η β w₀ clientSel delay batches i₀ s₀ ω
            (min (delay t i ω) t)) :=
        measurable_select_nat
          (fun r ω ↦ serverIterateWithout ℓ b η β w₀ clientSel delay batches i₀ s₀ ω r) t
          (fun r hr ↦ ih r (Nat.lt_succ_of_le hr)) _ hs_meas (fun ω ↦ min_le_right _ _)
      have hb_meas : Measurable (fun ω q r ↦ batches (min (delay t i ω) t) i q r ω) := by
        rw [measurable_pi_iff]
        intro q
        rw [measurable_pi_iff]
        intro r
        exact measurable_batch_at (fun s ω ↦ batches s i q r ω) (fun s ↦ hbat s i q r) _ hs_meas
      have hupd : Measurable (fun ω ↦ clientUpdate (ℓ i) η (b i)
          (serverIterateWithout ℓ b η β w₀ clientSel delay batches i₀ s₀ ω
            (min (delay t i ω) t))
          (fun q r ↦ batches (min (delay t i ω) t) i q r ω)) :=
        (measurable_clientUpdate_uncurry hreg i η).comp (hw_meas.prodMk hb_meas)
      by_cases hi : i = i₀
      · subst hi
        have hcond : MeasurableSet {ω | min (delay t i ω) t = s₀} :=
          hs_meas (measurableSet_singleton s₀)
        simpa [and_comm] using Measurable.ite hcond measurable_const hupd
      · simpa [hi] using hupd

/-- Measurability of the delayed local trajectory iterate `w_{i, q}^{\tau_i^t}` for all `t, i, q`.
-/
theorem measurable_localIterate_delayed {n d Q K : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ) (b : Fin n → ℕ) (η β : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d))
    {Ω : Type*} [MeasurableSpace Ω]
    {clientSel : ℕ → Fin K → Ω → Fin n} (hcs : ∀ t k, Measurable (clientSel t k))
    {delay : ℕ → Fin n → Ω → ℕ} (hdel : ∀ t i, Measurable (delay t i))
    {batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i}
    (hbat : ∀ s i q r, Measurable (batches s i q r))
    (t : ℕ) (hbound : ∀ r i ω, delay r i ω ≤ r) (i : Fin n) (q : ℕ) :
    Measurable (fun ω ↦ localIterate (ℓ i) η (b i)
      (serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω))
      (fun q' r ↦ batches (delay t i ω) i q' r ω) q) := by
  have hw_meas : Measurable (fun ω ↦
      serverIterate ℓ b η β w₀ clientSel delay batches ω (delay t i ω)) :=
    measurable_select_nat
      (fun r ω ↦ serverIterate ℓ b η β w₀ clientSel delay batches ω r) t
      (fun r _ ↦ measurable_serverIterate hreg b η β w₀ hcs hdel hbat r)
      (delay t i) (hdel t i) (hbound t i)
  have hb_meas : Measurable (fun ω q' r ↦ batches (delay t i ω) i q' r ω) := by
    rw [measurable_pi_iff]
    intro q'
    rw [measurable_pi_iff]
    intro r
    exact measurable_batch_at (fun s ω ↦ batches s i q' r ω) (fun s ↦ hbat s i q' r)
      (delay t i) (hdel t i)
  exact (measurable_localIterate_uncurry hreg i η q).comp (hw_meas.prodMk hb_meas)

end Measurability

/-! ### Single-client trajectory Fubini and second-moment bounds -/

section TrajectoryFubini

private lemma localTrajectory_insertNth_eq {d k m : ℕ} {S : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → S → ℝ) (η : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (q : Fin (k + 1)) (x₀ x : Fin m → S) (g : Fin k → Fin m → S) :
    localIterate ℓ η m v (q.insertNth x g) q.1 =
      localIterate ℓ η m v (q.insertNth x₀ g) q.1 := by
  refine localIterate_eq_of_lt ℓ η v q.1 fun j hj ↦ ?_
  have hj' : j.1 < k := Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ q.2)
  have hsucc : q.succAbove ⟨j.1, hj'⟩ = j :=
    Fin.succAbove_of_castSucc_lt q ⟨j.1, hj'⟩ hj
  rw [← hsucc, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

private lemma norm_le_one_add_norm_sq {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by
  have h : 0 ≤ (‖x‖ - 1) ^ 2 := sq_nonneg _
  nlinarith

/-- Variance reduction at step `q` of a single client's `Q`-step trajectory under
`batchMeasure (p i) Q m`. -/
theorem localTrajectory_step_variance_le {n d Q m bmin : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {σ : ℝ} (hvar : BoundedVariance p ℓ σ)
    (i : Fin n) [IsProbabilityMeasure (p i)]
    (hQ : 0 < Q) (hbmin : 0 < bmin) (hm : bmin ≤ m)
    (η : ℝ) (v : EuclideanSpace ℝ (Fin d)) (q : Fin Q) :
    Integrable (fun y : Fin Q → Fin m → S i ↦
        ‖gradient (fun x ↦ batchObjective (ℓ i) m x (y q)) (localIterate (ℓ i) η m v y q.1) -
          gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y q.1)‖ ^ 2)
      (batchMeasure (p i) Q m) ∧
      (∫ y : Fin Q → Fin m → S i,
        ‖gradient (fun x ↦ batchObjective (ℓ i) m x (y q)) (localIterate (ℓ i) η m v y q.1) -
          gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y q.1)‖ ^ 2
        ∂(batchMeasure (p i) Q m)) ≤ σ ^ 2 / bmin := by
  obtain ⟨k, hQ_eq⟩ := Nat.exists_eq_succ_of_ne_zero hQ.ne'
  subst hQ_eq
  let νs : Measure (Fin m → S i) := Measure.pi (fun _ : Fin m ↦ p i)
  let νr : Measure (Fin k → Fin m → S i) := Measure.pi (fun _ : Fin k ↦ νs)
  let e : (Fin m → S i) × (Fin k → Fin m → S i) ≃ᵐ (Fin (k + 1) → Fin m → S i) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Fin m → S i) q).symm
  have hem : MeasurePreserving e (νs.prod νr) (batchMeasure (p i) (k + 1) m) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ νs) q).symm
  have he_apply : ∀ x g, e (x, g) = q.insertNth x g := fun _ _ ↦ rfl
  let F : (Fin (k + 1) → Fin m → S i) → ℝ := fun y ↦
    ‖gradient (fun x ↦ batchObjective (ℓ i) m x (y q)) (localIterate (ℓ i) η m v y q.1) -
      gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y q.1)‖ ^ 2
  have hbg := measurable_batchGradient_single (m := m) (hreg.1 i) (hreg.2.1 i) (hreg.2.2.1 i)
  have hloc_meas : Measurable (fun y : Fin (k + 1) → Fin m → S i ↦
      localIterate (ℓ i) η m v y q.1) :=
    (measurable_localIterate_uncurry hreg i η q.1).comp (measurable_const.prodMk measurable_id)
  have hgrad_loc_meas : Measurable (gradient (localObjective p ℓ i)) := by
    have hfun : gradient (localObjective p ℓ i) =
        fun w ↦ ∫ ξ, gradient (fun u ↦ ℓ i u ξ) w ∂(p i) :=
      funext (gradient_localObjective_eq hreg i)
    rw [hfun]
    have hunc := measurable_uncurry_gradient (hreg.1 i) (hreg.2.1 i) (hreg.2.2.1 i)
    exact hunc.stronglyMeasurable.integral_prod_right.measurable
  have hF_meas : Measurable F := by
    have hdiff_meas : Measurable (fun y : Fin (k + 1) → Fin m → S i ↦
        gradient (fun x ↦ batchObjective (ℓ i) m x (y q)) (localIterate (ℓ i) η m v y q.1) -
          gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y q.1)) :=
      (hbg.comp (hloc_meas.prodMk (measurable_pi_apply q))).sub (hgrad_loc_meas.comp hloc_meas)
    exact hdiff_meas.norm.pow_const 2
  have hF_aesm : AEStronglyMeasurable (F ∘ e) (νs.prod νr) :=
    (hF_meas.comp e.measurable).aestronglyMeasurable
  have hne_S : Nonempty (S i) := nonempty_of_isProbabilityMeasure (p i)
  let x₀ : Fin m → S i := fun _ ↦ Classical.choice hne_S
  let w_g : (Fin k → Fin m → S i) → EuclideanSpace ℝ (Fin d) := fun g ↦
    localIterate (ℓ i) η m v (q.insertNth x₀ g) q.1
  have hFe_eq : ∀ x g, F (e (x, g)) =
      ‖gradient (fun z ↦ batchObjective (ℓ i) m z x) (w_g g) -
        gradient (localObjective p ℓ i) (w_g g)‖ ^ 2 := by
    intro x g
    rw [he_apply]
    dsimp only [F, w_g]
    rw [Fin.insertNth_apply_same, localTrajectory_insertNth_eq (ℓ i) η v q x₀ x g]
  have hcoord_meas : ∀ r : Fin m, Measurable (fun x : Fin m → S i ↦ x r) :=
    fun r ↦ measurable_pi_apply r
  have hcoord_ind : iIndepFun (fun (r : Fin m) (x : Fin m → S i) ↦ x r) νs :=
    iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hcoord_law : ∀ r : Fin m, Measure.map (fun x : Fin m → S i ↦ x r) νs = p i :=
    fun r ↦ by simpa [νs] using Measure.pi_map_eval (fun _ : Fin m ↦ p i) r
  have hslice : ∀ g : Fin k → Fin m → S i,
      Integrable (fun x ↦ F (e (x, g))) νs ∧
      (∫ x, F (e (x, g)) ∂νs) ≤ σ ^ 2 / bmin := by
    intro g
    have hbv := batch_gradient_variance_le hreg hvar i hbmin hm hcoord_meas hcoord_ind hcoord_law
      (w_g g)
    have hfun : (fun x ↦ F (e (x, g))) = fun x ↦
        ‖gradient (fun z ↦ batchObjective (ℓ i) m z x) (w_g g) -
          gradient (localObjective p ℓ i) (w_g g)‖ ^ 2 :=
      funext fun x ↦ hFe_eq x g
    rw [hfun]
    exact ⟨hbv.1, hbv.2.2⟩
  have hint_prod : Integrable (F ∘ e) (νs.prod νr) := by
    have hFe_swap_aesm :
        AEStronglyMeasurable (fun z : (Fin k → Fin m → S i) × (Fin m → S i) ↦
          ‖F (e (z.2, z.1))‖) (νr.prod νs) :=
      (hF_meas.comp
        (e.measurable.comp (measurable_snd.prodMk measurable_fst))).norm.aestronglyMeasurable
    rw [integrable_prod_iff' hF_aesm]
    refine ⟨Eventually.of_forall fun g ↦ (hslice g).1, ?_⟩
    refine Integrable.of_bound hFe_swap_aesm.integral_prod_right' (σ ^ 2 / bmin)
      (Eventually.of_forall fun g ↦ ?_)
    have hnn : ∀ x, 0 ≤ F (e (x, g)) := fun x ↦ sq_nonneg _
    change ‖∫ x, ‖F (e (x, g))‖ ∂νs‖ ≤ σ ^ 2 / bmin
    simp_rw [Real.norm_of_nonneg (hnn _), Real.norm_of_nonneg (integral_nonneg hnn)]
    exact (hslice g).2
  have hint_F : Integrable F (batchMeasure (p i) (k + 1) m) :=
    (hem.integrable_comp_emb e.measurableEmbedding).mp hint_prod
  refine ⟨hint_F, ?_⟩
  change (∫ y : Fin (k + 1) → Fin m → S i, F y ∂(batchMeasure (p i) (k + 1) m)) ≤ σ ^ 2 / bmin
  rw [← hem.integral_comp' F]
  change (∫ z : (Fin m → S i) × (Fin k → Fin m → S i), (F ∘ e) z ∂(νs.prod νr)) ≤ σ ^ 2 / bmin
  rw [integral_prod_symm (F ∘ e) hint_prod]
  calc
    (∫ g, ∫ x, F (e (x, g)) ∂νs ∂νr)
      ≤ ∫ _g, (σ ^ 2 / bmin) ∂νr := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun g ↦
          integral_nonneg fun x ↦ sq_nonneg _) (integrable_const (μ := νr) _)
          (Eventually.of_forall fun g ↦ (hslice g).2)
    _ = σ ^ 2 / bmin := by
        simp [measureReal_def]

/-- Second-moment bound along a single client's `Q`-step trajectory under `batchMeasure (p i) Q m`:
for every `r : ℕ`, there exist constants `A B ≥ 0` (independent of `v`) such that
`∫ y, ‖localIterate (ℓ i) η m v y r‖ ^ 2 ∂(batchMeasure (p i) Q m) ≤ A * ‖v‖ ^ 2 + B`. -/
theorem localTrajectory_secondMoment_bound {n d Q m bmin : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {L f_star : ℝ} (hsmooth : SmoothObjectives p ℓ L f_star)
    {σ : ℝ} (hvar : BoundedVariance p ℓ σ)
    (i : Fin n) [IsProbabilityMeasure (p i)]
    (hQ : 0 < Q) (hbmin : 0 < bmin) (hm : bmin ≤ m) (η : ℝ) (r : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ v : EuclideanSpace ℝ (Fin d),
      Integrable (fun y : Fin Q → Fin m → S i ↦ ‖localIterate (ℓ i) η m v y r‖ ^ 2)
        (batchMeasure (p i) Q m) ∧
      (∫ y : Fin Q → Fin m → S i, ‖localIterate (ℓ i) η m v y r‖ ^ 2
        ∂(batchMeasure (p i) Q m)) ≤ A * ‖v‖ ^ 2 + B := by
  have : IsProbabilityMeasure (batchMeasure (p i) Q m) :=
    isProbabilityMeasure_batchMeasure (p i) Q m
  induction r with
  | zero =>
    refine ⟨1, 0, zero_le_one, le_rfl, fun v ↦ ?_⟩
    simp
  | succ r ih =>
    obtain ⟨A, B, hA, hB, ihv⟩ := ih
    by_cases hr : r < Q
    · let q : Fin Q := ⟨r, hr⟩
      let g₀ : EuclideanSpace ℝ (Fin d) := gradient (localObjective p ℓ i) 0
      refine ⟨4 * (A + η ^ 2 * L ^ 2 * A),
        4 * (B + η ^ 2 * (σ ^ 2 / bmin + L ^ 2 * B + ‖g₀‖ ^ 2)),
        by positivity, by positivity, fun v ↦ ?_⟩
      obtain ⟨hint_w, hbd_w⟩ := ihv v
      obtain ⟨hint_var, hbd_var⟩ := localTrajectory_step_variance_le hreg hvar i hQ hbmin hm η v q
      change Integrable (fun y : Fin Q → Fin m → S i ↦
          ‖gradient (fun x ↦ batchObjective (ℓ i) m x (y q)) (localIterate (ℓ i) η m v y r) -
            gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y r)‖ ^ 2)
        (batchMeasure (p i) Q m) at hint_var
      change (∫ y : Fin Q → Fin m → S i,
          ‖gradient (fun x ↦ batchObjective (ℓ i) m x (y q)) (localIterate (ℓ i) η m v y r) -
            gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y r)‖ ^ 2
          ∂(batchMeasure (p i) Q m)) ≤ σ ^ 2 / bmin at hbd_var
      have hmeas_next : Measurable (fun y : Fin Q → Fin m → S i ↦
          ‖localIterate (ℓ i) η m v y (r + 1)‖ ^ 2) :=
        ((measurable_localIterate_uncurry hreg i η (r + 1)).comp
          (measurable_const.prodMk measurable_id)).norm.pow_const 2
      have hpoint : ∀ y : Fin Q → Fin m → S i,
          ‖localIterate (ℓ i) η m v y (r + 1)‖ ^ 2 ≤
            ((4 * ‖localIterate (ℓ i) η m v y r‖ ^ 2 +
            4 * η ^ 2 * ‖gradient (fun x ↦ batchObjective (ℓ i) m x (y q))
              (localIterate (ℓ i) η m v y r) -
              gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y r)‖ ^ 2) +
            4 * η ^ 2 * L ^ 2 * ‖localIterate (ℓ i) η m v y r‖ ^ 2) +
            4 * η ^ 2 * ‖g₀‖ ^ 2 := by
        intro y
        set u := localIterate (ℓ i) η m v y r
        set g_batch := gradient (fun x ↦ batchObjective (ℓ i) m x (y q)) u
        set g_loc := gradient (localObjective p ℓ i) u
        have hstep : localIterate (ℓ i) η m v y (r + 1) =
            u + (-η • (g_batch - g_loc)) + (-η • (g_loc - g₀)) + (-η • g₀) := by
          rw [localIterate_succ]
          simp only [hr, ↓reduceDIte]
          change u - η • g_batch = u + (-η • (g_batch - g_loc)) + (-η • (g_loc - g₀)) + (-η • g₀)
          simp only [neg_smul, smul_sub]
          abel
        rw [hstep]
        have h4 := norm_four_add_sq_le u (-η • (g_batch - g_loc)) (-η • (g_loc - g₀)) (-η • g₀)
        have hlip : ‖g_loc - g₀‖ ≤ L * ‖u‖ := by
          simpa [g_loc, g₀] using (hsmooth.2.1 i).lipschitz u 0
        have hlip_sq : ‖g_loc - g₀‖ ^ 2 ≤ L ^ 2 * ‖u‖ ^ 2 := by
          calc
            ‖g_loc - g₀‖ ^ 2 ≤ (L * ‖u‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hlip 2
            _ = L ^ 2 * ‖u‖ ^ 2 := by ring
        simp only [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h4
        nlinarith [sq_nonneg η]
      have hint_12 : Integrable (fun y : Fin Q → Fin m → S i ↦
          4 * ‖localIterate (ℓ i) η m v y r‖ ^ 2 +
          4 * η ^ 2 * ‖gradient (fun x ↦ batchObjective (ℓ i) m x (y q))
            (localIterate (ℓ i) η m v y r) -
            gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y r)‖ ^ 2)
          (batchMeasure (p i) Q m) :=
        (hint_w.const_mul 4).add (hint_var.const_mul (4 * η ^ 2))
      have hint_123 : Integrable (fun y : Fin Q → Fin m → S i ↦
          (4 * ‖localIterate (ℓ i) η m v y r‖ ^ 2 +
          4 * η ^ 2 * ‖gradient (fun x ↦ batchObjective (ℓ i) m x (y q))
            (localIterate (ℓ i) η m v y r) -
            gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y r)‖ ^ 2) +
          4 * η ^ 2 * L ^ 2 * ‖localIterate (ℓ i) η m v y r‖ ^ 2)
          (batchMeasure (p i) Q m) :=
        hint_12.add (hint_w.const_mul (4 * η ^ 2 * L ^ 2))
      have hint_rhs : Integrable (fun y : Fin Q → Fin m → S i ↦
          ((4 * ‖localIterate (ℓ i) η m v y r‖ ^ 2 +
          4 * η ^ 2 * ‖gradient (fun x ↦ batchObjective (ℓ i) m x (y q))
            (localIterate (ℓ i) η m v y r) -
            gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y r)‖ ^ 2) +
          4 * η ^ 2 * L ^ 2 * ‖localIterate (ℓ i) η m v y r‖ ^ 2) +
          4 * η ^ 2 * ‖g₀‖ ^ 2)
          (batchMeasure (p i) Q m) :=
        hint_123.add (integrable_const _)
      have hint_next : Integrable (fun y : Fin Q → Fin m → S i ↦
          ‖localIterate (ℓ i) η m v y (r + 1)‖ ^ 2)
          (batchMeasure (p i) Q m) := by
        refine hint_rhs.mono' hmeas_next.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hpoint y
      refine ⟨hint_next, ?_⟩
      have hint_eq : (∫ y, ((4 * ‖localIterate (ℓ i) η m v y r‖ ^ 2 +
            4 * η ^ 2 * ‖gradient (fun x ↦ batchObjective (ℓ i) m x (y q))
              (localIterate (ℓ i) η m v y r) -
              gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y r)‖ ^ 2) +
            4 * η ^ 2 * L ^ 2 * ‖localIterate (ℓ i) η m v y r‖ ^ 2) +
            4 * η ^ 2 * ‖g₀‖ ^ 2 ∂(batchMeasure (p i) Q m)) =
          4 * (∫ y, ‖localIterate (ℓ i) η m v y r‖ ^ 2 ∂(batchMeasure (p i) Q m)) +
          4 * η ^ 2 * (∫ y, ‖gradient (fun x ↦ batchObjective (ℓ i) m x (y q))
            (localIterate (ℓ i) η m v y r) -
            gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y r)‖ ^ 2
            ∂(batchMeasure (p i) Q m)) +
          4 * η ^ 2 * L ^ 2 * (∫ y, ‖localIterate (ℓ i) η m v y r‖ ^ 2
            ∂(batchMeasure (p i) Q m)) +
          4 * η ^ 2 * ‖g₀‖ ^ 2 := by
        rw [integral_add hint_123 (integrable_const _),
          integral_add hint_12 (hint_w.const_mul (4 * η ^ 2 * L ^ 2)),
          integral_add (hint_w.const_mul 4) (hint_var.const_mul (4 * η ^ 2)),
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const]
        simp [measureReal_def]
      calc
        (∫ y, ‖localIterate (ℓ i) η m v y (r + 1)‖ ^ 2 ∂(batchMeasure (p i) Q m))
          ≤ ∫ y, ((4 * ‖localIterate (ℓ i) η m v y r‖ ^ 2 +
              4 * η ^ 2 * ‖gradient (fun x ↦ batchObjective (ℓ i) m x (y q))
                (localIterate (ℓ i) η m v y r) -
                gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y r)‖ ^ 2) +
              4 * η ^ 2 * L ^ 2 * ‖localIterate (ℓ i) η m v y r‖ ^ 2) +
              4 * η ^ 2 * ‖g₀‖ ^ 2 ∂(batchMeasure (p i) Q m) :=
            integral_mono hint_next hint_rhs hpoint
        _ = 4 * (∫ y, ‖localIterate (ℓ i) η m v y r‖ ^ 2 ∂(batchMeasure (p i) Q m)) +
              4 * η ^ 2 * (∫ y, ‖gradient (fun x ↦ batchObjective (ℓ i) m x (y q))
                (localIterate (ℓ i) η m v y r) -
                gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y r)‖ ^ 2
                ∂(batchMeasure (p i) Q m)) +
              4 * η ^ 2 * L ^ 2 * (∫ y, ‖localIterate (ℓ i) η m v y r‖ ^ 2
                ∂(batchMeasure (p i) Q m)) +
              4 * η ^ 2 * ‖g₀‖ ^ 2 := hint_eq
        _ ≤ 4 * (A * ‖v‖ ^ 2 + B) + 4 * η ^ 2 * (σ ^ 2 / bmin) +
              4 * η ^ 2 * L ^ 2 * (A * ‖v‖ ^ 2 + B) + 4 * η ^ 2 * ‖g₀‖ ^ 2 := by
            have h1 : 4 * (∫ y, ‖localIterate (ℓ i) η m v y r‖ ^ 2 ∂(batchMeasure (p i) Q m)) ≤
                4 * (A * ‖v‖ ^ 2 + B) :=
              mul_le_mul_of_nonneg_left hbd_w (by norm_num)
            have h2 : 4 * η ^ 2 * (∫ y, ‖gradient (fun x ↦ batchObjective (ℓ i) m x (y q))
                (localIterate (ℓ i) η m v y r) -
                gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y r)‖ ^ 2
                ∂(batchMeasure (p i) Q m)) ≤
                4 * η ^ 2 * (σ ^ 2 / bmin) :=
              mul_le_mul_of_nonneg_left hbd_var (by positivity)
            have h3 : 4 * η ^ 2 * L ^ 2 *
                (∫ y, ‖localIterate (ℓ i) η m v y r‖ ^ 2 ∂(batchMeasure (p i) Q m)) ≤
                4 * η ^ 2 * L ^ 2 * (A * ‖v‖ ^ 2 + B) :=
              mul_le_mul_of_nonneg_left hbd_w (by positivity)
            linarith
        _ = 4 * (A + η ^ 2 * L ^ 2 * A) * ‖v‖ ^ 2 +
              4 * (B + η ^ 2 * (σ ^ 2 / bmin + L ^ 2 * B + ‖g₀‖ ^ 2)) := by
            ring
    · refine ⟨A, B, hA, hB, fun v ↦ ?_⟩
      simpa [localIterate_succ, hr] using ihv v

/-- Second-moment bound for `clientUpdate (ℓ i) η m v y` under `batchMeasure (p i) Q m`. -/
theorem clientUpdate_secondMoment_bound {n d Q m bmin : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {L f_star : ℝ} (hsmooth : SmoothObjectives p ℓ L f_star)
    {σ : ℝ} (hvar : BoundedVariance p ℓ σ)
    (i : Fin n) [IsProbabilityMeasure (p i)]
    (hQ : 0 < Q) (hbmin : 0 < bmin) (hm : bmin ≤ m) (η : ℝ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ v : EuclideanSpace ℝ (Fin d),
      Integrable (fun y : Fin Q → Fin m → S i ↦ ‖clientUpdate (ℓ i) η m v y‖ ^ 2)
        (batchMeasure (p i) Q m) ∧
      (∫ y : Fin Q → Fin m → S i, ‖clientUpdate (ℓ i) η m v y‖ ^ 2
        ∂(batchMeasure (p i) Q m)) ≤ A * ‖v‖ ^ 2 + B := by
  obtain ⟨A, B, hA, hB, htraj⟩ :=
    localTrajectory_secondMoment_bound hreg hsmooth hvar i hQ hbmin hm η Q
  have : IsProbabilityMeasure (batchMeasure (p i) Q m) :=
    isProbabilityMeasure_batchMeasure (p i) Q m
  refine ⟨2 + 2 * A, 2 * B, by positivity, by positivity, fun v ↦ ?_⟩
  obtain ⟨hint_Q, hbd_Q⟩ := htraj v
  have hmeas_cu : Measurable (fun y : Fin Q → Fin m → S i ↦ ‖clientUpdate (ℓ i) η m v y‖ ^ 2) :=
    ((measurable_clientUpdate_uncurry hreg i η).comp
      (measurable_const.prodMk measurable_id)).norm.pow_const 2
  have hpoint : ∀ y : Fin Q → Fin m → S i,
      ‖clientUpdate (ℓ i) η m v y‖ ^ 2 ≤
        2 * ‖v‖ ^ 2 + 2 * ‖localIterate (ℓ i) η m v y Q‖ ^ 2 := by
    intro y
    rw [clientUpdate_apply, sub_eq_add_neg]
    have h := norm_add_sq_le_of_pos v (-localIterate (ℓ i) η m v y Q) zero_lt_one
    norm_num at h
    simpa [norm_neg] using h
  have hint_rhs : Integrable (fun y : Fin Q → Fin m → S i ↦
      2 * ‖v‖ ^ 2 + 2 * ‖localIterate (ℓ i) η m v y Q‖ ^ 2) (batchMeasure (p i) Q m) :=
    (integrable_const _).add (hint_Q.const_mul 2)
  have hint_cu : Integrable (fun y : Fin Q → Fin m → S i ↦ ‖clientUpdate (ℓ i) η m v y‖ ^ 2)
      (batchMeasure (p i) Q m) := by
    refine hint_rhs.mono' hmeas_cu.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpoint y
  refine ⟨hint_cu, ?_⟩
  have h2 : (∫ y, 2 * ‖localIterate (ℓ i) η m v y Q‖ ^ 2 ∂(batchMeasure (p i) Q m)) =
      2 * ∫ y, ‖localIterate (ℓ i) η m v y Q‖ ^ 2 ∂(batchMeasure (p i) Q m) :=
    integral_const_mul 2 _
  calc
    (∫ y, ‖clientUpdate (ℓ i) η m v y‖ ^ 2 ∂(batchMeasure (p i) Q m))
      ≤ ∫ y, (2 * ‖v‖ ^ 2 + 2 * ‖localIterate (ℓ i) η m v y Q‖ ^ 2)
          ∂(batchMeasure (p i) Q m) :=
        integral_mono hint_cu hint_rhs hpoint
    _ = 2 * ‖v‖ ^ 2 + 2 * (∫ y, ‖localIterate (ℓ i) η m v y Q‖ ^ 2
          ∂(batchMeasure (p i) Q m)) := by
        rw [integral_add (integrable_const (μ := batchMeasure (p i) Q m) (2 * ‖v‖ ^ 2))
          (hint_Q.const_mul 2), h2, integral_const]
        simp [measureReal_def]
    _ ≤ 2 * ‖v‖ ^ 2 + 2 * (A * ‖v‖ ^ 2 + B) := by
        gcongr
    _ = (2 + 2 * A) * ‖v‖ ^ 2 + 2 * B := by ring

/-- Unbiasedness of step `q` along a single client's `Q`-step trajectory:
`∫ y, ⟪u, ∇ f̃_i(w_{i, q}(v, y), y_q)⟫ ∂ν = ∫ y, ⟪u, ∇ f_i(w_{i, q}(v, y))⟫ ∂ν`. -/
theorem localTrajectory_step_unbiased {n d Q m bmin : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {L f_star : ℝ} (hsmooth : SmoothObjectives p ℓ L f_star)
    {σ : ℝ} (hvar : BoundedVariance p ℓ σ)
    (i : Fin n) [IsProbabilityMeasure (p i)]
    (hQ : 0 < Q) (hbmin : 0 < bmin) (hm : bmin ≤ m)
    (η : ℝ) (u v : EuclideanSpace ℝ (Fin d)) (q : Fin Q) :
    Integrable (fun y : Fin Q → Fin m → S i ↦
        ⟪u, gradient (fun x ↦ batchObjective (ℓ i) m x (y q))
          (localIterate (ℓ i) η m v y q.1)⟫_ℝ)
      (batchMeasure (p i) Q m) ∧
      (∫ y : Fin Q → Fin m → S i,
        ⟪u, gradient (fun x ↦ batchObjective (ℓ i) m x (y q))
          (localIterate (ℓ i) η m v y q.1)⟫_ℝ
        ∂(batchMeasure (p i) Q m)) =
      ∫ y : Fin Q → Fin m → S i,
        ⟪u, gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y q.1)⟫_ℝ
        ∂(batchMeasure (p i) Q m) := by
  obtain ⟨k, hQ_eq⟩ := Nat.exists_eq_succ_of_ne_zero hQ.ne'
  subst hQ_eq
  let νs : Measure (Fin m → S i) := Measure.pi (fun _ : Fin m ↦ p i)
  let νr : Measure (Fin k → Fin m → S i) := Measure.pi (fun _ : Fin k ↦ νs)
  let e : (Fin m → S i) × (Fin k → Fin m → S i) ≃ᵐ (Fin (k + 1) → Fin m → S i) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Fin m → S i) q).symm
  have hem : MeasurePreserving e (νs.prod νr) (batchMeasure (p i) (k + 1) m) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ νs) q).symm
  have he_apply : ∀ x g, e (x, g) = q.insertNth x g := fun _ _ ↦ rfl
  let F : (Fin (k + 1) → Fin m → S i) → ℝ := fun y ↦
    ⟪u, gradient (fun x ↦ batchObjective (ℓ i) m x (y q)) (localIterate (ℓ i) η m v y q.1)⟫_ℝ
  let G : (Fin (k + 1) → Fin m → S i) → ℝ := fun y ↦
    ⟪u, gradient (localObjective p ℓ i) (localIterate (ℓ i) η m v y q.1)⟫_ℝ
  have hbg := measurable_batchGradient_single (m := m) (hreg.1 i) (hreg.2.1 i) (hreg.2.2.1 i)
  have hloc_meas : Measurable (fun y : Fin (k + 1) → Fin m → S i ↦
      localIterate (ℓ i) η m v y q.1) :=
    (measurable_localIterate_uncurry hreg i η q.1).comp (measurable_const.prodMk measurable_id)
  have hgrad_loc_meas : Measurable (gradient (localObjective p ℓ i)) :=
    (hsmooth.2.1 i).continuous_grad.measurable
  have hF_meas : Measurable F :=
    continuous_inner.measurable.comp
      (measurable_const.prodMk (hbg.comp (hloc_meas.prodMk (measurable_pi_apply q))))
  have hG_meas : Measurable G :=
    continuous_inner.measurable.comp (measurable_const.prodMk (hgrad_loc_meas.comp hloc_meas))
  have hm_pos : 0 < m := lt_of_lt_of_le hbmin hm
  obtain ⟨A, B, -, -, htraj⟩ :=
    localTrajectory_secondMoment_bound hreg hsmooth hvar i (Nat.succ_pos k) hbmin hm η q.1
  obtain ⟨hint_w, _⟩ := htraj v
  have hint_w_prod : Integrable (fun z : (Fin m → S i) × (Fin k → Fin m → S i) ↦
      ‖localIterate (ℓ i) η m v (e z) q.1‖ ^ 2) (νs.prod νr) :=
    (hem.integrable_comp_emb e.measurableEmbedding).mpr hint_w
  have hne_S : Nonempty (S i) := nonempty_of_isProbabilityMeasure (p i)
  let x₀ : Fin m → S i := fun _ ↦ Classical.choice hne_S
  let w_g : (Fin k → Fin m → S i) → EuclideanSpace ℝ (Fin d) := fun g ↦
    localIterate (ℓ i) η m v (q.insertNth x₀ g) q.1
  have hw_const : ∀ x g, localIterate (ℓ i) η m v (e (x, g)) q.1 = w_g g := fun x g ↦ by
    rw [he_apply]
    exact localTrajectory_insertNth_eq (ℓ i) η v q x₀ x g
  have hint_wg : Integrable (fun g ↦ ‖w_g g‖ ^ 2) νr := by
    have hfun : (fun g ↦ ‖w_g g‖ ^ 2) = fun g ↦
        ∫ x, ‖localIterate (ℓ i) η m v (e (x, g)) q.1‖ ^ 2 ∂νs := by
      ext g
      simp_rw [hw_const _ g]
      simp [measureReal_def]
    rw [hfun]
    exact hint_w_prod.integral_prod_right
  have hcoord_meas : ∀ r : Fin m, Measurable (fun x : Fin m → S i ↦ x r) :=
    fun r ↦ measurable_pi_apply r
  have hcoord_ind : iIndepFun (fun (r : Fin m) (x : Fin m → S i) ↦ x r) νs :=
    iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hcoord_law : ∀ r : Fin m, Measure.map (fun x : Fin m → S i ↦ x r) νs = p i :=
    fun r ↦ by simpa [νs] using Measure.pi_map_eval (fun _ : Fin m ↦ p i) r
  have hslice_eq : ∀ g, Integrable (fun x ↦ F (e (x, g))) νs ∧
      (∫ x, F (e (x, g)) ∂νs) = G (e (x₀, g)) := by
    intro g
    have hub := batch_gradient_unbiased hreg i hm_pos hcoord_meas hcoord_law (w_g g)
    have hfun : (fun x ↦ F (e (x, g))) = fun x ↦
        (innerSL ℝ u) (gradient (fun z ↦ batchObjective (ℓ i) m z x) (w_g g)) := by
      ext x
      dsimp only [F]
      rw [hw_const x g, he_apply, Fin.insertNth_apply_same]
      rfl
    rw [hfun]
    refine ⟨(innerSL ℝ u).integrable_comp hub.1, ?_⟩
    rw [(innerSL ℝ u).integral_comp_comm hub.1, hub.2]
    dsimp only [G]
    rw [hw_const x₀ g]
    rfl
  let g₀ : EuclideanSpace ℝ (Fin d) := gradient (localObjective p ℓ i) 0
  have hint_dom : Integrable (fun g ↦
      ‖u‖ * (1 + (σ ^ 2 / bmin) + L * (1 + ‖w_g g‖ ^ 2) + ‖g₀‖)) νr :=
    (((integrable_const (μ := νr) _).add
      (((integrable_const (μ := νr) (1 : ℝ)).add hint_wg).const_mul L)).add
      (integrable_const (μ := νr) _)).const_mul ‖u‖
  have hbound_g : ∀ᵐ g ∂νr,
      (∫ x, ‖F (e (x, g))‖ ∂νs) ≤
        ‖u‖ * (1 + (σ ^ 2 / bmin) + L * (1 + ‖w_g g‖ ^ 2) + ‖g₀‖) := by
    refine Eventually.of_forall fun g ↦ ?_
    have hbv := batch_gradient_variance_le hreg hvar i hbmin hm hcoord_meas hcoord_ind hcoord_law
      (w_g g)
    have hpt : ∀ x : Fin m → S i, ‖F (e (x, g))‖ ≤
        ‖u‖ * (1 + ‖gradient (fun z ↦ batchObjective (ℓ i) m z x) (w_g g) -
          gradient (localObjective p ℓ i) (w_g g)‖ ^ 2 +
          L * (1 + ‖w_g g‖ ^ 2) + ‖g₀‖) := by
      intro x
      have h1 : ‖F (e (x, g))‖ ≤ ‖u‖ * ‖gradient (fun z ↦ batchObjective (ℓ i) m z x) (w_g g)‖ := by
        dsimp only [F]
        rw [hw_const x g, he_apply, Fin.insertNth_apply_same]
        exact norm_inner_le_norm u _
      have h2 : ‖gradient (fun z ↦ batchObjective (ℓ i) m z x) (w_g g)‖ ≤
          ‖gradient (fun z ↦ batchObjective (ℓ i) m z x) (w_g g) -
            gradient (localObjective p ℓ i) (w_g g)‖ +
          ‖gradient (localObjective p ℓ i) (w_g g) - g₀‖ + ‖g₀‖ := by
        set a := gradient (fun z ↦ batchObjective (ℓ i) m z x) (w_g g) -
          gradient (localObjective p ℓ i) (w_g g)
        set b := gradient (localObjective p ℓ i) (w_g g) - g₀
        have heq_g : gradient (fun z ↦ batchObjective (ℓ i) m z x) (w_g g) = (a + b) + g₀ := by
          simp only [a, b, sub_add_sub_cancel, sub_add_cancel]
        rw [heq_g]
        calc
          ‖(a + b) + g₀‖ ≤ ‖a + b‖ + ‖g₀‖ := norm_add_le (a + b) g₀
          _ ≤ (‖a‖ + ‖b‖) + ‖g₀‖ := by
            gcongr
            exact norm_add_le a b
      have h3 : ‖gradient (fun z ↦ batchObjective (ℓ i) m z x) (w_g g) -
          gradient (localObjective p ℓ i) (w_g g)‖ ≤
          1 + ‖gradient (fun z ↦ batchObjective (ℓ i) m z x) (w_g g) -
            gradient (localObjective p ℓ i) (w_g g)‖ ^ 2 :=
        norm_le_one_add_norm_sq _
      have h4 : ‖gradient (localObjective p ℓ i) (w_g g) - g₀‖ ≤ L * (1 + ‖w_g g‖ ^ 2) := by
        have hlip := (hsmooth.2.1 i).lipschitz (w_g g) 0
        rw [sub_zero] at hlip
        exact hlip.trans (mul_le_mul_of_nonneg_left (norm_le_one_add_norm_sq (w_g g)) hsmooth.1.le)
      have hu0 : 0 ≤ ‖u‖ := norm_nonneg u
      nlinarith
    have hint_x1 : Integrable (fun x : Fin m → S i ↦
        (1 : ℝ) + ‖gradient (fun z ↦ batchObjective (ℓ i) m z x) (w_g g) -
          gradient (localObjective p ℓ i) (w_g g)‖ ^ 2) νs :=
      (integrable_const (μ := νs) _).add hbv.1
    have hint_x2 : Integrable (fun x : Fin m → S i ↦
        ((1 : ℝ) + ‖gradient (fun z ↦ batchObjective (ℓ i) m z x) (w_g g) -
          gradient (localObjective p ℓ i) (w_g g)‖ ^ 2) +
          L * (1 + ‖w_g g‖ ^ 2)) νs :=
      hint_x1.add (integrable_const (μ := νs) _)
    have hint_x3 : Integrable (fun x : Fin m → S i ↦
        (((1 : ℝ) + ‖gradient (fun z ↦ batchObjective (ℓ i) m z x) (w_g g) -
          gradient (localObjective p ℓ i) (w_g g)‖ ^ 2) +
          L * (1 + ‖w_g g‖ ^ 2)) + ‖g₀‖) νs :=
      hint_x2.add (integrable_const (μ := νs) _)
    have hint_rhs_x : Integrable (fun x : Fin m → S i ↦
        ‖u‖ * (1 + ‖gradient (fun z ↦ batchObjective (ℓ i) m z x) (w_g g) -
          gradient (localObjective p ℓ i) (w_g g)‖ ^ 2 +
          L * (1 + ‖w_g g‖ ^ 2) + ‖g₀‖)) νs :=
      hint_x3.const_mul ‖u‖
    have hint_x_eq : (∫ x, 1 + ‖gradient (fun z ↦ batchObjective (ℓ i) m z x) (w_g g) -
          gradient (localObjective p ℓ i) (w_g g)‖ ^ 2 +
          L * (1 + ‖w_g g‖ ^ 2) + ‖g₀‖ ∂νs) =
        1 + (∫ x, ‖gradient (fun z ↦ batchObjective (ℓ i) m z x) (w_g g) -
          gradient (localObjective p ℓ i) (w_g g)‖ ^ 2 ∂νs) +
          L * (1 + ‖w_g g‖ ^ 2) + ‖g₀‖ := by
      rw [integral_add hint_x2 (integrable_const (μ := νs) _),
        integral_add hint_x1 (integrable_const (μ := νs) _),
        integral_add (integrable_const (μ := νs) _) hbv.1,
        integral_const, integral_const, integral_const]
      simp [measureReal_def]
    calc
      (∫ x, ‖F (e (x, g))‖ ∂νs)
        ≤ ∫ x, ‖u‖ * (1 + ‖gradient (fun z ↦ batchObjective (ℓ i) m z x) (w_g g) -
            gradient (localObjective p ℓ i) (w_g g)‖ ^ 2 +
            L * (1 + ‖w_g g‖ ^ 2) + ‖g₀‖) ∂νs :=
          integral_mono (hslice_eq g).1.norm hint_rhs_x hpt
      _ = ‖u‖ * (∫ x, 1 + ‖gradient (fun z ↦ batchObjective (ℓ i) m z x) (w_g g) -
            gradient (localObjective p ℓ i) (w_g g)‖ ^ 2 +
            L * (1 + ‖w_g g‖ ^ 2) + ‖g₀‖ ∂νs) :=
          integral_const_mul _ _
      _ = ‖u‖ * (1 + (∫ x, ‖gradient (fun z ↦ batchObjective (ℓ i) m z x) (w_g g) -
            gradient (localObjective p ℓ i) (w_g g)‖ ^ 2 ∂νs) +
            L * (1 + ‖w_g g‖ ^ 2) + ‖g₀‖) := by
          rw [hint_x_eq]
      _ ≤ ‖u‖ * (1 + (σ ^ 2 / bmin) + L * (1 + ‖w_g g‖ ^ 2) + ‖g₀‖) := by
          gcongr
          exact hbv.2.2
  have hint_F_prod : Integrable (F ∘ e) (νs.prod νr) := by
    have hFe_aesm : AEStronglyMeasurable (F ∘ e) (νs.prod νr) :=
      (hF_meas.comp e.measurable).aestronglyMeasurable
    have hFe_swap_aesm :
        AEStronglyMeasurable (fun z : (Fin k → Fin m → S i) × (Fin m → S i) ↦
          ‖F (e (z.2, z.1))‖) (νr.prod νs) :=
      (hF_meas.comp
        (e.measurable.comp (measurable_snd.prodMk measurable_fst))).norm.aestronglyMeasurable
    rw [integrable_prod_iff' hFe_aesm]
    refine ⟨Eventually.of_forall fun g ↦ (hslice_eq g).1, ?_⟩
    refine hint_dom.mono' hFe_swap_aesm.integral_prod_right'
      (hbound_g.mono fun g hg ↦ by
        change ‖∫ x, ‖F (e (x, g))‖ ∂νs‖ ≤ _
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        exact hg)
  have hint_G_prod : Integrable (G ∘ e) (νs.prod νr) := by
    have hGe : (G ∘ e) = fun z : (Fin m → S i) × (Fin k → Fin m → S i) ↦ G (e (x₀, z.2)) := by
      ext ⟨x, g⟩
      dsimp only [Function.comp_apply, G]
      rw [hw_const x g, hw_const x₀ g]
    rw [hGe]
    have hint_Gx : Integrable (fun g ↦ G (e (x₀, g))) νr := by
      have heq_int : (fun g ↦ G (e (x₀, g))) = fun g ↦ ∫ x, F (e (x, g)) ∂νs :=
        funext fun g ↦ (hslice_eq g).2.symm
      rw [heq_int]
      exact hint_F_prod.integral_prod_right
    exact hint_Gx.comp_snd (μ := νs)
  have hint_F : Integrable F (batchMeasure (p i) (k + 1) m) :=
    (hem.integrable_comp_emb e.measurableEmbedding).mp hint_F_prod
  refine ⟨hint_F, ?_⟩
  change (∫ y : Fin (k + 1) → Fin m → S i, F y ∂(batchMeasure (p i) (k + 1) m)) =
    ∫ y : Fin (k + 1) → Fin m → S i, G y ∂(batchMeasure (p i) (k + 1) m)
  rw [← hem.integral_comp' F, ← hem.integral_comp' G]
  change (∫ z : (Fin m → S i) × (Fin k → Fin m → S i), (F ∘ e) z ∂(νs.prod νr)) =
    ∫ z : (Fin m → S i) × (Fin k → Fin m → S i), (G ∘ e) z ∂(νs.prod νr)
  rw [integral_prod_symm (F ∘ e) hint_F_prod,
    integral_prod_symm (G ∘ e) hint_G_prod]
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  change (∫ x, F (e (x, g)) ∂νs) = ∫ x, G (e (x, g)) ∂νs
  rw [(hslice_eq g).2]
  have hconst_x : (fun x : Fin m → S i ↦ G (e (x, g))) = fun _ ↦ G (e (x₀, g)) :=
    funext fun x ↦ by
      dsimp only [G]
      rw [hw_const x g, hw_const x₀ g]
  rw [hconst_x, integral_const]
  simp [measureReal_def]

end TrajectoryFubini

end Papers.arxiv_2210_01161
