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

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2210_01161.Algorithm
public import Papers.arxiv_2210_01161.Convergence

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Canonical Product Probability Space and Unbounded-Gradient FedBuff Witness

Constructs a canonical infinite-product probability space (`CanonicalFedBuffSpace` equipped with
`canonicalFedBuffMeasure`) supporting i.i.d. uniform client arrivals, i.i.d. mini-batch draws, and
a causal 1-step stale delay process (`causalFedBuffDelay`) satisfying `BoundedStaleness` and
`IndependentFedBuffSampling`. Instantiates Theorem `1` (`fedBuff_convergence`), Remark `1`
(`fedBuff_convergence_of_general_server_stepsize`), and Remark `2`
(`fedBuff_convergence_of_uniform_heterogeneity`) on a concrete 2-client stochastic quadratic
objective with unbounded gradients, positive population heterogeneity (`γ = 1`), positive
stochastic gradient variance (`σ = 1`), buffer size `K = 2`, mini-batch size `b = 2`, and genuine
asynchronous staleness (`τ = 1`).

## Main declarations

- `Papers.arxiv_2210_01161.uniformFinPMF`: uniform probability mass function on `Fin n`.
- `Papers.arxiv_2210_01161.CanonicalFedBuffSpace`,
  `Papers.arxiv_2210_01161.canonicalFedBuffMeasure`: canonical product probability space for
  FedBuff trajectories.
- `Papers.arxiv_2210_01161.boundedStaleness_canonicalFedBuff`,
  `Papers.arxiv_2210_01161.independentFedBuffSampling_canonicalFedBuff`: verification of
  Assumptions `1` and `3`–`4` sampling laws on `CanonicalFedBuffSpace`.
- `Papers.arxiv_2210_01161.twoClientLoss`,
  `Papers.arxiv_2210_01161.unbounded_localGradient_twoClientLoss`,
  `Papers.arxiv_2210_01161.twoClient_fedBuff_convergence`: concrete non-degenerate instantiation
  of Theorem `1` and Remarks `1`–`2` with unbounded gradients.

## Source correspondence

- Joint non-vacuity and intended-domain instantiation of Theorem `1`,
  Remark `1`, and Remark `2` in Section `2` of Toghani and Uribe (*Unbounded Gradients in
  Federated Learning with Buffered Asynchronous Aggregation*, `arXiv:2210.01161v1`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Topology ENNReal

namespace Papers.arxiv_2210_01161

section CanonicalSpace

universe u

/-- Uniform probability mass function on `Fin n` for `0 < n`. -/
noncomputable def uniformFinPMF (n : ℕ) (hn : 0 < n) : PMF (Fin n) :=
  PMF.ofFintype (fun _ : Fin n ↦ (n : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n))

/-- Pointwise mass of `uniformFinPMF`. -/
@[simp]
theorem uniformFinPMF_apply (n : ℕ) (hn : 0 < n) (i : Fin n) :
    uniformFinPMF n hn i = (n : ℝ≥0∞)⁻¹ := rfl

/-- Coordinate index type for the canonical FedBuff infinite-product probability space. -/
abbrev CanonicalFedBuffIdx (n Q K : ℕ) (b : Fin n → ℕ) : Type :=
  (ℕ × Fin K) ⊕ (ℕ × Σ i : Fin n, Fin Q × Fin (b i))

/-- Coordinate sample type at index `α` of `CanonicalFedBuffIdx`. -/
@[reducible]
def CanonicalFedBuffCoord {n Q K : ℕ} (b : Fin n → ℕ) (S : Fin n → Type u) :
    CanonicalFedBuffIdx n Q K b → Type u
  | Sum.inl _ => ULift.{u} (Fin n)
  | Sum.inr idx => S idx.2.1

/-- Measurable space instance on each coordinate of `CanonicalFedBuffIdx`. -/
instance measurableSpace_canonicalFedBuffCoord {n Q K : ℕ} (b : Fin n → ℕ)
    (S : Fin n → Type u) [∀ i, MeasurableSpace (S i)] :
    ∀ α : CanonicalFedBuffIdx n Q K b, MeasurableSpace (CanonicalFedBuffCoord b S α)
  | Sum.inl _ => inferInstance
  | Sum.inr _ => inferInstance

/-- Canonical infinite-product sample space for FedBuff client arrivals and mini-batch draws. -/
abbrev CanonicalFedBuffSpace (n Q K : ℕ) (b : Fin n → ℕ) (S : Fin n → Type u) : Type u :=
  ∀ α : CanonicalFedBuffIdx n Q K b, CanonicalFedBuffCoord b S α

/-- Coordinate probability measures on `CanonicalFedBuffIdx`: uniform on `ULift (Fin n)` for
client arrivals and `p i` for client `i`'s stochastic samples. -/
noncomputable def canonicalCoordMeasure {n Q K : ℕ} (hn : 0 < n) (b : Fin n → ℕ)
    {S : Fin n → Type u} [∀ i, MeasurableSpace (S i)] (p : ∀ i, Measure (S i)) :
    ∀ α : CanonicalFedBuffIdx n Q K b, Measure (CanonicalFedBuffCoord b S α)
  | Sum.inl _ => ((uniformFinPMF n hn).map ULift.up).toMeasure
  | Sum.inr idx => p idx.2.1

/-- Probability measure instance on each coordinate of `canonicalCoordMeasure`. -/
instance isProbabilityMeasure_canonicalCoordMeasure {n Q K : ℕ} (hn : 0 < n) (b : Fin n → ℕ)
    {S : Fin n → Type u} [∀ i, MeasurableSpace (S i)] (p : ∀ i, Measure (S i))
    [∀ i, IsProbabilityMeasure (p i)] :
    ∀ α : CanonicalFedBuffIdx n Q K b, IsProbabilityMeasure (canonicalCoordMeasure hn b p α) := by
  intro α
  cases α with
  | inl _ =>
    dsimp only [canonicalCoordMeasure]
    infer_instance
  | inr _ =>
    dsimp only [canonicalCoordMeasure]
    infer_instance

/-- Canonical infinite-product probability measure for FedBuff trajectories. -/
noncomputable def canonicalFedBuffMeasure {n : ℕ} (Q K : ℕ) (hn : 0 < n) (b : Fin n → ℕ)
    {S : Fin n → Type u} [∀ i, MeasurableSpace (S i)] (p : ∀ i, Measure (S i)) :
    Measure (CanonicalFedBuffSpace n Q K b S) :=
  Measure.infinitePi (canonicalCoordMeasure hn b p)

/-- Probability measure instance on `canonicalFedBuffMeasure`. -/
instance isProbabilityMeasure_canonicalFedBuffMeasure {n : ℕ} (Q K : ℕ) (hn : 0 < n)
    (b : Fin n → ℕ) {S : Fin n → Type u} [∀ i, MeasurableSpace (S i)] (p : ∀ i, Measure (S i))
    [∀ i, IsProbabilityMeasure (p i)] :
    IsProbabilityMeasure (canonicalFedBuffMeasure Q K hn b p) := by
  dsimp only [canonicalFedBuffMeasure]
  infer_instance

/-- Canonical client-selection process on `CanonicalFedBuffSpace`. -/
def canonicalClientSel (n Q K : ℕ) (b : Fin n → ℕ) (S : Fin n → Type u)
    (t : ℕ) (k : Fin K) (ω : CanonicalFedBuffSpace n Q K b S) : Fin n :=
  (ω (Sum.inl (t, k))).down

/-- Canonical mini-batch sample process on `CanonicalFedBuffSpace`. -/
def canonicalBatches (n Q K : ℕ) (b : Fin n → ℕ) (S : Fin n → Type u)
    (s : ℕ) (i : Fin n) (q : Fin Q) (r : Fin (b i)) (ω : CanonicalFedBuffSpace n Q K b S) :
    S i :=
  ω (Sum.inr (s, ⟨i, q, r⟩))

/-- Causal asynchronous download-timestamp process with maximum staleness `1`: client `i` holds
timestamp `t` at round `t` if it uploaded during round `t - 1`, and timestamp `t - 1` otherwise.
-/
def causalFedBuffDelay {n K : ℕ} {Ω : Type*} (clientSel : ℕ → Fin K → Ω → Fin n) :
    ℕ → Fin n → Ω → ℕ
  | 0, _, _ => 0
  | t + 1, i, ω => if ∃ k : Fin K, clientSel t k ω = i then t + 1 else t

private lemma measurable_causalFedBuffDelay {n K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {clientSel : ℕ → Fin K → Ω → Fin n} (hcs : ∀ t k, Measurable (clientSel t k))
    (t : ℕ) (i : Fin n) :
    Measurable (causalFedBuffDelay clientSel t i) := by
  cases t with
  | zero => exact measurable_const
  | succ t =>
    have hset : MeasurableSet {ω | ∃ k : Fin K, clientSel t k ω = i} := by
      have heq : {ω | ∃ k : Fin K, clientSel t k ω = i} =
          ⋃ k : Fin K, clientSel t k ⁻¹' {i} := by
        ext ω
        simp
      rw [heq]
      exact MeasurableSet.iUnion fun k ↦ (hcs t k) (measurableSet_singleton i)
    exact Measurable.ite hset measurable_const measurable_const

/-- The canonical process `(canonicalClientSel, causalFedBuffDelay)` satisfies
`BoundedStaleness` with maximum delay bound `τ = 1`. -/
theorem boundedStaleness_canonicalFedBuff {n : ℕ} (Q K : ℕ) (hn : 0 < n) (b : Fin n → ℕ)
    {S : Fin n → Type u} [∀ i, MeasurableSpace (S i)] (p : ∀ i, Measure (S i))
    [∀ i, IsProbabilityMeasure (p i)] :
    BoundedStaleness (canonicalFedBuffMeasure Q K hn b p) 1
      (canonicalClientSel n Q K b S) (causalFedBuffDelay (canonicalClientSel n Q K b S)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t i ω
    cases t with
    | zero => simp [causalFedBuffDelay]
    | succ t =>
      dsimp only [causalFedBuffDelay]
      split_ifs <;> omega
  · intro t i ω
    cases t with
    | zero => simp [causalFedBuffDelay]
    | succ t =>
      dsimp only [causalFedBuffDelay]
      split_ifs <;> omega
  · intro t k i
    have hev : {ω : CanonicalFedBuffSpace n Q K b S |
        canonicalClientSel n Q K b S t k ω = i} =
        (fun ω : CanonicalFedBuffSpace n Q K b S ↦ ω (Sum.inl (t, k))) ⁻¹'
          ({ULift.up i} : Set (CanonicalFedBuffCoord b S (Sum.inl (t, k)))) := by
      ext ω
      exact ⟨fun h ↦ ULift.ext h, fun h ↦ congrArg ULift.down h⟩
    have hmap : Measure.map (fun ω : CanonicalFedBuffSpace n Q K b S ↦ ω (Sum.inl (t, k)))
        (canonicalFedBuffMeasure Q K hn b p) =
        ((uniformFinPMF n hn).map ULift.up).toMeasure :=
      Measure.infinitePi_map_eval (canonicalCoordMeasure hn b p) (Sum.inl (t, k))
    rw [hev, ← Measure.map_apply (measurable_pi_apply (Sum.inl (t, k)))
      (measurableSet_singleton (ULift.up i)), hmap]
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.map_apply]
    simp only [ULift.up_inj, uniformFinPMF_apply]
    rw [tsum_eq_single i (fun j hj ↦ by simp [hj.symm])]
    simp
  · intro r t k i ω hrt hsel
    obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
    have hle_r : causalFedBuffDelay (canonicalClientSel n Q K b S) r i ω ≤ r := by
      cases r with
      | zero => simp [causalFedBuffDelay]
      | succ r' =>
        dsimp only [causalFedBuffDelay]
        split_ifs <;> omega
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hrt) with rfl | hrm
    · have hex : ∃ k' : Fin K, canonicalClientSel n Q K b S r k' ω = i := ⟨k, hsel⟩
      have hstep : causalFedBuffDelay (canonicalClientSel n Q K b S) (r + 1) i ω = r + 1 := by
        dsimp only [causalFedBuffDelay]
        split_ifs; simp_all
      omega
    · have hge_m : m ≤ causalFedBuffDelay (canonicalClientSel n Q K b S) (m + 1) i ω := by
        dsimp only [causalFedBuffDelay]
        split_ifs <;> omega
      omega

/-- The canonical process `(canonicalClientSel, causalFedBuffDelay, canonicalBatches)` satisfies
`IndependentFedBuffSampling`. -/
theorem independentFedBuffSampling_canonicalFedBuff {n : ℕ} (Q K : ℕ) (hn : 0 < n)
    (b : Fin n → ℕ) {S : Fin n → Type u} [∀ i, MeasurableSpace (S i)] (p : ∀ i, Measure (S i))
    [∀ i, IsProbabilityMeasure (p i)] :
    IndependentFedBuffSampling p (canonicalFedBuffMeasure Q K hn b p) b
      (canonicalClientSel n Q K b S) (causalFedBuffDelay (canonicalClientSel n Q K b S))
      (canonicalBatches n Q K b S) := by
  let μ := canonicalFedBuffMeasure Q K hn b p
  let cs := canonicalClientSel n Q K b S
  let del := causalFedBuffDelay cs
  let bat := canonicalBatches n Q K b S
  have hcs_meas : ∀ t k, Measurable (cs t k) := fun t k ↦
    measurable_down.comp (measurable_pi_apply (Sum.inl (t, k)))
  have hdel_meas : ∀ t i, Measurable (del t i) := measurable_causalFedBuffDelay hcs_meas
  have hbat_meas : ∀ s i q r, Measurable (bat s i q r) := fun s i q r ↦
    measurable_pi_apply ((Sum.inr (s, ⟨i, q, r⟩)) : CanonicalFedBuffIdx n Q K b)
  have hcoord_meas : ∀ α : CanonicalFedBuffIdx n Q K b,
      Measurable (fun ω : CanonicalFedBuffSpace n Q K b S ↦ ω α) :=
    fun α ↦ measurable_pi_apply α
  have hind_all : iIndepFun (fun α (ω : CanonicalFedBuffSpace n Q K b S) ↦ ω α) μ :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  refine ⟨hcs_meas, hdel_meas, hbat_meas, ?_, ?_, ?_, ?_⟩
  · refine hind_all.precomp ?_
    rintro ⟨s₁, i₁, q₁, r₁⟩ ⟨s₂, i₂, q₂, r₂⟩ h
    simp only [Sum.inr.injEq, Prod.mk.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, rfl, h1⟩ := h
    rw [heq_eq_eq] at h1
    cases h1
    rfl
  · intro s i q r
    exact Measure.infinitePi_map_eval (canonicalCoordMeasure hn b p) (Sum.inr (s, ⟨i, q, r⟩))
  · have hdisj_lr : Disjoint
        (Set.range (Sum.inl : ℕ × Fin K → CanonicalFedBuffIdx n Q K b))
        (Set.range (Sum.inr :
          (ℕ × Σ i : Fin n, Fin Q × Fin (b i)) → CanonicalFedBuffIdx n Q K b)) := by
      rw [Set.disjoint_iff_forall_ne]
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
      cases h
    have hind_lr := hind_all.indepFun_set (Set.range Sum.inl) (Set.range Sum.inr)
      hdisj_lr hcoord_meas
    let selOf : (∀ α : Set.range (Sum.inl : ℕ × Fin K → CanonicalFedBuffIdx n Q K b),
        CanonicalFedBuffCoord b S α.1) → ℕ → Fin K → Fin n :=
      fun f t k ↦ (f ⟨Sum.inl (t, k), ⟨(t, k), rfl⟩⟩).down
    let delOf : (∀ α : Set.range (Sum.inl : ℕ × Fin K → CanonicalFedBuffIdx n Q K b),
        CanonicalFedBuffCoord b S α.1) → ℕ → Fin n → ℕ
      | _, 0, _ => 0
      | f, t + 1, i => if ∃ k : Fin K, selOf f t k = i then t + 1 else t
    let φ : (∀ α : Set.range (Sum.inl : ℕ × Fin K → CanonicalFedBuffIdx n Q K b),
        CanonicalFedBuffCoord b S α.1) → (ℕ → Fin K → Fin n) × (ℕ → Fin n → ℕ) :=
      fun f ↦ (selOf f, delOf f)
    let ψ : (∀ α : Set.range (Sum.inr :
        (ℕ × Σ i : Fin n, Fin Q × Fin (b i)) → CanonicalFedBuffIdx n Q K b),
        CanonicalFedBuffCoord b S α.1) →
        ∀ idx : ℕ × Σ i : Fin n, Fin Q × Fin (b i), S idx.2.1 :=
      fun f idx ↦ f (⟨Sum.inr idx, ⟨idx, rfl⟩⟩ : Set.range
        (Sum.inr : (ℕ × Σ i : Fin n, Fin Q × Fin (b i)) → CanonicalFedBuffIdx n Q K b))
    have hselOf : Measurable selOf :=
      Measurable.of_eval fun t ↦ Measurable.of_eval fun k ↦
        measurable_down.comp (measurable_pi_apply (⟨Sum.inl (t, k), ⟨(t, k), rfl⟩⟩ :
          Set.range (Sum.inl : ℕ × Fin K → CanonicalFedBuffIdx n Q K b)))
    have hdelOf : Measurable delOf := by
      refine Measurable.of_eval fun t ↦ Measurable.of_eval fun i ↦ ?_
      cases t with
      | zero => exact measurable_const
      | succ t =>
        have hset : MeasurableSet {f | ∃ k : Fin K, selOf f t k = i} := by
          have heq : {f | ∃ k : Fin K, selOf f t k = i} =
              ⋃ k : Fin K, (fun f ↦ selOf f t k) ⁻¹' {i} := by
            ext f
            simp
          rw [heq]
          refine MeasurableSet.iUnion fun k ↦ ?_
          have htk : Measurable (fun f ↦ selOf f t k) :=
            measurable_down.comp (measurable_pi_apply (⟨Sum.inl (t, k), ⟨(t, k), rfl⟩⟩ :
              Set.range (Sum.inl : ℕ × Fin K → CanonicalFedBuffIdx n Q K b)))
          exact htk (measurableSet_singleton i)
        exact Measurable.ite hset measurable_const measurable_const
    have hφ : Measurable φ := hselOf.prodMk hdelOf
    have hψ : Measurable ψ := Measurable.of_eval fun idx ↦
      measurable_pi_apply (⟨Sum.inr idx, ⟨idx, rfl⟩⟩ : Set.range
        (Sum.inr : (ℕ × Σ i : Fin n, Fin Q × Fin (b i)) → CanonicalFedBuffIdx n Q K b))
    have hcomp_l : φ ∘ (fun ω (α : Set.range Sum.inl) ↦ ω α.1) =
        fun ω ↦ (fun t k ↦ cs t k ω, fun t i ↦ del t i ω) := by
      ext ω
      · rfl
      · rename_i t i
        induction t with
        | zero => rfl
        | succ t _ => rfl
    have hcomp_r : ψ ∘ (fun ω (α : Set.range Sum.inr) ↦ ω α.1) =
        fun ω (idx : ℕ × Σ i : Fin n, Fin Q × Fin (b i)) ↦
          bat idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 ω := rfl
    rw [← hcomp_l, ← hcomp_r]
    exact hind_lr.comp hφ hψ
  · intro t k
    let S_cur : Set (CanonicalFedBuffIdx n Q K b) := {Sum.inl (t, k)}
    let S_past : Set (CanonicalFedBuffIdx n Q K b) :=
      {α | (∃ r < t, ∃ k', α = Sum.inl (r, k')) ∨ (∃ idx, α = Sum.inr idx)}
    have hdisj : Disjoint S_cur S_past := by
      rw [Set.disjoint_singleton_left]
      rintro (⟨r, hr, k', h⟩ | ⟨idx, h⟩)
      · cases h
        omega
      · cases h
    have hind_cp := hind_all.indepFun_set S_cur S_past hdisj hcoord_meas
    let φ₁ : (∀ α : S_cur, CanonicalFedBuffCoord b S α.1) → Fin n :=
      fun f ↦ (f ⟨Sum.inl (t, k), rfl⟩).down
    let csPast : (∀ α : S_past, CanonicalFedBuffCoord b S α.1) → Fin t → Fin K → Fin n :=
      fun f r k' ↦ (f ⟨Sum.inl (r.1, k'), Or.inl ⟨r.1, r.2, k', rfl⟩⟩).down
    let delPast : (∀ α : S_past, CanonicalFedBuffCoord b S α.1) → Fin (t + 1) → Fin n → ℕ
      | _, ⟨0, _⟩, _ => 0
      | f, ⟨m + 1, hm⟩, i =>
        if ∃ k' : Fin K,
            (f ⟨Sum.inl (m, k'), Or.inl ⟨m, Nat.succ_lt_succ_iff.mp hm, k', rfl⟩⟩).down = i
        then m + 1 else m
    let batPast : (∀ α : S_past, CanonicalFedBuffCoord b S α.1) →
        Fin (t + 1) → ∀ i : Fin n, Fin Q → Fin (b i) → S i :=
      fun f s i q r ↦ f ⟨Sum.inr (s.1, ⟨i, q, r⟩), Or.inr ⟨_, rfl⟩⟩
    let ψ₁ : (∀ α : S_past, CanonicalFedBuffCoord b S α.1) →
        (Fin t → Fin K → Fin n) × (Fin (t + 1) → Fin n → ℕ) ×
          (Fin (t + 1) → ∀ i : Fin n, Fin Q → Fin (b i) → S i) :=
      fun f ↦ (csPast f, delPast f, batPast f)
    have hφ₁ : Measurable φ₁ :=
      measurable_down.comp (measurable_pi_apply (⟨Sum.inl (t, k), rfl⟩ : S_cur))
    have hcsPast : Measurable csPast :=
      Measurable.of_eval fun r ↦ Measurable.of_eval fun k' ↦
        measurable_down.comp (measurable_pi_apply
          (⟨Sum.inl (r.1, k'), Or.inl ⟨r.1, r.2, k', rfl⟩⟩ : S_past))
    have hdelPast : Measurable delPast := by
      refine Measurable.of_eval fun r ↦ Measurable.of_eval fun i ↦ ?_
      rcases r with ⟨_ | m, hm⟩
      · exact measurable_const
      · have hset : MeasurableSet {f : ∀ α : S_past, CanonicalFedBuffCoord b S α.1 |
            ∃ k' : Fin K, (f ⟨Sum.inl (m, k'),
              Or.inl ⟨m, Nat.succ_lt_succ_iff.mp hm, k', rfl⟩⟩).down = i} := by
          have heq : {f : ∀ α : S_past, CanonicalFedBuffCoord b S α.1 |
              ∃ k' : Fin K, (f ⟨Sum.inl (m, k'),
                Or.inl ⟨m, Nat.succ_lt_succ_iff.mp hm, k', rfl⟩⟩).down = i} =
              ⋃ k' : Fin K, (fun f : ∀ α : S_past, CanonicalFedBuffCoord b S α.1 ↦
                (f ⟨Sum.inl (m, k'),
                  Or.inl ⟨m, Nat.succ_lt_succ_iff.mp hm, k', rfl⟩⟩).down) ⁻¹' {i} := by
            ext f
            simp
          rw [heq]
          exact MeasurableSet.iUnion fun k' ↦
            (measurable_down.comp
              (measurable_pi_apply (⟨Sum.inl (m, k'),
                Or.inl ⟨m, Nat.succ_lt_succ_iff.mp hm, k', rfl⟩⟩ : S_past)))
              (measurableSet_singleton i)
        exact Measurable.ite hset measurable_const measurable_const
    have hbatPast : Measurable batPast :=
      Measurable.of_eval fun s ↦ Measurable.of_eval fun i ↦
        Measurable.of_eval fun q ↦ Measurable.of_eval fun r ↦
          measurable_pi_apply (⟨Sum.inr (s.1, ⟨i, q, r⟩), Or.inr ⟨_, rfl⟩⟩ : S_past)
    have hψ₁ : Measurable ψ₁ := hcsPast.prodMk (hdelPast.prodMk hbatPast)
    have hcomp_l : φ₁ ∘ (fun ω (α : S_cur) ↦ ω α.1) = cs t k := rfl
    have hcomp_r : ψ₁ ∘ (fun ω (α : S_past) ↦ ω α.1) =
        fun ω ↦ (fun r : Fin t ↦ fun k' ↦ cs r.1 k' ω,
          fun r : Fin (t + 1) ↦ fun i ↦ del r.1 i ω,
          fun s : Fin (t + 1) ↦ fun i q r ↦ bat s.1 i q r ω) := by
      ext ω
      · rfl
      · rename_i r i
        rcases r with ⟨_ | m, hm⟩ <;> rfl
      · rfl
    change IndepFun (cs t k)
      (fun ω ↦ (fun r : Fin t ↦ fun k' ↦ cs r.1 k' ω,
        fun r : Fin (t + 1) ↦ fun i ↦ del r.1 i ω,
        fun s : Fin (t + 1) ↦ fun i q r ↦ bat s.1 i q r ω)) μ
    rw [← hcomp_l, ← hcomp_r]
    exact hind_cp.comp hφ₁ hψ₁

/-- Genuine nonzero asynchronous staleness witness on `CanonicalFedBuffSpace`: whenever `2 ≤ n`
and each sample space `S i` is nonempty, there exists an execution `ω` whose round-`1` delay for
client `1` satisfies `1 - delay 1 1 ω = 1`. -/
theorem exists_strictly_stale_canonicalFedBuff {n Q K : ℕ} (hn2 : 2 ≤ n) (b : Fin n → ℕ)
    {S : Fin n → Type u} (hne : ∀ i, Nonempty (S i)) :
    ∃ ω : CanonicalFedBuffSpace n Q K b S,
      1 - causalFedBuffDelay (canonicalClientSel n Q K b S) 1 ⟨1, hn2⟩ ω = 1 := by
  have hn : 0 < n := by omega
  let ω : CanonicalFedBuffSpace n Q K b S
    | Sum.inl _ => ULift.up ⟨0, hn⟩
    | Sum.inr idx => (hne idx.2.1).some
  refine ⟨ω, ?_⟩
  have hno : ¬ ∃ k : Fin K, canonicalClientSel n Q K b S 0 k ω = ⟨1, hn2⟩ := by
    rintro ⟨k, hk⟩
    have h01 : (⟨0, hn⟩ : Fin n) = ⟨1, hn2⟩ := hk
    exact absurd (Fin.mk.inj h01) (by decide)
  dsimp only [causalFedBuffDelay]
  split_ifs; simp_all

end CanonicalSpace

section TwoClientWitness

/-- Target center `1` for client `0` and `-1` for client `1` in the 2-client witness. -/
def twoClientCenter (i : Fin 2) : ℝ := if i.1 = 0 then 1 else -1

/-- Symmetric Rademacher noise sign `+1` (`ξ = 0`) or `-1` (`ξ = 1`). -/
def rademacherSign (ξ : Fin 2) : ℝ := if ξ.1 = 0 then 1 else -1

/-- Concrete 2-client stochastic quadratic loss with unbounded gradients, heterogeneity `γ = 1`,
and stochastic gradient variance `σ = 1`:
`ℓ_i(w, ξ) = (1 / 2) * (w_0 - c_i)^2 + sign(ξ) * w_0` where `c_0 = 1, c_1 = -1`. -/
noncomputable def twoClientLoss (i : Fin 2) (w : EuclideanSpace ℝ (Fin 1)) (ξ : Fin 2) : ℝ :=
  (1 / 2 : ℝ) * (w 0 - twoClientCenter i) ^ 2 + rademacherSign ξ * w 0

/-- Uniform Rademacher data distribution on `Fin 2` for each client in the 2-client witness. -/
noncomputable def twoClientMeasure : Fin 2 → Measure (Fin 2) :=
  fun _ ↦ (uniformFinPMF 2 (by decide)).toMeasure

/-- Probability measure instance on `twoClientMeasure i`. -/
instance isProbabilityMeasure_twoClientMeasure (i : Fin 2) :
    IsProbabilityMeasure (twoClientMeasure i) := by
  dsimp only [twoClientMeasure]
  infer_instance

/-- Standard basis vector `e_0` in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def unitVec1 : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.basisFun (Fin 1) ℝ 0

private lemma unitVec1_apply (c : ℝ) : (c • unitVec1) 0 = c := by
  simp [unitVec1]

private lemma norm_unitVec1 : ‖unitVec1‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.norm_eq_one 0

private lemma inner_unitVec1 (v : EuclideanSpace ℝ (Fin 1)) : ⟪unitVec1, v⟫_ℝ = v 0 := by
  rw [unitVec1, ← OrthonormalBasis.repr_apply_apply, EuclideanSpace.basisFun_repr]

private lemma hasFDerivAt_coord0 (w : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0)
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) w :=
  (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt

/-- Exact Fréchet/gradient derivative of `twoClientLoss i · ξ` at any `w`. -/
theorem hasGradientAt_twoClientLoss (i : Fin 2) (w : EuclideanSpace ℝ (Fin 1)) (ξ : Fin 2) :
    HasGradientAt (fun u ↦ twoClientLoss i u ξ)
      ((w 0 - twoClientCenter i + rademacherSign ξ) • unitVec1) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have h1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0 - twoClientCenter i) p0 w :=
    (hasFDerivAt_coord0 w).sub_const (twoClientCenter i)
  have h2 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) ↦ (u 0 - twoClientCenter i) ^ 2)
      (((2 : ℕ) • (w 0 - twoClientCenter i) ^ (2 - 1)) • p0) w :=
    h1.pow 2
  have h3 : HasFDerivAt
      (fun u : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (u 0 - twoClientCenter i) ^ 2)
      ((1 / 2 : ℝ) • (((2 : ℕ) • (w 0 - twoClientCenter i) ^ (2 - 1)) • p0)) w :=
    h2.const_smul (1 / 2 : ℝ)
  have h4 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) ↦ rademacherSign ξ * u 0)
      (rademacherSign ξ • p0) w :=
    (hasFDerivAt_coord0 w).const_smul (rademacherSign ξ)
  have h5 := h3.add h4
  have hlin : (1 / 2 : ℝ) • (((2 : ℕ) • (w 0 - twoClientCenter i) ^ (2 - 1)) • p0) +
      rademacherSign ξ • p0 =
      innerSL ℝ ((w 0 - twoClientCenter i + rademacherSign ξ) • unitVec1) := by
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one, innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real,
      inner_unitVec1]
    have hp0 : p0 v = v 0 := rfl
    rw [hp0]
    ring
  rw [hlin] at h5
  exact h5

/-- Closed-form local objective `f_i(w) = (1 / 2) * (w_0 - c_i)^2` for `twoClientLoss`. -/
theorem localObjective_twoClientLoss (i : Fin 2) (w : EuclideanSpace ℝ (Fin 1)) :
    localObjective twoClientMeasure twoClientLoss i w =
      (1 / 2 : ℝ) * (w 0 - twoClientCenter i) ^ 2 := by
  rw [localObjective_apply]
  dsimp only [twoClientMeasure]
  rw [PMF.integral_eq_sum, Fin.sum_univ_two]
  simp only [uniformFinPMF_apply, smul_eq_mul, twoClientLoss, rademacherSign,
    Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero]
  norm_num
  ring

private lemma hasGradientAt_localObjective_twoClientLoss
    (i : Fin 2) (w : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (localObjective twoClientMeasure twoClientLoss i)
      ((w 0 - twoClientCenter i) • unitVec1) w := by
  have hfun : localObjective twoClientMeasure twoClientLoss i =
      fun u ↦ (1 / 2 : ℝ) * (u 0 - twoClientCenter i) ^ 2 :=
    funext (localObjective_twoClientLoss i)
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have h3 : HasFDerivAt
      (fun u : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (u 0 - twoClientCenter i) ^ 2)
      ((1 / 2 : ℝ) • (((2 : ℕ) • (w 0 - twoClientCenter i) ^ (2 - 1)) • p0)) w :=
    (((hasFDerivAt_coord0 w).sub_const (twoClientCenter i)).pow 2).const_smul (1 / 2 : ℝ)
  have hlin : (1 / 2 : ℝ) • (((2 : ℕ) • (w 0 - twoClientCenter i) ^ (2 - 1)) • p0) =
      innerSL ℝ ((w 0 - twoClientCenter i) • unitVec1) := by
    ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one,
      pow_one, innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real, inner_unitVec1]
    have hp0 : p0 v = v 0 := rfl
    rw [hp0]
    ring
  rw [hlin] at h3
  exact h3

/-- Closed-form gradient `∇ f_i(w) = (w_0 - c_i) • e_0` for `twoClientLoss`. -/
theorem gradient_localObjective_twoClientLoss (i : Fin 2) (w : EuclideanSpace ℝ (Fin 1)) :
    gradient (localObjective twoClientMeasure twoClientLoss i) w =
      (w 0 - twoClientCenter i) • unitVec1 :=
  (hasGradientAt_localObjective_twoClientLoss i w).gradient

/-- Closed-form global objective `f(w) = (1 / 2) * w_0^2 + 1 / 2` for `twoClientLoss`. -/
theorem globalObjective_twoClientLoss (w : EuclideanSpace ℝ (Fin 1)) :
    globalObjective 2 twoClientMeasure twoClientLoss w =
      (1 / 2 : ℝ) * (w 0) ^ 2 + (1 / 2 : ℝ) := by
  rw [globalObjective_apply, Fin.sum_univ_two, localObjective_twoClientLoss 0 w,
    localObjective_twoClientLoss 1 w]
  simp only [twoClientCenter, Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero]
  ring

/-- Closed-form global gradient `∇ f(w) = w_0 • e_0` for `twoClientLoss`. -/
theorem gradient_globalObjective_twoClientLoss (w : EuclideanSpace ℝ (Fin 1)) :
    gradient (globalObjective 2 twoClientMeasure twoClientLoss) w = (w 0) • unitVec1 := by
  have hdiff : ∀ i w, DifferentiableAt ℝ (localObjective twoClientMeasure twoClientLoss i) w :=
    fun i w ↦ (hasGradientAt_localObjective_twoClientLoss i w).differentiableAt
  rw [gradient_globalObjective_eq 2 twoClientMeasure twoClientLoss hdiff w, Fin.sum_univ_two,
    gradient_localObjective_twoClientLoss 0 w, gradient_localObjective_twoClientLoss 1 w]
  simp only [twoClientCenter, Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero]
  rw [← add_smul, ← smul_assoc, smul_eq_mul]
  congr 1
  ring

/-- Unboundedness of the local gradient norm `‖∇ f_0(w)‖` on `twoClientLoss`, witnessing that
FedBuff convergence applies without bounded-gradient assumptions. -/
theorem unbounded_localGradient_twoClientLoss :
    ∀ M : ℝ, ∃ w : EuclideanSpace ℝ (Fin 1),
      M < ‖gradient (localObjective twoClientMeasure twoClientLoss 0) w‖ := by
  intro M
  refine ⟨(|M| + 2) • unitVec1, ?_⟩
  rw [gradient_localObjective_twoClientLoss 0, unitVec1_apply, norm_smul, Real.norm_eq_abs,
    norm_unitVec1, mul_one]
  simp only [twoClientCenter, Fin.val_zero, ↓reduceIte]
  have hpos : 0 ≤ |M| + 1 := by positivity
  have habs : |(|M| + 2) - 1| = |M| + 1 := by
    rw [show (|M| + 2 : ℝ) - 1 = |M| + 1 by ring, abs_of_nonneg hpos]
  linarith [le_abs_self M]

/-- `twoClientLoss` satisfies `DifferentiableStochasticLoss`. -/
theorem differentiableStochasticLoss_twoClientLoss :
    DifferentiableStochasticLoss twoClientMeasure twoClientLoss := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i w ξ
    exact (hasGradientAt_twoClientLoss i w ξ).differentiableAt
  · intro i ξ
    have hgrad : (fun w ↦ gradient (fun u ↦ twoClientLoss i u ξ) w) =
        fun w ↦ (w 0 - twoClientCenter i + rademacherSign ξ) • unitVec1 :=
      funext fun w ↦ (hasGradientAt_twoClientLoss i w ξ).gradient
    rw [hgrad]
    exact (((EuclideanSpace.proj (0 : Fin 1)).continuous.sub continuous_const).add
      continuous_const).smul continuous_const
  · intro i w
    exact measurable_of_countable _
  · intro i w
    exact Integrable.of_finite
  · intro i w₀
    refine ⟨1, zero_lt_one, fun _ ↦ ‖w₀‖ + 3, integrable_const _, fun ξ w hw ↦ ?_⟩
    rw [(hasGradientAt_twoClientLoss i w ξ).gradient, norm_smul, Real.norm_eq_abs,
      norm_unitVec1, mul_one]
    have hw0_coord : |w 0| ≤ ‖w‖ := PiLp.norm_apply_le w 0
    have hw_norm : ‖w‖ ≤ ‖w₀‖ + 1 := by
      have hdist : ‖w - w₀‖ < 1 := Metric.mem_ball.mp hw
      have htri : ‖w‖ ≤ ‖w₀‖ + ‖w - w₀‖ := by
        simpa [norm_sub_rev] using norm_le_insert w₀ w
      linarith
    have hc_le : |twoClientCenter i| ≤ 1 := by
      fin_cases i <;> norm_num [twoClientCenter]
    have hs_le : |rademacherSign ξ| ≤ 1 := by
      fin_cases ξ <;> norm_num [rademacherSign]
    calc
      |w 0 - twoClientCenter i + rademacherSign ξ|
        ≤ |w 0 - twoClientCenter i| + |rademacherSign ξ| := abs_add_le _ _
      _ ≤ (|w 0| + |twoClientCenter i|) + |rademacherSign ξ| := by
          gcongr
          exact abs_sub _ _
      _ ≤ ((‖w₀‖ + 1) + 1) + 1 := by
          gcongr
          exact hw0_coord.trans hw_norm
      _ = ‖w₀‖ + 3 := by ring

/-- `twoClientLoss` satisfies `SmoothObjectives` with Lipschitz constant `L = 1` and global
minimum `f_star = 1 / 2`. -/
theorem smoothObjectives_twoClientLoss :
    SmoothObjectives twoClientMeasure twoClientLoss 1 (1 / 2) := by
  refine ⟨zero_lt_one, ?_, ?_⟩
  · intro i
    refine ⟨zero_le_one, fun w ↦ ?_, fun w u ↦ ?_⟩
    · dsimp only
      rw [gradient_localObjective_twoClientLoss i w]
      exact (hasGradientAt_localObjective_twoClientLoss i w).hasFDerivAt
    · dsimp only
      rw [gradient_localObjective_twoClientLoss i w, gradient_localObjective_twoClientLoss i u,
        ← sub_smul, norm_smul, Real.norm_eq_abs, norm_unitVec1, mul_one, one_mul]
      have hsub : (w 0 - twoClientCenter i) - (u 0 - twoClientCenter i) = (w - u) 0 := by
        simp
      rw [hsub]
      exact PiLp.norm_apply_le (w - u) 0
  · intro w
    rw [globalObjective_twoClientLoss w]
    linarith [sq_nonneg (w 0)]

/-- `twoClientLoss` satisfies `BoundedVariance` with positive variance bound `σ = 1`. -/
theorem boundedVariance_twoClientLoss :
    BoundedVariance twoClientMeasure twoClientLoss 1 := by
  refine ⟨zero_le_one, fun _ _ ↦ Integrable.of_finite, fun i w ↦ ?_⟩
  have hpt : ∀ ξ : Fin 2,
      ‖gradient (fun u ↦ twoClientLoss i u ξ) w -
        gradient (localObjective twoClientMeasure twoClientLoss i) w‖ ^ 2 = 1 := by
    intro ξ
    rw [(hasGradientAt_twoClientLoss i w ξ).gradient, gradient_localObjective_twoClientLoss i w,
      ← sub_smul, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, norm_unitVec1, mul_one]
    fin_cases ξ <;> norm_num [rademacherSign]
  simp_rw [hpt]
  simp [measureReal_def]

/-- `twoClientLoss` satisfies `UniformBoundedHeterogeneity` (and hence `BoundedPopulationDiversity`)
with positive heterogeneity bound `γ = 1`. -/
theorem uniformBoundedHeterogeneity_twoClientLoss :
    UniformBoundedHeterogeneity twoClientMeasure twoClientLoss 1 := by
  refine ⟨zero_le_one, fun i w ↦ ?_⟩
  rw [gradient_localObjective_twoClientLoss i w, gradient_globalObjective_twoClientLoss w,
    ← sub_smul, norm_smul, Real.norm_eq_abs, norm_unitVec1, mul_one]
  fin_cases i <;> norm_num [twoClientCenter]

/-- `twoClientLoss` satisfies `BoundedPopulationDiversity` with `γ = 1`. -/
theorem boundedPopulationDiversity_twoClientLoss :
    BoundedPopulationDiversity twoClientMeasure twoClientLoss 1 :=
  boundedPopulationDiversity_of_uniform (by decide) uniformBoundedHeterogeneity_twoClientLoss

/-- Mini-batch sizes `(2, 2)` for the 2-client witness. -/
abbrev twoClientB : Fin 2 → ℕ := fun _ ↦ 2

/-- Sample spaces `(Fin 2, Fin 2)` for the 2-client witness. -/
abbrev twoClientS : Fin 2 → Type := fun _ ↦ Fin 2

/-- Canonical product probability measure for the 2-client witness. -/
noncomputable abbrev twoClientMeas :
    Measure (CanonicalFedBuffSpace 2 1 2 twoClientB twoClientS) :=
  canonicalFedBuffMeasure 1 2 (by decide : 0 < 2) twoClientB twoClientMeasure

/-- Canonical client-selection process for the 2-client witness. -/
abbrev twoClientSel :
    ℕ → Fin 2 → CanonicalFedBuffSpace 2 1 2 twoClientB twoClientS → Fin 2 :=
  canonicalClientSel 2 1 2 twoClientB twoClientS

/-- Canonical 1-step stale delay process for the 2-client witness. -/
abbrev twoClientDelay :
    ℕ → Fin 2 → CanonicalFedBuffSpace 2 1 2 twoClientB twoClientS → ℕ :=
  causalFedBuffDelay twoClientSel

/-- Canonical mini-batch sampling process for the 2-client witness. -/
abbrev twoClientBatches :
    ℕ → ∀ i : Fin 2, Fin 1 → Fin (twoClientB i) →
      CanonicalFedBuffSpace 2 1 2 twoClientB twoClientS → twoClientS i :=
  canonicalBatches 2 1 2 twoClientB twoClientS

/-- Empirical average expected squared gradient norm over `10240` rounds for the 2-client witness
with server stepsize `β`, initial iterate `2 • e_0`, and local stepsize `1 / √10240`. -/
noncomputable def twoClientAvgGradNormSq (β : ℝ) : ℝ :=
  let w₀ : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • unitVec1
  let η : ℝ := ((1 : ℝ) * Real.sqrt (1 * (10240 : ℝ)))⁻¹
  (10240 : ℝ)⁻¹ * ∑ t ∈ Finset.range 10240, ∫ ω,
    ‖gradient (globalObjective 2 twoClientMeasure twoClientLoss)
      (serverIterate twoClientLoss twoClientB η β w₀
        twoClientSel twoClientDelay twoClientBatches ω t)‖ ^ 2 ∂twoClientMeas

/-- Evaluation lemma for `twoClientAvgGradNormSq`. -/
@[simp]
theorem twoClientAvgGradNormSq_eq (β : ℝ) :
    twoClientAvgGradNormSq β =
      let w₀ : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • unitVec1
      let η : ℝ := ((1 : ℝ) * Real.sqrt (1 * (10240 : ℝ)))⁻¹
      (10240 : ℝ)⁻¹ * ∑ t ∈ Finset.range 10240, ∫ ω,
        ‖gradient (globalObjective 2 twoClientMeasure twoClientLoss)
          (serverIterate twoClientLoss twoClientB η β w₀
            twoClientSel twoClientDelay twoClientBatches ω t)‖ ^ 2 ∂twoClientMeas := rfl

private lemma twoClient_boundedStaleness :
    BoundedStaleness twoClientMeas 1 twoClientSel twoClientDelay :=
  boundedStaleness_canonicalFedBuff 1 2 (by decide : 0 < 2) twoClientB twoClientMeasure

private lemma twoClient_independentSampling :
    IndependentFedBuffSampling twoClientMeasure twoClientMeas twoClientB
      twoClientSel twoClientDelay twoClientBatches :=
  independentFedBuffSampling_canonicalFedBuff 1 2
    (by decide : 0 < 2) twoClientB twoClientMeasure

private lemma twoClient_fedBuff_convergence_general {β c_lo c_hi : ℝ}
    (hc_lo : 0 < c_lo) (hβK_lo : c_lo ≤ β * 2) (hβK_hi : β * 2 ≤ c_hi)
    (hT₁ : (256 : ℝ) * 1 * c_hi ^ 2 ≤ 10240)
    (hT₂ : (160 : ℝ) * 1 * ((1 : ℝ) + 7) * ((1 : ℝ) + 1) ^ 3 * ((1 + c_hi ^ 2) / 2) ≤ 10240) :
    twoClientAvgGradNormSq β ≤
      8 * Real.sqrt 1 * (globalObjective 2 twoClientMeasure twoClientLoss ((2 : ℝ) • unitVec1) -
        1 / 2) / (c_lo * Real.sqrt 10240) +
      16 * c_hi * Real.sqrt 1 * (1 ^ 2 / 2 + 1 ^ 2) / Real.sqrt 10240 +
      160 * (1 + c_hi ^ 2) * 1 * ((1 : ℝ) + 1) * ((1 : ℝ) ^ 2 + 1) *
        (1 ^ 2 / 2 + 2 * 1 ^ 2) / 10240 := by
  have h := fedBuff_convergence_of_general_server_stepsize (n := 2) (d := 1) (Q := 1) (K := 2)
    (bmin := 2) (T := 10240)
    (S := twoClientS) (μ := twoClientMeas) (b := twoClientB)
    (clientSel := twoClientSel) (delay := twoClientDelay) (batches := twoClientBatches)
    (by decide) differentiableStochasticLoss_twoClientLoss smoothObjectives_twoClientLoss
    boundedVariance_twoClientLoss boundedPopulationDiversity_twoClientLoss
    (by decide) (by decide) (by decide) (fun _ ↦ le_rfl)
    twoClient_boundedStaleness twoClient_independentSampling
    hc_lo (by simpa using hβK_lo) (by simpa using hβK_hi)
    ((2 : ℝ) • unitVec1) (by simpa using hT₁) (by simpa using hT₂)
  rw [twoClientAvgGradNormSq_eq]
  dsimp only at h ⊢
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- Concrete non-degenerate instantiation of `fedBuff_convergence` on `twoClientLoss` over
`CanonicalFedBuffSpace 2 1 2 (fun _ ↦ 2) (fun _ ↦ Fin 2)` with `L = 1`, `f_star = 1 / 2`, `σ = 1`,
`γ = 1`, `Q = 1`, `K = 2`, `b = fun _ ↦ 2`, `τ = 1`, and `T = 10240`. -/
theorem twoClient_fedBuff_convergence :
    let w₀ : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • unitVec1
    let β : ℝ := (2 : ℝ)⁻¹
    let η : ℝ := ((1 : ℝ) * Real.sqrt (1 * (10240 : ℝ)))⁻¹
    ((10240 : ℝ)⁻¹ * ∑ t ∈ Finset.range 10240, ∫ ω,
        ‖gradient (globalObjective 2 twoClientMeasure twoClientLoss)
          (serverIterate twoClientLoss twoClientB η β w₀
            twoClientSel twoClientDelay twoClientBatches ω t)‖ ^ 2 ∂twoClientMeas) ≤
      8 * Real.sqrt 1 * (globalObjective 2 twoClientMeasure twoClientLoss w₀ - 1 / 2) /
        Real.sqrt 10240 +
      16 * Real.sqrt 1 * (1 ^ 2 / 2 + 1 ^ 2) / Real.sqrt 10240 +
      320 * 1 * ((1 : ℝ) + 1) * ((1 : ℝ) ^ 2 + 1) * (1 ^ 2 / 2 + 2 * 1 ^ 2) / 10240 := by
  intro w₀
  have h := fedBuff_convergence (n := 2) (d := 1) (Q := 1) (K := 2) (bmin := 2) (T := 10240)
    (S := twoClientS) (μ := twoClientMeas) (b := twoClientB)
    (clientSel := twoClientSel) (delay := twoClientDelay) (batches := twoClientBatches)
    (by decide) differentiableStochasticLoss_twoClientLoss smoothObjectives_twoClientLoss
    boundedVariance_twoClientLoss boundedPopulationDiversity_twoClientLoss
    (by decide) (by decide) (by decide) (fun _ ↦ le_rfl)
    twoClient_boundedStaleness twoClient_independentSampling w₀ (by norm_num)
  dsimp only at h ⊢
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- Concrete non-degenerate instantiation of `fedBuff_convergence_of_uniform_heterogeneity` on
`twoClientLoss`, showing the tightened `n`-free heterogeneity term `σ^2 / b_min + γ^2`. -/
theorem twoClient_fedBuff_convergence_of_uniform_heterogeneity :
    let w₀ : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • unitVec1
    let β : ℝ := (2 : ℝ)⁻¹
    let η : ℝ := ((1 : ℝ) * Real.sqrt (1 * (10240 : ℝ)))⁻¹
    ((10240 : ℝ)⁻¹ * ∑ t ∈ Finset.range 10240, ∫ ω,
        ‖gradient (globalObjective 2 twoClientMeasure twoClientLoss)
          (serverIterate twoClientLoss twoClientB η β w₀
            twoClientSel twoClientDelay twoClientBatches ω t)‖ ^ 2 ∂twoClientMeas) ≤
      8 * Real.sqrt 1 * (globalObjective 2 twoClientMeasure twoClientLoss w₀ - 1 / 2) /
        Real.sqrt 10240 +
      16 * Real.sqrt 1 * (1 ^ 2 / 2 + 1 ^ 2) / Real.sqrt 10240 +
      320 * 1 * ((1 : ℝ) + 1) * ((1 : ℝ) ^ 2 + 1) * (1 ^ 2 / 2 + 1 ^ 2) / 10240 := by
  intro w₀
  have h := fedBuff_convergence_of_uniform_heterogeneity (n := 2) (d := 1) (Q := 1) (K := 2)
    (bmin := 2) (T := 10240)
    (S := twoClientS) (μ := twoClientMeas) (b := twoClientB)
    (clientSel := twoClientSel) (delay := twoClientDelay) (batches := twoClientBatches)
    (by decide) differentiableStochasticLoss_twoClientLoss smoothObjectives_twoClientLoss
    boundedVariance_twoClientLoss uniformBoundedHeterogeneity_twoClientLoss
    (by decide) (by decide) (by decide) (fun _ ↦ le_rfl)
    twoClient_boundedStaleness twoClient_independentSampling w₀ (by norm_num)
  dsimp only at h ⊢
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- Concrete non-degenerate instantiation of `fedBuff_convergence_of_general_server_stepsize` on
`twoClientLoss` with non-canonical server stepsize `β = 1 / 3` (`c_lo = 2 / 3`, `c_hi = 1`,
`β * K = 2 / 3`). -/
theorem twoClient_fedBuff_convergence_of_general_server_stepsize :
    twoClientAvgGradNormSq (3 : ℝ)⁻¹ ≤
      8 * Real.sqrt 1 * (globalObjective 2 twoClientMeasure twoClientLoss ((2 : ℝ) • unitVec1) -
        1 / 2) / ((2 / 3 : ℝ) * Real.sqrt 10240) +
      16 * 1 * Real.sqrt 1 * (1 ^ 2 / 2 + 1 ^ 2) / Real.sqrt 10240 +
      160 * (1 + (1 : ℝ) ^ 2) * 1 * ((1 : ℝ) + 1) * ((1 : ℝ) ^ 2 + 1) *
        (1 ^ 2 / 2 + 2 * 1 ^ 2) / 10240 :=
  twoClient_fedBuff_convergence_general (β := (3 : ℝ)⁻¹) (c_lo := 2 / 3) (c_hi := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end TwoClientWitness

end Papers.arxiv_2210_01161
