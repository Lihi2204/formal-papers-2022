/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Park, "Extension of Simple Algorithms
   to the Matroid Secretary Problem", arXiv:2211.02755, https://arxiv.org/abs/2211.02755.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2211_02755.MatroidMWB
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Continuous-Arrival Matroid Secretary Framework

This module formalizes Sections 3.1–3.3 and the Strong Forbidden Sets definition of Section 4.5 of
Simon Park, *Extension of Simple Algorithms to the Matroid Secretary Problem* (`arXiv:2211.02755`).

## Main definitions

* `Papers.arxiv_2211_02755.arrivalMeasure`: the product i.i.d. `Uniform(0, 1]` arrival-time
  probability measure on `α → ℝ`.
* `Papers.arxiv_2211_02755.arrivedBefore`, `Papers.arxiv_2211_02755.sampleSet`,
  `Papers.arxiv_2211_02755.acceptedBefore`: the sets `V_t`, `S = V_p`, and `A_t`.
* `Papers.arxiv_2211_02755.OnlineMSPAlgo`: continuous-arrival online algorithm for the MSP
  satisfying correctness (`M.Indep`), the sampling property, online causality, and measurability.
* `Papers.arxiv_2211_02755.runOnline`, `Papers.arxiv_2211_02755.mkOnlineMSPAlgo`: canonical
  sequential builder for deterministic online MSP algorithms.
* `Papers.arxiv_2211_02755.HasUtilityCompRatio`, `Papers.arxiv_2211_02755.HasProbCompRatio`:
  utility and probability competitive ratios (Section 3.2).
* `Papers.arxiv_2211_02755.HasForbiddenSets`,
  `Papers.arxiv_2211_02755.HasStrongForbiddenSets`: Forbidden Sets (Section 3.3) and Strong
  Forbidden Sets (Section 4.5).

## Main results

* `Papers.arxiv_2211_02755.ae_injective_and_mem_Ioo`: arrival times are almost surely pairwise
  distinct and in `(0, 1)`.
* `Papers.arxiv_2211_02755.HasProbCompRatio.hasUtilityCompRatio`: probability competitive ratio
  implies utility competitive ratio (Section 3.2).
* `Papers.arxiv_2211_02755.HasStrongForbiddenSets.hasForbiddenSets`: Strong Forbidden Sets of
  size `k` imply Forbidden Sets of size `k`.
-/

public section

open Set MeasureTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2211_02755

/-! ### Continuous Arrival Setting (Section 3.1) -/

section ContinuousArrival

variable {α : Type*}

/-- The continuous-arrival probability measure on `α → ℝ`: each element `u : α` arrives at an
independent `Uniform(0, 1]` time (`TauCeti.Probability.uniformMeasure 0 1`). -/
noncomputable def arrivalMeasure (α : Type*) [Fintype α] : Measure (α → ℝ) :=
  Measure.pi (fun _ : α => TauCeti.Probability.uniformMeasure 0 1)

/-- Characterization of `arrivalMeasure` as a product of `Uniform(0, 1]` measures. -/
theorem arrivalMeasure_eq_pi (α : Type*) [Fintype α] :
    arrivalMeasure α = Measure.pi (fun _ : α => TauCeti.Probability.uniformMeasure 0 1) := by
  rw [arrivalMeasure]

/-- `arrivalMeasure α` is a probability measure. -/
instance instIsProbabilityMeasure_arrivalMeasure (α : Type*) [Fintype α] :
    IsProbabilityMeasure (arrivalMeasure α) := by
  rw [arrivalMeasure]
  infer_instance

/-- The set `V_τ = {u | t u < τ}` of elements arriving strictly before time `τ`. -/
def arrivedBefore (t : α → ℝ) (τ : ℝ) : Set α :=
  {u | t u < τ}

/-- The sample set `S = V_p = {u | t u < p}` of elements arriving strictly before threshold `p`. -/
def sampleSet (t : α → ℝ) (p : ℝ) : Set α :=
  {u | t u < p}

/-- Membership characterization for `arrivedBefore`. -/
theorem mem_arrivedBefore {t : α → ℝ} {τ : ℝ} {u : α} :
    u ∈ arrivedBefore t τ ↔ t u < τ := by
  rw [arrivedBefore]
  rfl

/-- Membership characterization for `sampleSet`. -/
theorem mem_sampleSet {t : α → ℝ} {p : ℝ} {u : α} :
    u ∈ sampleSet t p ↔ t u < p := by
  rw [sampleSet]
  rfl

/-- `sampleSet t p` equals `arrivedBefore t p`. -/
theorem sampleSet_eq_arrivedBefore (t : α → ℝ) (p : ℝ) :
    sampleSet t p = arrivedBefore t p := by
  rw [sampleSet, arrivedBefore]

/-- `sampleSet t p ⊆ arrivedBefore t τ` whenever `p ≤ τ`. -/
theorem sampleSet_subset_arrivedBefore {t : α → ℝ} {p τ : ℝ} (hp : p ≤ τ) :
    sampleSet t p ⊆ arrivedBefore t τ :=
  fun _ hu => lt_of_lt_of_le hu hp

/-- `arrivedBefore` is monotone in the time argument. -/
theorem arrivedBefore_mono {t : α → ℝ} {τ₁ τ₂ : ℝ} (h : τ₁ ≤ τ₂) :
    arrivedBefore t τ₁ ⊆ arrivedBefore t τ₂ :=
  fun _ hu => lt_of_lt_of_le hu h

/-- Measure of an open subinterval `(a, b) ⊆ [0, 1]` under `uniformMeasure 0 1`. -/
theorem uniformMeasure_zero_one_Ioo {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    TauCeti.Probability.uniformMeasure 0 1 (Ioo a b) = ENNReal.ofReal (b - a) := by
  rw [TauCeti.Probability.uniformMeasure_apply]
  have hsub : Ioo a b ∩ Ioc (0 : ℝ) 1 = Ioo a b :=
    inter_eq_left.mpr fun x hx => ⟨lt_of_le_of_lt ha hx.1, le_trans (le_of_lt hx.2) hb⟩
  rw [hsub, sub_zero, ENNReal.ofReal_one, inv_one, one_mul, Real.volume_Ioo]

/-- Measure of a half-open subinterval `[a, b) ⊆ [0, 1]` under `uniformMeasure 0 1`. -/
theorem uniformMeasure_zero_one_Ico {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    TauCeti.Probability.uniformMeasure 0 1 (Ico a b) = ENNReal.ofReal (b - a) := by
  rw [TauCeti.Probability.uniformMeasure_apply]
  have hdiff : Ioo a b ⊆ Ico a b ∩ Ioc (0 : ℝ) 1 := fun x hx =>
    ⟨⟨le_of_lt hx.1, hx.2⟩, ⟨lt_of_le_of_lt ha hx.1, le_trans (le_of_lt hx.2) hb⟩⟩
  have hsub : Ico a b ∩ Ioc (0 : ℝ) 1 ⊆ Ico a b := inter_subset_left
  have hvol : volume (Ico a b ∩ Ioc (0 : ℝ) 1) = ENNReal.ofReal (b - a) := by
    apply le_antisymm
    · calc volume (Ico a b ∩ Ioc (0 : ℝ) 1) ≤ volume (Ico a b) := measure_mono hsub
        _ = ENNReal.ofReal (b - a) := Real.volume_Ico
    · calc ENNReal.ofReal (b - a) = volume (Ioo a b) := Real.volume_Ioo.symm
        _ ≤ volume (Ico a b ∩ Ioc (0 : ℝ) 1) := measure_mono hdiff
  rw [hvol, sub_zero, ENNReal.ofReal_one, inv_one, one_mul]

/-- A singleton has measure zero under `uniformMeasure 0 1`. -/
theorem uniformMeasure_zero_one_singleton (c : ℝ) :
    TauCeti.Probability.uniformMeasure 0 1 {c} = 0 := by
  rw [TauCeti.Probability.uniformMeasure_apply]
  have hsub : ({c} : Set ℝ) ∩ Ioc 0 1 ⊆ {c} := inter_subset_left
  have h0 : volume (({c} : Set ℝ) ∩ Ioc 0 1) = 0 :=
    measure_mono_null hsub (Real.volume_singleton)
  simp [h0]

/-- Almost surely under `arrivalMeasure α`, arrival times are pairwise distinct and in `(0, 1)`. -/
theorem ae_injective_and_mem_Ioo [Fintype α] :
    ∀ᵐ t ∂arrivalMeasure α, Function.Injective t ∧ ∀ u, t u ∈ Ioo (0 : ℝ) 1 := by
  classical
  have hIoo : ∀ u : α, ∀ᵐ t ∂arrivalMeasure α, t u ∈ Ioo (0 : ℝ) 1 := by
    intro u
    have hmp : MeasurePreserving (fun t : α → ℝ => t u) (arrivalMeasure α)
        (TauCeti.Probability.uniformMeasure 0 1) :=
      measurePreserving_eval (fun _ : α => TauCeti.Probability.uniformMeasure 0 1) u
    have hnull : TauCeti.Probability.uniformMeasure 0 1 (Ioo (0 : ℝ) 1)ᶜ = 0 := by
      have hm : MeasurableSet (Ioo (0 : ℝ) 1) := measurableSet_Ioo
      rw [measure_compl hm (measure_ne_top _ _), measure_univ,
        uniformMeasure_zero_one_Ioo le_rfl le_rfl]
      simp
    rw [ae_iff]
    change arrivalMeasure α ((fun t : α → ℝ => t u) ⁻¹' (Ioo (0 : ℝ) 1)ᶜ) = 0
    rw [hmp.measure_preimage measurableSet_Ioo.compl.nullMeasurableSet, hnull]
  have hpair : ∀ u w : α, u ≠ w → ∀ᵐ t ∂arrivalMeasure α, t u ≠ t w := by
    intro u w huw
    have hmp := TauCeti.measurePreserving_eval_pair
      (fun _ : α => TauCeti.Probability.uniformMeasure 0 1) huw
    have hdiag : ((TauCeti.Probability.uniformMeasure 0 1).prod
        (TauCeti.Probability.uniformMeasure 0 1)) {q : ℝ × ℝ | q.1 = q.2} = 0 := by
      have hmeas : MeasurableSet {q : ℝ × ℝ | q.1 = q.2} :=
        measurableSet_eq_fun measurable_fst measurable_snd
      rw [Measure.prod_apply hmeas]
      have hsec : ∀ x : ℝ, TauCeti.Probability.uniformMeasure 0 1
          (Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2}) = 0 := by
        intro x
        have heq : Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2} = {x} := by
          ext y
          simp [eq_comm]
        rw [heq, uniformMeasure_zero_one_singleton]
      simp_rw [hsec]
      simp
    rw [ae_iff]
    have heq : {t : α → ℝ | ¬ t u ≠ t w} = (fun t : α → ℝ => (t u, t w)) ⁻¹' {q | q.1 = q.2} := by
      ext t
      simp
    rw [heq, arrivalMeasure, hmp.measure_preimage
      (measurableSet_eq_fun measurable_fst measurable_snd).nullMeasurableSet, hdiag]
  have hall_Ioo : ∀ᵐ t ∂arrivalMeasure α, ∀ u, t u ∈ Ioo (0 : ℝ) 1 :=
    ae_all_iff.mpr hIoo
  have hall_inj : ∀ᵐ t ∂arrivalMeasure α, Function.Injective t := by
    have h1 : ∀ᵐ t ∂arrivalMeasure α, ∀ u w : α, u ≠ w → t u ≠ t w :=
      ae_all_iff.mpr fun u => ae_all_iff.mpr fun w =>
        if h : u = w then by filter_upwards with t hn; exact absurd h hn
        else by filter_upwards [hpair u w h] with t ht _; exact ht
    filter_upwards [h1] with t ht u w huw
    by_contra hne
    exact ht u w hne huw
  filter_upwards [hall_inj, hall_Ioo] with t h1 h2
  exact ⟨h1, h2⟩

/-- An online algorithm for the continuous-arrival Matroid Secretary Problem on `M : Matroid α`,
satisfying correctness (`M.Indep`), the sampling property with threshold `p ∈ [0, 1]`, online
causality (decisions at time `τ` depend only on arrivals up to `τ`), and measurability of
acceptance events. -/
structure OnlineMSPAlgo [Fintype α] (M : Matroid α) where
  /-- Fixed sampling threshold (sampling probability) `p ∈ [0, 1]`. -/
  p : ℝ
  /-- `0 ≤ p`. -/
  hp_nonneg : 0 ≤ p
  /-- `p ≤ 1`. -/
  hp_le_one : p ≤ 1
  /-- The set `A(t)` of accepted elements for arrival-time profile `t : α → ℝ`. -/
  accepted : (α → ℝ) → Set α
  /-- Correctness: the output is always an independent set of `M` on injective arrivals. -/
  indep_accepted : ∀ t, Function.Injective t → M.Indep (accepted t)
  /-- Sampling property: elements arriving strictly before `p` are never accepted. -/
  notMem_accepted_of_lt : ∀ t u, t u < p → u ∉ accepted t
  /-- Online causality: if two injective arrival profiles agree on all elements arriving at or
  before time `τ`, then the algorithm makes the same decisions on those elements. -/
  causal : ∀ t₁ t₂, Function.Injective t₁ → Function.Injective t₂ → ∀ τ,
    (∀ u, t₁ u ≤ τ ∨ t₂ u ≤ τ → t₁ u = t₂ u) →
    ∀ u, t₁ u ≤ τ → (u ∈ accepted t₁ ↔ u ∈ accepted t₂)
  /-- Measurability of each acceptance event `{t | u ∈ accepted t}`. -/
  measurable_accepted : ∀ u, MeasurableSet {t | u ∈ accepted t}

/-- The set `A_τ = {u ∈ A | t u < τ}` of elements accepted strictly before time `τ`. -/
def acceptedBefore [Fintype α] {M : Matroid α} (alg : OnlineMSPAlgo M) (t : α → ℝ) (τ : ℝ) :
    Set α :=
  {u ∈ alg.accepted t | t u < τ}

/-- Membership characterization for `acceptedBefore`. -/
theorem mem_acceptedBefore [Fintype α] {M : Matroid α} {alg : OnlineMSPAlgo M}
    {t : α → ℝ} {τ : ℝ} {u : α} :
    u ∈ acceptedBefore alg t τ ↔ u ∈ alg.accepted t ∧ t u < τ := by
  rw [acceptedBefore]
  rfl

/-- `acceptedBefore alg t τ ⊆ alg.accepted t`. -/
theorem acceptedBefore_subset_accepted [Fintype α] {M : Matroid α} (alg : OnlineMSPAlgo M)
    (t : α → ℝ) (τ : ℝ) : acceptedBefore alg t τ ⊆ alg.accepted t :=
  fun _ hu => hu.1

/-- `acceptedBefore alg t τ ⊆ arrivedBefore t τ`. -/
theorem acceptedBefore_subset_arrivedBefore [Fintype α] {M : Matroid α} (alg : OnlineMSPAlgo M)
    (t : α → ℝ) (τ : ℝ) : acceptedBefore alg t τ ⊆ arrivedBefore t τ :=
  fun _ hu => hu.2

/-- `acceptedBefore` is independent in `M` on injective arrivals. -/
theorem acceptedBefore_indep [Fintype α] {M : Matroid α} (alg : OnlineMSPAlgo M)
    {t : α → ℝ} (ht : Function.Injective t) (τ : ℝ) : M.Indep (acceptedBefore alg t τ) :=
  (alg.indep_accepted t ht).subset (acceptedBefore_subset_accepted alg t τ)

/-- `acceptedBefore` is disjoint from `sampleSet`. -/
theorem disjoint_acceptedBefore_sampleSet [Fintype α] {M : Matroid α} (alg : OnlineMSPAlgo M)
    (t : α → ℝ) (τ : ℝ) : Disjoint (acceptedBefore alg t τ) (sampleSet t alg.p) :=
  Set.disjoint_left.mpr fun u huA huS => alg.notMem_accepted_of_lt t u huS huA.1

/-- `acceptedBefore` is monotone in `τ`. -/
theorem acceptedBefore_mono [Fintype α] {M : Matroid α} (alg : OnlineMSPAlgo M)
    (t : α → ℝ) {τ₁ τ₂ : ℝ} (h : τ₁ ≤ τ₂) :
    acceptedBefore alg t τ₁ ⊆ acceptedBefore alg t τ₂ :=
  fun _ hu => ⟨hu.1, lt_of_lt_of_le hu.2 h⟩

/-- `acceptedBefore` is causal with respect to strict past arrivals `< τ`. -/
theorem acceptedBefore_eq_of_eq_lt [Fintype α] {M : Matroid α} (alg : OnlineMSPAlgo M)
    {t₁ t₂ : α → ℝ} (ht₁ : Function.Injective t₁) (ht₂ : Function.Injective t₂) {τ : ℝ}
    (hagree : ∀ u, t₁ u < τ ∨ t₂ u < τ → t₁ u = t₂ u) :
    acceptedBefore alg t₁ τ = acceptedBefore alg t₂ τ := by
  ext u
  simp only [mem_acceptedBefore]
  constructor
  · rintro ⟨huA, hlt⟩
    have heq : t₁ u = t₂ u := hagree u (Or.inl hlt)
    have hc : ∀ w, t₁ w ≤ t₁ u ∨ t₂ w ≤ t₁ u → t₁ w = t₂ w := fun w hw =>
      hagree w (hw.imp (fun h => lt_of_le_of_lt h hlt) (fun h => lt_of_le_of_lt h hlt))
    exact ⟨(alg.causal t₁ t₂ ht₁ ht₂ (t₁ u) hc u le_rfl).mp huA, heq ▸ hlt⟩
  · rintro ⟨huA, hlt⟩
    have heq : t₁ u = t₂ u := hagree u (Or.inr hlt)
    have hc : ∀ w, t₁ w ≤ t₁ u ∨ t₂ w ≤ t₁ u → t₁ w = t₂ w := fun w hw =>
      hagree w (hw.imp (fun h => lt_of_le_of_lt h (heq.symm ▸ hlt))
        (fun h => lt_of_le_of_lt h (heq.symm ▸ hlt)))
    exact ⟨(alg.causal t₁ t₂ ht₁ ht₂ (t₁ u) hc u le_rfl).mpr huA, heq.symm ▸ hlt⟩

/-! ### Generic Sequential Runner for Deterministic Online MSP Algorithms -/

/-- Arrival rank of `u` under arrival-time profile `t`: the number of elements arriving strictly
before `u`. -/
noncomputable def arrivalRank [Fintype α] (t : α → ℝ) (u : α) : ℕ := by
  classical
  exact (Finset.univ.filter fun x => t x < t u).card

/-- Auxiliary recursion computing the set of accepted elements among those of arrival rank `< k`. -/
noncomputable def runOnlineAux [Fintype α]
    (decideStep : Set α → Set α → Set α → α → Prop) (p : ℝ) (t : α → ℝ) : ℕ → Set α
  | 0 => ∅
  | k + 1 =>
    let A := runOnlineAux decideStep p t k
    A ∪ {u | arrivalRank t u = k ∧ p ≤ t u ∧
      decideStep (sampleSet t p) (arrivedBefore t (t u)) A u}

/-- The accepted set of a sequential online algorithm with step predicate `decideStep S V A u`
and sampling threshold `p`. -/
noncomputable def runOnline [Fintype α]
    (decideStep : Set α → Set α → Set α → α → Prop) (p : ℝ) (t : α → ℝ) : Set α :=
  runOnlineAux decideStep p t (Fintype.card α)

/-- Every element has `arrivalRank t u < Fintype.card α`. -/
theorem arrivalRank_lt_card [Fintype α] (t : α → ℝ) (u : α) :
    arrivalRank t u < Fintype.card α := by
  classical
  rw [arrivalRank]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
  intro heq
  have hmem : u ∈ Finset.univ.filter (fun x => t x < t u) := by
    rw [heq]
    exact Finset.mem_univ u
  exact lt_irrefl (t u) (Finset.mem_filter.mp hmem).2

/-- On injective arrival profiles, `arrivalRank` strictly preserves order. -/
theorem arrivalRank_lt_iff [Fintype α] {t : α → ℝ} {x u : α} :
    arrivalRank t x < arrivalRank t u ↔ t x < t u := by
  classical
  simp only [arrivalRank]
  constructor
  · intro hlt
    by_contra hge
    have hle : t u ≤ t x := not_lt.mp hge
    have hsub : Finset.univ.filter (fun y => t y < t u) ⊆
        Finset.univ.filter (fun y => t y < t x) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact lt_of_lt_of_le hy hle
    exact not_lt.mpr (Finset.card_le_card hsub) hlt
  · intro hlt
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact lt_trans hy hlt
    · intro heq
      have hmem : x ∈ Finset.univ.filter (fun y => t y < t u) := by
        simp [hlt]
      rw [← heq] at hmem
      exact lt_irrefl (t x) (Finset.mem_filter.mp hmem).2

/-- On injective arrival profiles, `arrivalRank t` is injective. -/
theorem arrivalRank_inj [Fintype α] {t : α → ℝ} (ht : Function.Injective t) :
    Function.Injective (arrivalRank t) := by
  intro x y hxy
  rcases lt_trichotomy (t x) (t y) with h | h | h
  · exact absurd (arrivalRank_lt_iff.mpr h) (by omega)
  · exact ht h
  · exact absurd (arrivalRank_lt_iff.mpr h) (by omega)

private theorem runOnlineAux_subset_rank_lt [Fintype α]
    (decideStep : Set α → Set α → Set α → α → Prop) (p : ℝ) (t : α → ℝ) :
    ∀ k u, u ∈ runOnlineAux decideStep p t k → arrivalRank t u < k := by
  intro k
  induction k with
  | zero => intro _ h; exact False.elim h
  | succ k ih =>
    rintro u (hu | ⟨hrk, _, _⟩)
    · exact Nat.lt_succ_of_lt (ih u hu)
    · omega

private theorem runOnlineAux_mono [Fintype α]
    (decideStep : Set α → Set α → Set α → α → Prop) (p : ℝ) (t : α → ℝ) :
    ∀ {k₁ k₂}, k₁ ≤ k₂ → runOnlineAux decideStep p t k₁ ⊆ runOnlineAux decideStep p t k₂ := by
  intro k₁ k₂ hle
  induction hle with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans subset_union_left

private theorem mem_runOnlineAux_iff_of_lt [Fintype α]
    (decideStep : Set α → Set α → Set α → α → Prop) (p : ℝ) (t : α → ℝ) :
    ∀ {k₁ k₂}, k₁ ≤ k₂ → ∀ {u}, arrivalRank t u < k₁ →
      (u ∈ runOnlineAux decideStep p t k₁ ↔ u ∈ runOnlineAux decideStep p t k₂) := by
  intro k₁ k₂ hle
  induction hle with
  | refl => intro _ _; exact Iff.rfl
  | @step m hm ih =>
    intro u hu
    rw [ih hu]
    refine ⟨fun h => Or.inl h, fun h => ?_⟩
    rcases h with h | ⟨hrk, _, _⟩
    · exact h
    · have : arrivalRank t u < m := lt_of_lt_of_le hu hm
      omega

/-- Exact acceptance equation for `runOnline` on injective arrival profiles. -/
theorem mem_runOnline_iff [Fintype α]
    (decideStep : Set α → Set α → Set α → α → Prop) (p : ℝ) {t : α → ℝ} (u : α) :
    u ∈ runOnline decideStep p t ↔
      p ≤ t u ∧
        decideStep (sampleSet t p) (arrivedBefore t (t u))
          {x ∈ runOnline decideStep p t | t x < t u} u := by
  have hlt_card : arrivalRank t u < Fintype.card α := arrivalRank_lt_card t u
  have hAeq : {x ∈ runOnline decideStep p t | t x < t u} =
      runOnlineAux decideStep p t (arrivalRank t u) := by
    ext x
    simp only [mem_ofPred_eq, ← arrivalRank_lt_iff]
    constructor
    · rintro ⟨hx, hrank⟩
      exact (mem_runOnlineAux_iff_of_lt decideStep p t (le_of_lt hlt_card) hrank).mpr hx
    · intro hx
      have hrank : arrivalRank t x < arrivalRank t u :=
        runOnlineAux_subset_rank_lt decideStep p t _ _ hx
      exact ⟨runOnlineAux_mono decideStep p t (le_of_lt hlt_card) hx, hrank⟩
  rw [hAeq, runOnline,
    ← mem_runOnlineAux_iff_of_lt decideStep p t (Nat.succ_le_of_lt hlt_card) (Nat.lt_succ_self _)]
  change u ∈ runOnlineAux decideStep p t (arrivalRank t u) ∨
      (arrivalRank t u = arrivalRank t u ∧ p ≤ t u ∧ _) ↔ _
  constructor
  · rintro (hu | ⟨_, hp, hd⟩)
    · exact absurd (runOnlineAux_subset_rank_lt decideStep p t _ _ hu) (lt_irrefl _)
    · exact ⟨hp, hd⟩
  · rintro ⟨hp, hd⟩
    exact Or.inr ⟨rfl, hp, hd⟩

private theorem runOnlineAux_notMem_of_lt [Fintype α]
    (decideStep : Set α → Set α → Set α → α → Prop) (p : ℝ) (t : α → ℝ) :
    ∀ k u, t u < p → u ∉ runOnlineAux decideStep p t k := by
  intro k
  induction k with
  | zero => intro _ _ h; exact h
  | succ k ih =>
    rintro u hlt (hu | ⟨_, hge, _⟩)
    · exact ih u hlt hu
    · linarith

private theorem runOnlineAux_indep [Fintype α] {M : Matroid α}
    (decideStep : Set α → Set α → Set α → α → Prop)
    (hstep : ∀ S V A u, M.Indep A → decideStep S V A u → M.Indep (insert u A))
    (p : ℝ) {t : α → ℝ} (ht : Function.Injective t) :
    ∀ k, M.Indep (runOnlineAux decideStep p t k) := by
  intro k
  induction k with
  | zero => exact M.empty_indep
  | succ k ih =>
    set T := {u | arrivalRank t u = k ∧ p ≤ t u ∧
      decideStep (sampleSet t p) (arrivedBefore t (t u)) (runOnlineAux decideStep p t k) u}
    by_cases hT : T.Nonempty
    · obtain ⟨u, hu⟩ := hT
      have hTeq : T = {u} := by
        ext w
        simp only [mem_singleton_iff]
        exact ⟨fun hw => arrivalRank_inj ht (hw.1.trans hu.1.symm), fun hw => hw ▸ hu⟩
      change M.Indep (runOnlineAux decideStep p t k ∪ T)
      rw [hTeq, union_singleton]
      exact hstep _ _ _ _ ih hu.2.2
    · rw [not_nonempty_iff_eq_empty] at hT
      change M.Indep (runOnlineAux decideStep p t k ∪ T)
      rw [hT, union_empty]
      exact ih

private theorem runOnline_causal [Fintype α]
    (decideStep : Set α → Set α → Set α → α → Prop) (p : ℝ)
    (t₁ t₂ : α → ℝ) (_ht₁ : Function.Injective t₁) (_ht₂ : Function.Injective t₂) (τ : ℝ)
    (hagree : ∀ u, t₁ u ≤ τ ∨ t₂ u ≤ τ → t₁ u = t₂ u) :
    ∀ u, t₁ u ≤ τ → (u ∈ runOnline decideStep p t₁ ↔ u ∈ runOnline decideStep p t₂) := by
  intro u hu
  induction hn : arrivalRank t₁ u using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    have heq_u : t₁ u = t₂ u := hagree u (Or.inl hu)
    rw [mem_runOnline_iff decideStep p u, mem_runOnline_iff decideStep p u, ← heq_u]
    by_cases hpu : p ≤ t₁ u
    · have hS : sampleSet t₁ p = sampleSet t₂ p := by
        ext x
        simp only [mem_sampleSet]
        constructor
        · intro hx
          have hxτ : t₁ x ≤ τ := le_trans (le_of_lt (lt_of_lt_of_le hx hpu)) hu
          rwa [← hagree x (Or.inl hxτ)]
        · intro hx
          have hxτ : t₂ x ≤ τ := le_trans (le_of_lt (lt_of_lt_of_le hx hpu)) hu
          rwa [hagree x (Or.inr hxτ)]
      have hV : arrivedBefore t₁ (t₁ u) = arrivedBefore t₂ (t₁ u) := by
        ext x
        simp only [mem_arrivedBefore]
        constructor
        · intro hx
          rwa [← hagree x (Or.inl (le_trans (le_of_lt hx) hu))]
        · intro hx
          rwa [hagree x (Or.inr (le_trans (le_of_lt hx) hu))]
      have hA : {x ∈ runOnline decideStep p t₁ | t₁ x < t₁ u} =
          {x ∈ runOnline decideStep p t₂ | t₂ x < t₁ u} := by
        ext x
        simp only [mem_ofPred_eq]
        constructor
        · rintro ⟨hxA, hxlt⟩
          have hxle : t₁ x ≤ τ := le_trans (le_of_lt hxlt) hu
          have hxeq : t₁ x = t₂ x := hagree x (Or.inl hxle)
          have hrlt : arrivalRank t₁ x < n := hn ▸ arrivalRank_lt_iff.mpr hxlt
          exact ⟨(ih (arrivalRank t₁ x) hrlt x hxle rfl).mp hxA, hxeq ▸ hxlt⟩
        · rintro ⟨hxA, hxlt⟩
          have hxle2 : t₂ x ≤ τ := le_trans (le_of_lt hxlt) hu
          have hxeq : t₁ x = t₂ x := hagree x (Or.inr hxle2)
          have hxlt1 : t₁ x < t₁ u := hxeq.symm ▸ hxlt
          have hxle1 : t₁ x ≤ τ := le_trans (le_of_lt hxlt1) hu
          have hrlt : arrivalRank t₁ x < n := hn ▸ arrivalRank_lt_iff.mpr hxlt1
          exact ⟨(ih (arrivalRank t₁ x) hrlt x hxle1 rfl).mpr hxA, hxlt1⟩
      rw [hS, hV, hA]
    · simp [hpu]

private theorem measurableSet_mem_runOnline [Fintype α]
    (decideStep : Set α → Set α → Set α → α → Prop) (p : ℝ) (u : α) :
    MeasurableSet {t : α → ℝ | u ∈ runOnline decideStep p t} := by
  classical
  let prof : (α → ℝ) → (α × α → Bool) × (α → Bool) :=
    fun t => (fun q => decide (t q.1 < t q.2), fun x => decide (t x < p))
  have hprof_meas : Measurable prof := by
    refine Measurable.prodMk ?_ ?_
    · refine measurable_pi_iff.mpr fun q => ?_
      have hite : (fun t : α → ℝ => decide (t q.1 < t q.2)) =
          fun t => if t q.1 < t q.2 then true else false := by
        ext t; by_cases h : t q.1 < t q.2 <;> simp [h]
      rw [hite]
      exact Measurable.ite (measurableSet_lt (measurable_pi_apply q.1) (measurable_pi_apply q.2))
        measurable_const measurable_const
    · refine measurable_pi_iff.mpr fun x => ?_
      have hite : (fun t : α → ℝ => decide (t x < p)) =
          fun t => if t x < p then true else false := by
        ext t; by_cases h : t x < p <;> simp [h]
      rw [hite]
      exact Measurable.ite (measurableSet_lt (measurable_pi_apply x) measurable_const)
        measurable_const measurable_const
  have hcompat : ∀ t₁ t₂ : α → ℝ, prof t₁ = prof t₂ →
      (u ∈ runOnline decideStep p t₁ ↔ u ∈ runOnline decideStep p t₂) := by
    intro t₁ t₂ hprof
    have hlt : ∀ x y, t₁ x < t₁ y ↔ t₂ x < t₂ y := fun x y => by
      have h := congr_fun (congr_arg Prod.fst hprof) (x, y)
      simpa [prof] using h
    have hp : ∀ x, t₁ x < p ↔ t₂ x < p := fun x => by
      have h := congr_fun (congr_arg Prod.snd hprof) x
      simpa [prof] using h
    have hrank : ∀ x, arrivalRank t₁ x = arrivalRank t₂ x := fun x => by
      simp only [arrivalRank]
      congr 1
      ext y
      simp [hlt y x]
    have hS : sampleSet t₁ p = sampleSet t₂ p := by
      ext x
      exact hp x
    have hV : ∀ x, arrivedBefore t₁ (t₁ x) = arrivedBefore t₂ (t₂ x) := fun x => by
      ext y
      exact hlt y x
    have haux : ∀ k, runOnlineAux decideStep p t₁ k = runOnlineAux decideStep p t₂ k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        ext x
        simp only [runOnlineAux, mem_union, mem_ofPred_eq, ih, hrank, hS, hV,
          ← not_lt (a := t₁ x), ← not_lt (a := t₂ x), hp x]
    exact by rw [runOnline, runOnline, haux]
  let S_prof : Set ((α × α → Bool) × (α → Bool)) :=
    {c | ∃ t : α → ℝ, prof t = c ∧ u ∈ runOnline decideStep p t}
  have heq : {t : α → ℝ | u ∈ runOnline decideStep p t} = prof ⁻¹' S_prof := by
    ext t
    simp only [mem_ofPred_eq, mem_preimage, S_prof]
    exact ⟨fun ht => ⟨t, rfl, ht⟩, fun ⟨t', ht', hu'⟩ => (hcompat t t' ht'.symm).mpr hu'⟩
  rw [heq]
  exact hprof_meas (MeasurableSet.of_discrete)

/-- Construct an `OnlineMSPAlgo M` from any independence-preserving step rule
`decideStep S V A u` and threshold `p ∈ [0, 1]`. -/
noncomputable def mkOnlineMSPAlgo [Fintype α] {M : Matroid α}
    (decideStep : Set α → Set α → Set α → α → Prop)
    (hstep : ∀ S V A u, M.Indep A → decideStep S V A u → M.Indep (insert u A))
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : OnlineMSPAlgo M where
  p := p
  hp_nonneg := hp0
  hp_le_one := hp1
  accepted := runOnline decideStep p
  indep_accepted _ ht := runOnlineAux_indep decideStep hstep p ht (Fintype.card α)
  notMem_accepted_of_lt t u hlt := runOnlineAux_notMem_of_lt decideStep p t (Fintype.card α) u hlt
  causal := runOnline_causal decideStep p
  measurable_accepted := measurableSet_mem_runOnline decideStep p

/-- The sampling threshold of `mkOnlineMSPAlgo` is `p`. -/
@[simp]
theorem mkOnlineMSPAlgo_p [Fintype α] {M : Matroid α}
    (decideStep : Set α → Set α → Set α → α → Prop)
    (hstep : ∀ S V A u, M.Indep A → decideStep S V A u → M.Indep (insert u A))
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (mkOnlineMSPAlgo decideStep hstep p hp0 hp1).p = p := by
  rw [mkOnlineMSPAlgo]

/-- Exact step characterization for algorithms built with `mkOnlineMSPAlgo`. -/
theorem mem_mkOnlineMSPAlgo_iff [Fintype α] {M : Matroid α}
    (decideStep : Set α → Set α → Set α → α → Prop)
    (hstep : ∀ S V A u, M.Indep A → decideStep S V A u → M.Indep (insert u A))
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : α → ℝ) (u : α) :
    u ∈ (mkOnlineMSPAlgo decideStep hstep p hp0 hp1).accepted t ↔
      p ≤ t u ∧
        decideStep (sampleSet t p) (arrivedBefore t (t u))
          (acceptedBefore (mkOnlineMSPAlgo decideStep hstep p hp0 hp1) t (t u)) u :=
  mem_runOnline_iff decideStep p (t := t) u

end ContinuousArrival

/-! ### Competitive Ratios (Section 3.2) -/

section CompetitiveRatio

variable {α : Type*} [Fintype α] {M : Matroid α}

/-- Expected total weight `𝔼[v(A)]` of the output of `alg` under `arrivalMeasure α`. -/
noncomputable def expectedWeight (alg : OnlineMSPAlgo M) (v : α → ℝ) : ℝ := by
  classical
  exact ∫ t, (∑ u : α, if u ∈ alg.accepted t then v u else 0) ∂arrivalMeasure α

/-- Total weight `v(MWB(U))` of the maximum-weight basis of `M`. -/
noncomputable def mwbWeight (M : Matroid α) (v : α → ℝ) : ℝ := by
  classical
  exact ∑ u : α, if u ∈ mwb M v then v u else 0

/-- Sum characterization of `mwbWeight`. -/
theorem mwbWeight_eq_sum (M : Matroid α) (v : α → ℝ) [DecidablePred (· ∈ mwb M v)] :
    mwbWeight M v = ∑ u : α, if u ∈ mwb M v then v u else 0 := by
  rw [mwbWeight]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : u ∈ mwb M v <;> simp [h]

/-- Section 3.2, Definition 1: `alg` has *utility competitive ratio* `r` if
`𝔼[v(A)] ≥ r · v(MWB(U))`. -/
def HasUtilityCompRatio (M : Matroid α) (v : α → ℝ) (alg : OnlineMSPAlgo M) (r : ℝ) : Prop :=
  r * mwbWeight M v ≤ expectedWeight alg v

/-- Unfolding characterization of `HasUtilityCompRatio`. -/
theorem hasUtilityCompRatio_iff {M : Matroid α} {v : α → ℝ} {alg : OnlineMSPAlgo M} {r : ℝ} :
    HasUtilityCompRatio M v alg r ↔ r * mwbWeight M v ≤ expectedWeight alg v := by
  rw [HasUtilityCompRatio]

/-- Section 3.2, Definition 2: `alg` has *probability competitive ratio* `r` if
`Pr[u ∈ A] ≥ r` for every `u ∈ MWB(U)`. -/
def HasProbCompRatio (M : Matroid α) (v : α → ℝ) (alg : OnlineMSPAlgo M) (r : ℝ) : Prop :=
  ∀ u ∈ mwb M v, r ≤ (arrivalMeasure α {t | u ∈ alg.accepted t}).toReal

/-- Unfolding characterization of `HasProbCompRatio`. -/
theorem hasProbCompRatio_iff {M : Matroid α} {v : α → ℝ} {alg : OnlineMSPAlgo M} {r : ℝ} :
    HasProbCompRatio M v alg r ↔
      ∀ u ∈ mwb M v, r ≤ (arrivalMeasure α {t | u ∈ alg.accepted t}).toReal := by
  rw [HasProbCompRatio]

/-- Linearity of expectation for `expectedWeight`:
`𝔼[v(A)] = ∑ u, v u * Pr[u ∈ A]`. -/
theorem expectedWeight_eq_sum (alg : OnlineMSPAlgo M) (v : α → ℝ) :
    expectedWeight alg v =
      ∑ u : α, v u * (arrivalMeasure α {t | u ∈ alg.accepted t}).toReal := by
  classical
  rw [expectedWeight]
  have hint : ∀ u ∈ (Finset.univ : Finset α),
      Integrable (fun t : α → ℝ => if u ∈ alg.accepted t then v u else 0) (arrivalMeasure α) := by
    intro u _
    have heq : (fun t : α → ℝ => if u ∈ alg.accepted t then v u else 0) =
        ({t | u ∈ alg.accepted t}).indicator (fun _ => v u) := by
      ext t
      simp [Set.indicator]
    rw [heq]
    exact (integrable_const (v u)).indicator (alg.measurable_accepted u)
  rw [MeasureTheory.integral_finsetSum Finset.univ hint]
  refine Finset.sum_congr rfl fun u _ => ?_
  have heq : (fun t : α → ℝ => if u ∈ alg.accepted t then v u else 0) =
      ({t | u ∈ alg.accepted t}).indicator (fun _ => v u) := by
    ext t
    simp [Set.indicator]
  rw [heq, integral_indicator (alg.measurable_accepted u), setIntegral_const, smul_eq_mul,
    mul_comm, Measure.real]

/-- Section 3.2 observation: probability competitive ratio `r` implies utility competitive ratio `r`
for nonnegative weights `v`. -/
theorem HasProbCompRatio.hasUtilityCompRatio {v : α → ℝ} (hv0 : ∀ u, 0 ≤ v u)
    {alg : OnlineMSPAlgo M} {r : ℝ} (hprob : HasProbCompRatio M v alg r) :
    HasUtilityCompRatio M v alg r := by
  classical
  rw [HasUtilityCompRatio, expectedWeight_eq_sum, mwbWeight, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  by_cases hu : u ∈ mwb M v
  · rw [ite_eq_left_iff.mpr (fun h => absurd hu h), mul_comm]
    exact mul_le_mul_of_nonneg_left (hprob u hu) (hv0 u)
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hu), mul_zero]
    exact mul_nonneg (hv0 u) ENNReal.toReal_nonneg

end CompetitiveRatio

/-! ### Forbidden Sets & Strong Forbidden Sets (Section 3.3 & Section 4.5) -/

section ForbiddenSets

variable {α : Type*} [Fintype α]

/-- Section 3.3, Definition: an algorithm `alg` has *Forbidden Sets* of size `k` if for every
triple `(X, Y, u)` with `u ∈ MWB(Y)` and `X ⊆ Y \ {u}`, there is a set `F X Y u ⊆ X` of size at
most `k` such that whenever `u` arrives at `t u ≥ p` with `u ∈ MWB(V_{t(u)} ∪ {u})` and no
post-sample arrival `u' ∈ V_{t(u)} \ S` belongs to `F (V_{t(u')} ∪ {u'}) (V_{t(u)} ∪ {u}) u`,
the algorithm accepts `u`. -/
def HasForbiddenSets (M : Matroid α) (v : α → ℝ) (alg : OnlineMSPAlgo M) (k : ℕ) : Prop :=
  ∃ F : Set α → Set α → α → Set α,
    (∀ X Y u, u ∈ mwbOn M v Y → X ⊆ Y \ {u} → F X Y u ⊆ X ∧ (F X Y u).ncard ≤ k) ∧
    ∀ t, Function.Injective t → (∀ x, t x ∈ Icc (0 : ℝ) 1) → ∀ u,
      alg.p ≤ t u →
      u ∈ mwbOn M v (insert u (arrivedBefore t (t u))) →
      (∀ u' ∈ arrivedBefore t (t u) \ sampleSet t alg.p,
        u' ∉ F (insert u' (arrivedBefore t (t u'))) (insert u (arrivedBefore t (t u))) u) →
      u ∈ alg.accepted t

/-- Unfolding characterization of `HasForbiddenSets`. -/
theorem hasForbiddenSets_iff {M : Matroid α} {v : α → ℝ} {alg : OnlineMSPAlgo M} {k : ℕ} :
    HasForbiddenSets M v alg k ↔
      ∃ F : Set α → Set α → α → Set α,
        (∀ X Y u, u ∈ mwbOn M v Y → X ⊆ Y \ {u} → F X Y u ⊆ X ∧ (F X Y u).ncard ≤ k) ∧
        ∀ t, Function.Injective t → (∀ x, t x ∈ Icc (0 : ℝ) 1) → ∀ u,
          alg.p ≤ t u →
          u ∈ mwbOn M v (insert u (arrivedBefore t (t u))) →
          (∀ u' ∈ arrivedBefore t (t u) \ sampleSet t alg.p,
            u' ∉ F (insert u' (arrivedBefore t (t u')))
              (insert u (arrivedBefore t (t u))) u) →
          u ∈ alg.accepted t := by
  rw [HasForbiddenSets]

/-- Section 4.5, Definition: an algorithm `alg` has *Strong Forbidden Sets* of size `k` if the
forbidden set depends only on `(Y, u)` (not on the intermediate prefix `X`). -/
def HasStrongForbiddenSets (M : Matroid α) (v : α → ℝ) (alg : OnlineMSPAlgo M) (k : ℕ) : Prop :=
  ∃ F : Set α → α → Set α,
    (∀ Y u, u ∈ mwbOn M v Y → F Y u ⊆ Y \ {u} ∧ (F Y u).ncard ≤ k) ∧
    ∀ t, Function.Injective t → (∀ x, t x ∈ Icc (0 : ℝ) 1) → ∀ u,
      alg.p ≤ t u →
      u ∈ mwbOn M v (insert u (arrivedBefore t (t u))) →
      (∀ u' ∈ arrivedBefore t (t u) \ sampleSet t alg.p,
        u' ∉ F (insert u (arrivedBefore t (t u))) u) →
      u ∈ alg.accepted t

/-- Unfolding characterization of `HasStrongForbiddenSets`. -/
theorem hasStrongForbiddenSets_iff {M : Matroid α} {v : α → ℝ} {alg : OnlineMSPAlgo M} {k : ℕ} :
    HasStrongForbiddenSets M v alg k ↔
      ∃ F : Set α → α → Set α,
        (∀ Y u, u ∈ mwbOn M v Y → F Y u ⊆ Y \ {u} ∧ (F Y u).ncard ≤ k) ∧
        ∀ t, Function.Injective t → (∀ x, t x ∈ Icc (0 : ℝ) 1) → ∀ u,
          alg.p ≤ t u →
          u ∈ mwbOn M v (insert u (arrivedBefore t (t u))) →
          (∀ u' ∈ arrivedBefore t (t u) \ sampleSet t alg.p,
            u' ∉ F (insert u (arrivedBefore t (t u))) u) →
          u ∈ alg.accepted t := by
  rw [HasStrongForbiddenSets]

/-- Strong Forbidden Sets of size `k` imply Forbidden Sets of size `k`. -/
theorem HasStrongForbiddenSets.hasForbiddenSets {M : Matroid α} {v : α → ℝ}
    {alg : OnlineMSPAlgo M} {k : ℕ} (h : HasStrongForbiddenSets M v alg k) :
    HasForbiddenSets M v alg k := by
  obtain ⟨F, hFcard, hFacc⟩ := h
  refine ⟨fun X Y u => F Y u ∩ X, fun X Y u hu _ => ?_, ?_⟩
  · refine ⟨inter_subset_right, ?_⟩
    exact le_trans (Set.ncard_le_ncard inter_subset_left (Set.toFinite _)) (hFcard Y u hu).2
  · intro t ht hIcc u hp humwb havoid
    exact hFacc t ht hIcc u hp humwb fun u' hu' hmem =>
      havoid u' hu' ⟨hmem, mem_insert u' _⟩

end ForbiddenSets

end Papers.arxiv_2211_02755
