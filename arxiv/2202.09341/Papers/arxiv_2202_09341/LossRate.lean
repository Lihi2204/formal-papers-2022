module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Masanet, Pascal Moyal, "Perfect
   sampling of stochastic matching models with reneging", arXiv:2202.09341 (v2),
   https://arxiv.org/abs/2202.09341, DOI: https://doi.org/10.1017/apr.2023.62. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09341.Algo3Efficiency
public import Papers.arxiv_2202_09341.FCFMCharacterization
public import TauCeti.MeasureTheory.MeasurableSpace.Option

import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Monoid

/-!
# Asymptotic Loss Rate and Ergodic Convergence (`subsubsec:compare`)

This module formalizes Section 4.5 (`subsubsec:compare`, Equation `eqloss`, L1959–1982) of
Masanet and Moyal (`arXiv:2202.09341v2`) under standard Lean axioms: slot-`0` loss events,
stationary per-class and total loss rates, exact first-step identity for `FCFM`, an `LCFM` witness
showing why general policies require `Φ x v ≠ some 0`, the joint buffer-arrival Markov kernel
`pairKernel`, and almost-sure Cesàro ergodic convergence of empirical loss frequencies.

## Main declarations

* `Papers.arxiv_2202_09341.slot0LossPairs`, `Papers.arxiv_2202_09341.slot0LossPairs_fcfm`:
  slot-`0` loss event pairs `(x, v)` and `FCFM` non-adjacency characterization.
* `Papers.arxiv_2202_09341.stationaryLossRate`, `Papers.arxiv_2202_09341.totalLossRate`,
  `Papers.arxiv_2202_09341.stationaryLossRate_eq_sum_nonadj_fcfm`: stationary loss rates and
  Equation `eqloss`.
* `Papers.arxiv_2202_09341.lcfm_slot0_loss_at_adj`: concrete `(K_2, p = 2, LCFM)` witness
  showing that general policies can lose slot `0` on compatible arrivals.
* `Papers.arxiv_2202_09341.pairKernel`, `Papers.arxiv_2202_09341.isUnichain_pairKernel`,
  `Papers.arxiv_2202_09341.ae_tendsto_lossFreq_pairKernel`,
  `Papers.arxiv_2202_09341.ae_tendsto_totalLossFreq_pairKernel`,
  `Papers.arxiv_2202_09341.ae_tendsto_lossFreq_of_isCompatibleOnlyPolicy`: joint Markov kernel
  unichainness and almost-sure ergodic Cesàro convergence of empirical loss frequencies.

## Source correspondence

* `Perfect_Sample_Matching_R2_2.tex`:
  * Section  & Eq.  (L1959–1982): `slot0LossPairs`,
    `stationaryLossRate`, `totalLossRate`, `stationaryLossRate_eq_sum_nonadj_fcfm`, `pairKernel`,
    `isUnichain_pairKernel`, `ae_tendsto_lossFreq_pairKernel`.

## Formalization notes

* In Section  (, L1964–1976), restricting to
  `(i, j) ∉ E` with `x_1 = i` captures slot-`0` loss under `FCFM`
  (`stationaryLossRate_eq_sum_nonadj_fcfm`), whereas general policies such as `LCFM` or `ML` can
  also lose slot `0` on compatible arrivals (`Φ x v ≠ some 0`, `lcfm_slot0_loss_at_adj`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2202_09341

section LossRateAndErgodicLimit

variable {V : Type*}

/-- Pairs `(x, v)` causing an item of class `i` at slot `0` to expire unmatched
(`subsubsec:compare`, L1964–1976): `x 0 = some i ∧ Φ x v ≠ some 0`. -/
def slot0LossPairs {p : ℕ} [NeZero p] (Φ : (Fin p → Option V) → V → Option (Fin p)) (i : V) :
    Set ((Fin p → Option V) × V) :=
  {q | q.1 0 = some i ∧ Φ q.1 q.2 ≠ some 0}

/-- Definitional unfolding of `slot0LossPairs`. -/
theorem slot0LossPairs_def {p : ℕ} [NeZero p] (Φ : (Fin p → Option V) → V → Option (Fin p))
    (i : V) :
    slot0LossPairs Φ i = {q | q.1 0 = some i ∧ Φ q.1 q.2 ≠ some 0} := by
  rfl

/-- Membership characterization for `slot0LossPairs`. -/
@[simp]
theorem mem_slot0LossPairs_iff {p : ℕ} [NeZero p]
    (Φ : (Fin p → Option V) → V → Option (Fin p)) (i : V) (q : (Fin p → Option V) × V) :
    q ∈ slot0LossPairs Φ i ↔ q.1 0 = some i ∧ Φ q.1 q.2 ≠ some 0 := Iff.rfl

/-- Under `FCFM`, `q ∈ slot0LossPairs (fcfmWordPolicy G p) i` holds iff `q.1 0 = some i` and `i` is
not adjacent to `q.2` (`(i, q.2) ∉ E`, `subsubsec:compare`, L1964–1965). -/
theorem slot0LossPairs_fcfm (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℕ} [NeZero p] (i : V)
    (q : (Fin p → Option V) × V) :
    q ∈ slot0LossPairs (fcfmWordPolicy G p) i ↔ q.1 0 = some i ∧ ¬ G.Adj i q.2 := by
  rw [mem_slot0LossPairs_iff]
  refine and_congr_right fun hq0 ↦ ⟨fun hne hadj ↦ hne ?_, fun hnadj h0 ↦ ?_⟩
  · have hsome : fcfmWordPolicy G p q.1 q.2 = some 0 := by
      change (List.finRange p).find? (fun k : Fin p ↦
        match q.1 k with | some u => decide (G.Adj u q.2) | none => false) = some 0
      rw [List.find?_eq_some_iff_getElem]
      refine ⟨?_, 0, by simp [NeZero.pos p], by simp, fun j hj ↦ (by omega : False).elim⟩
      simp [hq0, hadj]
    exact hsome
  · obtain ⟨u, hqu, hadj⟩ := ((isValidWordPolicy_def _ _ _).mp (isValidWordPolicy_fcfm G p)
      q.1 q.2).1 0 h0
    rw [hq0, Option.some.injEq] at hqu
    subst hqu
    exact hnadj hadj

/-- Stationary loss rate `\rho(i)` of class `i` items under policy `Φ`, stationary law `π`, and
arrival law `μ` (`subsubsec:compare`, Eq. `eqloss`, L1966–1977). -/
noncomputable def stationaryLossRate [Fintype V] {p : ℕ} [NeZero p]
    [MeasurableSpace (Fin p → Option V)] [MeasurableSpace V]
    (π : Measure (Fin p → Option V)) (Φ : (Fin p → Option V) → V → Option (Fin p))
    (μ : Measure V) (i : V) : ℝ :=
  ∑ v : V, π.real {x : Fin p → Option V | x 0 = some i ∧ Φ x v ≠ some 0} * μ.real {v}

/-- Definitional unfolding of `stationaryLossRate` (`Φ x v ≠ some 0`). -/
theorem stationaryLossRate_def [Fintype V] {p : ℕ} [NeZero p]
    [MeasurableSpace (Fin p → Option V)] [MeasurableSpace V]
    (π : Measure (Fin p → Option V)) (Φ : (Fin p → Option V) → V → Option (Fin p))
    (μ : Measure V) (i : V) :
    stationaryLossRate π Φ μ i =
      ∑ v : V, π.real {x : Fin p → Option V | x 0 = some i ∧ Φ x v ≠ some 0} * μ.real {v} := by
  rfl

/-- Product-measure representation
`stationaryLossRate π Φ μ i = (π.prod μ).real (slot0LossPairs Φ i)`. -/
theorem stationaryLossRate_eq_prod_real [Fintype V] {p : ℕ} [NeZero p]
    [MeasurableSpace (Fin p → Option V)] [MeasurableSingletonClass (Fin p → Option V)]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (π : Measure (Fin p → Option V)) [IsFiniteMeasure π]
    (Φ : (Fin p → Option V) → V → Option (Fin p))
    (μ : Measure V) [IsFiniteMeasure μ] (i : V) :
    stationaryLossRate π Φ μ i = (π.prod μ).real (slot0LossPairs Φ i) := by
  classical
  have hm_slice : ∀ v : V,
      MeasurableSet {x : Fin p → Option V | x 0 = some i ∧ Φ x v ≠ some 0} := fun v ↦
    (Set.to_countable _).measurableSet
  have hpair : slot0LossPairs Φ i =
      ⋃ v ∈ (Finset.univ : Finset V),
        {x : Fin p → Option V | x 0 = some i ∧ Φ x v ≠ some 0} ×ˢ ({v} : Set V) := by
    ext ⟨x, v⟩
    simp only [mem_slot0LossPairs_iff, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and,
      Set.mem_prod, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨hx, hne⟩ ↦ ⟨v, ⟨hx, hne⟩, rfl⟩, fun ⟨w, ⟨hx, hne⟩, hw⟩ ↦ hw ▸ ⟨hx, hne⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset V) fun v : V ↦
      {x : Fin p → Option V | x 0 = some i ∧ Φ x v ≠ some 0} ×ˢ ({v} : Set V) :=
    fun v₁ _ v₂ _ hne ↦ Set.disjoint_left.mpr fun ⟨_, w⟩ h1 h2 ↦
      hne (h1.2.symm.trans h2.2)
  rw [stationaryLossRate_def, Measure.real_def, hpair,
    measure_biUnion_finset hdisj (fun v _ ↦ (hm_slice v).prod (measurableSet_singleton v)),
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Measure.prod_prod, ENNReal.toReal_mul, Measure.real_def, Measure.real_def]

/-- **First-step equation (`eqloss`, L1973–1976) for `FCFM`**: under `FCFM`, `stationaryLossRate`
reduces to summing `π.real {x | x 0 = some i} * μ.real {v}` over non-adjacent arrivals
`¬ G.Adj i v`. -/
theorem stationaryLossRate_eq_sum_nonadj_fcfm [Fintype V] {p : ℕ} [NeZero p]
    [MeasurableSpace (Fin p → Option V)] [MeasurableSpace V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Measure (Fin p → Option V)) (μ : Measure V) (i : V) :
    stationaryLossRate π (fcfmWordPolicy G p) μ i =
      ∑ v ∈ Finset.univ.filter (fun v ↦ ¬ G.Adj i v),
        π.real {x : Fin p → Option V | x 0 = some i} * μ.real {v} := by
  classical
  rw [stationaryLossRate_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun v ↦ ¬ G.Adj i v)]
  have hzero : ∑ v ∈ Finset.univ.filter (fun v ↦ ¬¬ G.Adj i v),
      π.real {x : Fin p → Option V | x 0 = some i ∧ fcfmWordPolicy G p x v ≠ some 0} *
        μ.real {v} = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hadj : G.Adj i v := not_not.mp (Finset.mem_filter.mp hv).2
    have hempty : {x : Fin p → Option V | x 0 = some i ∧ fcfmWordPolicy G p x v ≠ some 0} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      intro hx0
      by_contra hne
      exact ((slot0LossPairs_fcfm G i (x, v)).mp ⟨hx0, hne⟩).2 hadj
    simp [hempty]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hnadj : ¬ G.Adj i v := (Finset.mem_filter.mp hv).2
  congr 1
  have heq : {x : Fin p → Option V | x 0 = some i ∧ fcfmWordPolicy G p x v ≠ some 0} =
      {x : Fin p → Option V | x 0 = some i} := by
    ext x
    simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro hx0
    exact ((slot0LossPairs_fcfm G i (x, v)).mpr ⟨hx0, hnadj⟩).2
  rw [heq]

/-- Total stationary loss rate `\rho = \sum_{i ∈ V} \rho(i)` (`subsubsec:compare`, L1978). -/
noncomputable def totalLossRate [Fintype V] {p : ℕ} [NeZero p]
    [MeasurableSpace (Fin p → Option V)] [MeasurableSpace V]
    (π : Measure (Fin p → Option V)) (Φ : (Fin p → Option V) → V → Option (Fin p))
    (μ : Measure V) : ℝ :=
  ∑ i : V, stationaryLossRate π Φ μ i

/-- Definitional unfolding of `totalLossRate`. -/
theorem totalLossRate_def [Fintype V] {p : ℕ} [NeZero p]
    [MeasurableSpace (Fin p → Option V)] [MeasurableSpace V]
    (π : Measure (Fin p → Option V)) (Φ : (Fin p → Option V) → V → Option (Fin p))
    (μ : Measure V) :
    totalLossRate π Φ μ = ∑ i : V, stationaryLossRate π Φ μ i := by
  rfl

/-- Product-measure formula for `totalLossRate`: equals `(π.prod μ).real (⋃ i, slot0LossPairs Φ i)`.
-/
theorem totalLossRate_eq_prod_real [Fintype V] {p : ℕ} [NeZero p]
    [MeasurableSpace (Fin p → Option V)] [MeasurableSingletonClass (Fin p → Option V)]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (π : Measure (Fin p → Option V)) [IsFiniteMeasure π]
    (Φ : (Fin p → Option V) → V → Option (Fin p))
    (μ : Measure V) [IsFiniteMeasure μ] :
    totalLossRate π Φ μ = (π.prod μ).real (⋃ i : V, slot0LossPairs Φ i) := by
  have hm : ∀ i : V, MeasurableSet (slot0LossPairs Φ i) :=
    fun _ ↦ (Set.to_countable _).measurableSet
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset V) (slot0LossPairs Φ) :=
    fun i₁ _ i₂ _ hne ↦ Set.disjoint_left.mpr fun q h1 h2 ↦
      hne (Option.some.inj (h1.1.symm.trans h2.1))
  rw [totalLossRate_def,
    show (⋃ i : V, slot0LossPairs Φ i) = ⋃ i ∈ (Finset.univ : Finset V), slot0LossPairs Φ i from
      by ext q; simp,
    Measure.real_def, measure_biUnion_finset hdisj (fun i _ ↦ hm i),
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  exact Finset.sum_congr rfl fun i _ ↦ stationaryLossRate_eq_prod_real π Φ μ i

/-- `lcfmWordPolicy` is a valid admissible matching policy. -/
theorem isValidWordPolicy_lcfm (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ) :
    IsValidWordPolicy G p (lcfmWordPolicy G p) := by
  rw [isValidWordPolicy_def]
  intro x v
  have hdef : lcfmWordPolicy G p x v = (List.finRange p).reverse.find? (fun i : Fin p ↦
      match x i with
      | some u => decide (G.Adj u v)
      | none => false) := rfl
  rw [hdef]
  cases h : (List.finRange p).reverse.find? (fun i : Fin p ↦
      match x i with
      | some u => decide (G.Adj u v)
      | none => false) with
  | none =>
    refine ⟨fun _ he ↦ (by cases he), fun _ idx u hx hadj ↦ ?_⟩
    have hnot := List.find?_eq_none.mp h idx (by simp)
    simp only [hx, decide_eq_true_eq] at hnot
    exact absurd hadj (by simp [hnot])
  | some k =>
    refine ⟨fun idx hidx ↦ ?_, fun hnone ↦ (by cases hnone)⟩
    have hk := List.find?_some h
    cases hidx
    cases hxk : x k with
    | none => simp [hxk] at hk
    | some u => exact ⟨u, rfl, by simpa [hxk] using hk⟩

/-- `lcfmWordPolicy` is a compatible-only admissible matching policy. -/
theorem isCompatibleOnlyPolicy_lcfm (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ) :
    IsCompatibleOnlyPolicy G p (lcfmWordPolicy G p) := by
  rw [isCompatibleOnlyPolicy_def]
  intro x y v hview
  rw [compatibleViewEq_def] at hview
  have hdef : ∀ z : Fin p → Option V, lcfmWordPolicy G p z v = (List.finRange p).reverse.find?
      (fun i : Fin p ↦ match z i with | some u => decide (G.Adj u v) | none => false) :=
    fun _ ↦ rfl
  rw [hdef x, hdef y]
  congr 1
  funext i
  cases hxi : x i with
  | none =>
    cases hyi : y i with
    | none => rfl
    | some u =>
      by_cases hadj : G.Adj u v
      · have heq := hview i (Or.inr ⟨u, hyi, hadj⟩)
        rw [hxi, hyi] at heq; cases heq
      · simp [hadj]
  | some u =>
    by_cases hadj : G.Adj u v
    · have heq := hview i (Or.inl ⟨u, hxi, hadj⟩)
      rw [← heq, hxi]
    · cases hyi : y i with
      | none => simp [hadj]
      | some w =>
        by_cases hadjw : G.Adj w v
        · have heq := hview i (Or.inr ⟨w, hyi, hadjw⟩)
          rw [hxi, hyi, Option.some.injEq] at heq
          subst heq; exact absurd hadjw hadj
        · simp [hadj, hadjw]

/-- **Witness showing why general policies need `Φ x v ≠ some 0` in `eqloss` (L1964–1976)**:
on `K_2` (`⊤ : SimpleGraph (Fin 2)`), `p = 2`, under `LCFM` (`lcfmWordPolicy`), state
`(some 0, some 0)` loses its slot-`0` item `0` upon arrival of compatible class `1`
(`(x, 1) ∈ slot0LossPairs (lcfmWordPolicy (⊤ : SimpleGraph (Fin 2)) 2) 0`), making the true
stationary loss rate strictly exceed the unguarded `¬ G.Adj` sum under uniform `μ`. -/
theorem lcfm_slot0_loss_at_adj :
    let G : SimpleGraph (Fin 2) := ⊤
    let Φ := lcfmWordPolicy G 2
    let x : Fin 2 → Option (Fin 2) := fun _ ↦ some 0
    let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
    have : MeasurableSingletonClass (Option (Fin 2)) :=
      ⟨fun o ↦ by
        cases o with
        | none => exact Option.measurableSet_none
        | some a =>
          have : ({some a} : Set (Option (Fin 2))) = some '' ({a} : Set (Fin 2)) := by simp
          rw [this]
          exact Option.measurableEmbedding_some.measurableSet_image.mpr (measurableSet_singleton a)⟩
    x 0 = some 0 ∧ G.Adj 0 1 ∧ (x, 1) ∈ slot0LossPairs Φ 0 ∧
      ∃ π : Measure (Fin 2 → Option (Fin 2)), IsProbabilityMeasure π ∧
        (srsKernel (wordStep Φ) (measurable_of_countable _) μ).Invariant π ∧
        ∑ v ∈ Finset.univ.filter (fun v ↦ ¬ G.Adj 0 v),
            π.real {y | y 0 = some 0} * μ.real {v} <
          stationaryLossRate π Φ μ 0 := by
  intro G Φ x μ _
  have h1 : (x, (1 : Fin 2)) ∈ slot0LossPairs Φ 0 := ⟨rfl, by decide⟩
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp [μ, ENNReal.inv_mul_cancel]
  obtain ⟨_, _, _, _, _, _, π, hπ_prob, hπ_inv, _, _, _⟩ :=
    prop_detpatience_algo3 G 2 (isCompatibleOnlyPolicy_lcfm G 2) μ
  have hword4 : ∀ y : Fin 2 → Option (Fin 2),
      wordEval Φ y [0, 0, 0, 0] = x := by
    decide
  have hpos_x : 0 < π.real {x} := by
    let κ := srsKernel (wordStep Φ) (measurable_of_countable _) μ
    have hpow : ∀ y : Fin 2 → Option (Fin 2),
        (2 : ℝ≥0∞)⁻¹ ^ 4 ≤ (κ ^ 4) y {x} := fun y ↦ by
      rw [srsKernel_pow_apply _ _ μ 0 4 y,
        Measure.map_apply (measurable_srsStepN (measurable_of_countable _) 0 4 y)
          (measurableSet_singleton x)]
      have hsub : {v : ℤ → Fin 2 | ∀ j : Fin 4, v (j.1 : ℤ) ∈ ({(0 : Fin 2)} : Set (Fin 2))} ⊆
          (fun v : ℤ → Fin 2 ↦ srsStepN (wordStep Φ) v 0 4 y) ⁻¹' {x} := fun v hv ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        have hv0 : v 0 = 0 := hv 0
        have hv1 : v 1 = 0 := hv 1
        have hv2 : v 2 = 0 := hv 2
        have hv3 : v 3 = 0 := hv 3
        have hv4 : List.ofFn (fun j : Fin 4 ↦ v (0 + (j.1 : ℤ))) = [0, 0, 0, 0] := by
          simp [List.ofFn_succ, hv0, hv1, hv2, hv3]
        rw [srsStepN_wordStep_eq_wordEval, hv4, hword4 y]
      have hcyl : twoSidedIID μ
          {v : ℤ → Fin 2 | ∀ j : Fin 4, v (j.1 : ℤ) ∈ ({(0 : Fin 2)} : Set (Fin 2))} =
          (2 : ℝ≥0∞)⁻¹ ^ 4 := by
        have hi := ((isTwoSidedIID_iff _ _ _).mp (isTwoSidedIID_eval μ)).1
        have hset : {v : ℤ → Fin 2 | ∀ j : Fin 4, v (j.1 : ℤ) ∈ ({(0 : Fin 2)} : Set (Fin 2))} =
            ⋂ j ∈ (Finset.univ : Finset (Fin 4)),
              (fun v : ℤ → Fin 2 ↦ v (j.1 : ℤ)) ⁻¹' ({0} : Set (Fin 2)) := by
          ext v; simp
        have hpre : ∀ j : Fin 4,
            twoSidedIID μ ((fun v : ℤ → Fin 2 ↦ v (j.1 : ℤ)) ⁻¹' ({0} : Set (Fin 2))) =
              (2 : ℝ≥0∞)⁻¹ := fun j ↦ by
          rw [← Measure.map_apply (measurable_pi_apply (j.1 : ℤ)) (measurableSet_singleton 0),
            twoSidedIID_def, Measure.infinitePi_map_eval]
          simp [μ]
        rw [hset, (hi.precomp (g := fun j : Fin 4 ↦ (j.1 : ℤ))
            (fun _ _ h ↦ Fin.ext
              (by dsimp only at h; exact_mod_cast h))).measure_inter_preimage_eq_mul
          Finset.univ (sets := fun _ ↦ ({0} : Set (Fin 2)))
          (fun _ _ ↦ measurableSet_singleton 0)]
        simp_rw [hpre]
        simp
      exact hcyl ▸ measure_mono hsub
    have hpi_ge : (2 : ℝ≥0∞)⁻¹ ^ 4 ≤ π {x} := by
      have hbind : π {x} = ∫⁻ y, (κ ^ 4) y {x} ∂π := by
        rw [← Measure.bind_apply (measurableSet_singleton x) (κ ^ 4).aemeasurable]
        exact congrArg (fun ν : Measure _ ↦ ν {x}) (hπ_inv.pow_comp 4).symm
      rw [hbind]
      calc (2 : ℝ≥0∞)⁻¹ ^ 4 = ∫⁻ _, (2 : ℝ≥0∞)⁻¹ ^ 4 ∂π := by simp
        _ ≤ ∫⁻ y, (κ ^ 4) y {x} ∂π := lintegral_mono hpow
    rw [Measure.real_def]
    have hpow_pos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ ^ 4 :=
      ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) 4
    exact ENNReal.toReal_pos (lt_of_lt_of_le hpow_pos hpi_ge).ne' (measure_ne_top _ _)
  have hmu1 : (0 : ℝ) < μ.real {1} := by
    rw [Measure.real_def]; simp [μ]
  refine ⟨rfl, by decide, h1, π, hπ_prob, hπ_inv, ?_⟩
  rw [stationaryLossRate_def, Fin.sum_univ_two, Finset.sum_filter]
  simp only [Fin.sum_univ_two, show G.Adj 0 0 ↔ False by simp [G], not_false_eq_true,
    ↓reduceIte, show G.Adj 0 1 ↔ True by decide, not_true_eq_false, add_zero]
  have h0_eq : {y : Fin 2 → Option (Fin 2) | y 0 = some 0 ∧ Φ y 0 ≠ some 0} =
      {y | y 0 = some 0} := by
    ext y
    simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro hy0 h0
    obtain ⟨u, hyu, hadj⟩ := ((isValidWordPolicy_def _ _ _).mp (isValidWordPolicy_lcfm G 2) y 0).1
      0 h0
    rw [hy0, Option.some.injEq] at hyu
    subst hyu
    exact G.loopless.irrefl 0 hadj
  have hx_mem : x ∈ {y : Fin 2 → Option (Fin 2) | y 0 = some 0 ∧ Φ y 1 ≠ some 0} := h1
  have hle_x : π.real {x} ≤
      π.real {y : Fin 2 → Option (Fin 2) | y 0 = some 0 ∧ Φ y 1 ≠ some 0} :=
    measureReal_mono (Set.singleton_subset_iff.mpr hx_mem)
  rw [h0_eq]
  linarith [mul_pos (lt_of_lt_of_le hpos_x hle_x) hmu1]

/-- Joint transition map on buffer-arrival pairs `(Fin p → Option V) × V`: steps the buffer via
`wordStep Φ` and emits the newly arrived class `v'`. -/
@[expose] def pairStep {p : ℕ} (Φ : (Fin p → Option V) → V → Option (Fin p))
    (q : (Fin p → Option V) × V) (v' : V) : (Fin p → Option V) × V :=
  (wordStep Φ q.1 q.2, v')

/-- One-step Markov kernel `pairKernel Φ μ` on `(Fin p → Option V) × V`. -/
noncomputable def pairKernel [Finite V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {p : ℕ} [MeasurableSpace (Fin p → Option V)] [MeasurableSingletonClass (Fin p → Option V)]
    (Φ : (Fin p → Option V) → V → Option (Fin p)) (μ : Measure V) [SFinite μ] :
    Kernel ((Fin p → Option V) × V) ((Fin p → Option V) × V) :=
  srsKernel (pairStep Φ) (measurable_of_countable _) μ

/-- `pairKernel Φ μ` is a Markov kernel whenever `μ` is a probability measure. -/
scoped instance instIsMarkovKernelPairKernel [Finite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {p : ℕ} [MeasurableSpace (Fin p → Option V)]
    [MeasurableSingletonClass (Fin p → Option V)]
    (Φ : (Fin p → Option V) → V → Option (Fin p)) (μ : Measure V) [IsProbabilityMeasure μ] :
    IsMarkovKernel (pairKernel Φ μ) := by
  unfold pairKernel
  infer_instance

/-- Pointwise evaluation of `pairKernel`. -/
theorem pairKernel_apply [Finite V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {p : ℕ} [MeasurableSpace (Fin p → Option V)] [MeasurableSingletonClass (Fin p → Option V)]
    (Φ : (Fin p → Option V) → V → Option (Fin p)) (μ : Measure V) [SFinite μ]
    (q : (Fin p → Option V) × V) :
    pairKernel Φ μ q = μ.map (fun v' ↦ (wordStep Φ q.1 q.2, v')) := by
  unfold pairKernel
  exact srsKernel_apply (pairStep Φ) (measurable_of_countable _) μ q

private lemma measure_ext_of_finite_singleton {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ₁ μ₂ : Measure α}
    (h : ∀ a : α, μ₁ {a} = μ₂ {a}) : μ₁ = μ₂ := by
  ext s _
  have := Fintype.ofFinite α
  classical
  let fs := s.toFinite.toFinset
  have hs_eq : s = ⋃ a ∈ fs, ({a} : Set α) := by
    ext x; simp [fs]
  have hdisj : Set.PairwiseDisjoint (fs : Set α) (fun a : α ↦ ({a} : Set α)) :=
    fun _ _ _ _ hab ↦ Set.disjoint_singleton.mpr hab
  rw [hs_eq, measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _),
    measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _)]
  exact Finset.sum_congr rfl fun a _ ↦ h a

private lemma pairKernel_pow_succ_apply [Finite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {p : ℕ}
    [MeasurableSpace (Fin p → Option V)] [MeasurableSingletonClass (Fin p → Option V)]
    (Φ : (Fin p → Option V) → V → Option (Fin p)) (μ : Measure V) [SFinite μ]
    (m : ℕ) (x : Fin p → Option V) (v : V) :
    (pairKernel Φ μ ^ (m + 1)) (x, v) =
      ((srsKernel (wordStep Φ) (measurable_of_countable _) μ ^ m) (wordStep Φ x v)).prod μ := by
  let κ := srsKernel (wordStep Φ) (measurable_of_countable _) μ
  induction m with
  | zero =>
    refine measure_ext_of_finite_singleton fun ⟨y, w⟩ ↦ ?_
    rw [pow_one, pairKernel_apply,
      Measure.map_apply (measurable_of_countable _) (measurableSet_singleton (y, w)),
      pow_zero, Kernel.one_def, Kernel.id_apply]
    conv_rhs => rw [← Set.singleton_prod_singleton, Measure.prod_prod, Measure.dirac_apply]
    by_cases hxy : y = wordStep Φ x v
    · subst hxy
      have hpre : (fun v' ↦ (wordStep Φ x v, v')) ⁻¹' {(wordStep Φ x v, w)} = {w} := by
        ext v'; simp
      rw [hpre, Set.indicator_of_mem rfl, Pi.one_apply, one_mul]
    · have hpre : (fun v' ↦ (wordStep Φ x v, v')) ⁻¹' {(y, w)} = ∅ := by
        ext v'; simp [Ne.symm hxy]
      rw [hpre, measure_empty, Set.indicator_of_notMem (by simp [Ne.symm hxy]), zero_mul]
  | succ m ih =>
    rw [show m + 1 + 1 = 1 + (m + 1) by omega, Kernel.pow_add, pow_one, Kernel.comp_apply, ih]
    refine measure_ext_of_finite_singleton fun ⟨y, w⟩ ↦ ?_
    rw [Measure.bind_apply (measurableSet_singleton (y, w)) (pairKernel Φ μ).aemeasurable]
    conv_rhs => rw [← Set.singleton_prod_singleton, Measure.prod_prod]
    have hl : ∀ q : (Fin p → Option V) × V, pairKernel Φ μ q {(y, w)} =
        ((fun u : V ↦ wordStep Φ q.1 u) ⁻¹' {y}).indicator (1 : V → ℝ≥0∞) q.2 * μ {w} := by
      rintro ⟨z, u⟩
      rw [pairKernel_apply,
        Measure.map_apply (measurable_of_countable _) (measurableSet_singleton (y, w))]
      by_cases hzu : wordStep Φ z u = y
      · have hpre : (fun v' ↦ (wordStep Φ z u, v')) ⁻¹' {(y, w)} = {w} := by
          ext v'; simp [hzu]
        rw [hpre, Set.indicator_of_mem (by simpa using hzu), Pi.one_apply, one_mul]
      · have hpre : (fun v' ↦ (wordStep Φ z u, v')) ⁻¹' {(y, w)} = ∅ := by
          ext v'; simp [hzu]
        rw [hpre, measure_empty, Set.indicator_of_notMem (by simpa using hzu), zero_mul]
    simp_rw [hl]
    rw [lintegral_prod _ (measurable_of_countable _).aemeasurable]
    have hinner : ∀ z : Fin p → Option V,
        (∫⁻ u : V, ((fun u : V ↦ wordStep Φ z u) ⁻¹' {y}).indicator (1 : V → ℝ≥0∞) u *
          μ {w} ∂μ) = κ z {y} * μ {w} := fun z ↦ by
      rw [lintegral_mul_const _ (measurable_of_countable _),
        lintegral_indicator_one ((measurableSet_singleton y).preimage (measurable_of_countable _)),
        srsKernel_apply, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton y)]
    simp_rw [hinner, lintegral_mul_const _ ((κ.measurable_coe (measurableSet_singleton y))),
      ← Measure.bind_apply (measurableSet_singleton y) κ.aemeasurable]
    have hcomp : κ ∘ₘ (κ ^ m) (wordStep Φ x v) = (κ ^ (m + 1)) (wordStep Φ x v) := by
      rw [← Kernel.comp_apply, show m + 1 = 1 + m by omega, Kernel.pow_add, pow_one]
    rw [hcomp]

/-- If `π` is invariant for `srsKernel (wordStep Φ) _ μ`, then `π.prod μ` is invariant for
`pairKernel Φ μ`. -/
theorem invariant_pairKernel_prod [Finite V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {p : ℕ} [MeasurableSpace (Fin p → Option V)] [MeasurableSingletonClass (Fin p → Option V)]
    {Φ : (Fin p → Option V) → V → Option (Fin p)} {μ : Measure V} [SFinite μ]
    {π : Measure (Fin p → Option V)}
    (hπ : (srsKernel (wordStep Φ) (measurable_of_countable _) μ).Invariant π) :
    (pairKernel Φ μ).Invariant (π.prod μ) := by
  let κ := srsKernel (wordStep Φ) (measurable_of_countable _) μ
  rw [Kernel.Invariant]
  refine measure_ext_of_finite_singleton fun ⟨y, w⟩ ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton (y, w)) (pairKernel Φ μ).aemeasurable]
  conv_rhs => rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  have hl : ∀ q : (Fin p → Option V) × V, pairKernel Φ μ q {(y, w)} =
      ((fun u : V ↦ wordStep Φ q.1 u) ⁻¹' {y}).indicator (1 : V → ℝ≥0∞) q.2 * μ {w} := by
    rintro ⟨z, u⟩
    rw [pairKernel_apply,
      Measure.map_apply (measurable_of_countable _) (measurableSet_singleton (y, w))]
    by_cases hzu : wordStep Φ z u = y
    · have hpre : (fun v' ↦ (wordStep Φ z u, v')) ⁻¹' {(y, w)} = {w} := by
        ext v'; simp [hzu]
      rw [hpre, Set.indicator_of_mem (by simpa using hzu), Pi.one_apply, one_mul]
    · have hpre : (fun v' ↦ (wordStep Φ z u, v')) ⁻¹' {(y, w)} = ∅ := by
        ext v'; simp [hzu]
      rw [hpre, measure_empty, Set.indicator_of_notMem (by simpa using hzu), zero_mul]
  simp_rw [hl]
  rw [lintegral_prod _ (measurable_of_countable _).aemeasurable]
  have hinner : ∀ z : Fin p → Option V,
      (∫⁻ u : V, ((fun u : V ↦ wordStep Φ z u) ⁻¹' {y}).indicator (1 : V → ℝ≥0∞) u *
        μ {w} ∂μ) = κ z {y} * μ {w} := fun z ↦ by
    rw [lintegral_mul_const _ (measurable_of_countable _),
      lintegral_indicator_one ((measurableSet_singleton y).preimage (measurable_of_countable _)),
      srsKernel_apply, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton y)]
  simp_rw [hinner, lintegral_mul_const _ (κ.measurable_coe (measurableSet_singleton y)),
    ← Measure.bind_apply (measurableSet_singleton y) κ.aemeasurable]
  exact congrArg (· * μ {w}) (congrArg (fun ν : Measure _ ↦ ν {y}) hπ)

/-- Whenever `srsKernel (wordStep Φ) _ μ` is unichain, `pairKernel Φ μ` is also unichain. -/
theorem isUnichain_pairKernel [Finite V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {p : ℕ} [MeasurableSpace (Fin p → Option V)] [MeasurableSingletonClass (Fin p → Option V)]
    {Φ : (Fin p → Option V) → V → Option (Fin p)} {μ : Measure V} [IsProbabilityMeasure μ]
    (hU : IsUnichainKernel (srsKernel (wordStep Φ) (measurable_of_countable _) μ)) :
    IsUnichainKernel (pairKernel Φ μ) := by
  let κ := srsKernel (wordStep Φ) (measurable_of_countable _) μ
  have : Nonempty (Fin p → Option V) := ⟨emptyBuffer V p⟩
  obtain ⟨yStar, hyStar⟩ := (isUnichainKernel_iff_exists_forall_reaches κ).mp hU
  have hv_ex : ∃ vStar : V, 0 < μ {vStar} := by
    have := Fintype.ofFinite V
    have hsum : ∑ v : V, μ {v} = 1 := by
      rw [← measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
        (fun _ _ ↦ measurableSet_singleton _),
        show (⋃ v ∈ (Finset.univ : Finset V), ({v} : Set V)) = Set.univ from by ext x; simp,
        measure_univ]
    by_contra hall; push Not at hall
    have h0 : ∀ v : V, μ {v} = 0 := fun v ↦ le_antisymm (hall v) zero_le
    simp [h0] at hsum
  obtain ⟨vStar, hvStar⟩ := hv_ex
  refine (isUnichainKernel_iff_exists_forall_reaches (pairKernel Φ μ)).mpr
    ⟨(yStar, vStar), fun ⟨x, v⟩ ↦ ?_⟩
  obtain ⟨n, hn⟩ := (Kernel.reaches_def (wordStep Φ x v) yStar).mp (hyStar (wordStep Φ x v))
  refine (Kernel.reaches_def (x, v) (yStar, vStar)).mpr ⟨n + 1, ?_⟩
  rw [pairKernel_pow_succ_apply, ← Set.singleton_prod_singleton, Measure.prod_prod]
  exact ENNReal.mul_pos hn.ne' hvStar.ne'

/-- Unique stationary measure of `pairKernel Φ μ` equals `hU.stationary.prod μ`. -/
theorem stationary_pairKernel_eq_prod [Finite V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {p : ℕ} [MeasurableSpace (Fin p → Option V)] [MeasurableSingletonClass (Fin p → Option V)]
    {Φ : (Fin p → Option V) → V → Option (Fin p)} {μ : Measure V} [IsProbabilityMeasure μ]
    (hU : IsUnichainKernel (srsKernel (wordStep Φ) (measurable_of_countable _) μ)) :
    (isUnichain_pairKernel hU).stationary = hU.stationary.prod μ := by
  have : IsProbabilityMeasure hU.stationary := hU.isProbabilityMeasure_stationary
  exact ((isUnichain_pairKernel hU).eq_stationary
    (invariant_pairKernel_prod hU.invariant_stationary)).symm

private lemma tendsto_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simpa only [Finset.sum_insert hx] using
      (hf x (Finset.mem_insert_self x s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Ergodic Cesàro convergence of empirical loss frequency (`subsubsec:compare`, L1967–1977)**:
along `markovChainLaw ν (pairKernel Φ μ)`, the time average of `1_{slot0LossPairs Φ i}` over
steps `1, …, N` converges almost surely to `stationaryLossRate hU.stationary Φ μ i`. -/
theorem ae_tendsto_lossFreq_pairKernel [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {p : ℕ} [NeZero p]
    [MeasurableSpace (Fin p → Option V)] [MeasurableSingletonClass (Fin p → Option V)]
    {Φ : (Fin p → Option V) → V → Option (Fin p)} {μ : Measure V} [IsProbabilityMeasure μ]
    (hU : IsUnichainKernel (srsKernel (wordStep Φ) (measurable_of_countable _) μ))
    (ν : Measure ((Fin p → Option V) × V)) (i : V) :
    ∀ᵐ ω ∂markovChainLaw ν (pairKernel Φ μ),
      Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
        (slot0LossPairs Φ i).indicator (fun _ ↦ (1 : ℝ)) (ω (k + 1)))
        atTop (𝓝 (stationaryLossRate hU.stationary Φ μ i)) := by
  classical
  let P := pairKernel Φ μ
  let hPU := isUnichain_pairKernel hU
  let A : Finset ((Fin p → Option V) × V) :=
    Finset.univ.filter (fun q ↦ q ∈ slot0LossPairs Φ i)
  have hae : ∀ᵐ ω ∂markovChainLaw ν P, ∀ q ∈ A,
      Tendsto (fun N : ℕ ↦ (visitCount (fun k ↦ ω (k + 1)) q N : ℝ) / N)
        atTop (𝓝 (hPU.stationary.real {q})) := by
    have hall : ∀ᵐ ω ∂markovChainLaw ν P, ∀ q : (Fin p → Option V) × V,
        Tendsto (fun N : ℕ ↦ (visitCount (fun k ↦ ω (k + 1)) q N : ℝ) / N)
          atTop (𝓝 (hPU.stationary.real {q})) :=
      ae_all_iff.mpr fun q ↦ hPU.ae_tendsto_visitCount_div_markovChainLaw ν q
    filter_upwards [hall] with ω hω q _
    exact hω q
  have hsum_stat : ∑ q ∈ A, hPU.stationary.real {q} = stationaryLossRate hU.stationary Φ μ i := by
    have : IsProbabilityMeasure hU.stationary := hU.isProbabilityMeasure_stationary
    rw [stationary_pairKernel_eq_prod hU, stationaryLossRate_eq_prod_real]
    have hA_set : (slot0LossPairs Φ i) = ⋃ q ∈ A, ({q} : Set ((Fin p → Option V) × V)) := by
      ext q; simp [A]
    have hdisj : Set.PairwiseDisjoint (A : Set ((Fin p → Option V) × V))
        (fun q ↦ ({q} : Set ((Fin p → Option V) × V))) :=
      fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
    rw [Measure.real_def, hA_set,
      measure_biUnion_finset hdisj (fun q _ ↦ measurableSet_singleton q),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    rfl
  filter_upwards [hae] with ω hω
  have htend := tendsto_finset_sum' A fun q hq ↦ hω q hq
  rw [hsum_stat] at htend
  refine htend.congr fun N ↦ ?_
  have hcount : ∑ q ∈ A, (visitCount (fun k ↦ ω (k + 1)) q N : ℝ) =
      ∑ k ∈ Finset.range N, (slot0LossPairs Φ i).indicator (fun _ ↦ (1 : ℝ)) (ω (k + 1)) := by
    have hq_sum : ∀ q : (Fin p → Option V) × V,
        (visitCount (fun k ↦ ω (k + 1)) q N : ℝ) =
          ∑ k ∈ Finset.range N, if ω (k + 1) = q then (1 : ℝ) else 0 := fun q ↦ by
      rw [visitCount_eq_count, Nat.count_eq_card_filter_range, Finset.card_filter]
      simp
    simp_rw [hq_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hmem : ω (k + 1) ∈ A
    · have huniq : ∑ q ∈ A, (if ω (k + 1) = q then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single (ω (k + 1)) (fun _ _ hne ↦ by simp [hne.symm])
          (fun h ↦ (h hmem).elim)]
        simp
      have hslot : ω (k + 1) ∈ slot0LossPairs Φ i := (Finset.mem_filter.mp hmem).2
      rw [huniq, Set.indicator_of_mem hslot]
    · have hzero : ∑ q ∈ A, (if ω (k + 1) = q then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun q hq ↦ by simp [show ω (k + 1) ≠ q from fun heq ↦ hmem (heq ▸ hq)]
      have hnslot : ω (k + 1) ∉ slot0LossPairs Φ i := fun h ↦
        hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [hzero, Set.indicator_of_notMem hnslot]
  rw [← Finset.sum_div, hcount, one_div, div_eq_inv_mul]

/-- **Ergodic Cesàro convergence of total loss frequency (`subsubsec:compare`, L1978)**: along
`markovChainLaw ν (pairKernel Φ μ)`, the empirical frequency of losing any item at slot `0`
converges a.s. to `totalLossRate hU.stationary Φ μ`. -/
theorem ae_tendsto_totalLossFreq_pairKernel [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {p : ℕ} [NeZero p]
    [MeasurableSpace (Fin p → Option V)] [MeasurableSingletonClass (Fin p → Option V)]
    {Φ : (Fin p → Option V) → V → Option (Fin p)} {μ : Measure V} [IsProbabilityMeasure μ]
    (hU : IsUnichainKernel (srsKernel (wordStep Φ) (measurable_of_countable _) μ))
    (ν : Measure ((Fin p → Option V) × V)) :
    ∀ᵐ ω ∂markovChainLaw ν (pairKernel Φ μ),
      Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
        (⋃ i : V, slot0LossPairs Φ i).indicator (fun _ ↦ (1 : ℝ)) (ω (k + 1)))
        atTop (𝓝 (totalLossRate hU.stationary Φ μ)) := by
  classical
  have hae : ∀ᵐ ω ∂markovChainLaw ν (pairKernel Φ μ), ∀ i : V,
      Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
        (slot0LossPairs Φ i).indicator (fun _ ↦ (1 : ℝ)) (ω (k + 1)))
        atTop (𝓝 (stationaryLossRate hU.stationary Φ μ i)) :=
    ae_all_iff.mpr fun i ↦ ae_tendsto_lossFreq_pairKernel hU ν i
  filter_upwards [hae] with ω hω
  have htend := tendsto_finset_sum' (Finset.univ : Finset V) fun i _ ↦ hω i
  rw [← totalLossRate_def] at htend
  refine htend.congr fun N ↦ ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hex : ω (k + 1) ∈ ⋃ i : V, slot0LossPairs Φ i
  · obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hex
    rw [Set.indicator_of_mem hex, Finset.sum_eq_single i₀]
    · rw [Set.indicator_of_mem hi₀]
    · intro j _ hj
      have hnj : ω (k + 1) ∉ slot0LossPairs Φ j := fun hjmem ↦
        hj (Option.some.inj (hjmem.1.symm.trans hi₀.1))
      rw [Set.indicator_of_notMem hnj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [Set.indicator_of_notMem hex]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hnj : ω (k + 1) ∉ slot0LossPairs Φ j := fun hjmem ↦ hex (Set.mem_iUnion.mpr ⟨j, hjmem⟩)
    rw [Set.indicator_of_notMem hnj]

/-- Specialization of `ae_tendsto_lossFreq_pairKernel` to any `IsCompatibleOnlyPolicy G p Φ`
(including `FCFM` and `LCFM`), deriving unichainness and stationary law directly from
`prop_detpatience_algo3`. -/
theorem ae_tendsto_lossFreq_of_isCompatibleOnlyPolicy [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (p : ℕ) [NeZero p]
    [MeasurableSpace (Fin p → Option V)] [MeasurableSingletonClass (Fin p → Option V)]
    {Φ : (Fin p → Option V) → V → Option (Fin p)}
    (hcompat : IsCompatibleOnlyPolicy G p Φ) (μ : Measure V) [IsProbabilityMeasure μ]
    (ν : Measure ((Fin p → Option V) × V)) (i : V) :
    ∃ (π : Measure (Fin p → Option V)), IsProbabilityMeasure π ∧
      (srsKernel (wordStep Φ) (measurable_of_countable _) μ).Invariant π ∧
      ∀ᵐ ω ∂markovChainLaw ν (pairKernel Φ μ),
        Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
          (slot0LossPairs Φ i).indicator (fun _ ↦ (1 : ℝ)) (ω (k + 1)))
          atTop (𝓝 (stationaryLossRate π Φ μ i)) := by
  obtain ⟨hU, _, _, _, _, _, π, hprob, hinv, _, _, _⟩ :=
    prop_detpatience_algo3 G p hcompat μ
  have hpi : π = hU.stationary := hU.eq_stationary hinv
  refine ⟨π, hprob, hinv, ?_⟩
  simpa [hpi] using ae_tendsto_lossFreq_pairKernel hU ν i

end LossRateAndErgodicLimit

end Papers.arxiv_2202_09341
