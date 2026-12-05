module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lucas Blakeslee,
"On the Genus of Random Regular Graphs", arXiv:2210.15162 (v2),
https://arxiv.org/abs/2210.15162. Original paper copyright (c) 2022 Lucas Blakeslee,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import PaperLib.Probability.Combinatorics.ConfigurationModel.Basic

import PaperLib.Probability.Combinatorics.ConfigurationModel.SimpleProbBase
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Random Regular Graphs and High-Probability Asymptotics

This module establishes the probabilistic foundations and high-probability asymptotic API for the
asymptotic genus theory of random `d`-regular simple graphs:

1. **Uniform random `d`-regular graph law**: the constant degree sequence
   `Papers.arxiv_2210_15162.regularDegreeSeq`, the uniform measure
   `Papers.arxiv_2210_15162.uniformRegularMeasure` on `d`-regular simple graphs on `Fin n`,
   parity necessity `Even (d * n)`, and nonemptiness and `IsProbabilityMeasure` in the asymptotic
   regime `1000 * d ^ 2 ≤ n`.
2. **Admissible parity filter and high-probability asymptotics**: the parity-admissible filter
   `Papers.arxiv_2210_15162.regularAdmissibleFilter` along which `n → ∞` through `Even (d * n)`,
   the event predicate `Papers.arxiv_2210_15162.WithHighProbability`, monotonicity and
   conjunction combinators, complement tail-bound criteria, and
   `Papers.arxiv_2210_15162.IsLittleOWithHighProbability`.

## Main declarations

- `Papers.arxiv_2210_15162.regularDegreeSeq`,
  `Papers.arxiv_2210_15162.uniformRegularMeasure`,
  `Papers.arxiv_2210_15162.uniformRegularMeasure_eq_uniformOn`,
  `Papers.arxiv_2210_15162.mem_prescribedDegreeSet_regularDegreeSeq`,
  `Papers.arxiv_2210_15162.mem_prescribedDegreeSet_regularDegreeSeq_iff`,
  `Papers.arxiv_2210_15162.even_mul_of_nonempty_prescribedDegreeSet_regularDegreeSeq`,
  `Papers.arxiv_2210_15162.nonempty_prescribedDegreeSet_regularDegreeSeq`,
  `Papers.arxiv_2210_15162.isProbabilityMeasure_uniformRegularMeasure`.
- `Papers.arxiv_2210_15162.regularAdmissibleFilter`,
  `Papers.arxiv_2210_15162.neBot_regularAdmissibleFilter`,
  `Papers.arxiv_2210_15162.instNeBotRegularAdmissibleFilter`,
  `Papers.arxiv_2210_15162.regularAdmissibleFilter_eq_atTop_of_even`,
  `Papers.arxiv_2210_15162.eventually_regularAdmissibleFilter`,
  `Papers.arxiv_2210_15162.eventually_even_and_ge_regularAdmissibleFilter`,
  `Papers.arxiv_2210_15162.WithHighProbability`,
  `Papers.arxiv_2210_15162.WithHighProbability.mono_regular`,
  `Papers.arxiv_2210_15162.WithHighProbability.mono`,
  `Papers.arxiv_2210_15162.WithHighProbability.and`,
  `Papers.arxiv_2210_15162.withHighProbability_of_eventually_compl_le`,
  `Papers.arxiv_2210_15162.withHighProbability_of_eventually_regular`,
  `Papers.arxiv_2210_15162.IsLittleOWithHighProbability`.

## Source correspondence

`arXiv:2210.15162v2`, Section 2 (Results):
- Random `d`-regular simple graph model, `with high probability`, and `f(G) = o(h(n))` w.h.p.
  (Section 2, opening paragraph): `regularDegreeSeq`, `uniformRegularMeasure`,
  `regularAdmissibleFilter`, `WithHighProbability`, `IsLittleOWithHighProbability`.
-/

public section

namespace Papers.arxiv_2210_15162

open SimpleGraph MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Random `d`-regular simple graph law -/

section RegularLaw

/-- The constant degree sequence `fun _ ↦ d` on `Fin n` for `d`-regular simple graphs on `n`
vertices. -/
def regularDegreeSeq (n d : ℕ) : Fin n → ℕ :=
  fun _ ↦ d

/-- Definitional equality for `Papers.arxiv_2210_15162.regularDegreeSeq`. -/
theorem regularDegreeSeq_def (n d : ℕ) :
    regularDegreeSeq n d = fun _ ↦ d := by rfl

@[simp, grind =]
theorem regularDegreeSeq_apply (n d : ℕ) (v : Fin n) :
    regularDegreeSeq n d v = d := by rfl

/-- The uniform probability measure on `d`-regular simple graphs on `Fin n`, defined as
`uniformPrescribedDegreeMeasure (regularDegreeSeq n d)`. -/
noncomputable def uniformRegularMeasure (n d : ℕ) : MeasureTheory.Measure (SimpleGraph (Fin n)) :=
  uniformPrescribedDegreeMeasure (regularDegreeSeq n d)

/-- Definitional equality for `Papers.arxiv_2210_15162.uniformRegularMeasure`. -/
theorem uniformRegularMeasure_def (n d : ℕ) :
    uniformRegularMeasure n d = uniformPrescribedDegreeMeasure (regularDegreeSeq n d) := by rfl

/-- `uniformRegularMeasure n d` coincides with `ProbabilityTheory.uniformOn` on the set of
`d`-regular simple graphs `prescribedDegreeSet (regularDegreeSeq n d)`. -/
theorem uniformRegularMeasure_eq_uniformOn (n d : ℕ) :
    uniformRegularMeasure n d =
      ProbabilityTheory.uniformOn (prescribedDegreeSet (regularDegreeSeq n d)) :=
  uniformPrescribedDegreeMeasure_def (regularDegreeSeq n d)

/-- Decidability-free `Set.ncard` characterization of membership in
`prescribedDegreeSet (regularDegreeSeq n d)`. -/
theorem mem_prescribedDegreeSet_regularDegreeSeq {n d : ℕ} {G : SimpleGraph (Fin n)} :
    G ∈ prescribedDegreeSet (regularDegreeSeq n d) ↔
      ∀ v : Fin n, (G.neighborSet v).ncard = d := by
  simp [mem_prescribedDegreeSet]

/-- For a graph `G : SimpleGraph (Fin n)` with decidable adjacency, membership in
`prescribedDegreeSet (regularDegreeSeq n d)` is equivalent to `G.IsRegularOfDegree d`. -/
theorem mem_prescribedDegreeSet_regularDegreeSeq_iff {n d : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] :
    G ∈ prescribedDegreeSet (regularDegreeSeq n d) ↔ G.IsRegularOfDegree d := by
  rw [mem_prescribedDegreeSet_iff_degree]
  simp [IsRegularOfDegree]

/-- Necessary handshaking parity condition: if `prescribedDegreeSet (regularDegreeSeq n d)` is
nonempty, then `Even (d * n)`. -/
theorem even_mul_of_nonempty_prescribedDegreeSet_regularDegreeSeq {n d : ℕ}
    (hne : (prescribedDegreeSet (regularDegreeSeq n d)).Nonempty) :
    Even (d * n) := by
  classical
  obtain ⟨G, hG⟩ := hne
  have hdeg : ∀ v : Fin n, G.degree v = d :=
    mem_prescribedDegreeSet_regularDegreeSeq_iff.mp hG
  have hsum : ∑ v : Fin n, G.degree v = 2 * #G.edgeFinset :=
    G.sum_degrees_eq_twice_card_edges
  have hconst : ∑ v : Fin n, G.degree v = d * n := by
    simp [hdeg, Nat.mul_comm]
  exact ⟨#G.edgeFinset, by omega⟩

/-- Existence of `d`-regular simple graphs on `Fin n` in the asymptotic regime: whenever
`Even (d * n)` and `1000 * d ^ 2 ≤ n`, `prescribedDegreeSet (regularDegreeSeq n d)` is nonempty. -/
theorem nonempty_prescribedDegreeSet_regularDegreeSeq {n d : ℕ}
    (heven : Even (d * n)) (hn : 1000 * d ^ 2 ≤ n) :
    (prescribedDegreeSet (regularDegreeSeq n d)).Nonempty := by
  by_cases hd0 : d = 0
  · subst hd0
    exact ⟨⊥, mem_prescribedDegreeSet_regularDegreeSeq_iff.mpr IsRegularOfDegree.bot⟩
  · have hsum_eq : ∑ v : Fin n, regularDegreeSeq n d v = d * n := by
      simp [Nat.mul_comm]
    have hsup_le : Finset.univ.sup (regularDegreeSeq n d) ≤ d :=
      Finset.sup_le fun _ _ ↦ le_rfl
    have hsup3 : (Finset.univ.sup (regularDegreeSeq n d)) ^ 3 ≤ d ^ 3 :=
      Nat.pow_le_pow_left hsup_le 3
    have hL : 1000 * (Finset.univ.sup (regularDegreeSeq n d)) ^ 3 ≤
        ∑ v : Fin n, regularDegreeSeq n d v := by
      rw [hsum_eq]
      calc 1000 * (Finset.univ.sup (regularDegreeSeq n d)) ^ 3
          ≤ 1000 * d ^ 3 := Nat.mul_le_mul_left 1000 hsup3
        _ = d * (1000 * d ^ 2) := by ring
        _ ≤ d * n := Nat.mul_le_mul_left d hn
    have hpos : 0 < #(pairingClass (regularDegreeSeq n d) 0 0 0) :=
      card_pairingClass_zero_pos (regularDegreeSeq n d) (hsum_eq ▸ heven) hL
    obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hpos
    have hsimple : IsSimplePairing σ := mem_pairingClass_zero_iff.mp hσ
    exact ⟨pairingToSimpleGraph σ,
      mem_prescribedDegreeSet_iff_degree.mpr hsimple.degree_pairingToSimpleGraph⟩

/-- Whenever `Even (d * n)` and `1000 * d ^ 2 ≤ n`, `uniformRegularMeasure n d` is a probability
measure on `SimpleGraph (Fin n)`. -/
theorem isProbabilityMeasure_uniformRegularMeasure {n d : ℕ}
    (heven : Even (d * n)) (hn : 1000 * d ^ 2 ≤ n) :
    MeasureTheory.IsProbabilityMeasure (uniformRegularMeasure n d) := by
  rw [uniformRegularMeasure_def]
  exact isProbabilityMeasure_uniformPrescribedDegreeMeasure
    (nonempty_prescribedDegreeSet_regularDegreeSeq heven hn)

end RegularLaw

/-! ### 2. Admissible parity filter and high-probability asymptotics -/

section Asymptotics

/-- The parity-admissible asymptotic filter on vertex counts `n : ℕ` for `d`-regular graphs,
defined as `Filter.atTop ⊓ Filter.principal {n : ℕ | Even (d * n)}`. -/
def regularAdmissibleFilter (d : ℕ) : Filter ℕ :=
  Filter.atTop ⊓ Filter.principal {n : ℕ | Even (d * n)}

/-- Definitional equality for `Papers.arxiv_2210_15162.regularAdmissibleFilter`. -/
theorem regularAdmissibleFilter_def (d : ℕ) :
    regularAdmissibleFilter d = Filter.atTop ⊓ Filter.principal {n : ℕ | Even (d * n)} := by rfl

/-- `regularAdmissibleFilter d` is nontrivial for every degree `d : ℕ` since all even vertex counts
`2 * k` satisfy `Even (d * (2 * k))`. -/
theorem neBot_regularAdmissibleFilter (d : ℕ) : (regularAdmissibleFilter d).NeBot := by
  rw [regularAdmissibleFilter_def, Filter.inf_principal_neBot_iff]
  intro U hU
  obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hU
  exact ⟨2 * N, hN (2 * N) (by omega), ⟨d * N, by ring⟩⟩

/-- Typeclass instance witnessing that `regularAdmissibleFilter d` is nontrivial. -/
scoped instance instNeBotRegularAdmissibleFilter (d : ℕ) : (regularAdmissibleFilter d).NeBot :=
  neBot_regularAdmissibleFilter d

/-- When `d` is even, `Even (d * n)` holds for every `n : ℕ`, so
`regularAdmissibleFilter d = Filter.atTop`. -/
theorem regularAdmissibleFilter_eq_atTop_of_even {d : ℕ} (hd : Even d) :
    regularAdmissibleFilter d = Filter.atTop := by
  rw [regularAdmissibleFilter_def]
  have huniv : {n : ℕ | Even (d * n)} = Set.univ :=
    Set.eq_univ_of_forall fun n ↦ hd.mul_right n
  rw [huniv, Filter.principal_univ, inf_top_eq]

/-- Characterization of eventual properties along `regularAdmissibleFilter d`. -/
theorem eventually_regularAdmissibleFilter {d : ℕ} {p : ℕ → Prop} :
    (∀ᶠ n in regularAdmissibleFilter d, p n) ↔ ∃ N : ℕ, ∀ n ≥ N, Even (d * n) → p n := by
  rw [regularAdmissibleFilter_def, Filter.eventually_inf_principal, Filter.eventually_atTop]
  rfl

/-- Along `regularAdmissibleFilter d`, `n` eventually satisfies both `Even (d * n)` and `N ≤ n`. -/
theorem eventually_even_and_ge_regularAdmissibleFilter (d N : ℕ) :
    ∀ᶠ n in regularAdmissibleFilter d, Even (d * n) ∧ N ≤ n := by
  rw [regularAdmissibleFilter_def, Filter.eventually_inf_principal]
  exact (Filter.eventually_ge_atTop N).mono fun n hn heven ↦ ⟨heven, hn⟩

/-- A sequence of graph properties `P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop` holds *with high
probability* (`WithHighProbability d P`) for random `d`-regular graphs if
`(uniformRegularMeasure n d).real {G | P n G} → 1` along `regularAdmissibleFilter d`. -/
def WithHighProbability (d : ℕ) (P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop) : Prop :=
  Filter.Tendsto (fun n ↦ (uniformRegularMeasure n d).real {G | P n G})
    (regularAdmissibleFilter d) (nhds 1)

/-- Definitional equality for `Papers.arxiv_2210_15162.WithHighProbability`. -/
theorem withHighProbability_def (d : ℕ) (P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop) :
    WithHighProbability d P =
      Filter.Tendsto (fun n ↦ (uniformRegularMeasure n d).real {G | P n G})
        (regularAdmissibleFilter d) (nhds 1) := by rfl

@[simp, grind =]
theorem withHighProbability_iff {d : ℕ} {P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop} :
    WithHighProbability d P ↔
      Filter.Tendsto (fun n ↦ (uniformRegularMeasure n d).real {G | P n G})
        (regularAdmissibleFilter d) (nhds 1) := Iff.rfl

private lemma uniformRegularMeasure_real_eq_inter_prescribed (n d : ℕ)
    (S : Set (SimpleGraph (Fin n))) :
    (uniformRegularMeasure n d).real S =
      (uniformRegularMeasure n d).real (prescribedDegreeSet (regularDegreeSeq n d) ∩ S) := by
  rw [uniformRegularMeasure_eq_uniformOn]
  have hmeas : MeasurableSet (prescribedDegreeSet (regularDegreeSeq n d)) :=
    (Set.toFinite _).measurableSet
  have heq : ProbabilityTheory.uniformOn (prescribedDegreeSet (regularDegreeSeq n d)) S =
      ProbabilityTheory.uniformOn (prescribedDegreeSet (regularDegreeSeq n d))
        (prescribedDegreeSet (regularDegreeSeq n d) ∩ S) := by
    rw [ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply hmeas,
      ProbabilityTheory.cond_apply hmeas, ← Set.inter_assoc, Set.inter_self]
  simp only [Measure.real, heq]

/-- Eventual monotonicity of `WithHighProbability` restricted to the support
`prescribedDegreeSet (regularDegreeSeq n d)` of `d`-regular graphs. -/
theorem WithHighProbability.mono_regular {d : ℕ} {P Q : ∀ n : ℕ, SimpleGraph (Fin n) → Prop}
    (hP : WithHighProbability d P)
    (himp : ∀ᶠ n in regularAdmissibleFilter d,
      ∀ G ∈ prescribedDegreeSet (regularDegreeSeq n d), P n G → Q n G) :
    WithHighProbability d Q := by
  rw [withHighProbability_iff] at hP ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hP tendsto_const_nhds ?_ ?_
  · refine ((eventually_even_and_ge_regularAdmissibleFilter d (1000 * d ^ 2)).and himp).mono ?_
    rintro n ⟨⟨heven, hn⟩, himp_n⟩
    have : IsProbabilityMeasure (uniformRegularMeasure n d) :=
      isProbabilityMeasure_uniformRegularMeasure heven hn
    rw [uniformRegularMeasure_real_eq_inter_prescribed n d {G | P n G}]
    refine measureReal_mono ?_
    rintro G ⟨hGreg, hPG⟩
    exact himp_n G hGreg hPG
  · refine (eventually_even_and_ge_regularAdmissibleFilter d (1000 * d ^ 2)).mono ?_
    rintro n ⟨heven, hn⟩
    have : IsProbabilityMeasure (uniformRegularMeasure n d) :=
      isProbabilityMeasure_uniformRegularMeasure heven hn
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Pointwise monotonicity of `WithHighProbability`. -/
theorem WithHighProbability.mono {d : ℕ} {P Q : ∀ n : ℕ, SimpleGraph (Fin n) → Prop}
    (hP : WithHighProbability d P) (himp : ∀ n G, P n G → Q n G) :
    WithHighProbability d Q :=
  hP.mono_regular (Filter.Eventually.of_forall fun n G _ ↦ himp n G)

/-- Finite conjunction stability of `WithHighProbability`. -/
theorem WithHighProbability.and {d : ℕ} {P Q : ∀ n : ℕ, SimpleGraph (Fin n) → Prop}
    (hP : WithHighProbability d P) (hQ : WithHighProbability d Q) :
    WithHighProbability d (fun n G ↦ P n G ∧ Q n G) := by
  rw [withHighProbability_iff] at hP hQ ⊢
  have hlow : Filter.Tendsto
      (fun n ↦ (uniformRegularMeasure n d).real {G | P n G} +
        (uniformRegularMeasure n d).real {G | Q n G} - 1)
      (regularAdmissibleFilter d) (nhds 1) := by
    have h := (hP.add hQ).sub (tendsto_const_nhds (x := (1 : ℝ)))
    norm_num at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · refine (eventually_even_and_ge_regularAdmissibleFilter d (1000 * d ^ 2)).mono ?_
    rintro n ⟨heven, hn⟩
    have : IsProbabilityMeasure (uniformRegularMeasure n d) :=
      isProbabilityMeasure_uniformRegularMeasure heven hn
    have hunion := measureReal_union_add_inter (μ := uniformRegularMeasure n d)
      (s := {G | P n G}) ((Set.toFinite {G | Q n G}).measurableSet)
    have hle1 : (uniformRegularMeasure n d).real ({G | P n G} ∪ {G | Q n G}) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hinter : ({G | P n G} ∩ {G | Q n G} : Set (SimpleGraph (Fin n))) =
        {G | P n G ∧ Q n G} := rfl
    rw [hinter] at hunion
    linarith
  · refine (eventually_even_and_ge_regularAdmissibleFilter d (1000 * d ^ 2)).mono ?_
    rintro n ⟨heven, hn⟩
    have : IsProbabilityMeasure (uniformRegularMeasure n d) :=
      isProbabilityMeasure_uniformRegularMeasure heven hn
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Complement tail-bound criterion for `WithHighProbability`: if the complement probability
`(uniformRegularMeasure n d).real {G | ¬ P n G}` is bounded for all `n ≥ N` with `Even (d * n)` by
a deterministic sequence `b : ℕ → ℝ` tending to `0` at `Filter.atTop`, then
`WithHighProbability d P` holds. -/
theorem withHighProbability_of_eventually_compl_le {d : ℕ}
    {P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop} {N : ℕ} {b : ℕ → ℝ}
    (hb : Filter.Tendsto b Filter.atTop (nhds 0))
    (hle : ∀ n ≥ N, Even (d * n) → (uniformRegularMeasure n d).real {G | ¬ P n G} ≤ b n) :
    WithHighProbability d P := by
  rw [withHighProbability_iff]
  have hb_adm : Filter.Tendsto b (regularAdmissibleFilter d) (nhds 0) :=
    hb.mono_left inf_le_left
  have h1sub : Filter.Tendsto (fun n ↦ 1 - b n) (regularAdmissibleFilter d) (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hb_adm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1sub tendsto_const_nhds ?_ ?_
  · refine (eventually_even_and_ge_regularAdmissibleFilter d (max N (1000 * d ^ 2))).mono ?_
    rintro n ⟨heven, hn⟩
    have : IsProbabilityMeasure (uniformRegularMeasure n d) :=
      isProbabilityMeasure_uniformRegularMeasure heven (le_of_max_le_right hn)
    have hcompl : (uniformRegularMeasure n d).real {G | ¬ P n G} =
        1 - (uniformRegularMeasure n d).real {G | P n G} := by
      have hc : ({G : SimpleGraph (Fin n) | ¬ P n G}) = ({G | P n G})ᶜ := rfl
      rw [hc, probReal_compl_eq_one_sub ((Set.toFinite _).measurableSet)]
    have hbn := hle n (le_of_max_le_left hn) heven
    linarith
  · refine (eventually_even_and_ge_regularAdmissibleFilter d (1000 * d ^ 2)).mono ?_
    rintro n ⟨heven, hn⟩
    have : IsProbabilityMeasure (uniformRegularMeasure n d) :=
      isProbabilityMeasure_uniformRegularMeasure heven hn
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Deterministic `d`-regular criterion for `WithHighProbability`: if `P n G` holds for every
`d`-regular graph `G` once `n ≥ N` and `Even (d * n)`, then `WithHighProbability d P` holds. -/
theorem withHighProbability_of_eventually_regular {d : ℕ}
    {P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop}
    (h : ∃ N : ℕ, ∀ n ≥ N, Even (d * n) →
      ∀ G ∈ prescribedDegreeSet (regularDegreeSeq n d), P n G) :
    WithHighProbability d P := by
  obtain ⟨N, hN⟩ := h
  refine withHighProbability_of_eventually_compl_le (N := N) (b := fun _ ↦ 0)
    tendsto_const_nhds fun n hn heven ↦ ?_
  rw [uniformRegularMeasure_real_eq_inter_prescribed]
  have hempty : prescribedDegreeSet (regularDegreeSeq n d) ∩ {G | ¬ P n G} = ∅ := by
    ext G
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
      not_not]
    exact hN n hn heven G
  rw [hempty, measureReal_empty]

/-- Probabilistic little-`o` asymptotic relation `f(G) = o(h(n))` with high probability: for every
constant `c > 0`, the event `f n G < c * h n` holds with high probability under the uniform
`d`-regular graph law. -/
def IsLittleOWithHighProbability (d : ℕ) (f : ∀ n : ℕ, SimpleGraph (Fin n) → ℝ)
    (h : ℕ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → WithHighProbability d (fun n G ↦ f n G < c * h n)

/-- Definitional equality for `Papers.arxiv_2210_15162.IsLittleOWithHighProbability`. -/
theorem isLittleOWithHighProbability_def (d : ℕ) (f : ∀ n : ℕ, SimpleGraph (Fin n) → ℝ)
    (h : ℕ → ℝ) :
    IsLittleOWithHighProbability d f h =
      (∀ c : ℝ, 0 < c → WithHighProbability d (fun n G ↦ f n G < c * h n)) := by rfl

@[simp, grind =]
theorem isLittleOWithHighProbability_iff {d : ℕ} {f : ∀ n : ℕ, SimpleGraph (Fin n) → ℝ}
    {h : ℕ → ℝ} :
    IsLittleOWithHighProbability d f h ↔
      ∀ c : ℝ, 0 < c → WithHighProbability d (fun n G ↦ f n G < c * h n) := Iff.rfl

end Asymptotics

end Papers.arxiv_2210_15162
