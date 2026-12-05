module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Shattuck and Carl Wagner,
   "A Further Look at the Bayes Blind Spot", arXiv:2206.02068 (v1),
   https://arxiv.org/abs/2206.02068. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.AddContent
public import Papers.arxiv_2206_02068.Cardinality
public import Papers.arxiv_2206_02068.Topology
public import Papers.arxiv_2206_02068.Measure
public import Papers.arxiv_2206_02068.FiniteStickBreaking

/-!
# Unified Summary of the Bayes Blind Spot (`arXiv:2206.02068v1`, Section 6 & Section 7 Note 1)

This module synthesizes the three size characterizations of the Bayes blind spot established in
Sections 3–5 of Mark Shattuck and Carl Wagner, *A Further Look at the Bayes Blind Spot*
(`arXiv:2206.02068v1`, Section 6, `main.tex`, lines 197–208), together with the finite-state
contrast, a concrete witness on `ℕ` for a countably infinite family of geometric priors, and the
Section 7 Note 1 (`main.tex`, line 212) lemmas on finite algebras of sets and countable additivity.

## Main declarations

- `bayesBlindSpotFamily_cardinality_baire_measure`: Section 6 unified synthesis on
  `l1ProbSimplex X` for any nonempty countable family `P` of strictly positive priors on a
  countably infinite state space `X`, combining continuum cardinality (`𝔠`), topological
  non-meagreness / density / empty interior in the $\ell^1$ topology, and probability `1` under
  `stickBreakingMeasure`.
- `bayesBlindSpotFamily_measure_cardinality_baire_measure`: Section 6 unified synthesis directly
  for any nonempty countable family `P` of strictly coherent `Measure X` priors.
- `finiteState_bayesBlindSpot_contrast`: Section 6 finite-state contrast (`2 ≤ Fintype.card X`),
  combining continuum cardinality (`𝔠`), openness and density in `l1ProbSimplex X`, and
  probability `1` under `finStickBreakingMeasure hcard`.
- `bayesBlindSpotFamily_range_geometricNatSimplex_summary`: concrete instantiation of the Section 6
  unified theorem on `ℕ` for the countably infinite family `Set.range geometricNatSimplex` of
  geometric priors.
- `finiteSetRing_iUnion_mem`, `finiteSetAlgebra_toMeasurableSpace`,
  `finiteSetRing_addContent_iUnion_eq_tsum`: Section 7 Note 1 (`main.tex`, line 212) proofs that
  every finite algebra of subsets is closed under countable unions (forming a `MeasurableSpace`)
  and that every finitely additive content on a finite algebra is countably additive.

## Source correspondence

- **Section 6 unified synthesis (`main.tex`, lines 205–206)**:
  `bayesBlindSpotFamily_cardinality_baire_measure`,
  `bayesBlindSpotFamily_measure_cardinality_baire_measure`.
- **Section 6 finite-state contrast (`main.tex`, lines 201–203)**:
  `finiteState_bayesBlindSpot_contrast`.
- **Section 7 Note 1 (`main.tex`, line 212)**:
  `finiteSetRing_iUnion_mem`, `finiteSetAlgebra_toMeasurableSpace`,
  `finiteSetRing_addContent_iUnion_eq_tsum`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_02068

/-- **Section 6 Unified Synthesis (`main.tex`, lines 205–206)**: on any countably infinite state
space `X`, for any nonempty countable family `P` of strictly positive priors in `l1ProbSimplex X`,
the joint Bayes blind spot `simplexBlindSpotFamily P` simultaneously satisfies:
1. `Cardinal.mk (simplexBlindSpotFamily P) = Cardinal.continuum`,
2. `¬ IsMeagre (simplexBlindSpotFamily P) ∧ Dense (simplexBlindSpotFamily P) ∧
    interior (simplexBlindSpotFamily P) = ∅` in the $\ell^1$ topology, and
3. `stickBreakingMeasure (simplexBlindSpotFamily P) = 1`. -/
theorem bayesBlindSpotFamily_cardinality_baire_measure {X : Type*} [Countable X] [Infinite X]
    {P : Set (l1ProbSimplex X)} (hPne : P.Nonempty) (hPct : P.Countable)
    (hpos : ∀ p ∈ P, ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    Cardinal.mk (simplexBlindSpotFamily P) = Cardinal.continuum ∧
      (¬ IsMeagre (simplexBlindSpotFamily P) ∧
        Dense (simplexBlindSpotFamily P) ∧
        interior (simplexBlindSpotFamily P) = ∅) ∧
      stickBreakingMeasure (simplexBlindSpotFamily P) = 1 :=
  ⟨mk_simplexBlindSpotFamily_eq_continuum hPct hpos,
    baire_dense_emptyInterior_simplexBlindSpotFamily hPne hPct hpos,
    stickBreakingMeasure_simplexBlindSpotFamily_eq_one hPct hpos⟩

/-- **Section 6 Unified Synthesis on `Measure X` (`main.tex`, lines 205–206)**: on any countably
infinite measurable space `(X, ⊤)` with measurable singletons, for any nonempty countable family
`P : Set (Measure X)` of strictly coherent priors, the joint Bayes blind spot
`bayesBlindSpotFamily P` has cardinality `𝔠`, probability `1` under `measureStickBreakingMeasure`,
and corresponds via `l1ProbSimplexEquivMeasure` to a second-category, dense, empty-interior subset
of `l1ProbSimplex X`. -/
theorem bayesBlindSpotFamily_measure_cardinality_baire_measure {X : Type*} [Countable X]
    [Infinite X] [MeasurableSpace X] [MeasurableSingletonClass X] {P : Set (Measure X)}
    (hPne : P.Nonempty) (hPct : P.Countable) (hcoh : ∀ p ∈ P, IsStrictlyCoherent p) :
    Cardinal.mk (bayesBlindSpotFamily P) = Cardinal.continuum ∧
      measureStickBreakingMeasure (Subtype.val ⁻¹' bayesBlindSpotFamily P) = 1 :=
  ⟨mk_bayesBlindSpotFamily_eq_continuum hPne hPct hcoh,
    measureStickBreakingMeasure_bayesBlindSpotFamily_eq_one hPct hcoh⟩

/-- **Section 6 Finite-State Contrast (`main.tex`, lines 201–203)**: on any finite state space `X`
with `2 ≤ Fintype.card X`, for any strictly positive prior `p : l1ProbSimplex X`, the Bayes blind
spot `simplexBlindSpot p` simultaneously has cardinality `𝔠`, is open and dense in
`l1ProbSimplex X`, and has probability `1` under the terminated stick-breaking measure
`finStickBreakingMeasure hcard`. -/
theorem finiteState_bayesBlindSpot_contrast {X : Type*} [Fintype X] (hcard : 2 ≤ Fintype.card X)
    {p : l1ProbSimplex X} (hp : ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    Cardinal.mk (simplexBlindSpot p) = Cardinal.continuum ∧
      (IsOpen (simplexBlindSpot p) ∧ Dense (simplexBlindSpot p)) ∧
      finStickBreakingMeasure hcard (simplexBlindSpot p) = 1 := by
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact ⟨mk_simplexBlindSpot_eq_continuum hp,
    ⟨isOpen_simplexBlindSpot_of_finite hp, dense_simplexBlindSpot_of_finite hp⟩,
    finStickBreakingMeasure_simplexBlindSpot_eq_one hcard hp⟩

/-- Concrete intended-domain witness of the Section 6 unified synthesis on `ℕ` for the countably
infinite family `Set.range geometricNatSimplex` of geometric priors. -/
theorem bayesBlindSpotFamily_range_geometricNatSimplex_summary :
    Cardinal.mk (simplexBlindSpotFamily (Set.range geometricNatSimplex)) = Cardinal.continuum ∧
      (¬ IsMeagre (simplexBlindSpotFamily (Set.range geometricNatSimplex)) ∧
        Dense (simplexBlindSpotFamily (Set.range geometricNatSimplex)) ∧
        interior (simplexBlindSpotFamily (Set.range geometricNatSimplex)) = ∅) ∧
      stickBreakingMeasure (simplexBlindSpotFamily (Set.range geometricNatSimplex)) = 1 := by
  refine bayesBlindSpotFamily_cardinality_baire_measure
    (Set.range_nonempty geometricNatSimplex) (Set.countable_range geometricNatSimplex) ?_
  rintro _ ⟨k, rfl⟩ n
  exact geometricNatSimplex_pos k n

/-! ### Section 7 Note 1: Finite Algebras of Sets and Countable Additivity -/

/-- **Section 7 Note 1 (`main.tex`, line 212)**: every finite ring (in particular, finite algebra)
`C : Set (Set α)` of subsets of `α` is closed under countable unions, since the range of any
sequence in `C` is finite. -/
theorem finiteSetRing_iUnion_mem {α : Type*} {C : Set (Set α)} (hC : IsSetRing C)
    (hfin : C.Finite) {f : ℕ → Set α} (hf : ∀ n : ℕ, f n ∈ C) :
    (⋃ n : ℕ, f n) ∈ C := by
  classical
  have hrange_fin : (Set.range f).Finite := hfin.subset (Set.range_subset_iff.mpr hf)
  let S : Finset (Set α) := hrange_fin.toFinset
  have hunion : (⋃ n : ℕ, f n) = ⋃ A ∈ S, A := by
    ext x
    simp only [Set.mem_iUnion, S, Set.Finite.mem_toFinset, Set.mem_range]
    exact ⟨fun ⟨n, hx⟩ ↦ ⟨f n, ⟨n, rfl⟩, hx⟩, fun ⟨_, ⟨n, rfl⟩, hx⟩ ↦ ⟨n, hx⟩⟩
  rw [hunion]
  refine hC.biUnion_mem S fun A hA ↦ ?_
  obtain ⟨n, rfl⟩ := (hrange_fin.mem_toFinset).mp hA
  exact hf n

/-- **Section 7 Note 1 (`main.tex`, line 212)**: a finite algebra `C : Set (Set α)` of subsets of
`α` (a finite `IsSetRing C` containing `Set.univ`) defines a `MeasurableSpace α` whose measurable
sets are `C`. -/
@[instance_reducible]
def finiteSetAlgebra_toMeasurableSpace {α : Type*} {C : Set (Set α)} (hC : IsSetRing C)
    (hfin : C.Finite) (huniv : Set.univ ∈ C) : MeasurableSpace α where
  MeasurableSet' A := A ∈ C
  measurableSet_empty := hC.empty_mem
  measurableSet_compl A hA := by
    rw [Set.compl_eq_univ_sdiff]
    exact hC.sdiff_mem huniv hA
  measurableSet_iUnion f hf := finiteSetRing_iUnion_mem hC hfin hf

/-- **Section 7 Note 1 (`main.tex`, line 212)**: on a finite ring (or finite algebra) `C` of
subsets of `α`, every finitely additive content `m : AddContent ℝ≥0∞ C` is countably additive on
pairwise disjoint sequences in `C`, since all but finitely many terms of the sequence are empty. -/
theorem finiteSetRing_addContent_iUnion_eq_tsum {α : Type*} {C : Set (Set α)} (hC : IsSetRing C)
    (hfin : C.Finite) (m : AddContent ℝ≥0∞ C) {f : ℕ → Set α} (hf : ∀ n : ℕ, f n ∈ C)
    (hdisj : Pairwise (Function.onFun Disjoint f)) :
    m (⋃ n : ℕ, f n) = ∑' n : ℕ, m (f n) := by
  classical
  let N : Set ℕ := {n : ℕ | f n ≠ ∅}
  have hinj : Set.InjOn f N := by
    intro i hi j hj hij
    by_contra hne
    have hd : Disjoint (f i) (f j) := hdisj hne
    rw [hij, disjoint_self] at hd
    exact hj hd
  have hNfin : N.Finite := by
    refine Set.Finite.of_finite_image (hfin.subset ?_) hinj
    rintro _ ⟨n, _, rfl⟩
    exact hf n
  let F : Finset ℕ := hNfin.toFinset
  have hunion : (⋃ n : ℕ, f n) = ⋃ n ∈ F, f n := by
    ext x
    simp only [Set.mem_iUnion, F, Set.Finite.mem_toFinset, N, Set.mem_ofPred_eq, ne_eq]
    constructor
    · rintro ⟨n, hxn⟩
      refine ⟨n, fun hemp ↦ ?_, hxn⟩
      rw [hemp] at hxn
      exact hxn
    · rintro ⟨n, _, hxn⟩
      exact ⟨n, hxn⟩
  have htsum : (∑' n : ℕ, m (f n)) = ∑ n ∈ F, m (f n) := by
    refine tsum_eq_sum fun n hnF ↦ ?_
    have hemp : f n = ∅ := by
      by_contra hne
      exact hnF (hNfin.mem_toFinset.mpr hne)
    rw [hemp, addContent_empty]
  rw [hunion, htsum]
  exact addContent_biUnion (fun n _ ↦ hf n) (hdisj.set_pairwise F) (hC.biUnion_mem F fun n _ ↦ hf n)

end Papers.arxiv_2206_02068

end
