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

public import Papers.arxiv_2211_02755.GreedyAndSamples

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Strong Forbidden Sets Lower Bound (Section 4.5)

This module formalizes Section 4.5 of Simon Park, *Extension of Simple Algorithms to the Matroid
Secretary Problem* (`arXiv:2211.02755v1`), including:

1. A refinement of Lemma 45: a public counterexample on
   `U_{1, 2}` showing that the literal statement without `u ∈ MWB(S ∪ {u})` fails for Dynkin's
   algorithm (`SAMPLE`), paired with the sharp repaired lemma adding `u ∈ MWB(S ∪ {u})`.
2. Theorem 46: no online MSP algorithm with sampling threshold
   `p ∈ (0, 1)` has Strong Forbidden Sets of size `1` on the doubled-triangle graphic matroid
   (Figure 4), hence not on all graphic matroids.

## Main definitions

* `Papers.arxiv_2211_02755.doubledTriangleGraph`,
  `Papers.arxiv_2211_02755.doubledTriangleMatroid`,
  `Papers.arxiv_2211_02755.doubledTriangleWeight`: the 3-vertex, 6-edge doubled-triangle
  multigraph of Figure 4 with weights `v(e_{i, j}) = i + 3(j - 1)`.

## Main results

* `Papers.arxiv_2211_02755.counterexample_forbiddenFirstAfterSample_unrepaired`: counterexample
  to the unrepaired literal statement of Lemma 45.
* `Papers.arxiv_2211_02755.lemma_forbiddenFirstAfterSample`: sharp repaired Lemma 45.
* `Papers.arxiv_2211_02755.thm_strongForbiddenSetsSize1`:
  Theorem 46 (impossibility of Strong Forbidden Sets of size `1` on graphic matroids for
  `0 < alg.p < 1`).
-/

public section

open Set Matroid Graph
open scoped Graph

namespace Papers.arxiv_2211_02755

/-! ### Refinement of Lemma 45 -/

section FirstAfterSample

/-- Sharp repaired Lemma 45: if `alg` has Forbidden Sets of any
size `k`, `u` is the first element arriving after the sampling phase (`alg.p ≤ t u` and
`V_{t(u)} ⊆ S`), and `u ∈ MWB(S ∪ {u})`, then `alg` accepts `u`. -/
theorem lemma_forbiddenFirstAfterSample {α : Type*} [Fintype α] {M : Matroid α} {v : α → ℝ}
    {alg : OnlineMSPAlgo M} {k : ℕ} (hFS : HasForbiddenSets M v alg k)
    {t : α → ℝ} (ht_inj : Function.Injective t) (ht_Icc : ∀ x, t x ∈ Icc (0 : ℝ) 1)
    {u : α} (hpu : alg.p ≤ t u) (hfirst : arrivedBefore t (t u) ⊆ sampleSet t alg.p)
    (humwb : u ∈ mwbOn M v (insert u (sampleSet t alg.p))) :
    u ∈ alg.accepted t := by
  obtain ⟨F, _, hFacc⟩ := hasForbiddenSets_iff.mp hFS
  have hV_eq_S : arrivedBefore t (t u) = sampleSet t alg.p :=
    subset_antisymm hfirst (sampleSet_subset_arrivedBefore hpu)
  refine hFacc t ht_inj ht_Icc u hpu (by rwa [hV_eq_S]) ?_
  intro u' ⟨hu'V, hu'S⟩
  exact absurd (hfirst hu'V) hu'S

/-- Weights `v(0) = 1`, `v(1) = 2` on `Fin 2` used to refute the unrepaired Lemma 45. -/
def unifTwoWeight (i : Fin 2) : ℝ :=
  (i.1 : ℝ) + 1

private theorem mwbOn_unif_one_two {S : Set (Fin 2)} {u : Fin 2} :
    u ∈ mwbOn (Matroid.unif 1 2) unifTwoWeight S ↔
      u ∈ S ∧ ∀ x ∈ S, x ≤ u := by
  have hS : S ⊆ (Matroid.unif 1 2).E := by simp [Matroid.unif_ground]
  rw [mem_mwbOn_iff hS]
  have hheavy : {x ∈ S | unifTwoWeight u < unifTwoWeight x} = {x ∈ S | u < x} := by
    ext x
    simp only [mem_ofPred_eq, unifTwoWeight]
    constructor
    · rintro ⟨hx, hlt⟩
      refine ⟨hx, ?_⟩
      have : (u.1 : ℝ) < (x.1 : ℝ) := by linarith
      exact Fin.lt_def.mpr (Nat.cast_lt.mp this)
    · rintro ⟨hx, hlt⟩
      refine ⟨hx, ?_⟩
      have : (u.1 : ℝ) < (x.1 : ℝ) := Nat.cast_lt.mpr (Fin.lt_def.mp hlt)
      linarith
  rw [hheavy]
  constructor
  · rintro ⟨huS, hnotcl⟩
    refine ⟨huS, fun x hxS => ?_⟩
    by_contra hnotle
    have hlt : u < x := not_le.mp hnotle
    have hxbase : (Matroid.unif 1 2).IsBase {x} := by
      rw [Matroid.unif_isBase_iff (by omega), Set.encard_singleton]; rfl
    have hcl_univ : (Matroid.unif 1 2).closure {x} = Set.univ := by
      rw [hxbase.closure_eq, Matroid.unif_ground]
    have hucl : u ∈ (Matroid.unif 1 2).closure {y ∈ S | u < y} := by
      have hsub := (Matroid.unif 1 2).closure_subset_closure
        (singleton_subset_iff.mpr (show x ∈ {y ∈ S | u < y} from ⟨hxS, hlt⟩))
      rw [hcl_univ] at hsub
      exact hsub (mem_univ u)
    exact hnotcl hucl
  · rintro ⟨huS, hmax⟩
    refine ⟨huS, fun hcl => ?_⟩
    have hempty : {x ∈ S | u < x} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hxS hlt
      exact not_le.mpr hlt (hmax x hxS)
    rw [hempty] at hcl
    have hind : (Matroid.unif 1 2).Indep (insert u ∅) := by
      rw [Matroid.unif_indep_iff, insert_empty_eq, Set.encard_singleton]; exact le_rfl
    exact (((Matroid.unif 1 2).empty_indep.insert_indep_iff_of_notMem (notMem_empty u)).mp hind).2
      hcl

/-- Counterexample to the unrepaired literal statement of Lemma 45
(without the hypothesis `u ∈ MWB(S ∪ {u})`): on `U_{1, 2}` with weights `1, 2` and any
`p ∈ (0, 1)`, Dynkin's algorithm (`sampleAlgo`) has Strong Forbidden Sets (hence Forbidden Sets)
of size `1`, yet rejects the lighter element `0` even when `0` is the first element arriving after
the sampling phase (with `1 ∈ S`). -/
theorem counterexample_forbiddenFirstAfterSample_unrepaired {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let alg := sampleAlgo (Matroid.unif 1 2) unifTwoWeight p (le_of_lt hp0) (le_of_lt hp1)
    HasStrongForbiddenSets (Matroid.unif 1 2) unifTwoWeight alg 1 ∧
      ∃ t : Fin 2 → ℝ, Function.Injective t ∧ (∀ x, t x ∈ Icc (0 : ℝ) 1) ∧
        alg.p ≤ t 0 ∧ arrivedBefore t (t 0) ⊆ sampleSet t alg.p ∧ (0 : Fin 2) ∉ alg.accepted t := by
  set alg := sampleAlgo (Matroid.unif 1 2) unifTwoWeight p (le_of_lt hp0) (le_of_lt hp1)
  constructor
  · rw [hasStrongForbiddenSets_iff]
    refine ⟨fun Y u => Y \ {u}, ?_, ?_⟩
    · intro Y u _
      refine ⟨Subset.rfl, ?_⟩
      have hsub : Y \ {u} ⊆ ({u}ᶜ : Set (Fin 2)) := fun x hx => hx.2
      have hcompl : ({u}ᶜ : Set (Fin 2)).ncard = 1 := by
        fin_cases u
        · have heq : ({(⟨0, by decide⟩ : Fin 2)}ᶜ : Set (Fin 2)) = {1} := by
            ext x; fin_cases x <;> simp
          rw [heq, Set.ncard_singleton]
        · have heq : ({(⟨1, by decide⟩ : Fin 2)}ᶜ : Set (Fin 2)) = {0} := by
            ext x; fin_cases x <;> simp
          rw [heq, Set.ncard_singleton]
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (le_of_eq hcompl)
    · intro t _ _ u hpu hu_mwb havoid
      have hpu' : p ≤ t u := by simpa [alg] using hpu
      rw [mem_sampleAlgo_iff]
      have hA_empty : acceptedBefore alg t (t u) = ∅ := by
        ext x
        simp only [mem_acceptedBefore, mem_empty_iff_false, iff_false, not_and]
        intro hxA hlt
        have hxV : x ∈ arrivedBefore t (t u) := mem_arrivedBefore.mpr hlt
        have hxne : x ≠ u := fun h => lt_irrefl _ (h ▸ hlt)
        have hxnotS : x ∉ sampleSet t alg.p := fun hS =>
          alg.notMem_accepted_of_lt t x (mem_sampleSet.mp hS) hxA
        exact havoid x ⟨hxV, hxnotS⟩ ⟨Or.inr hxV, hxne⟩
      refine ⟨hpu', ?_, ?_⟩
      · rw [hA_empty, Matroid.unif_indep_iff, insert_empty_eq, Set.encard_singleton]; exact le_rfl
      · rw [mwbOn_unif_one_two] at hu_mwb ⊢
        refine ⟨mem_insert u _, fun x hx => hu_mwb.2 x ?_⟩
        rcases mem_insert_iff.mp hx with rfl | hxS
        · exact mem_insert x _
        · exact Or.inr (sampleSet_subset_arrivedBefore hpu' hxS)
  · let t : Fin 2 → ℝ := ![(p + 1) / 2, p / 2]
    refine ⟨t, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp [t] at hab ⊢
    · intro x
      fin_cases x <;> simp [t] <;> constructor <;> linarith
    · simp [alg, t]; linarith
    · intro x hx
      rw [mem_arrivedBefore] at hx
      rw [mem_sampleSet]
      fin_cases x
      · exact absurd hx (lt_irrefl _)
      · simp [alg, t]; linarith
    · intro h0acc
      rw [mem_sampleAlgo_iff, mwbOn_unif_one_two] at h0acc
      have h1S : (1 : Fin 2) ∈ sampleSet t p := by rw [mem_sampleSet]; simp [t]; linarith
      have hle := h0acc.2.2.2 1 (Or.inr h1S)
      exact absurd hle (by decide)

end FirstAfterSample

/-! ### Doubled-Triangle Graphic Matroid and Theorem 46 -/

section DoubledTriangle

/-- Endpoint assignment for the 3-vertex, 6-edge doubled-triangle multigraph of Figure 4:
edges `(i, 0)` and `(i, 1)` are parallel on side `i` (`0 ↦ (0, 1)`, `1 ↦ (1, 2)`, `2 ↦ (2, 0)`). -/
def doubledTriangleEnds : Fin 3 × Fin 2 → Fin 3 × Fin 3
  | (⟨0, _⟩, _) => (0, 1)
  | (⟨1, _⟩, _) => (1, 2)
  | (⟨2, _⟩, _) => (2, 0)

/-- The doubled-triangle multigraph of Figure 4 (Theorem 46). -/
def doubledTriangleGraph : Graph (Fin 3) (Fin 3 × Fin 2) :=
  graphOfEnds doubledTriangleEnds

/-- The graphic matroid of the doubled-triangle multigraph. -/
noncomputable def doubledTriangleMatroid : Matroid (Fin 3 × Fin 2) :=
  doubledTriangleGraph.cycleMatroid

/-- Weights `v(e_{i, j}) = i + 3(j - 1)` (with 0-based `Fin 3 × Fin 2`, values `1, 2, 3, 4, 5, 6`)
from the proof of Theorem 46. -/
def doubledTriangleWeight (e : Fin 3 × Fin 2) : ℝ :=
  (e.1.1 : ℝ) + 1 + 3 * (e.2.1 : ℝ)

/-- Ground set of `doubledTriangleMatroid` is `Set.univ`. -/
theorem doubledTriangleMatroid_ground : doubledTriangleMatroid.E = Set.univ :=
  graphOfEnds_cycleMatroid_ground doubledTriangleEnds

private theorem doubledTriangleGraph_isLink (e : Fin 3 × Fin 2) :
    doubledTriangleGraph.IsLink e (doubledTriangleEnds e).1 (doubledTriangleEnds e).2 := by
  rw [doubledTriangleGraph, graphOfEnds_isLink]; exact Or.inl ⟨rfl, rfl⟩

private theorem doubledTriangleGraph_restrict_reachable_iff (S : Set (Fin 3 × Fin 2))
    (e : Fin 3 × Fin 2) :
    (doubledTriangleGraph.restrict S).Reachable
        (doubledTriangleEnds e).1 (doubledTriangleEnds e).2 ↔
      (∃ j : Fin 2, (e.1, j) ∈ S) ∨ (∀ i' : Fin 3, i' ≠ e.1 → ∃ j : Fin 2, (i', j) ∈ S) := by
  rcases e with ⟨i, j0⟩
  constructor
  · intro hr
    by_contra hnot
    push Not at hnot
    obtain ⟨hno_i, i', hi'ne, hno_i'⟩ := hnot
    obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hr
    clear hr
    fin_cases i <;> fin_cases i'
    all_goals try exact absurd rfl hi'ne
    · -- `i = 0, i' = 1`: vertex `1` is isolated (only side `2 = (2, 0)` can be in `S`).
      have hinv : ∀ {x y : Fin 3}, (doubledTriangleGraph.restrict S).Walk x y →
          (x = 1 ↔ y = 1) := by
        intro x y q
        induction q with
        | nil => exact Iff.rfl
        | cons f hf _ ih =>
          rcases hf with ⟨hfS, hfl⟩
          rw [doubledTriangleGraph, graphOfEnds_isLink] at hfl
          rcases f with ⟨fi, fj⟩
          fin_cases fi
          · exact absurd hfS (hno_i fj)
          · exact absurd hfS (hno_i' fj)
          · simp only [doubledTriangleEnds] at hfl
            rcases hfl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
      have h := hinv p; simp [doubledTriangleEnds] at h
    · -- `i = 0, i' = 2`: vertex `0` is isolated.
      have hinv : ∀ {x y : Fin 3}, (doubledTriangleGraph.restrict S).Walk x y →
          (x = 0 ↔ y = 0) := by
        intro x y q
        induction q with
        | nil => exact Iff.rfl
        | cons f hf _ ih =>
          rcases hf with ⟨hfS, hfl⟩
          rw [doubledTriangleGraph, graphOfEnds_isLink] at hfl
          rcases f with ⟨fi, fj⟩
          fin_cases fi
          · exact absurd hfS (hno_i fj)
          · simp only [doubledTriangleEnds] at hfl
            rcases hfl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
          · exact absurd hfS (hno_i' fj)
      have h := hinv p; simp [doubledTriangleEnds] at h
    · -- `i = 1, i' = 0`: vertex `1` is isolated.
      have hinv : ∀ {x y : Fin 3}, (doubledTriangleGraph.restrict S).Walk x y →
          (x = 1 ↔ y = 1) := by
        intro x y q
        induction q with
        | nil => exact Iff.rfl
        | cons f hf _ ih =>
          rcases hf with ⟨hfS, hfl⟩
          rw [doubledTriangleGraph, graphOfEnds_isLink] at hfl
          rcases f with ⟨fi, fj⟩
          fin_cases fi
          · exact absurd hfS (hno_i' fj)
          · exact absurd hfS (hno_i fj)
          · simp only [doubledTriangleEnds] at hfl
            rcases hfl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
      have h := hinv p; simp [doubledTriangleEnds] at h
    · -- `i = 1, i' = 2`: vertex `2` is isolated.
      have hinv : ∀ {x y : Fin 3}, (doubledTriangleGraph.restrict S).Walk x y →
          (x = 2 ↔ y = 2) := by
        intro x y q
        induction q with
        | nil => exact Iff.rfl
        | cons f hf _ ih =>
          rcases hf with ⟨hfS, hfl⟩
          rw [doubledTriangleGraph, graphOfEnds_isLink] at hfl
          rcases f with ⟨fi, fj⟩
          fin_cases fi
          · simp only [doubledTriangleEnds] at hfl
            rcases hfl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
          · exact absurd hfS (hno_i fj)
          · exact absurd hfS (hno_i' fj)
      have h := hinv p; simp [doubledTriangleEnds] at h
    · -- `i = 2, i' = 0`: vertex `0` is isolated.
      have hinv : ∀ {x y : Fin 3}, (doubledTriangleGraph.restrict S).Walk x y →
          (x = 0 ↔ y = 0) := by
        intro x y q
        induction q with
        | nil => exact Iff.rfl
        | cons f hf _ ih =>
          rcases hf with ⟨hfS, hfl⟩
          rw [doubledTriangleGraph, graphOfEnds_isLink] at hfl
          rcases f with ⟨fi, fj⟩
          fin_cases fi
          · exact absurd hfS (hno_i' fj)
          · simp only [doubledTriangleEnds] at hfl
            rcases hfl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
          · exact absurd hfS (hno_i fj)
      have h := hinv p; simp [doubledTriangleEnds] at h
    · -- `i = 2, i' = 1`: vertex `2` is isolated.
      have hinv : ∀ {x y : Fin 3}, (doubledTriangleGraph.restrict S).Walk x y →
          (x = 2 ↔ y = 2) := by
        intro x y q
        induction q with
        | nil => exact Iff.rfl
        | cons f hf _ ih =>
          rcases hf with ⟨hfS, hfl⟩
          rw [doubledTriangleGraph, graphOfEnds_isLink] at hfl
          rcases f with ⟨fi, fj⟩
          fin_cases fi
          · simp only [doubledTriangleEnds] at hfl
            rcases hfl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
          · exact absurd hfS (hno_i' fj)
          · exact absurd hfS (hno_i fj)
      have h := hinv p; simp [doubledTriangleEnds] at h
  · rintro (⟨j, hjS⟩ | hother)
    · have hend : doubledTriangleEnds (i, j) = doubledTriangleEnds (i, j0) := by
        fin_cases i <;> rfl
      have hl : (doubledTriangleGraph.restrict S).IsLink (i, j)
          (doubledTriangleEnds (i, j0)).1 (doubledTriangleEnds (i, j0)).2 := by
        rw [← hend]; exact ⟨hjS, doubledTriangleGraph_isLink (i, j)⟩
      exact hl.reachable
    · fin_cases i
      · obtain ⟨j1, hj1⟩ := hother 1 (by simp)
        obtain ⟨j2, hj2⟩ := hother 2 (by simp)
        have h1 : (doubledTriangleGraph.restrict S).IsLink (2, j2) 0 2 :=
          ⟨hj2, by rw [doubledTriangleGraph, graphOfEnds_isLink]; exact Or.inr ⟨rfl, rfl⟩⟩
        have h2 : (doubledTriangleGraph.restrict S).IsLink (1, j1) 2 1 :=
          ⟨hj1, by rw [doubledTriangleGraph, graphOfEnds_isLink]; exact Or.inr ⟨rfl, rfl⟩⟩
        exact h1.reachable.trans h2.reachable
      · obtain ⟨j0', hj0'⟩ := hother 0 (by simp)
        obtain ⟨j2, hj2⟩ := hother 2 (by simp)
        have h1 : (doubledTriangleGraph.restrict S).IsLink (0, j0') 1 0 :=
          ⟨hj0', by rw [doubledTriangleGraph, graphOfEnds_isLink]; exact Or.inr ⟨rfl, rfl⟩⟩
        have h2 : (doubledTriangleGraph.restrict S).IsLink (2, j2) 0 2 :=
          ⟨hj2, by rw [doubledTriangleGraph, graphOfEnds_isLink]; exact Or.inr ⟨rfl, rfl⟩⟩
        exact h1.reachable.trans h2.reachable
      · obtain ⟨j0', hj0'⟩ := hother 0 (by simp)
        obtain ⟨j1, hj1⟩ := hother 1 (by simp)
        have h1 : (doubledTriangleGraph.restrict S).IsLink (1, j1) 2 1 :=
          ⟨hj1, by rw [doubledTriangleGraph, graphOfEnds_isLink]; exact Or.inr ⟨rfl, rfl⟩⟩
        have h2 : (doubledTriangleGraph.restrict S).IsLink (0, j0') 1 0 :=
          ⟨hj0', by rw [doubledTriangleGraph, graphOfEnds_isLink]; exact Or.inr ⟨rfl, rfl⟩⟩
        exact h1.reachable.trans h2.reachable

/-- Exact closure characterization in `doubledTriangleMatroid`. -/
theorem doubledTriangleMatroid_mem_closure_iff (S : Set (Fin 3 × Fin 2)) (e : Fin 3 × Fin 2) :
    e ∈ doubledTriangleMatroid.closure S ↔
      (∃ j : Fin 2, (e.1, j) ∈ S) ∨ (∀ i' : Fin 3, i' ≠ e.1 → ∃ j : Fin 2, (i', j) ∈ S) := by
  rw [doubledTriangleMatroid, cycleMatroid_mem_closure_iff_reachable
    (show E(doubledTriangleGraph) = Set.univ from graphOfEnds_edgeSet doubledTriangleEnds)
    (doubledTriangleGraph_isLink e),
    doubledTriangleGraph_restrict_reachable_iff]

/-- Exact independence characterization in `doubledTriangleMatroid`: `I` is independent iff it
contains no parallel pair `{(i, 0), (i, 1)}` and does not hit all three sides of the triangle. -/
theorem doubledTriangleMatroid_indep_iff (I : Set (Fin 3 × Fin 2)) :
    doubledTriangleMatroid.Indep I ↔
      (∀ i : Fin 3, ¬ ((i, (0 : Fin 2)) ∈ I ∧ (i, (1 : Fin 2)) ∈ I)) ∧
      ¬ (∀ i : Fin 3, ∃ j : Fin 2, (i, j) ∈ I) := by
  constructor
  · intro hI
    refine ⟨fun i ⟨h0, h1⟩ => ?_, fun hall => ?_⟩
    · have hsub : doubledTriangleMatroid.Indep (I \ {(i, 0)}) := hI.subset sdiff_subset
      have hins : insert (i, (0 : Fin 2)) (I \ {(i, 0)}) = I := by
        rw [insert_sdiff_singleton, insert_eq_of_mem h0]
      have hI' : doubledTriangleMatroid.Indep (insert (i, (0 : Fin 2)) (I \ {(i, 0)})) := by
        rwa [hins]
      have hcl : (i, (0 : Fin 2)) ∈ doubledTriangleMatroid.closure (I \ {(i, 0)}) := by
        rw [doubledTriangleMatroid_mem_closure_iff]
        exact Or.inl ⟨1, h1, by simp⟩
      exact ((hsub.insert_indep_iff_of_notMem (by simp)).mp hI').2 hcl
    · obtain ⟨j0, hj0⟩ := hall 0
      obtain ⟨j1, hj1⟩ := hall 1
      obtain ⟨j2, hj2⟩ := hall 2
      have hsub : doubledTriangleMatroid.Indep (I \ {(0, j0)}) := hI.subset sdiff_subset
      have hins : insert ((0 : Fin 3), j0) (I \ {(0, j0)}) = I := by
        rw [insert_sdiff_singleton, insert_eq_of_mem hj0]
      have hI' : doubledTriangleMatroid.Indep (insert ((0 : Fin 3), j0) (I \ {(0, j0)})) := by
        rwa [hins]
      have hcl : ((0 : Fin 3), j0) ∈ doubledTriangleMatroid.closure (I \ {(0, j0)}) := by
        rw [doubledTriangleMatroid_mem_closure_iff]
        right
        intro i' hi'
        fin_cases i'
        · exact absurd rfl hi'
        · exact ⟨j1, hj1, by simp⟩
        · exact ⟨j2, hj2, by simp⟩
      exact ((hsub.insert_indep_iff_of_notMem (by simp)).mp hI').2 hcl
  · classical
    suffices hfin : ∀ F : Finset (Fin 3 × Fin 2),
        (∀ i : Fin 3, ¬ ((i, (0 : Fin 2)) ∈ (F : Set (Fin 3 × Fin 2)) ∧
          (i, (1 : Fin 2)) ∈ (F : Set (Fin 3 × Fin 2)))) ∧
        ¬ (∀ i : Fin 3, ∃ j : Fin 2, (i, j) ∈ (F : Set (Fin 3 × Fin 2))) →
        doubledTriangleMatroid.Indep (F : Set (Fin 3 × Fin 2)) by
      intro hcond
      have hF := hfin (Set.toFinite I).toFinset (by simpa using hcond)
      simpa using hF
    intro F
    induction F using Finset.induction_on with
    | empty => intro _; simp
    | insert e F heF ih =>
      intro ⟨hpar, htri⟩
      rw [Finset.coe_insert] at hpar htri ⊢
      have hsub : doubledTriangleMatroid.Indep (F : Set (Fin 3 × Fin 2)) :=
        ih ⟨fun i ⟨h0, h1⟩ => hpar i ⟨Or.inr h0, Or.inr h1⟩,
          fun hall => htri fun i => let ⟨j, hj⟩ := hall i; ⟨j, Or.inr hj⟩⟩
      refine (hsub.insert_indep_iff_of_notMem (by simpa using heF)).mpr
        ⟨by rw [doubledTriangleMatroid_ground]; exact mem_univ _, ?_⟩
      rw [doubledTriangleMatroid_mem_closure_iff]
      rintro (⟨j, hjF⟩ | hother)
      · rcases e with ⟨ei, ej⟩
        fin_cases ej <;> fin_cases j
        · exact heF (by simpa using hjF)
        · exact hpar ei ⟨Or.inl rfl, Or.inr hjF⟩
        · exact hpar ei ⟨Or.inr hjF, Or.inl rfl⟩
        · exact heF (by simpa using hjF)
      · apply htri
        intro i
        by_cases hi : i = e.1
        · subst hi; exact ⟨e.2, Or.inl rfl⟩
        · obtain ⟨j, hj⟩ := hother i hi; exact ⟨j, Or.inr hj⟩

/-- Helper: given disjoint finite sets `S_pre`, `{u1}`, `Y_mid`, `{u2}` in a finite type `α` and
threshold `p ∈ (0, 1)`, there exists an injective arrival profile `t : α → (0, 1)` placing
`S_pre` in `[0, p)`, `u1` immediately after `p`, `Y_mid` between `u1` and `u2`, `u2` next, and
all remaining elements after `u2`. -/
private theorem exists_staged_profile {α : Type*} [Finite α]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (S_pre Y_mid : Finset α) (u1 u2 : α)
    (hu12 : u1 ≠ u2) (hu1S : u1 ∉ S_pre) (hu2S : u2 ∉ S_pre)
    (hu1M : u1 ∉ Y_mid) (hu2M : u2 ∉ Y_mid) (hdisj : Disjoint S_pre Y_mid) :
    ∃ t : α → ℝ, Function.Injective t ∧ (∀ x, t x ∈ Icc (0 : ℝ) 1) ∧
      sampleSet t p = (S_pre : Set α) ∧
      p ≤ t u1 ∧ arrivedBefore t (t u1) = (S_pre : Set α) ∧
      p ≤ t u2 ∧
        insert u2 (arrivedBefore t (t u2)) =
          (S_pre : Set α) ∪ {u1, u2} ∪ (Y_mid : Set α) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let rest : Finset α := Finset.univ \ (S_pre ∪ Y_mid ∪ {u1, u2})
  let eS := Fintype.equivFin S_pre
  let eM := Fintype.equivFin Y_mid
  let eR := Fintype.equivFin rest
  let M : ℕ := Fintype.card α + 3
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  let t : α → ℝ := fun x =>
    if hS : x ∈ S_pre then
      p * (((eS ⟨x, hS⟩).1 : ℝ) + 1) / ((Fintype.card S_pre : ℝ) + 1)
    else if h1 : x = u1 then
      p + (1 - p) * (1 : ℝ) / (M : ℝ)
    else if hM : x ∈ Y_mid then
      p + (1 - p) * (((eM ⟨x, hM⟩).1 : ℝ) + 2) / (M : ℝ)
    else if h2 : x = u2 then
      p + (1 - p) * ((Fintype.card Y_mid : ℝ) + 2) / (M : ℝ)
    else
      have hR : x ∈ rest := by
        simp only [rest, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨⟨hS, hM⟩, ⟨h1, h2⟩⟩
      p + (1 - p) * ((Fintype.card Y_mid : ℝ) + 3 + ((eR ⟨x, hR⟩).1 : ℝ)) / (M : ℝ)
  -- Assign a strict integer rank to every post-sample element so injectivity and order are trivial.
  have ht_lt_p : ∀ x, x ∈ S_pre → t x < p := by
    intro x hS
    simp only [t, hS, ↓reduceDIte]
    have hlt : ((eS ⟨x, hS⟩).1 : ℝ) < (Fintype.card S_pre : ℝ) :=
      Nat.cast_lt.mpr (eS ⟨x, hS⟩).2
    have hden : (0 : ℝ) < (Fintype.card S_pre : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hden]
    nlinarith
  have ht_pos_S : ∀ x, x ∈ S_pre → 0 < t x := by
    intro x hS
    simp only [t, hS, ↓reduceDIte]
    positivity
  have hcard_YM_R : Fintype.card Y_mid + Fintype.card rest + 2 ≤ Fintype.card α := by
    have hsub : Y_mid ∪ rest ∪ {u1, u2} ⊆ Finset.univ := Finset.subset_univ _
    have hd1 : Disjoint Y_mid rest := Finset.disjoint_left.mpr fun x hxM hxR => by
      simp only [rest, Finset.mem_sdiff, Finset.mem_union] at hxR; exact hxR.2 (Or.inl (Or.inr hxM))
    have hd2 : Disjoint (Y_mid ∪ rest) ({u1, u2} : Finset α) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 => by
        rcases Finset.mem_union.mp hx1 with hxM | hxR
        · rcases Finset.mem_insert.mp hx2 with rfl | hx2'
          · exact hu1M hxM
          · rw [Finset.mem_singleton] at hx2'; exact hu2M (hx2' ▸ hxM)
        · simp only [rest, Finset.mem_sdiff, Finset.mem_union] at hxR
          exact hxR.2 (Or.inr hx2)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_pair hu12, Finset.card_univ] at hcard
    simpa [Fintype.card_coe] using hcard
  have htu1 : t u1 = p + (1 - p) * (1 : ℝ) / (M : ℝ) := by
    simp only [t, hu1S, ↓reduceDIte]
  have htu2 : t u2 = p + (1 - p) * ((Fintype.card Y_mid : ℝ) + 2) / (M : ℝ) := by
    simp only [t, hu2S, hu12.symm, hu2M, ↓reduceDIte]
  have ht_M : ∀ x (hM : x ∈ Y_mid),
      t x = p + (1 - p) * (((eM ⟨x, hM⟩).1 : ℝ) + 2) / (M : ℝ) := by
    intro x hM
    have hxS : x ∉ S_pre := Finset.disjoint_right.mp hdisj hM
    have hxu1 : x ≠ u1 := fun h => hu1M (h ▸ hM)
    simp only [t, hxS, hxu1, hM, ↓reduceDIte]
  have ht_R : ∀ x (hR : x ∈ rest),
      t x = p + (1 - p) * ((Fintype.card Y_mid : ℝ) + 3 + ((eR ⟨x, hR⟩).1 : ℝ)) / (M : ℝ) := by
    intro x hR
    have hnot := (Finset.mem_sdiff.mp hR).2
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    simp only [t, hnot.1.1, hnot.2.1, hnot.1.2, hnot.2.2, ↓reduceDIte]
  have hmem_rest : ∀ x, x ∉ S_pre → x ≠ u1 → x ∉ Y_mid → x ≠ u2 → x ∈ rest := by
    intro x h1 h2 h3 h4
    simp only [rest, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
  have h1mp : 0 < 1 - p := by linarith
  have ht_ge_p : ∀ x, x ∉ S_pre → p < t x := by
    intro x hxS
    by_cases h1 : x = u1
    · subst h1; rw [htu1]
      have : 0 < (1 - p) * (1 : ℝ) / (M : ℝ) := by positivity
      linarith
    · by_cases hM : x ∈ Y_mid
      · rw [ht_M x hM]
        have : 0 < (1 - p) * (((eM ⟨x, hM⟩).1 : ℝ) + 2) / (M : ℝ) := by positivity
        linarith
      · by_cases h2 : x = u2
        · subst h2; rw [htu2]
          have : 0 < (1 - p) * ((Fintype.card Y_mid : ℝ) + 2) / (M : ℝ) := by positivity
          linarith
        · rw [ht_R x (hmem_rest x hxS h1 hM h2)]
          have : 0 < (1 - p) * ((Fintype.card Y_mid : ℝ) + 3 +
              ((eR ⟨x, hmem_rest x hxS h1 hM h2⟩).1 : ℝ)) / (M : ℝ) := by positivity
          linarith
  refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Injectivity of `t`.
    intro a b hab
    by_cases haS : a ∈ S_pre <;> by_cases hbS : b ∈ S_pre
    · simp only [t, haS, hbS, ↓reduceDIte] at hab
      have hden : ((Fintype.card S_pre : ℝ) + 1) ≠ 0 := by positivity
      have hmul : (((eS ⟨a, haS⟩).1 : ℝ) + 1) = (((eS ⟨b, hbS⟩).1 : ℝ) + 1) := by
        have h1 : p * (((eS ⟨a, haS⟩).1 : ℝ) + 1) = p * (((eS ⟨b, hbS⟩).1 : ℝ) + 1) := by
          exact (div_left_inj₀ hden).mp hab
        exact mul_left_cancel₀ (ne_of_gt hp0) h1
      have hnat : (eS ⟨a, haS⟩).1 = (eS ⟨b, hbS⟩).1 := by
        exact Nat.cast_injective (by linarith : (((eS ⟨a, haS⟩).1 : ℝ) = ((eS ⟨b, hbS⟩).1 : ℝ)))
      exact congr_arg Subtype.val (eS.injective (Fin.ext hnat))
    · linarith [ht_lt_p a haS, ht_ge_p b hbS]
    · linarith [ht_lt_p b hbS, ht_ge_p a haS]
    · -- Both outside `S_pre`: compare numerators of `(1 - p) * num / M`.
      have hcancel : ∀ n₁ n₂ : ℝ,
          p + (1 - p) * n₁ / (M : ℝ) = p + (1 - p) * n₂ / (M : ℝ) → n₁ = n₂ := by
        intro n₁ n₂ h
        have h1 : (1 - p) * n₁ / (M : ℝ) = (1 - p) * n₂ / (M : ℝ) := by linarith
        have h2 : (1 - p) * n₁ = (1 - p) * n₂ := (div_left_inj₀ (ne_of_gt hMpos)).mp h1
        exact mul_left_cancel₀ (ne_of_gt h1mp) h2
      by_cases ha1 : a = u1 <;> by_cases hb1 : b = u1
      · exact ha1.trans hb1.symm
      · subst ha1; rw [htu1] at hab
        by_cases hbM : b ∈ Y_mid
        · rw [ht_M b hbM] at hab; have := hcancel _ _ hab
          have : (0 : ℝ) ≤ ((eM ⟨b, hbM⟩).1 : ℝ) := Nat.cast_nonneg _; linarith
        · by_cases hb2 : b = u2
          · subst hb2; rw [htu2] at hab; have := hcancel _ _ hab
            have : (0 : ℝ) ≤ (Fintype.card Y_mid : ℝ) := Nat.cast_nonneg _; linarith
          · rw [ht_R b (hmem_rest b hbS hb1 hbM hb2)] at hab; have := hcancel _ _ hab
            have : (0 : ℝ) ≤ (Fintype.card Y_mid : ℝ) := Nat.cast_nonneg _
            have : (0 : ℝ) ≤ ((eR ⟨b, hmem_rest b hbS hb1 hbM hb2⟩).1 : ℝ) := Nat.cast_nonneg _
            linarith
      · subst hb1; rw [htu1] at hab
        by_cases haM : a ∈ Y_mid
        · rw [ht_M a haM] at hab; have := hcancel _ _ hab
          have : (0 : ℝ) ≤ ((eM ⟨a, haM⟩).1 : ℝ) := Nat.cast_nonneg _; linarith
        · by_cases ha2 : a = u2
          · subst ha2; rw [htu2] at hab; have := hcancel _ _ hab
            have : (0 : ℝ) ≤ (Fintype.card Y_mid : ℝ) := Nat.cast_nonneg _; linarith
          · rw [ht_R a (hmem_rest a haS ha1 haM ha2)] at hab; have := hcancel _ _ hab
            have : (0 : ℝ) ≤ (Fintype.card Y_mid : ℝ) := Nat.cast_nonneg _
            have : (0 : ℝ) ≤ ((eR ⟨a, hmem_rest a haS ha1 haM ha2⟩).1 : ℝ) := Nat.cast_nonneg _
            linarith
      · by_cases haM : a ∈ Y_mid <;> by_cases hbM : b ∈ Y_mid
        · rw [ht_M a haM, ht_M b hbM] at hab
          have h := hcancel _ _ hab
          have hnat : (eM ⟨a, haM⟩).1 = (eM ⟨b, hbM⟩).1 :=
            Nat.cast_injective (by linarith : ((eM ⟨a, haM⟩).1 : ℝ) = ((eM ⟨b, hbM⟩).1 : ℝ))
          exact congr_arg Subtype.val (eM.injective (Fin.ext hnat))
        · rw [ht_M a haM] at hab
          have hltM : ((eM ⟨a, haM⟩).1 : ℝ) < (Fintype.card Y_mid : ℝ) :=
            Nat.cast_lt.mpr (eM ⟨a, haM⟩).2
          by_cases hb2 : b = u2
          · subst hb2; rw [htu2] at hab; have := hcancel _ _ hab; linarith
          · rw [ht_R b (hmem_rest b hbS hb1 hbM hb2)] at hab; have := hcancel _ _ hab
            have : (0 : ℝ) ≤ ((eR ⟨b, hmem_rest b hbS hb1 hbM hb2⟩).1 : ℝ) := Nat.cast_nonneg _
            linarith
        · rw [ht_M b hbM] at hab
          have hltM : ((eM ⟨b, hbM⟩).1 : ℝ) < (Fintype.card Y_mid : ℝ) :=
            Nat.cast_lt.mpr (eM ⟨b, hbM⟩).2
          by_cases ha2 : a = u2
          · subst ha2; rw [htu2] at hab; have := hcancel _ _ hab; linarith
          · rw [ht_R a (hmem_rest a haS ha1 haM ha2)] at hab; have := hcancel _ _ hab
            have : (0 : ℝ) ≤ ((eR ⟨a, hmem_rest a haS ha1 haM ha2⟩).1 : ℝ) := Nat.cast_nonneg _
            linarith
        · by_cases ha2 : a = u2 <;> by_cases hb2 : b = u2
          · exact ha2.trans hb2.symm
          · subst ha2; rw [htu2, ht_R b (hmem_rest b hbS hb1 hbM hb2)] at hab
            have := hcancel _ _ hab
            have : (0 : ℝ) ≤ ((eR ⟨b, hmem_rest b hbS hb1 hbM hb2⟩).1 : ℝ) := Nat.cast_nonneg _
            linarith
          · subst hb2; rw [htu2, ht_R a (hmem_rest a haS ha1 haM ha2)] at hab
            have := hcancel _ _ hab
            have : (0 : ℝ) ≤ ((eR ⟨a, hmem_rest a haS ha1 haM ha2⟩).1 : ℝ) := Nat.cast_nonneg _
            linarith
          · have haR := hmem_rest a haS ha1 haM ha2
            have hbR := hmem_rest b hbS hb1 hbM hb2
            rw [ht_R a haR, ht_R b hbR] at hab
            have h := hcancel _ _ hab
            have hnat : (eR ⟨a, haR⟩).1 = (eR ⟨b, hbR⟩).1 :=
              Nat.cast_injective (by linarith : ((eR ⟨a, haR⟩).1 : ℝ) = ((eR ⟨b, hbR⟩).1 : ℝ))
            exact congr_arg Subtype.val (eR.injective (Fin.ext hnat))
  · -- Range `t x ∈ [0, 1]`.
    intro x
    by_cases hxS : x ∈ S_pre
    · exact ⟨le_of_lt (ht_pos_S x hxS), le_of_lt (lt_trans (ht_lt_p x hxS) hp1)⟩
    · refine ⟨le_of_lt (lt_trans hp0 (ht_ge_p x hxS)), ?_⟩
      have hbound : ∀ n : ℝ, n ≤ (M : ℝ) → p + (1 - p) * n / (M : ℝ) ≤ 1 := by
        intro n hn
        have hdiv : n / (M : ℝ) ≤ 1 := (div_le_one hMpos).mpr hn
        have hmul : (1 - p) * (n / (M : ℝ)) ≤ (1 - p) * 1 :=
          mul_le_mul_of_nonneg_left hdiv (le_of_lt h1mp)
        rw [mul_div_assoc]; linarith
      by_cases h1 : x = u1
      · subst h1; rw [htu1]; apply hbound
        have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
        exact this
      · by_cases hM : x ∈ Y_mid
        · rw [ht_M x hM]; apply hbound
          have h1' : (eM ⟨x, hM⟩).1 < Fintype.card Y_mid := (eM ⟨x, hM⟩).2
          have hle : (eM ⟨x, hM⟩).1 + 2 ≤ M := by omega
          exact_mod_cast hle
        · by_cases h2 : x = u2
          · subst h2; rw [htu2]; apply hbound
            have hle : Fintype.card Y_mid + 2 ≤ M := by omega
            exact_mod_cast hle
          · have hR := hmem_rest x hxS h1 hM h2
            rw [ht_R x hR]; apply hbound
            have h1' : (eR ⟨x, hR⟩).1 < Fintype.card rest := (eR ⟨x, hR⟩).2
            have hle : Fintype.card Y_mid + 3 + (eR ⟨x, hR⟩).1 ≤ M := by omega
            exact_mod_cast hle
  · -- `sampleSet t p = S_pre`.
    ext x
    rw [mem_sampleSet, Finset.mem_coe]
    exact ⟨fun h => by by_contra hxS; linarith [ht_ge_p x hxS], ht_lt_p x⟩
  · -- `p ≤ t u1`.
    exact le_of_lt (ht_ge_p u1 hu1S)
  · -- `arrivedBefore t (t u1) = S_pre`.
    ext x
    rw [mem_arrivedBefore, Finset.mem_coe]
    constructor
    · intro hlt
      by_contra hxS
      by_cases h1 : x = u1
      · subst h1; exact lt_irrefl _ hlt
      · by_cases hM : x ∈ Y_mid
        · rw [ht_M x hM, htu1] at hlt
          have hle : (1 : ℝ) ≤ ((eM ⟨x, hM⟩).1 : ℝ) + 2 := by
            have : (0 : ℝ) ≤ ((eM ⟨x, hM⟩).1 : ℝ) := Nat.cast_nonneg _; linarith
          have : (1 - p) * 1 / (M : ℝ) ≤ (1 - p) * (((eM ⟨x, hM⟩).1 : ℝ) + 2) / (M : ℝ) := by
            gcongr
          linarith
        · by_cases h2 : x = u2
          · subst h2; rw [htu2, htu1] at hlt
            have hle : (1 : ℝ) ≤ (Fintype.card Y_mid : ℝ) + 2 := by
              have : (0 : ℝ) ≤ (Fintype.card Y_mid : ℝ) := Nat.cast_nonneg _; linarith
            have : (1 - p) * 1 / (M : ℝ) ≤ (1 - p) * ((Fintype.card Y_mid : ℝ) + 2) / (M : ℝ) := by
              gcongr
            linarith
          · rw [ht_R x (hmem_rest x hxS h1 hM h2), htu1] at hlt
            have hle : (1 : ℝ) ≤ (Fintype.card Y_mid : ℝ) + 3 +
                ((eR ⟨x, hmem_rest x hxS h1 hM h2⟩).1 : ℝ) := by
              have : (0 : ℝ) ≤ (Fintype.card Y_mid : ℝ) := Nat.cast_nonneg _
              have : (0 : ℝ) ≤ ((eR ⟨x, hmem_rest x hxS h1 hM h2⟩).1 : ℝ) := Nat.cast_nonneg _
              linarith
            have : (1 - p) * 1 / (M : ℝ) ≤ (1 - p) * ((Fintype.card Y_mid : ℝ) + 3 +
                ((eR ⟨x, hmem_rest x hxS h1 hM h2⟩).1 : ℝ)) / (M : ℝ) := by
              gcongr
            linarith
    · intro hxS
      exact lt_trans (ht_lt_p x hxS) (ht_ge_p u1 hu1S)
  · -- `p ≤ t u2`.
    exact le_of_lt (ht_ge_p u2 hu2S)
  · -- `insert u2 (arrivedBefore t (t u2)) = S_pre ∪ {u1, u2} ∪ Y_mid`.
    ext x
    simp only [mem_insert_iff, mem_arrivedBefore, mem_union, Finset.mem_coe, mem_singleton_iff]
    constructor
    · rintro (rfl | hlt)
      · exact Or.inl (Or.inr (Or.inr rfl))
      · by_cases hxS : x ∈ S_pre
        · exact Or.inl (Or.inl hxS)
        · by_cases h1 : x = u1
          · exact Or.inl (Or.inr (Or.inl h1))
          · by_cases hM : x ∈ Y_mid
            · exact Or.inr hM
            · by_cases h2 : x = u2
              · exact Or.inl (Or.inr (Or.inr h2))
              · exfalso
                rw [ht_R x (hmem_rest x hxS h1 hM h2), htu2] at hlt
                have hle : (Fintype.card Y_mid : ℝ) + 2 ≤ (Fintype.card Y_mid : ℝ) + 3 +
                    ((eR ⟨x, hmem_rest x hxS h1 hM h2⟩).1 : ℝ) := by
                  have : (0 : ℝ) ≤ ((eR ⟨x, hmem_rest x hxS h1 hM h2⟩).1 : ℝ) := Nat.cast_nonneg _
                  linarith
                have : (1 - p) * ((Fintype.card Y_mid : ℝ) + 2) / (M : ℝ) ≤
                    (1 - p) * ((Fintype.card Y_mid : ℝ) + 3 +
                      ((eR ⟨x, hmem_rest x hxS h1 hM h2⟩).1 : ℝ)) / (M : ℝ) := by
                  gcongr
                linarith
    · rintro ((hxS | (rfl | rfl)) | hM)
      · exact Or.inr (lt_trans (ht_lt_p x hxS) (ht_ge_p u2 hu2S))
      · right
        rw [htu1, htu2]
        have hlt : (1 : ℝ) < (Fintype.card Y_mid : ℝ) + 2 := by
          have : (0 : ℝ) ≤ (Fintype.card Y_mid : ℝ) := Nat.cast_nonneg _; linarith
        have : (1 - p) * 1 / (M : ℝ) < (1 - p) * ((Fintype.card Y_mid : ℝ) + 2) / (M : ℝ) := by
          gcongr
        linarith
      · exact Or.inl rfl
      · right
        rw [ht_M x hM, htu2]
        have hlt : ((eM ⟨x, hM⟩).1 : ℝ) + 2 < (Fintype.card Y_mid : ℝ) + 2 := by
          have : ((eM ⟨x, hM⟩).1 : ℝ) < (Fintype.card Y_mid : ℝ) := Nat.cast_lt.mpr (eM ⟨x, hM⟩).2
          linarith
        have : (1 - p) * (((eM ⟨x, hM⟩).1 : ℝ) + 2) / (M : ℝ) <
            (1 - p) * ((Fintype.card Y_mid : ℝ) + 2) / (M : ℝ) := by
          gcongr
        linarith

/-- Theorem 46: there is no online MSP algorithm with sampling
threshold `p ∈ (0, 1)` that has Strong Forbidden Sets of size `1` on the doubled-triangle graphic
matroid (and hence none on all graphic matroids). -/
theorem thm_strongForbiddenSetsSize1 (alg : OnlineMSPAlgo doubledTriangleMatroid)
    (hp0 : 0 < alg.p) (hp1 : alg.p < 1) :
    ¬ HasStrongForbiddenSets doubledTriangleMatroid doubledTriangleWeight alg 1 := by
  intro hSFS
  have hFS := hSFS.hasForbiddenSets
  obtain ⟨F, hFcard, hFacc⟩ := hasStrongForbiddenSets_iff.mp hSFS
  -- Key claim: for any side `i` and any `Y` with `(i, 0) ∈ Y` and `(i, 1) ∈ MWB(Y)`,
  -- necessarily `F Y (i, 1) = {(i, 0)}`.
  have hF_eq : ∀ (i : Fin 3) (Y : Set (Fin 3 × Fin 2)),
      (i, (0 : Fin 2)) ∈ Y →
      (i, (1 : Fin 2)) ∈ mwbOn doubledTriangleMatroid doubledTriangleWeight Y →
      F Y (i, 1) = {(i, 0)} := by
    intro i Y hi0Y hi1_mwb
    have hspec := hFcard Y (i, 1) hi1_mwb
    by_contra hne
    have hi0_notF : (i, (0 : Fin 2)) ∉ F Y (i, 1) := by
      intro hmem
      have hpos : 0 < (F Y (i, 1)).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, hmem⟩
      have hcard1 : (F Y (i, 1)).ncard = 1 := by omega
      obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hcard1
      have : (i, (0 : Fin 2)) = w := by rw [hw, mem_singleton_iff] at hmem; exact hmem
      exact hne (this ▸ hw)
    have hi1_notF : (i, (1 : Fin 2)) ∉ F Y (i, 1) := fun h => (hspec.1 h).2 rfl
    classical
    let S_pre : Finset (Fin 3 × Fin 2) := (Set.toFinite (F Y (i, 1))).toFinset
    let Y_fin : Finset (Fin 3 × Fin 2) := (Set.toFinite Y).toFinset
    let Y_mid : Finset (Fin 3 × Fin 2) := Y_fin \ (S_pre ∪ {(i, 0), (i, 1)})
    have hS_coe : (S_pre : Set (Fin 3 × Fin 2)) = F Y (i, 1) := by simp [S_pre]
    have hS_sub_Y : S_pre ⊆ Y_fin := fun x hx => by
      have : x ∈ F Y (i, 1) := by simpa [S_pre] using hx
      simpa [Y_fin] using (hspec.1 this).1
    have hu1S : (i, (0 : Fin 2)) ∉ S_pre := by simpa [S_pre] using hi0_notF
    have hu2S : (i, (1 : Fin 2)) ∉ S_pre := by simpa [S_pre] using hi1_notF
    have hu1M : (i, (0 : Fin 2)) ∉ Y_mid := by simp [Y_mid]
    have hu2M : (i, (1 : Fin 2)) ∉ Y_mid := by simp [Y_mid]
    have hdisj : Disjoint S_pre Y_mid := Finset.disjoint_left.mpr fun x hxS hxM => by
      simp [Y_mid, hxS] at hxM
    obtain ⟨t, ht_inj, ht_Icc, hS_eq, hpu1, hV1, hpu2, hY2⟩ :=
      exists_staged_profile hp0 hp1 S_pre Y_mid (i, 0) (i, 1) (by simp)
        hu1S hu2S hu1M hu2M hdisj
    have hY2_eq : insert (i, (1 : Fin 2)) (arrivedBefore t (t (i, 1))) = Y := by
      rw [hY2]
      ext x
      simp only [mem_union, hS_coe, mem_insert_iff, mem_singleton_iff, Finset.mem_coe, Y_mid,
        Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Y_fin,
        Set.Finite.mem_toFinset]
      constructor
      · rintro ((hxF | (rfl | rfl)) | ⟨hxY, _⟩)
        · exact (hspec.1 hxF).1
        · exact hi0Y
        · exact (mwbOn_subset _ _ _ hi1_mwb)
        · exact hxY
      · intro hxY
        by_cases hxF : x ∈ F Y (i, 1)
        · exact Or.inl (Or.inl hxF)
        · by_cases h1 : x = (i, 0)
          · exact Or.inl (Or.inr (Or.inl h1))
          · by_cases h2 : x = (i, 1)
            · exact Or.inl (Or.inr (Or.inr h2))
            · refine Or.inr ⟨hxY, ?_⟩
              simp [S_pre, hxF, h1, h2]
    -- Show `insert (i, 0) (F Y (i, 1))` is independent, hence `(i, 0) ∈ MWB(S ∪ {(i, 0)})`.
    have hind_ins : doubledTriangleMatroid.Indep (insert (i, (0 : Fin 2)) (sampleSet t alg.p)) := by
      rw [hS_eq, hS_coe, doubledTriangleMatroid_indep_iff]
      refine ⟨fun k ⟨hk0, hk1⟩ => ?_, fun hall => ?_⟩
      · rcases mem_insert_iff.mp hk0 with h0' | hk0F <;>
          rcases mem_insert_iff.mp hk1 with h1' | hk1F
        · exact absurd (Prod.ext_iff.mp h1').2 (by simp)
        · have hki : k = i := (Prod.ext_iff.mp h0').1
          subst hki; exact hi1_notF hk1F
        · exact absurd (Prod.ext_iff.mp h1').2 (by simp)
        · have hc2 : ({(k, (0 : Fin 2)), (k, (1 : Fin 2))} : Set (Fin 3 × Fin 2)).ncard = 2 :=
            Set.ncard_pair (by simp)
          have h2 : 2 ≤ (F Y (i, 1)).ncard := by
            calc 2 = ({(k, (0 : Fin 2)), (k, (1 : Fin 2))} : Set (Fin 3 × Fin 2)).ncard := hc2.symm
              _ ≤ (F Y (i, 1)).ncard := Set.ncard_le_ncard (pair_subset hk0F hk1F) (Set.toFinite _)
          omega
      · -- Three edges on three distinct sides would force `|insert (i, 0) (F Y (i, 1))| ≥ 3`.
        have hle2 : (insert (i, (0 : Fin 2)) (F Y (i, 1))).ncard ≤ 2 := by
          rw [Set.ncard_insert_of_notMem hi0_notF (Set.toFinite _)]
          omega
        obtain ⟨j0, hj0⟩ := hall 0
        obtain ⟨j1, hj1⟩ := hall 1
        obtain ⟨j2, hj2⟩ := hall 2
        have h3 : 3 ≤ (insert (i, (0 : Fin 2)) (F Y (i, 1))).ncard := by
          have hsub3 : ({((0 : Fin 3), j0), ((1 : Fin 3), j1), ((2 : Fin 3), j2)} :
              Set (Fin 3 × Fin 2)) ⊆ insert (i, (0 : Fin 2)) (F Y (i, 1)) := by
            intro x hx; rcases hx with rfl | rfl | rfl <;> assumption
          have hc3 : ({((0 : Fin 3), j0), ((1 : Fin 3), j1), ((2 : Fin 3), j2)} :
              Set (Fin 3 × Fin 2)).ncard = 3 := by
            rw [Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
              Set.ncard_pair (by simp)]
          calc 3 = ({((0 : Fin 3), j0), ((1 : Fin 3), j1), ((2 : Fin 3), j2)} :
                Set (Fin 3 × Fin 2)).ncard := hc3.symm
            _ ≤ (insert (i, (0 : Fin 2)) (F Y (i, 1))).ncard :=
                Set.ncard_le_ncard hsub3 (Set.toFinite _)
        omega
    have hi0_mwb : (i, (0 : Fin 2)) ∈ mwbOn doubledTriangleMatroid doubledTriangleWeight
        (insert (i, (0 : Fin 2)) (sampleSet t alg.p)) := by
      have hbasis := mwbOn_isBasis (M := doubledTriangleMatroid)
        (v := doubledTriangleWeight)
        (S := insert (i, (0 : Fin 2)) (sampleSet t alg.p))
        (by rw [doubledTriangleMatroid_ground]; exact subset_univ _)
        (Set.toFinite _)
        (by
          intro a _ b _ hab
          rcases a with ⟨ai, aj⟩; rcases b with ⟨bi, bj⟩
          fin_cases ai <;> fin_cases aj <;> fin_cases bi <;> fin_cases bj <;>
            simp [doubledTriangleWeight] at hab ⊢ <;> linarith)
      have heq := hbasis.eq_of_subset_indep hind_ins hbasis.subset Subset.rfl
      rw [heq]
      exact mem_insert _ _
    have hi0_acc : (i, (0 : Fin 2)) ∈ alg.accepted t :=
      lemma_forbiddenFirstAfterSample hFS ht_inj ht_Icc hpu1 (by rw [hV1, hS_eq]) hi0_mwb
    have hi1_acc : (i, (1 : Fin 2)) ∈ alg.accepted t := by
      refine hFacc t ht_inj ht_Icc (i, 1) hpu2 (by rwa [hY2_eq]) ?_
      intro u' ⟨_, hu'notS⟩ hu'F
      rw [hY2_eq] at hu'F
      exact hu'notS (by rw [hS_eq, hS_coe]; exact hu'F)
    have hind_acc := (doubledTriangleMatroid_indep_iff (alg.accepted t)).mp
      (alg.indep_accepted t ht_inj)
    exact hind_acc.1 i ⟨hi0_acc, hi1_acc⟩
  -- Now put `(0, 0), (1, 0), (2, 0)` in `S` and arrive `(0, 1), (1, 1), (2, 1)` in that order!
  let δ := (1 - alg.p) / 4
  have hδ : 0 < δ := by positivity
  let t : Fin 3 × Fin 2 → ℝ := fun e =>
    match e with
    | (⟨0, _⟩, ⟨0, _⟩) => alg.p / 4
    | (⟨1, _⟩, ⟨0, _⟩) => alg.p / 2
    | (⟨2, _⟩, ⟨0, _⟩) => 3 * alg.p / 4
    | (⟨0, _⟩, ⟨1, _⟩) => alg.p + δ
    | (⟨1, _⟩, ⟨1, _⟩) => alg.p + 2 * δ
    | (⟨2, _⟩, ⟨1, _⟩) => alg.p + 3 * δ
  have ht_inj : Function.Injective t := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ hab
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
      simp [t] at hab ⊢ <;> linarith
  have ht_Icc : ∀ e, t e ∈ Icc (0 : ℝ) 1 := by
    rintro ⟨a1, a2⟩
    fin_cases a1 <;> fin_cases a2 <;> simp [t, δ] <;> constructor <;> linarith
  have hS : sampleSet t alg.p = {(0, 0), (1, 0), (2, 0)} := by
    ext ⟨a1, a2⟩
    rw [mem_sampleSet]
    fin_cases a1 <;> fin_cases a2 <;> simp [t, δ] <;> linarith
  -- Helper: check `(i, 1) ∈ MWB(Y)` for any `Y` containing `(i, 1)` and having at most 1 strictly
  -- heavier edge outside side `i` (here `(0, 1)` has no heavier edges in `Y0`, `(1, 1)` has none
  -- in `Y1`, `(2, 1)` has none in `Y2`!).
  have htop_mwb : ∀ (i : Fin 3),
      (i, (1 : Fin 2)) ∈ mwbOn doubledTriangleMatroid doubledTriangleWeight
        (insert (i, (1 : Fin 2)) (arrivedBefore t (t (i, 1)))) := by
    intro i
    have hsub :
        insert (i, (1 : Fin 2)) (arrivedBefore t (t (i, 1))) ⊆ doubledTriangleMatroid.E := by
      rw [doubledTriangleMatroid_ground]; exact subset_univ _
    rw [mem_mwbOn_iff hsub]
    refine ⟨mem_insert _ _, ?_⟩
    have hempty : {x ∈ insert (i, (1 : Fin 2)) (arrivedBefore t (t (i, 1))) |
        doubledTriangleWeight (i, 1) < doubledTriangleWeight x} = ∅ := by
      ext ⟨a1, a2⟩
      simp only [mem_ofPred_eq, mem_insert_iff, mem_arrivedBefore, mem_empty_iff_false, iff_false,
        not_and]
      intro hmem hlt
      fin_cases i <;> fin_cases a1 <;> fin_cases a2 <;>
        simp [t, δ, doubledTriangleWeight] at hmem hlt <;> linarith
    rw [hempty, doubledTriangleMatroid_mem_closure_iff]
    rintro (⟨_, h⟩ | hall)
    · exact h
    · have hex := hall (if i = 0 then 1 else 0) (by fin_cases i <;> decide)
      rcases hex with ⟨_, h⟩; exact h
  have hacc_side : ∀ i : Fin 3, (i, (1 : Fin 2)) ∈ alg.accepted t := by
    intro i
    have hpu : alg.p ≤ t (i, 1) := by fin_cases i <;> simp [t, δ] <;> linarith
    have hi0_in : (i, (0 : Fin 2)) ∈ insert (i, (1 : Fin 2)) (arrivedBefore t (t (i, 1))) := by
      right
      rw [mem_arrivedBefore]
      fin_cases i <;> simp [t, δ] <;> linarith
    have hFi := hF_eq i _ hi0_in (htop_mwb i)
    refine hFacc t ht_inj ht_Icc (i, 1) hpu (htop_mwb i) ?_
    intro u' ⟨_, hu'notS⟩ hu'F
    rw [hFi, mem_singleton_iff] at hu'F
    subst hu'F
    exact hu'notS (by rw [hS]; fin_cases i <;> simp)
  have hind_acc := (doubledTriangleMatroid_indep_iff (alg.accepted t)).mp
    (alg.indep_accepted t ht_inj)
  exact hind_acc.2 fun i => ⟨1, hacc_side i⟩

end DoubledTriangle

end Papers.arxiv_2211_02755
