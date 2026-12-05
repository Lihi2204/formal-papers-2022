module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tolson Bell, Alan Frieze, "Rainbow powers
   of a Hamilton cycle in G n,p", arXiv:2210.08534v2, https://arxiv.org/abs/2210.08534v2, DOI:
   https://doi.org/10.1002/jgt.23054. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.TransitiveThreshold
public import PaperLib.Combinatorics.HypergraphRegularity.BlowUpApplications
public import PaperLib.Combinatorics.SetFamily.SpreadApproximation
public import PaperLib.Combinatorics.SimpleGraph.SubgraphCountingExt
public import Mathlib.Data.Finset.Slice
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Probability.Distributions.Uniform

import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Core Definitions for Rainbow Powers of a Hamilton Cycle in $G_{n,p}$

Definitions and foundational API for Bell and Frieze (`arXiv:2210.08534`), *Rainbow powers of a
Hamilton cycle in $G_{n,p}$*:

1. **Hypergraph regularity & symmetry (`IsEdgeTransitive`, `overlapCount`, `ConditionP1`)**:
   edge-transitivity via `BooleanFunction.familyAutGroup`, intersection-size counts
   $f_{t,A} = |\{B \in \mathcal{H} : |B \cap A| = t\}|$, and the overlap upper bound
   $f_{t,A} \le (K_0 / \kappa)^t |\mathcal{H}|$ for $1 \le t \le \alpha r$.
2. **Rainbow colorings & Stage 2 remainders (`IsRainbow`, `rainbowEdges`,
   `overlapCountRainbow`, `minRemainder`, `IsBadPair`, `IsSuccessSample`)**:
   rainbow-colored hyperedges $\mathcal{H}^*(c)$, colored overlap counts $f^*_{t,A}(c)$,
   minimal remainders $T^*(A, W_0) = B \setminus W_0$ with $B \in \mathcal{H}'$ and
   $B \subseteq A \cup W_0$, bad pairs $|T^*(A, W_0)| \ge \omega$, and successful $m$-samples.
3. **Finite uniform probability spaces (`coloringMeasure`, `subsetCardMeasure`,
   `jointSampleMeasure`)**: uniform random $q$-colorings of $X$ and uniform random $m$-subsets of
   $X$ via `MeasureTheory.Measure.uniformOfFinset`.
4. **Cycle-power hypergraph (`cyclePowerHypergraph`)**: the hypergraph of isomorphic copies of
   $C_n^k$ (`SimpleGraph.cyclePowerGraph n k`) on $\binom{[n]}{2}$.

## Main declarations

- `Papers.«arxiv-2210.08534».IsEdgeTransitive`
- `Papers.«arxiv-2210.08534».overlapCount`, `Papers.«arxiv-2210.08534».overlapCount_map_perm`
- `Papers.«arxiv-2210.08534».ConditionP1`
- `Papers.«arxiv-2210.08534».IsRainbow`, `Papers.«arxiv-2210.08534».rainbowEdges`,
  `Papers.«arxiv-2210.08534».overlapCountRainbow`
- `Papers.«arxiv-2210.08534».minRemainderWitness`, `Papers.«arxiv-2210.08534».minRemainder`,
  `Papers.«arxiv-2210.08534».minRemainder_subset_inter_of_mem`
- `Papers.«arxiv-2210.08534».IsBadPair`, `Papers.«arxiv-2210.08534».IsSuccessSample`
- `Papers.«arxiv-2210.08534».coloringMeasure`, `Papers.«arxiv-2210.08534».subsetCardMeasure`,
  `Papers.«arxiv-2210.08534».jointSampleMeasure`
- `Papers.«arxiv-2210.08534».cyclePowerHypergraph`

## Source correspondence

Corresponds to Section 1 (`Introduction`, lines 239–279), Section 2.1 (`The size of H*`, line 295),
and Section 2.2 (`Random sample from X`, lines 321–336) of `main.tex`
(`arXiv:2210.08534v2`).
-/

@[expose] public section

namespace Papers.arxiv_2210_08534

open Finset MeasureTheory

/-! ### 1. Hypergraph Symmetry and Overlap Bounds -/

section HypergraphStructure

/-- A finite hypergraph `ℋ` on ground type `X` is *edge-transitive* if for every pair of
hyperedges `A, B ∈ ℋ`, there exists a permutation `σ ∈ familyAutGroup ℋ` mapping `A` to `B`. -/
def IsEdgeTransitive {X : Type*} (ℋ : Finset (Finset X)) : Prop :=
  ∀ A ∈ ℋ, ∀ B ∈ ℋ,
    ∃ σ ∈ BooleanFunction.familyAutGroup (ℋ : Set (Finset X)), A.map σ.toEmbedding = B

/-- Definitional unfolding of `IsEdgeTransitive`. -/
theorem isEdgeTransitive_def {X : Type*} (ℋ : Finset (Finset X)) :
    IsEdgeTransitive ℋ =
      (∀ A ∈ ℋ, ∀ B ∈ ℋ,
        ∃ σ ∈ BooleanFunction.familyAutGroup (ℋ : Set (Finset X)), A.map σ.toEmbedding = B) :=
  rfl

/-- Characterization of `IsEdgeTransitive`. -/
@[simp, grind =]
theorem isEdgeTransitive_iff {X : Type*} {ℋ : Finset (Finset X)} :
    IsEdgeTransitive ℋ ↔
      ∀ A ∈ ℋ, ∀ B ∈ ℋ,
        ∃ σ ∈ BooleanFunction.familyAutGroup (ℋ : Set (Finset X)), A.map σ.toEmbedding = B :=
  Iff.rfl

/-- The number `f_{t, A} = |{B ∈ ℋ : |B ∩ A| = t}|` of hyperedges of `ℋ` meeting `A` in `t`
elements. -/
def overlapCount {X : Type*} [DecidableEq X]
    (ℋ : Finset (Finset X)) (A : Finset X) (t : ℕ) : ℕ :=
  (ℋ.filter (fun B ↦ (B ∩ A).card = t)).card

/-- Definitional unfolding of `overlapCount`. -/
theorem overlapCount_def {X : Type*} [DecidableEq X]
    (ℋ : Finset (Finset X)) (A : Finset X) (t : ℕ) :
    overlapCount ℋ A t = (ℋ.filter (fun B ↦ (B ∩ A).card = t)).card := rfl

/-- Filter-cardinality characterization of `overlapCount`. -/
@[simp]
theorem overlapCount_eq_card_filter {X : Type*} [DecidableEq X]
    (ℋ : Finset (Finset X)) (A : Finset X) (t : ℕ) :
    overlapCount ℋ A t = (ℋ.filter (fun B ↦ (B ∩ A).card = t)).card := rfl

/-- `overlapCount ℋ A t` is at most the total number of hyperedges `ℋ.card`. -/
theorem overlapCount_le_card {X : Type*} [DecidableEq X]
    (ℋ : Finset (Finset X)) (A : Finset X) (t : ℕ) :
    overlapCount ℋ A t ≤ ℋ.card :=
  Finset.card_filter_le _ _

/-- If `A.card < t`, then `overlapCount ℋ A t = 0`. -/
theorem overlapCount_zero_of_lt {X : Type*} [DecidableEq X]
    (ℋ : Finset (Finset X)) {A : Finset X} {t : ℕ} (ht : A.card < t) :
    overlapCount ℋ A t = 0 := by
  rw [overlapCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro B _ hcard
  have hle : (B ∩ A).card ≤ A.card := Finset.card_le_card Finset.inter_subset_right
  omega

/-- Automorphisms of `ℋ` preserve the overlap counts `overlapCount ℋ A t`. -/
theorem overlapCount_map_perm {X : Type*} [DecidableEq X] {ℋ : Finset (Finset X)}
    {σ : Equiv.Perm X} (hσ : σ ∈ BooleanFunction.familyAutGroup (ℋ : Set (Finset X)))
    (A : Finset X) (t : ℕ) :
    overlapCount ℋ (A.map σ.toEmbedding) t = overlapCount ℋ A t := by
  rw [overlapCount_def, overlapCount_def]
  refine Finset.card_bij (fun B _ ↦ B.map σ⁻¹.toEmbedding) ?_ ?_ ?_
  · intro B hB
    simp only [Finset.mem_filter] at hB ⊢
    refine ⟨(hσ (B.map σ⁻¹.toEmbedding)).mp ?_, ?_⟩
    · simpa [Finset.map_map] using hB.1
    · have hinter : (B.map σ⁻¹.toEmbedding) ∩ A =
          (B ∩ A.map σ.toEmbedding).map σ⁻¹.toEmbedding := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_map, Equiv.coe_toEmbedding]
        refine ⟨fun ⟨⟨y, hyB, hyx⟩, hxA⟩ ↦ ?_, ?_⟩
        · refine ⟨y, ⟨hyB, ⟨x, hxA, ?_⟩⟩, hyx⟩
          rw [← hyx]
          exact σ.apply_symm_apply y
        · rintro ⟨y, ⟨hyB, ⟨z, hzA, hzy⟩⟩, hyx⟩
          refine ⟨⟨y, hyB, hyx⟩, ?_⟩
          rw [← hyx, ← hzy]
          simpa [Equiv.Perm.inv_def] using hzA
      rw [hinter, Finset.card_map, hB.2]
  · intro B₁ _ B₂ _ hEq
    have hmap := congrArg (Finset.map σ.toEmbedding) hEq
    simpa [Finset.map_map] using hmap
  · intro B hB
    simp only [Finset.mem_filter] at hB
    refine ⟨B.map σ.toEmbedding, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨(hσ B).mpr hB.1, ?_⟩), by simp [Finset.map_map]⟩
    rw [← Finset.map_inter, Finset.card_map, hB.2]

/-- The small-overlap bound `f_{t, A} ≤ (K₀ / κ)^t * |ℋ|` for all `A ∈ ℋ` and `1 ≤ t ≤ α r`. -/
def ConditionP1 {X : Type*} [DecidableEq X]
    (ℋ : Finset (Finset X)) (r : ℕ) (κ α K₀ : ℝ) : Prop :=
  ∀ A ∈ ℋ, ∀ t : ℕ, 1 ≤ t → (t : ℝ) ≤ α * (r : ℝ) →
    (overlapCount ℋ A t : ℝ) ≤ (K₀ / κ) ^ t * (ℋ.card : ℝ)

/-- Definitional unfolding of `ConditionP1`. -/
theorem conditionP1_def {X : Type*} [DecidableEq X]
    (ℋ : Finset (Finset X)) (r : ℕ) (κ α K₀ : ℝ) :
    ConditionP1 ℋ r κ α K₀ =
      (∀ A ∈ ℋ, ∀ t : ℕ, 1 ≤ t → (t : ℝ) ≤ α * (r : ℝ) →
        (overlapCount ℋ A t : ℝ) ≤ (K₀ / κ) ^ t * (ℋ.card : ℝ)) :=
  rfl

/-- Characterization of `ConditionP1`. -/
@[simp, grind =]
theorem conditionP1_iff {X : Type*} [DecidableEq X]
    {ℋ : Finset (Finset X)} {r : ℕ} {κ α K₀ : ℝ} :
    ConditionP1 ℋ r κ α K₀ ↔
      ∀ A ∈ ℋ, ∀ t : ℕ, 1 ≤ t → (t : ℝ) ≤ α * (r : ℝ) →
        (overlapCount ℋ A t : ℝ) ≤ (K₀ / κ) ^ t * (ℋ.card : ℝ) :=
  Iff.rfl

end HypergraphStructure

/-! ### 2. Rainbow Colorings and Stage 2 Minimal Remainders -/

section RainbowAndRemainders

/-- A subset `A` of `X` is *rainbow* under a coloring `c : X → Fin q` if `c` is injective on `A`. -/
def IsRainbow {X : Type*} {q : ℕ} (c : X → Fin q) (A : Finset X) : Prop :=
  Set.InjOn c (A : Set X)

/-- Definitional unfolding of `IsRainbow`. -/
theorem isRainbow_def {X : Type*} {q : ℕ} (c : X → Fin q) (A : Finset X) :
    IsRainbow c A = Set.InjOn c (A : Set X) := rfl

/-- Characterization of `IsRainbow`. -/
@[simp, grind =]
theorem isRainbow_iff {X : Type*} {q : ℕ} {c : X → Fin q} {A : Finset X} :
    IsRainbow c A ↔ Set.InjOn c (A : Set X) := Iff.rfl

/-- The empty finset is always rainbow. -/
theorem isRainbow_empty {X : Type*} {q : ℕ} (c : X → Fin q) :
    IsRainbow c (∅ : Finset X) := by
  simp [isRainbow_iff]

/-- Any subset of a rainbow set is rainbow. -/
theorem IsRainbow.subset {X : Type*} {q : ℕ} {c : X → Fin q} {A B : Finset X}
    (hBA : B ⊆ A) (hA : IsRainbow c A) : IsRainbow c B :=
  hA.mono (Finset.coe_subset.mpr hBA)

/-- A finite set `A` is rainbow under `c` iff its image `A.image c` has the same cardinality. -/
theorem isRainbow_iff_card_image {X : Type*} {q : ℕ}
    (c : X → Fin q) (A : Finset X) :
    IsRainbow c A ↔ (A.image c).card = A.card := by
  rw [isRainbow_iff, Finset.card_image_iff]

/-- Decidability of `IsRainbow c A` on finite sets. -/
instance instDecidableIsRainbow {X : Type*} {q : ℕ}
    (c : X → Fin q) (A : Finset X) : Decidable (IsRainbow c A) :=
  decidable_of_iff ((A.image c).card = A.card) (isRainbow_iff_card_image c A).symm

/-- The sub-hypergraph `ℋ*(c)` of edges of `ℋ` that are rainbow under `c`. -/
def rainbowEdges {X : Type*} {q : ℕ}
    (ℋ : Finset (Finset X)) (c : X → Fin q) : Finset (Finset X) :=
  ℋ.filter (fun A ↦ IsRainbow c A)

/-- Definitional unfolding of `rainbowEdges`. -/
theorem rainbowEdges_def {X : Type*} {q : ℕ}
    (ℋ : Finset (Finset X)) (c : X → Fin q) :
    rainbowEdges ℋ c = ℋ.filter (fun A ↦ IsRainbow c A) := rfl

/-- Membership characterization for `rainbowEdges`. -/
@[simp, grind =]
theorem mem_rainbowEdges_iff {X : Type*} {q : ℕ}
    {ℋ : Finset (Finset X)} {c : X → Fin q} {A : Finset X} :
    A ∈ rainbowEdges ℋ c ↔ A ∈ ℋ ∧ IsRainbow c A := by
  simp [rainbowEdges_def]

/-- `rainbowEdges ℋ c` is a sub-hypergraph of `ℋ`. -/
theorem rainbowEdges_subset {X : Type*} {q : ℕ}
    (ℋ : Finset (Finset X)) (c : X → Fin q) :
    rainbowEdges ℋ c ⊆ ℋ := by
  intro A hA
  exact (mem_rainbowEdges_iff.mp hA).1

/-- The colored overlap count `f*_{t, A}(c) = |{B ∈ ℋ*(c) : |B ∩ A| = t}|`. -/
def overlapCountRainbow {X : Type*} [DecidableEq X] {q : ℕ}
    (ℋ : Finset (Finset X)) (c : X → Fin q) (A : Finset X) (t : ℕ) : ℕ :=
  overlapCount (rainbowEdges ℋ c) A t

/-- Definitional unfolding of `overlapCountRainbow`. -/
theorem overlapCountRainbow_def {X : Type*} [DecidableEq X] {q : ℕ}
    (ℋ : Finset (Finset X)) (c : X → Fin q) (A : Finset X) (t : ℕ) :
    overlapCountRainbow ℋ c A t = overlapCount (rainbowEdges ℋ c) A t := rfl

/-- Filter-cardinality characterization of `overlapCountRainbow`. -/
theorem overlapCountRainbow_eq_card_filter {X : Type*} [DecidableEq X] {q : ℕ}
    (ℋ : Finset (Finset X)) (c : X → Fin q) (A : Finset X) (t : ℕ) :
    overlapCountRainbow ℋ c A t =
      ((rainbowEdges ℋ c).filter (fun B ↦ (B ∩ A).card = t)).card := rfl

/-- `overlapCountRainbow ℋ c A t` is bounded above by `overlapCount ℋ A t`. -/
theorem overlapCountRainbow_le_overlapCount {X : Type*} [DecidableEq X] {q : ℕ}
    (ℋ : Finset (Finset X)) (c : X → Fin q) (A : Finset X) (t : ℕ) :
    overlapCountRainbow ℋ c A t ≤ overlapCount ℋ A t := by
  rw [overlapCountRainbow_def, overlapCount_def, overlapCount_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (rainbowEdges_subset ℋ c))

/-- A chosen hyperedge `B ∈ ℋ'` contained in `A ∪ W₀` minimizing `(B \ W₀).card` (or `∅` when
`A ∉ ℋ'`). -/
noncomputable def minRemainderWitness {X : Type*} [DecidableEq X]
    (ℋ' : Finset (Finset X)) (A W₀ : Finset X) : Finset X :=
  if hA : A ∈ ℋ' then
    (Finset.exists_min_image (ℋ'.filter (fun B ↦ B ⊆ A ∪ W₀)) (fun B ↦ (B \ W₀).card)
      ⟨A, Finset.mem_filter.mpr ⟨hA, Finset.subset_union_left⟩⟩).choose
  else ∅

/-- Definitional unfolding of `minRemainderWitness`. -/
theorem minRemainderWitness_def {X : Type*} [DecidableEq X]
    (ℋ' : Finset (Finset X)) (A W₀ : Finset X) :
    minRemainderWitness ℋ' A W₀ =
      if hA : A ∈ ℋ' then
        (Finset.exists_min_image (ℋ'.filter (fun B ↦ B ⊆ A ∪ W₀)) (fun B ↦ (B \ W₀).card)
          ⟨A, Finset.mem_filter.mpr ⟨hA, Finset.subset_union_left⟩⟩).choose
      else ∅ := rfl

/-- Specification of `minRemainderWitness` when `A ∈ ℋ'`. -/
theorem minRemainderWitness_spec {X : Type*} [DecidableEq X]
    {ℋ' : Finset (Finset X)} {A : Finset X} (hA : A ∈ ℋ') (W₀ : Finset X) :
    minRemainderWitness ℋ' A W₀ ∈ ℋ' ∧
      minRemainderWitness ℋ' A W₀ ⊆ A ∪ W₀ ∧
      ∀ B ∈ ℋ', B ⊆ A ∪ W₀ →
        (minRemainderWitness ℋ' A W₀ \ W₀).card ≤ (B \ W₀).card := by
  rw [minRemainderWitness_def]
  split_ifs
  have hspec := (Finset.exists_min_image (ℋ'.filter (fun B ↦ B ⊆ A ∪ W₀))
    (fun B ↦ (B \ W₀).card) ⟨A, Finset.mem_filter.mpr ⟨hA, Finset.subset_union_left⟩⟩).choose_spec
  obtain ⟨hmem, hsub⟩ := Finset.mem_filter.mp hspec.1
  exact ⟨hmem, hsub, fun B hB hBsub ↦ hspec.2 B (Finset.mem_filter.mpr ⟨hB, hBsub⟩)⟩

/-- The minimal remainder `T*(A, W₀) = B \ W₀` for `A ∈ ℋ'` and sample `W₀`. -/
noncomputable def minRemainder {X : Type*} [DecidableEq X]
    (ℋ' : Finset (Finset X)) (A W₀ : Finset X) : Finset X :=
  minRemainderWitness ℋ' A W₀ \ W₀

/-- Definitional unfolding of `minRemainder`. -/
theorem minRemainder_def {X : Type*} [DecidableEq X]
    (ℋ' : Finset (Finset X)) (A W₀ : Finset X) :
    minRemainder ℋ' A W₀ = minRemainderWitness ℋ' A W₀ \ W₀ := rfl

/-- `minRemainder ℋ' A W₀` is always disjoint from `W₀`. -/
theorem disjoint_minRemainder {X : Type*} [DecidableEq X]
    (ℋ' : Finset (Finset X)) (A W₀ : Finset X) :
    Disjoint (minRemainder ℋ' A W₀) W₀ :=
  Finset.sdiff_disjoint

/-- For `A ∈ ℋ'`, `minRemainder ℋ' A W₀` is a subset of `A \ W₀`. -/
theorem minRemainder_subset_sdiff {X : Type*} [DecidableEq X]
    {ℋ' : Finset (Finset X)} {A : Finset X} (hA : A ∈ ℋ') (W₀ : Finset X) :
    minRemainder ℋ' A W₀ ⊆ A \ W₀ := by
  rw [minRemainder_def]
  have hsub := (minRemainderWitness_spec hA W₀).2.1
  intro x hx
  obtain ⟨hxB, hxW⟩ := Finset.mem_sdiff.mp hx
  rcases Finset.mem_union.mp (hsub hxB) with hxA | hxW'
  · exact Finset.mem_sdiff.mpr ⟨hxA, hxW⟩
  · exact absurd hxW' hxW

/-- For `A ∈ ℋ'`, `minRemainder ℋ' A W₀ ∪ W₀ ⊆ A ∪ W₀`. -/
theorem minRemainder_union_subset {X : Type*} [DecidableEq X]
    {ℋ' : Finset (Finset X)} {A : Finset X} (hA : A ∈ ℋ') (W₀ : Finset X) :
    minRemainder ℋ' A W₀ ∪ W₀ ⊆ A ∪ W₀ :=
  Finset.union_subset
    ((minRemainder_subset_sdiff hA W₀).trans (Finset.sdiff_subset.trans Finset.subset_union_left))
    Finset.subset_union_right

/-- For `A ∈ ℋ'`, there exists `B ∈ ℋ'` with `B ⊆ A ∪ W₀` and `B \ W₀ = minRemainder ℋ' A W₀`. -/
theorem exists_mem_subset_union_sdiff_eq_minRemainder {X : Type*} [DecidableEq X]
    {ℋ' : Finset (Finset X)} {A : Finset X} (hA : A ∈ ℋ') (W₀ : Finset X) :
    ∃ B ∈ ℋ', B ⊆ A ∪ W₀ ∧ B \ W₀ = minRemainder ℋ' A W₀ :=
  ⟨minRemainderWitness ℋ' A W₀, (minRemainderWitness_spec hA W₀).1,
    (minRemainderWitness_spec hA W₀).2.1, rfl⟩

/-- Key minimality inclusion: if `A ∈ ℋ'`, `B ∈ ℋ'`, and `B ⊆ minRemainder ℋ' A W₀ ∪ W₀`, then
`minRemainder ℋ' A W₀ ⊆ B ∩ A`. -/
theorem minRemainder_subset_inter_of_mem {X : Type*} [DecidableEq X]
    {ℋ' : Finset (Finset X)} {A B W₀ : Finset X}
    (hA : A ∈ ℋ') (hB : B ∈ ℋ') (hBsub : B ⊆ minRemainder ℋ' A W₀ ∪ W₀) :
    minRemainder ℋ' A W₀ ⊆ B ∩ A := by
  have hBAW : B ⊆ A ∪ W₀ := hBsub.trans (minRemainder_union_subset hA W₀)
  have hmin : (minRemainder ℋ' A W₀).card ≤ (B \ W₀).card :=
    (minRemainderWitness_spec hA W₀).2.2 B hB hBAW
  have hsdiff_sub : B \ W₀ ⊆ minRemainder ℋ' A W₀ := by
    intro x hx
    obtain ⟨hxB, hxW⟩ := Finset.mem_sdiff.mp hx
    rcases Finset.mem_union.mp (hBsub hxB) with hxT | hxW'
    · exact hxT
    · exact absurd hxW' hxW
  have heq : B \ W₀ = minRemainder ℋ' A W₀ :=
    Finset.eq_of_subset_of_card_le hsdiff_sub hmin
  refine Finset.subset_inter ?_ ((minRemainder_subset_sdiff hA W₀).trans Finset.sdiff_subset)
  rw [← heq]
  exact Finset.sdiff_subset

/-- A pair `(A, W₀)` is *bad* at threshold `ω` if `ω ≤ (minRemainder ℋ' A W₀).card`. -/
def IsBadPair {X : Type*} [DecidableEq X]
    (ℋ' : Finset (Finset X)) (ω : ℕ) (A W₀ : Finset X) : Prop :=
  ω ≤ (minRemainder ℋ' A W₀).card

/-- Definitional unfolding of `IsBadPair`. -/
theorem isBadPair_def {X : Type*} [DecidableEq X]
    (ℋ' : Finset (Finset X)) (ω : ℕ) (A W₀ : Finset X) :
    IsBadPair ℋ' ω A W₀ = (ω ≤ (minRemainder ℋ' A W₀).card) := rfl

/-- Characterization of `IsBadPair`. -/
@[simp, grind =]
theorem isBadPair_iff {X : Type*} [DecidableEq X]
    {ℋ' : Finset (Finset X)} {ω : ℕ} {A W₀ : Finset X} :
    IsBadPair ℋ' ω A W₀ ↔ ω ≤ (minRemainder ℋ' A W₀).card := Iff.rfl

/-- A sample `W₀` is a *success* for `ℋ'` at threshold `ω` if at most `|ℋ'| / 2` elements
`A ∈ ℋ'` form a bad pair `(A, W₀)`. -/
noncomputable def IsSuccessSample {X : Type*} [DecidableEq X]
    (ℋ' : Finset (Finset X)) (ω : ℕ) (W₀ : Finset X) : Prop := by
  classical
  exact ((ℋ'.filter (fun A ↦ IsBadPair ℋ' ω A W₀)).card : ℝ) ≤ (ℋ'.card : ℝ) / 2

/-- Definitional unfolding of `IsSuccessSample`. -/
theorem isSuccessSample_def {X : Type*} [DecidableEq X]
    (ℋ' : Finset (Finset X)) (ω : ℕ) (W₀ : Finset X) :
    IsSuccessSample ℋ' ω W₀ = by
      classical
      exact ((ℋ'.filter (fun A ↦ IsBadPair ℋ' ω A W₀)).card : ℝ) ≤ (ℋ'.card : ℝ) / 2 := rfl

/-- Characterization of `IsSuccessSample`. -/
@[simp, grind =]
theorem isSuccessSample_iff {X : Type*} [DecidableEq X]
    {ℋ' : Finset (Finset X)} {ω : ℕ} {W₀ : Finset X} :
    IsSuccessSample ℋ' ω W₀ ↔ by
      classical
      exact ((ℋ'.filter (fun A ↦ IsBadPair ℋ' ω A W₀)).card : ℝ) ≤ (ℋ'.card : ℝ) / 2 := Iff.rfl

/-- Instance-independent characterization of `IsSuccessSample`. -/
theorem isSuccessSample_iff_of_decidable {X : Type*} [DecidableEq X]
    {ℋ' : Finset (Finset X)} {ω : ℕ} {W₀ : Finset X}
    [DecidablePred (fun A ↦ IsBadPair ℋ' ω A W₀)] :
    IsSuccessSample ℋ' ω W₀ ↔
      ((ℋ'.filter (fun A ↦ IsBadPair ℋ' ω A W₀)).card : ℝ) ≤ (ℋ'.card : ℝ) / 2 := by
  rw [isSuccessSample_iff]
  congr! 3
  ext A
  simp

end RainbowAndRemainders

/-! ### 3. Finite Uniform Probability Measures -/

section UniformMeasures

/-- Uniform probability measure on all colorings `X → Fin q`. -/
noncomputable def coloringMeasure (X : Type*) [Fintype X] [DecidableEq X] (q : ℕ) :
    Measure (X → Fin q) :=
  Measure.uniformOfFinset (Finset.univ : Finset (X → Fin q))

/-- Definitional unfolding of `coloringMeasure`. -/
theorem coloringMeasure_def (X : Type*) [Fintype X] [DecidableEq X] (q : ℕ) :
    coloringMeasure X q = Measure.uniformOfFinset (Finset.univ : Finset (X → Fin q)) := rfl

/-- Uniform probability measure on `m`-element subsets of `X`. -/
noncomputable def subsetCardMeasure (X : Type*) [Fintype X] (m : ℕ) :
    Measure (Finset X) :=
  Measure.uniformOfFinset ((Finset.univ : Finset X).powersetCard m)

/-- Definitional unfolding of `subsetCardMeasure`. -/
theorem subsetCardMeasure_def (X : Type*) [Fintype X] (m : ℕ) :
    subsetCardMeasure X m =
      Measure.uniformOfFinset ((Finset.univ : Finset X).powersetCard m) := rfl

/-- Product probability measure for independent uniform coloring `c : X → Fin q` and uniform
`m`-subset `W : Finset X`. -/
noncomputable def jointSampleMeasure (X : Type*) [Fintype X] [DecidableEq X] (q m : ℕ) :
    Measure ((X → Fin q) × Finset X) :=
  (coloringMeasure X q).prod (subsetCardMeasure X m)

/-- Definitional unfolding of `jointSampleMeasure`. -/
theorem jointSampleMeasure_def (X : Type*) [Fintype X] [DecidableEq X] (q m : ℕ) :
    jointSampleMeasure X q m = (coloringMeasure X q).prod (subsetCardMeasure X m) := rfl

/-- `coloringMeasure X q` is a probability measure whenever `0 < q`. -/
theorem isProbabilityMeasure_coloringMeasure (X : Type*) [Fintype X] [DecidableEq X]
    {q : ℕ} (hq : 0 < q) :
    IsProbabilityMeasure (coloringMeasure X q) := by
  have : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
  rw [coloringMeasure_def, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset]
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn
    (Finset.univ : Finset (X → Fin q)).finite_toSet Finset.univ_nonempty

/-- `subsetCardMeasure X m` is a probability measure whenever `m ≤ Fintype.card X`. -/
theorem isProbabilityMeasure_subsetCardMeasure (X : Type*) [Fintype X]
    {m : ℕ} (hm : m ≤ Fintype.card X) :
    IsProbabilityMeasure (subsetCardMeasure X m) := by
  rw [subsetCardMeasure_def, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset]
  refine ProbabilityTheory.isProbabilityMeasure_uniformOn
    ((Finset.univ : Finset X).powersetCard m).finite_toSet ?_
  rw [Finset.coe_nonempty, Finset.powersetCard_nonempty]
  simpa using hm

/-- `jointSampleMeasure X q m` is a probability measure when `0 < q` and `m ≤ Fintype.card X`. -/
theorem isProbabilityMeasure_jointSampleMeasure (X : Type*) [Fintype X] [DecidableEq X]
    {q m : ℕ} (hq : 0 < q) (hm : m ≤ Fintype.card X) :
    IsProbabilityMeasure (jointSampleMeasure X q m) := by
  have := isProbabilityMeasure_coloringMeasure X hq
  have := isProbabilityMeasure_subsetCardMeasure X hm
  rw [jointSampleMeasure_def]
  infer_instance

end UniformMeasures

/-! ### 4. Cycle-Power Hypergraph -/

section CyclePowerHypergraph

/-- The hypergraph on `Sym2 (Fin n)` whose hyperedges are the edge sets of all labeled copies of
the `k`-th power `C_n^k` (`SimpleGraph.cyclePowerGraph n k`) of a Hamilton cycle on `Fin n`. -/
def cyclePowerHypergraph (n k : ℕ) : Finset (Finset (Sym2 (Fin n))) :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).image
    (fun σ ↦ ((SimpleGraph.cyclePowerGraph n k).map σ.toEmbedding).edgeFinset)

/-- Definitional unfolding of `cyclePowerHypergraph`. -/
theorem cyclePowerHypergraph_def (n k : ℕ) :
    cyclePowerHypergraph n k =
      (Finset.univ : Finset (Equiv.Perm (Fin n))).image
        (fun σ ↦ ((SimpleGraph.cyclePowerGraph n k).map σ.toEmbedding).edgeFinset) := rfl

/-- Membership characterization for `cyclePowerHypergraph`. -/
@[simp, grind =]
theorem mem_cyclePowerHypergraph_iff {n k : ℕ} {S : Finset (Sym2 (Fin n))} :
    S ∈ cyclePowerHypergraph n k ↔
      ∃ σ : Equiv.Perm (Fin n),
        ((SimpleGraph.cyclePowerGraph n k).map σ.toEmbedding).edgeFinset = S := by
  simp [cyclePowerHypergraph_def]

end CyclePowerHypergraph

end Papers.arxiv_2210_08534
