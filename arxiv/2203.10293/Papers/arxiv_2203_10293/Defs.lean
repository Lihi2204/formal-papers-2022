module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. L. Polyakov, "A note on the Canonical
   Ramsey Theorem and Ramsey ultrafilters", arXiv:2203.10293 (v1),
   https://arxiv.org/abs/2203.10293. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.InfiniteRamsey
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Fin.Basic

/-!
# Foundational Definitions for the Canonical Partition Theorem

This module formalizes the foundational Section 1 definitions and preliminary properties from
N. L. Polyakov, *"A note on the Canonical Ramsey Theorem and Ramsey ultrafilters"*
(`arXiv:2203.10293v1`), under standard Lean axioms:

1. **Partitions, equivalence relations, and homogeneity**: `IsPartition` (allowing the empty set
   as an optional block), the induced relation `partEquiv` ($\approx_{\mathcal{P}}$), and
   `IsHomogeneous` for subsets $Y$ of $k$-element subset partitions.
2. **Order indexing**: `finsetNth` ($x_{[i]}$) via `Finset.orderEmbOfFin` and `setNth` ($X_{[i]}$)
   via `Nat.nth`, with strict monotonicity, injectivity, rank characterization, and range formulas.
3. **$I$-canonical and canonical sets**: `IsICanonical` and `IsCanonical`, downward subset closure,
   canonicality of singletons and finite sets, and equivalence between $\emptyset$-canonicality
   and homogeneity.
4. **Canonical partition $\mathcal{P}^*$**: `QSet`, `atomPiece`, and `canonPartition`, proving
   finiteness, the partition property on $[\mathbb{N}]^{2n}$, and the sharp cardinality bound
   $|\mathcal{P}^*| \le 2^{\binom{2n}{n}(\binom{2n}{n}-1)/2}$.
5. **Concrete witnesses on $[\mathbb{N}]^2$**: Positive (`minPart2`, $\{0\}$-canonical on
   `Set.univ`) and negative (`consecPart2`, non-canonical on `{0, 1, 2}` and `Set.univ`)
   witnesses for genuine partitions of $[\mathbb{N}]^2$.

## Main declarations

- `IsPartition`, `partEquiv`, `IsHomogeneous` and their `_def`/`_iff` and bridge lemmas.
- `finsetNth`, `setNth` and their order-indexing, rank, image, and `ncard` APIs.
- `IsICanonical`, `IsCanonical`, `isCanonical_singleton`, `isCanonical_finite`,
  `isHomogeneous_of_isICanonical_empty`, `isICanonical_empty_iff_isHomogeneous`.
- `QSet`, `atomPiece`, `canonPartition`, `canonPartition_finite`, `isPartition_canonPartition`,
  `ncard_canonPartition_le`.
- `minPart2`, `isCanonical_minPart2`, `consecPart2`, `not_isCanonical_consecPart2_univ`.

## Source correspondence

Corresponds to Section 1 of `main.tex` (`arXiv:2203.10293v1`,
lines 54–128):
- Partitions, $\approx_{\mathcal{P}}$, and Definition 1 (homogeneity): `IsPartition`, `partEquiv`,
  `IsHomogeneous`.
- Order indexing $X_{[i]}$: `finsetNth`, `setNth`.
- Definition 2 ($I$-canonical and canonical sets): `IsICanonical`, `IsCanonical`.
- Sets $Q_{\mathbf{p}\mathbf{q}}$ and canonical partition $\mathcal{P}^*$: `QSet`, `atomPiece`,
  `canonPartition`, `canonPartition_finite`, `isPartition_canonPartition`,
  `ncard_canonPartition_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_10293

/-! ### 1. Partitions, Equivalence Relations, and Homogeneous Sets -/

section Partitions

/-- A family `P : Set (Set α)` is a partition of `Z : Set α` if its union equals `Z` and its
members are pairwise disjoint (the empty set is permitted as a block of `P`). -/
def IsPartition {α : Type*} (P : Set (Set α)) (Z : Set α) : Prop :=
  ⋃₀ P = Z ∧ P.PairwiseDisjoint id

/-- Definitional equality for `IsPartition`. -/
lemma isPartition_def {α : Type*} (P : Set (Set α)) (Z : Set α) :
    IsPartition P Z = (⋃₀ P = Z ∧ P.PairwiseDisjoint id) := by rfl

/-- Characterization of `IsPartition`. -/
@[simp, grind =]
lemma isPartition_iff {α : Type*} {P : Set (Set α)} {Z : Set α} :
    IsPartition P Z ↔ ⋃₀ P = Z ∧ P.PairwiseDisjoint id := by rfl

/-- Every element of a block of a partition `P` of `Z` belongs to `Z`. -/
theorem IsPartition.mem_union_of_mem {α : Type*} {P : Set (Set α)} {Z : Set α}
    (hP : IsPartition P Z) {S : Set α} {x : α} (hS : S ∈ P) (hx : x ∈ S) : x ∈ Z :=
  hP.1 ▸ Set.mem_sUnion_of_mem hx hS

/-- Every block of a partition `P` of `Z` is a subset of `Z`. -/
theorem IsPartition.subset_of_mem {α : Type*} {P : Set (Set α)} {Z : Set α}
    (hP : IsPartition P Z) {S : Set α} (hS : S ∈ P) : S ⊆ Z :=
  fun _ hx ↦ hP.mem_union_of_mem hS hx

/-- Every element of `Z` belongs to at least one block of a partition `P` of `Z`. -/
theorem IsPartition.exists_mem_of_mem {α : Type*} {P : Set (Set α)} {Z : Set α}
    (hP : IsPartition P Z) {x : α} (hx : x ∈ Z) : ∃ S ∈ P, x ∈ S :=
  Set.mem_sUnion.mp (hP.1 ▸ hx)

/-- Any two blocks of a partition `P` sharing an element `x` must be equal. -/
theorem IsPartition.eq_of_mem {α : Type*} {P : Set (Set α)} {Z : Set α}
    (hP : IsPartition P Z) {S T : Set α} (hS : S ∈ P) (hT : T ∈ P) {x : α}
    (hxS : x ∈ S) (hxT : x ∈ T) : S = T := by
  by_contra hne
  exact (hP.2 hS hT hne).le_bot ⟨hxS, hxT⟩

/-- Every element of `Z` belongs to a unique block of a partition `P` of `Z`. -/
theorem IsPartition.existsUnique_mem_of_mem {α : Type*} {P : Set (Set α)} {Z : Set α}
    (hP : IsPartition P Z) {x : α} (hx : x ∈ Z) : ∃! S, S ∈ P ∧ x ∈ S := by
  obtain ⟨S, hS, hxS⟩ := hP.exists_mem_of_mem hx
  exact ⟨S, ⟨hS, hxS⟩, fun T ⟨hT, hxT⟩ ↦ hP.eq_of_mem hT hS hxT hxS⟩

/-- Equivalence relation induced by a family `P : Set (Set α)`: `x` and `y` lie in a common
block `S ∈ P`. -/
def partEquiv {α : Type*} (P : Set (Set α)) (x y : α) : Prop :=
  ∃ S ∈ P, x ∈ S ∧ y ∈ S

/-- Definitional equality for `partEquiv`. -/
lemma partEquiv_def {α : Type*} (P : Set (Set α)) (x y : α) :
    partEquiv P x y = (∃ S ∈ P, x ∈ S ∧ y ∈ S) := by rfl

/-- Characterization of `partEquiv`. -/
@[simp, grind =]
lemma partEquiv_iff {α : Type*} {P : Set (Set α)} {x y : α} :
    partEquiv P x y ↔ ∃ S ∈ P, x ∈ S ∧ y ∈ S := by rfl

/-- Symmetry of `partEquiv`. -/
theorem partEquiv_symm {α : Type*} {P : Set (Set α)} {x y : α}
    (h : partEquiv P x y) : partEquiv P y x :=
  let ⟨S, hS, hx, hy⟩ := h
  ⟨S, hS, hy, hx⟩

/-- Symmetry equivalence for `partEquiv`. -/
theorem partEquiv_comm {α : Type*} {P : Set (Set α)} {x y : α} :
    partEquiv P x y ↔ partEquiv P y x :=
  ⟨partEquiv_symm, partEquiv_symm⟩

/-- Reflexivity of `partEquiv` on the ground set `Z` of a partition `P`. -/
theorem IsPartition.partEquiv_refl {α : Type*} {P : Set (Set α)} {Z : Set α}
    (hP : IsPartition P Z) {x : α} (hx : x ∈ Z) : partEquiv P x x :=
  let ⟨S, hS, hxS⟩ := hP.exists_mem_of_mem hx
  ⟨S, hS, hxS, hxS⟩

/-- Transitivity of `partEquiv` for a partition `P`. -/
theorem IsPartition.partEquiv_trans {α : Type*} {P : Set (Set α)} {Z : Set α}
    (hP : IsPartition P Z) {x y z : α}
    (hxy : partEquiv P x y) (hyz : partEquiv P y z) : partEquiv P x z := by
  obtain ⟨S, hS, hxS, hyS⟩ := hxy
  obtain ⟨T, hT, hyT, hzT⟩ := hyz
  obtain rfl : S = T := hP.eq_of_mem hS hT hyS hyT
  exact ⟨S, hS, hxS, hzT⟩

/-- Left endpoint of `partEquiv` lies in `Z`. -/
theorem IsPartition.partEquiv_mem_left {α : Type*} {P : Set (Set α)} {Z : Set α}
    (hP : IsPartition P Z) {x y : α} (h : partEquiv P x y) : x ∈ Z :=
  let ⟨_, hS, hxS, _⟩ := h
  hP.mem_union_of_mem hS hxS

/-- Right endpoint of `partEquiv` lies in `Z`. -/
theorem IsPartition.partEquiv_mem_right {α : Type*} {P : Set (Set α)} {Z : Set α}
    (hP : IsPartition P Z) {x y : α} (h : partEquiv P x y) : y ∈ Z :=
  hP.partEquiv_mem_left (partEquiv_symm h)

/-- If `x` lies in block `S ∈ P` of a partition `P` and `partEquiv P x y`, then `y ∈ S`. -/
theorem IsPartition.mem_of_partEquiv {α : Type*} {P : Set (Set α)} {Z : Set α}
    (hP : IsPartition P Z) {S : Set α} (hS : S ∈ P) {x y : α}
    (hx : x ∈ S) (hxy : partEquiv P x y) : y ∈ S := by
  obtain ⟨T, hT, hxT, hyT⟩ := hxy
  obtain rfl : S = T := hP.eq_of_mem hS hT hx hxT
  exact hyT

/-- Two elements lying in blocks `S, T ∈ P` of a partition `P` are `partEquiv` iff `S = T`. -/
theorem IsPartition.partEquiv_iff_eq_of_mem {α : Type*} {P : Set (Set α)} {Z : Set α}
    (hP : IsPartition P Z) {S T : Set α} (hS : S ∈ P) (hT : T ∈ P) {x y : α}
    (hx : x ∈ S) (hy : y ∈ T) : partEquiv P x y ↔ S = T :=
  ⟨fun hxy ↦ hP.eq_of_mem hS hT (hP.mem_of_partEquiv hS hx hxy) hy,
    fun hST ↦ ⟨S, hS, hx, hST ▸ hy⟩⟩

/-- A subset `Y : Set ℕ` is homogeneous of arity `n` for `P : Set (Set (Finset ℕ))` if
`Finset.kSubsets Y n` is contained in a single block `S ∈ P`. -/
def IsHomogeneous (n : ℕ) (P : Set (Set (Finset ℕ))) (Y : Set ℕ) : Prop :=
  ∃ S ∈ P, Finset.kSubsets Y n ⊆ S

/-- Definitional equality for `IsHomogeneous`. -/
lemma isHomogeneous_def (n : ℕ) (P : Set (Set (Finset ℕ))) (Y : Set ℕ) :
    IsHomogeneous n P Y = (∃ S ∈ P, Finset.kSubsets Y n ⊆ S) := by rfl

/-- Characterization of `IsHomogeneous`. -/
@[simp, grind =]
lemma isHomogeneous_iff {n : ℕ} {P : Set (Set (Finset ℕ))} {Y : Set ℕ} :
    IsHomogeneous n P Y ↔ ∃ S ∈ P, Finset.kSubsets Y n ⊆ S := by rfl

/-- Downward subset closure of `IsHomogeneous`. -/
theorem IsHomogeneous.subset {n : ℕ} {P : Set (Set (Finset ℕ))} {Y Z : Set ℕ}
    (hY : IsHomogeneous n P Y) (hZY : Z ⊆ Y) : IsHomogeneous n P Z :=
  let ⟨S, hS, hsub⟩ := hY
  ⟨S, hS, (Finset.kSubsets_mono hZY).trans hsub⟩

/-- Any two `n`-element subsets of a homogeneous set `Y` are equivalent under `partEquiv P`. -/
theorem IsHomogeneous.partEquiv {n : ℕ} {P : Set (Set (Finset ℕ))} {Y : Set ℕ}
    (hY : IsHomogeneous n P Y) :
    ∀ p ∈ Finset.kSubsets Y n, ∀ q ∈ Finset.kSubsets Y n, partEquiv P p q := by
  obtain ⟨S, hS, hsub⟩ := hY
  exact fun p hp q hq ↦ ⟨S, hS, hsub hp, hsub hq⟩

/-- On a partition `P` of `Finset.kSubsets X n`, if `Y ⊆ X`, `Finset.kSubsets Y n` is nonempty,
and all pairs in `Finset.kSubsets Y n` are `partEquiv P`, then `Y` is homogeneous for `P`. -/
theorem IsPartition.isHomogeneous_of_forall_partEquiv {n : ℕ} {P : Set (Set (Finset ℕ))}
    {X Y : Set ℕ} (hP : IsPartition P (Finset.kSubsets X n)) (hYX : Y ⊆ X)
    (hne : (Finset.kSubsets Y n).Nonempty)
    (h : ∀ p ∈ Finset.kSubsets Y n, ∀ q ∈ Finset.kSubsets Y n, partEquiv P p q) :
    IsHomogeneous n P Y := by
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨S, hS, hp₀S⟩ := hP.exists_mem_of_mem (Finset.kSubsets_mono hYX hp₀)
  exact ⟨S, hS, fun q hq ↦ hP.mem_of_partEquiv hS hp₀S (h p₀ hp₀ q hq)⟩

/-- Equivalence between `IsHomogeneous n P Y` and pairwise `partEquiv P` on `Finset.kSubsets Y n`
when `P` is a nonempty partition of `Finset.kSubsets X n` and `Y ⊆ X`. -/
theorem IsPartition.isHomogeneous_iff_forall_partEquiv {n : ℕ} {P : Set (Set (Finset ℕ))}
    {X Y : Set ℕ} (hP : IsPartition P (Finset.kSubsets X n)) (hYX : Y ⊆ X)
    (hPne : P.Nonempty) :
    IsHomogeneous n P Y ↔
      ∀ p ∈ Finset.kSubsets Y n, ∀ q ∈ Finset.kSubsets Y n, partEquiv P p q := by
  refine ⟨IsHomogeneous.partEquiv, fun h ↦ ?_⟩
  by_cases hne : (Finset.kSubsets Y n).Nonempty
  · exact hP.isHomogeneous_of_forall_partEquiv hYX hne h
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    obtain ⟨S, hS⟩ := hPne
    exact ⟨S, hS, by simp [hne]⟩

/-- Unconditional equivalence between `IsHomogeneous n P Y` and pairwise `partEquiv P` on
`Finset.kSubsets Y n` for any partition `P` of `Finset.kSubsets Set.univ n`. -/
theorem IsPartition.isHomogeneous_iff_forall_partEquiv_univ {n : ℕ} {P : Set (Set (Finset ℕ))}
    (hP : IsPartition P (Finset.kSubsets Set.univ n)) (Y : Set ℕ) :
    IsHomogeneous n P Y ↔
      ∀ p ∈ Finset.kSubsets Y n, ∀ q ∈ Finset.kSubsets Y n, partEquiv P p q := by
  obtain ⟨e₀, he₀⟩ := Finset.nonempty_kSubsets (Set.infinite_univ (α := ℕ)) n
  obtain ⟨S₀, hS₀, -⟩ := hP.exists_mem_of_mem he₀
  exact hP.isHomogeneous_iff_forall_partEquiv (Set.subset_univ Y) ⟨S₀, hS₀⟩

end Partitions

/-! ### 2. Order Indexing (`finsetNth` and `setNth`) -/

section OrderIndexing

/-- The `i`-th element (0-indexed, in increasing order) of a finite set `x : Finset ℕ`, defaulting
to `0` when `x.card ≤ i`. -/
def finsetNth (x : Finset ℕ) (i : ℕ) : ℕ :=
  if hi : i < x.card then x.orderEmbOfFin rfl ⟨i, hi⟩ else 0

/-- Definitional equality for `finsetNth`. -/
lemma finsetNth_def (x : Finset ℕ) (i : ℕ) :
    finsetNth x i = if hi : i < x.card then x.orderEmbOfFin rfl ⟨i, hi⟩ else 0 := by rfl

/-- Formula for `finsetNth x i` when `i < x.card`. -/
lemma finsetNth_of_lt {x : Finset ℕ} {i : ℕ} (hi : i < x.card) :
    finsetNth x i = x.orderEmbOfFin rfl ⟨i, hi⟩ :=
  dite_eq_left hi

/-- Default value of `finsetNth x i` when `x.card ≤ i`. -/
lemma finsetNth_of_le {x : Finset ℕ} {i : ℕ} (hi : x.card ≤ i) :
    finsetNth x i = 0 :=
  dite_eq_right (not_lt.mpr hi)

/-- For `i < x.card`, `finsetNth x i` belongs to `x`. -/
theorem finsetNth_mem {x : Finset ℕ} {i : ℕ} (hi : i < x.card) : finsetNth x i ∈ x := by
  rw [finsetNth_of_lt hi]
  exact Finset.orderEmbOfFin_mem x rfl ⟨i, hi⟩

/-- `finsetNth x` is strictly increasing on `Set.Iio x.card`. -/
theorem finsetNth_strictMono (x : Finset ℕ) : StrictMonoOn (finsetNth x) (Set.Iio x.card) := by
  intro i hi j hj hij
  rw [finsetNth_of_lt hi, finsetNth_of_lt hj]
  exact (x.orderEmbOfFin rfl).strictMono hij

/-- Strict monotonicity equivalence for `finsetNth x` within `Set.Iio x.card`. -/
theorem finsetNth_lt_iff_lt {x : Finset ℕ} {i j : ℕ} (hi : i < x.card) (hj : j < x.card) :
    finsetNth x i < finsetNth x j ↔ i < j :=
  (finsetNth_strictMono x).lt_iff_lt hi hj

/-- Monotonicity equivalence for `finsetNth x` within `Set.Iio x.card`. -/
theorem finsetNth_le_iff_le {x : Finset ℕ} {i j : ℕ} (hi : i < x.card) (hj : j < x.card) :
    finsetNth x i ≤ finsetNth x j ↔ i ≤ j :=
  (finsetNth_strictMono x).le_iff_le hi hj

/-- `finsetNth x` is injective on `Set.Iio x.card`. -/
theorem finsetNth_injOn (x : Finset ℕ) : (Set.Iio x.card).InjOn (finsetNth x) :=
  (finsetNth_strictMono x).injOn

/-- Equality characterization for `finsetNth x` within `Set.Iio x.card`. -/
theorem finsetNth_eq_iff_eq {x : Finset ℕ} {i j : ℕ} (hi : i < x.card) (hj : j < x.card) :
    finsetNth x i = finsetNth x j ↔ i = j :=
  (finsetNth_injOn x).eq_iff hi hj

/-- Number of elements of `x` strictly below `finsetNth x i` equals `i` when `i < x.card`. -/
theorem card_filter_lt_finsetNth {x : Finset ℕ} {i : ℕ} (hi : i < x.card) :
    (x.filter (· < finsetNth x i)).card = i := by
  classical
  let e := x.orderEmbOfFin rfl
  let F : Finset (Fin x.card) := Finset.univ.filter (fun k : Fin x.card ↦ k < ⟨i, hi⟩)
  have him : x.filter (· < finsetNth x i) = F.image e := by
    ext a
    simp only [F, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨ha, halt⟩ ↦ ?_, ?_⟩
    · have ha' : a ∈ Set.range e := by
        simpa only [e, Finset.range_orderEmbOfFin, Finset.mem_coe] using ha
      obtain ⟨k, rfl⟩ := ha'
      rw [finsetNth_of_lt hi] at halt
      exact ⟨k, e.lt_iff_lt.mp halt, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨Finset.orderEmbOfFin_mem x rfl k, ?_⟩
      rw [finsetNth_of_lt hi]
      exact e.lt_iff_lt.mpr hk
  have hFimg : F.image Fin.val = Finset.range i := by
    ext m
    simp only [F, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
      Finset.mem_range]
    refine ⟨?_, fun hm ↦ ⟨⟨m, hm.trans hi⟩, hm, rfl⟩⟩
    rintro ⟨k, hk, rfl⟩
    exact hk
  rw [him, Finset.card_image_of_injective _ e.injective,
    ← Finset.card_image_of_injective F Fin.val_injective, hFimg, Finset.card_range]

/-- Rank characterization of `finsetNth x i` for `i < x.card`: `z = finsetNth x i` iff `z ∈ x`
and exactly `i` elements of `x` are strictly smaller than `z`. -/
theorem finsetNth_eq_iff {x : Finset ℕ} {i z : ℕ} (hi : i < x.card) :
    z = finsetNth x i ↔ z ∈ x ∧ (x.filter (· < z)).card = i := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨finsetNth_mem hi, card_filter_lt_finsetNth hi⟩
  · rintro ⟨hz, hcard⟩
    have hz' : z ∈ Set.range (x.orderEmbOfFin rfl) := by
      simpa only [Finset.range_orderEmbOfFin, Finset.mem_coe] using hz
    obtain ⟨j, rfl⟩ := hz'
    have hj : j.1 < x.card := j.2
    rw [← finsetNth_of_lt hj] at hcard ⊢
    rw [card_filter_lt_finsetNth hj] at hcard
    rw [hcard]

/-- For any `z ∈ x`, the count of elements of `x` strictly below `z` is strictly less than
`x.card`. -/
theorem card_filter_lt_lt_card {x : Finset ℕ} {z : ℕ} (hz : z ∈ x) :
    (x.filter (· < z)).card < x.card :=
  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ x, fun heq ↦ by
    have hz' : z ∈ x.filter (· < z) := by simpa [heq] using hz
    exact (lt_irrefl z) (Finset.mem_filter.mp hz').2⟩)

/-- For any `z ∈ x`, `finsetNth x (x.filter (· < z)).card = z`. -/
theorem finsetNth_card_filter_lt {x : Finset ℕ} {z : ℕ} (hz : z ∈ x) :
    finsetNth x (x.filter (· < z)).card = z :=
  ((finsetNth_eq_iff (card_filter_lt_lt_card hz)).mpr ⟨hz, rfl⟩).symm

/-- The image of `Finset.range x.card` under `finsetNth x` equals `x`. -/
@[simp]
theorem image_finsetNth_range (x : Finset ℕ) : (Finset.range x.card).image (finsetNth x) = x := by
  ext z
  simp only [Finset.mem_image, Finset.mem_range]
  refine ⟨?_, fun hz ↦ ⟨(x.filter (· < z)).card, card_filter_lt_lt_card hz,
    finsetNth_card_filter_lt hz⟩⟩
  rintro ⟨i, hi, rfl⟩
  exact finsetNth_mem hi

/-- Membership in the image of a subset `s ⊆ Set.Iio x.card` under `finsetNth x`. -/
theorem finsetNth_mem_image_iff {x s : Finset ℕ} (hs : (s : Set ℕ) ⊆ Set.Iio x.card)
    {i : ℕ} (hi : i < x.card) :
    finsetNth x i ∈ s.image (finsetNth x) ↔ i ∈ s := by
  refine ⟨fun hmem ↦ ?_, fun his ↦ Finset.mem_image_of_mem (finsetNth x) his⟩
  obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hmem
  have hjlt : j < x.card := hs hj
  obtain rfl : j = i := (finsetNth_eq_iff_eq hjlt hi).mp heq
  exact hj

/-- Uniqueness of increasing indexing: any strictly increasing function `f` on `Set.Iio k`
whose image on `Finset.range k` is `x` coincides with `finsetNth x` on `Set.Iio k`, and
`x.card = k`. -/
theorem finsetNth_unique {x : Finset ℕ} {f : ℕ → ℕ} {k : ℕ}
    (hf : StrictMonoOn f (Set.Iio k)) (him : (Finset.range k).image f = x) :
    x.card = k ∧ ∀ i < k, finsetNth x i = f i := by
  have hinj : Set.InjOn f (Finset.range k : Set ℕ) := by
    simpa only [Finset.coe_range] using hf.injOn
  have hcard : x.card = k := by
    rw [← him, Finset.card_image_of_injOn hinj, Finset.card_range]
  refine ⟨hcard, fun i hi ↦ ?_⟩
  have hfi : f i ∈ x := by
    rw [← him]
    exact Finset.mem_image_of_mem f (Finset.mem_range.mpr hi)
  have hfilt : x.filter (· < f i) = (Finset.range i).image f := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨hz, hzlt⟩
      rw [← him, Finset.mem_image] at hz
      obtain ⟨j, hj, rfl⟩ := hz
      rw [Finset.mem_range] at hj
      exact ⟨j, (hf.lt_iff_lt hj hi).mp hzlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      have hjk : j < k := hj.trans hi
      refine ⟨?_, (hf.lt_iff_lt hjk hi).mpr hj⟩
      rw [← him]
      exact Finset.mem_image_of_mem f (Finset.mem_range.mpr hjk)
  have hcardf : (x.filter (· < f i)).card = i := by
    rw [hfilt, Finset.card_image_of_injOn (hinj.mono (by
      intro j hj
      simp only [Finset.coe_range, Set.mem_Iio] at hj ⊢
      exact hj.trans hi)), Finset.card_range]
  exact ((finsetNth_eq_iff (hcard ▸ hi)).mpr ⟨hfi, hcardf⟩).symm

/-- Cardinality of `p.image (finsetNth z)` when `(p : Set ℕ) ⊆ Set.Iio z.card`. -/
theorem card_image_finsetNth {z p : Finset ℕ} (hp : (p : Set ℕ) ⊆ Set.Iio z.card) :
    (p.image (finsetNth z)).card = p.card :=
  Finset.card_image_of_injOn ((finsetNth_injOn z).mono hp)

/-- Order-indexing composition for `p.image (finsetNth z)` when `(p : Set ℕ) ⊆ Set.Iio z.card`. -/
theorem finsetNth_image_finsetNth {z p : Finset ℕ} (hp : (p : Set ℕ) ⊆ Set.Iio z.card)
    {i : ℕ} (hi : i < p.card) :
    finsetNth (p.image (finsetNth z)) i = finsetNth z (finsetNth p i) := by
  have hmono : StrictMonoOn (fun j ↦ finsetNth z (finsetNth p j)) (Set.Iio p.card) := by
    intro a ha b hb hab
    exact (finsetNth_strictMono z) (hp (finsetNth_mem ha)) (hp (finsetNth_mem hb))
      ((finsetNth_strictMono p) ha hb hab)
  have him : (Finset.range p.card).image (fun j ↦ finsetNth z (finsetNth p j)) =
      p.image (finsetNth z) := by
    change (Finset.range p.card).image (finsetNth z ∘ finsetNth p) = p.image (finsetNth z)
    rw [← Finset.image_image, image_finsetNth_range]
  exact (finsetNth_unique hmono him).2 i hi

/-- If `x ⊆ y` and every element of `y` smaller than `finsetNth x i` already belongs to `x`,
then `finsetNth x i = finsetNth y i`. -/
theorem finsetNth_eq_of_subset {x y : Finset ℕ} (hxy : x ⊆ y) {i : ℕ} (hi : i < x.card)
    (hinit : ∀ a ∈ y, a < finsetNth x i → a ∈ x) :
    finsetNth x i = finsetNth y i := by
  have hiy : i < y.card := hi.trans_le (Finset.card_le_card hxy)
  have hmem : finsetNth x i ∈ y := hxy (finsetNth_mem hi)
  have hfilt : y.filter (· < finsetNth x i) = x.filter (· < finsetNth x i) := by
    ext a
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hay, halt⟩ ↦ ⟨hinit a hay halt, halt⟩, fun ⟨hax, halt⟩ ↦ ⟨hxy hax, halt⟩⟩
  rw [finsetNth_eq_iff hiy]
  exact ⟨hmem, by rw [hfilt, card_filter_lt_finsetNth hi]⟩

/-- The `0`-th element of a nonempty `x : Finset ℕ` is `x.min'`. -/
theorem finsetNth_zero_eq_min' {x : Finset ℕ} (hx : x.Nonempty) :
    finsetNth x 0 = x.min' hx := by
  have hpos : 0 < x.card := Finset.card_pos.mpr hx
  rw [finsetNth_of_lt hpos, Finset.orderEmbOfFin_zero rfl hpos]

/-- `finsetNth` of a singleton `{a}` at index `0`. -/
@[simp]
theorem finsetNth_singleton (a : ℕ) : finsetNth {a} 0 = a := by
  rw [finsetNth_zero_eq_min' (Finset.singleton_nonempty a), Finset.min'_singleton]

/-- `finsetNth` of a two-element set `{a, b}` with `a < b` at index `0`. -/
theorem finsetNth_pair_zero {a b : ℕ} (hab : a < b) : finsetNth ({a, b} : Finset ℕ) 0 = a := by
  have hcard : ({a, b} : Finset ℕ).card = 2 := Finset.card_pair hab.ne
  refine ((finsetNth_eq_iff (by omega : 0 < ({a, b} : Finset ℕ).card)).mpr ⟨by simp, ?_⟩).symm
  have hfilt : ({a, b} : Finset ℕ).filter (· < a) = ∅ := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | rfl) <;> omega
  simp [hfilt]

/-- `finsetNth` of a two-element set `{a, b}` with `a < b` at index `1`. -/
theorem finsetNth_pair_one {a b : ℕ} (hab : a < b) : finsetNth ({a, b} : Finset ℕ) 1 = b := by
  have hcard : ({a, b} : Finset ℕ).card = 2 := Finset.card_pair hab.ne
  refine ((finsetNth_eq_iff (by omega : 1 < ({a, b} : Finset ℕ).card)).mpr ⟨by simp, ?_⟩).symm
  have hfilt : ({a, b} : Finset ℕ).filter (· < b) = {a} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hz⟩ <;> omega
    · rintro rfl; exact ⟨Or.inl rfl, hab⟩
  simp [hfilt]

/-- The `i`-th element (0-indexed, in increasing order) of a set `X : Set ℕ` via `Nat.nth`. -/
noncomputable def setNth (X : Set ℕ) (i : ℕ) : ℕ :=
  Nat.nth (· ∈ X) i

/-- Definitional equality for `setNth`. -/
lemma setNth_def (X : Set ℕ) (i : ℕ) : setNth X i = Nat.nth (· ∈ X) i := by rfl

/-- For an infinite set `X : Set ℕ`, `setNth X i ∈ X` for every `i : ℕ`. -/
theorem setNth_mem {X : Set ℕ} (hX : X.Infinite) (i : ℕ) : setNth X i ∈ X :=
  Nat.nth_mem_of_infinite hX i

/-- For an infinite set `X : Set ℕ`, `setNth X` is strictly monotone. -/
theorem setNth_strictMono {X : Set ℕ} (hX : X.Infinite) : StrictMono (setNth X) :=
  Nat.nth_strictMono hX

/-- Strict order equivalence for `setNth X` on an infinite set `X : Set ℕ`. -/
theorem setNth_lt_iff_lt {X : Set ℕ} (hX : X.Infinite) {i j : ℕ} :
    setNth X i < setNth X j ↔ i < j :=
  (setNth_strictMono hX).lt_iff_lt

/-- Weak order equivalence for `setNth X` on an infinite set `X : Set ℕ`. -/
theorem setNth_le_iff_le {X : Set ℕ} (hX : X.Infinite) {i j : ℕ} :
    setNth X i ≤ setNth X j ↔ i ≤ j :=
  (setNth_strictMono hX).le_iff_le

/-- For an infinite set `X : Set ℕ`, `setNth X` is injective. -/
theorem setNth_inj {X : Set ℕ} (hX : X.Infinite) : Function.Injective (setNth X) :=
  Nat.nth_injective hX

/-- The range of `setNth X` equals `X` when `X : Set ℕ` is infinite. -/
theorem range_setNth_of_infinite {X : Set ℕ} (hX : X.Infinite) :
    Set.range (setNth X) = X :=
  Nat.range_nth_of_infinite hX

/-- Every element of an infinite set `X : Set ℕ` is of the form `setNth X i` for some `i`. -/
theorem setNth_surj_of_infinite {X : Set ℕ} (hX : X.Infinite) :
    ∀ ⦃x : ℕ⦄, x ∈ X → ∃ i : ℕ, setNth X i = x := by
  intro x hx
  rw [← range_setNth_of_infinite hX] at hx
  exact hx

/-- For an infinite set `X : Set ℕ`, the number of elements of `X` strictly below `setNth X i`
equals `i`. -/
theorem ncard_inter_Iio_setNth {X : Set ℕ} (hX : X.Infinite) (i : ℕ) :
    (X ∩ Set.Iio (setNth X i)).ncard = i := by
  have him : X ∩ Set.Iio (setNth X i) = setNth X '' Set.Iio i := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_image]
    refine ⟨fun ⟨hx, hxlt⟩ ↦ ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := setNth_surj_of_infinite hX hx
      exact ⟨k, (setNth_lt_iff_lt hX).mp hxlt, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨setNth_mem hX k, (setNth_lt_iff_lt hX).mpr hk⟩
  rw [him, Set.ncard_image_of_injective _ (setNth_inj hX)]
  have hrange : (Set.Iio i : Set ℕ) = (Finset.range i : Set ℕ) := by
    ext k
    simp
  rw [hrange, Set.ncard_coe_finset, Finset.card_range]

/-- Agreement of `setNth` on a finite set `(x : Set ℕ)` with `finsetNth x` below `x.card`. -/
theorem setNth_coe_finset (x : Finset ℕ) {i : ℕ} (hi : i < x.card) :
    setNth (x : Set ℕ) i = finsetNth x i := by
  classical
  have hf : (Set.ofPred (· ∈ (x : Set ℕ))).Finite := x.finite_toSet
  have hcard : hf.toFinset = x := by
    ext a
    simp
  have hi' : i < hf.toFinset.card := hcard.symm ▸ hi
  rw [setNth_def, Nat.nth_eq_orderEmbOfFin hf hi', finsetNth_of_lt hi]
  exact (by rintro _ rfl _; rfl :
    ∀ (y : Finset ℕ) (_ : y = x) (hiy : i < y.card),
      y.orderEmbOfFin rfl ⟨i, hiy⟩ = x.orderEmbOfFin rfl ⟨i, hi⟩) hf.toFinset hcard hi'

end OrderIndexing

/-! ### 3. I-Canonical and Canonical Sets -/

section CanonicalSets

/-- A set `X : Set ℕ` is `I`-canonical for `P : Set (Set (Finset ℕ))` of arity `n` (where
`I : Set (Fin n)`) if two `n`-element subsets `p, q` of `X` lie in the same block of `P` iff
their order-indexed coordinates agree on `I`. -/
def IsICanonical (n : ℕ) (P : Set (Set (Finset ℕ))) (I : Set (Fin n)) (X : Set ℕ) : Prop :=
  ∀ p ∈ Finset.kSubsets X n, ∀ q ∈ Finset.kSubsets X n,
    partEquiv P p q ↔ ∀ i ∈ I, finsetNth p i.1 = finsetNth q i.1

/-- Definitional equality for `IsICanonical`. -/
lemma isICanonical_def (n : ℕ) (P : Set (Set (Finset ℕ))) (I : Set (Fin n)) (X : Set ℕ) :
    IsICanonical n P I X =
      (∀ p ∈ Finset.kSubsets X n, ∀ q ∈ Finset.kSubsets X n,
        partEquiv P p q ↔ ∀ i ∈ I, finsetNth p i.1 = finsetNth q i.1) := by rfl

/-- Characterization of `IsICanonical`. -/
lemma isICanonical_iff {n : ℕ} {P : Set (Set (Finset ℕ))} {I : Set (Fin n)} {X : Set ℕ} :
    IsICanonical n P I X ↔
      ∀ p ∈ Finset.kSubsets X n, ∀ q ∈ Finset.kSubsets X n,
        partEquiv P p q ↔ ∀ i ∈ I, finsetNth p i.1 = finsetNth q i.1 := by rfl

/-- A set `X : Set ℕ` is canonical for `P : Set (Set (Finset ℕ))` of arity `n` if it is
`I`-canonical for some index set `I : Set (Fin n)`. -/
def IsCanonical (n : ℕ) (P : Set (Set (Finset ℕ))) (X : Set ℕ) : Prop :=
  ∃ I : Set (Fin n), IsICanonical n P I X

/-- Definitional equality for `IsCanonical`. -/
lemma isCanonical_def (n : ℕ) (P : Set (Set (Finset ℕ))) (X : Set ℕ) :
    IsCanonical n P X = (∃ I : Set (Fin n), IsICanonical n P I X) := by rfl

/-- Characterization of `IsCanonical`. -/
lemma isCanonical_iff {n : ℕ} {P : Set (Set (Finset ℕ))} {X : Set ℕ} :
    IsCanonical n P X ↔ ∃ I : Set (Fin n), IsICanonical n P I X := by rfl

/-- Downward subset closure of `IsICanonical`. -/
theorem IsICanonical.subset {n : ℕ} {P : Set (Set (Finset ℕ))} {I : Set (Fin n)}
    {X Y : Set ℕ} (hX : IsICanonical n P I X) (hYX : Y ⊆ X) : IsICanonical n P I Y :=
  fun p hp q hq ↦ hX p (Finset.kSubsets_mono hYX hp) q (Finset.kSubsets_mono hYX hq)

/-- Downward subset closure of `IsCanonical`. -/
theorem IsCanonical.subset {n : ℕ} {P : Set (Set (Finset ℕ))} {X Y : Set ℕ}
    (hX : IsCanonical n P X) (hYX : Y ⊆ X) : IsCanonical n P Y :=
  let ⟨I, hI⟩ := hX
  ⟨I, hI.subset hYX⟩

/-- For `1 ≤ n`, the empty set is vacuously `I`-canonical for any `P` and `I`. -/
theorem isICanonical_empty {n : ℕ} (hn : 1 ≤ n) (P : Set (Set (Finset ℕ))) (I : Set (Fin n)) :
    IsICanonical n P I ∅ := by
  intro p hp
  rw [Finset.kSubsets_empty_of_pos hn] at hp
  exact False.elim hp

/-- For any partition `P` of `Finset.kSubsets Set.univ n`, every singleton `{a}` is
`∅`-canonical for `P`. -/
theorem isICanonical_singleton {n : ℕ} {P : Set (Set (Finset ℕ))}
    (hP : IsPartition P (Finset.kSubsets Set.univ n)) (a : ℕ) :
    IsICanonical n P ∅ {a} := by
  intro p hp q hq
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [Finset.kSubsets_zero] at hp hq
    obtain rfl := Set.mem_singleton_iff.mp hp
    obtain rfl := Set.mem_singleton_iff.mp hq
    have hem : (∅ : Finset ℕ) ∈ Finset.kSubsets Set.univ 0 := by simp
    exact iff_of_true (hP.partEquiv_refl hem) (fun _ hi ↦ False.elim hi)
  · rcases eq_or_ne n 1 with rfl | hne
    · rw [Finset.kSubsets_one, Set.mem_image] at hp hq
      obtain ⟨x, hx, rfl⟩ := hp
      obtain ⟨y, hy, rfl⟩ := hq
      rw [Set.mem_singleton_iff] at hx hy
      rw [hx, hy]
      have ha1 : ({a} : Finset ℕ) ∈ Finset.kSubsets Set.univ 1 := by simp
      exact iff_of_true (hP.partEquiv_refl ha1) (fun _ hi ↦ False.elim hi)
    · rw [Finset.mem_kSubsets] at hp
      have h2 : 2 ≤ n := by omega
      have hcard : p.card ≤ 1 := by
        have hsub : p ⊆ {a} := Finset.coe_subset.mp (by simpa using hp.1)
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton a)
      have hpeq : p.card = n := hp.2
      omega

/-- For any partition `P` of `Finset.kSubsets Set.univ n`, every singleton `{a}` is canonical
for `P`. -/
theorem isCanonical_singleton {n : ℕ} {P : Set (Set (Finset ℕ))}
    (hP : IsPartition P (Finset.kSubsets Set.univ n)) (a : ℕ) :
    IsCanonical n P {a} :=
  ⟨∅, isICanonical_singleton hP a⟩

/-- Every finite set `X : Set ℕ` is a finite union of canonical sets for any partition `P` of
`Finset.kSubsets Set.univ n`. -/
theorem isCanonical_finite {n : ℕ} {P : Set (Set (Finset ℕ))}
    (hP : IsPartition P (Finset.kSubsets Set.univ n)) {X : Set ℕ} (hX : X.Finite) :
    ∃ F : Set (Set ℕ), F.Finite ∧ ⋃₀ F = X ∧ ∀ R ∈ F, IsCanonical n P R := by
  refine ⟨(fun a : ℕ ↦ ({a} : Set ℕ)) '' X, hX.image _, ?_, ?_⟩
  · ext x
    simp
  · rintro R ⟨a, -, rfl⟩
    exact isCanonical_singleton hP a

/-- Any `∅`-canonical set `X` for a partition `P` of `Finset.kSubsets Set.univ n` is homogeneous
for `P`. -/
theorem isHomogeneous_of_isICanonical_empty {n : ℕ} {P : Set (Set (Finset ℕ))} {X : Set ℕ}
    (hP : IsPartition P (Finset.kSubsets Set.univ n)) (hX : IsICanonical n P ∅ X) :
    IsHomogeneous n P X := by
  rw [hP.isHomogeneous_iff_forall_partEquiv_univ]
  intro p hp q hq
  exact (hX p hp q hq).mpr fun _ hi ↦ False.elim hi

/-- For any partition `P` of `Finset.kSubsets Set.univ n`, `X` is `∅`-canonical for `P` iff `X`
is homogeneous for `P`. -/
theorem isICanonical_empty_iff_isHomogeneous {n : ℕ} {P : Set (Set (Finset ℕ))} {X : Set ℕ}
    (hP : IsPartition P (Finset.kSubsets Set.univ n)) :
    IsICanonical n P ∅ X ↔ IsHomogeneous n P X := by
  refine ⟨isHomogeneous_of_isICanonical_empty hP, fun hY ↦ ?_⟩
  intro p hp q hq
  exact iff_of_true (hY.partEquiv p hp q hq) (fun _ hi ↦ False.elim hi)

end CanonicalSets

/-! ### 4. Canonical Partition `canonPartition` -/

section CanonicalPartition

/-- For `p, q : Finset ℕ`, `QSet n P p q` consists of all `z ∈ Finset.kSubsets Set.univ (2 * n)`
whose `p`-indexed and `q`-indexed subsets are `partEquiv P`. -/
def QSet (n : ℕ) (P : Set (Set (Finset ℕ))) (p q : Finset ℕ) : Set (Finset ℕ) :=
  {z ∈ Finset.kSubsets Set.univ (2 * n) |
    partEquiv P (p.image (finsetNth z)) (q.image (finsetNth z))}

/-- Definitional equality for `QSet`. -/
lemma QSet_def (n : ℕ) (P : Set (Set (Finset ℕ))) (p q : Finset ℕ) :
    QSet n P p q = {z ∈ Finset.kSubsets Set.univ (2 * n) |
      partEquiv P (p.image (finsetNth z)) (q.image (finsetNth z))} := by rfl

/-- Membership characterization for `QSet`. -/
@[simp, grind =]
lemma mem_QSet {n : ℕ} {P : Set (Set (Finset ℕ))} {p q z : Finset ℕ} :
    z ∈ QSet n P p q ↔ z ∈ Finset.kSubsets Set.univ (2 * n) ∧
      partEquiv P (p.image (finsetNth z)) (q.image (finsetNth z)) := by rfl

/-- Every `QSet n P p q` is contained in `Finset.kSubsets Set.univ (2 * n)`. -/
theorem QSet_subset (n : ℕ) (P : Set (Set (Finset ℕ))) (p q : Finset ℕ) :
    QSet n P p q ⊆ Finset.kSubsets Set.univ (2 * n) :=
  fun _ hz ↦ hz.1

/-- For `p ∈ Finset.kSubsets (Set.Iio (2 * n)) n` and a partition `P` of
`Finset.kSubsets Set.univ n`, `QSet n P p p` equals all of `Finset.kSubsets Set.univ (2 * n)`. -/
theorem QSet_self {n : ℕ} {P : Set (Set (Finset ℕ))}
    (hP : IsPartition P (Finset.kSubsets Set.univ n)) {p : Finset ℕ}
    (hp : p ∈ Finset.kSubsets (Set.Iio (2 * n)) n) :
    QSet n P p p = Finset.kSubsets Set.univ (2 * n) := by
  refine (QSet_subset n P p p).antisymm fun z hz ↦ ?_
  refine ⟨hz, hP.partEquiv_refl ?_⟩
  rw [Finset.mem_kSubsets] at hp hz ⊢
  refine ⟨Set.subset_univ _, ?_⟩
  have hp' : (p : Set ℕ) ⊆ Set.Iio z.card := by
    simpa only [hz.2] using hp.1
  rw [card_image_finsetNth hp', hp.2]

/-- Symmetry of `QSet` in `p` and `q`. -/
theorem QSet_comm (n : ℕ) (P : Set (Set (Finset ℕ))) (p q : Finset ℕ) :
    QSet n P p q = QSet n P q p := by
  ext z
  simp only [mem_QSet, and_congr_right_iff]
  exact fun _ ↦ partEquiv_comm

/-- Boolean atom of the Boolean algebra generated by `{QSet n P p q | p, q ∈ [2n]^n}` inside
`Finset.kSubsets Set.univ (2 * n)` determined by `S : (Finset ℕ × Finset ℕ) → Bool`. -/
def atomPiece (n : ℕ) (P : Set (Set (Finset ℕ)))
    (S : (Finset ℕ × Finset ℕ) → Bool) : Set (Finset ℕ) :=
  Finset.kSubsets Set.univ (2 * n) ∩
    ⋂ p ∈ Finset.kSubsets (Set.Iio (2 * n)) n,
    ⋂ q ∈ Finset.kSubsets (Set.Iio (2 * n)) n,
      if S (p, q) then QSet n P p q else Finset.kSubsets Set.univ (2 * n) \ QSet n P p q

/-- Definitional equality for `atomPiece`. -/
lemma atomPiece_def (n : ℕ) (P : Set (Set (Finset ℕ)))
    (S : (Finset ℕ × Finset ℕ) → Bool) :
    atomPiece n P S = Finset.kSubsets Set.univ (2 * n) ∩
      ⋂ p ∈ Finset.kSubsets (Set.Iio (2 * n)) n,
      ⋂ q ∈ Finset.kSubsets (Set.Iio (2 * n)) n,
        if S (p, q) then QSet n P p q else Finset.kSubsets Set.univ (2 * n) \ QSet n P p q := by
  rfl

/-- Every `atomPiece` is a subset of `Finset.kSubsets Set.univ (2 * n)`. -/
theorem atomPiece_subset (n : ℕ) (P : Set (Set (Finset ℕ)))
    (S : (Finset ℕ × Finset ℕ) → Bool) :
    atomPiece n P S ⊆ Finset.kSubsets Set.univ (2 * n) :=
  Set.inter_subset_left

/-- Membership characterization for `atomPiece`. -/
theorem mem_atomPiece_iff {n : ℕ} {P : Set (Set (Finset ℕ))}
    {S : (Finset ℕ × Finset ℕ) → Bool} {z : Finset ℕ} :
    z ∈ atomPiece n P S ↔ z ∈ Finset.kSubsets Set.univ (2 * n) ∧
      ∀ p ∈ Finset.kSubsets (Set.Iio (2 * n)) n, ∀ q ∈ Finset.kSubsets (Set.Iio (2 * n)) n,
        (S (p, q) = true ↔ z ∈ QSet n P p q) := by
  simp only [atomPiece, Set.mem_inter_iff, Set.mem_iInter, and_congr_right_iff]
  intro hz
  refine forall₂_congr fun p _ ↦ forall₂_congr fun q _ ↦ ?_
  cases hS : S (p, q)
  · simp [hz]
  · simp

/-- The canonical partition `P^*` (`canonPartition n P`) of `Finset.kSubsets Set.univ (2 * n)`
consisting of all nonempty `atomPiece n P S`. -/
def canonPartition (n : ℕ) (P : Set (Set (Finset ℕ))) : Set (Set (Finset ℕ)) :=
  {Q : Set (Finset ℕ) | Q.Nonempty ∧ ∃ S, Q = atomPiece n P S}

/-- Definitional equality for `canonPartition`. -/
lemma canonPartition_def (n : ℕ) (P : Set (Set (Finset ℕ))) :
    canonPartition n P = {Q : Set (Finset ℕ) | Q.Nonempty ∧ ∃ S, Q = atomPiece n P S} := by rfl

/-- Membership characterization for `canonPartition`. -/
lemma mem_canonPartition_iff {n : ℕ} {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)} :
    Q ∈ canonPartition n P ↔ Q.Nonempty ∧ ∃ S, Q = atomPiece n P S := by rfl

private lemma mem_kSubsets_Iio_iff {m n : ℕ} {p : Finset ℕ} :
    p ∈ Finset.kSubsets (Set.Iio m) n ↔ p ∈ (Finset.range m).powersetCard n := by
  simp [Finset.mem_kSubsets, Finset.mem_powersetCard, Set.subset_def, Finset.subset_iff]

private lemma atomPiece_eq_of_eqOn {n : ℕ} {P : Set (Set (Finset ℕ))}
    {S₁ S₂ : (Finset ℕ × Finset ℕ) → Bool}
    (h : ∀ p ∈ Finset.kSubsets (Set.Iio (2 * n)) n,
      ∀ q ∈ Finset.kSubsets (Set.Iio (2 * n)) n, S₁ (p, q) = S₂ (p, q)) :
    atomPiece n P S₁ = atomPiece n P S₂ := by
  ext z
  simp only [mem_atomPiece_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun p hp ↦ forall₂_congr fun q hq ↦ ?_
  rw [h p hp q hq]

/-- The canonical partition `canonPartition n P` is finite. -/
theorem canonPartition_finite (n : ℕ) (P : Set (Set (Finset ℕ))) :
    (canonPartition n P).Finite := by
  classical
  let K : Finset (Finset ℕ) := (Finset.range (2 * n)).powersetCard n
  let extend : (↥(K ×ˢ K) → Bool) → (Finset ℕ × Finset ℕ) → Bool :=
    fun f pq ↦ if hpq : pq ∈ K ×ˢ K then f ⟨pq, hpq⟩ else false
  have hsub : canonPartition n P ⊆
      Set.range (fun f : ↥(K ×ˢ K) → Bool ↦ atomPiece n P (extend f)) := by
    rintro Q ⟨-, S, rfl⟩
    refine ⟨fun pq ↦ S pq.1, atomPiece_eq_of_eqOn fun p hp q hq ↦ ?_⟩
    have hpq : (p, q) ∈ K ×ˢ K :=
      Finset.mem_product.mpr ⟨mem_kSubsets_Iio_iff.mp hp, mem_kSubsets_Iio_iff.mp hq⟩
    dsimp only [extend]
    rw [dite_eq_left hpq]
  exact (Set.finite_range _).subset hsub

/-- `canonPartition n P` is a partition of `Finset.kSubsets Set.univ (2 * n)`. -/
theorem isPartition_canonPartition (n : ℕ) (P : Set (Set (Finset ℕ))) :
    IsPartition (canonPartition n P) (Finset.kSubsets Set.univ (2 * n)) := by
  classical
  refine ⟨?_, ?_⟩
  · ext z
    simp only [Set.mem_sUnion, mem_canonPartition_iff]
    refine ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨Q, ⟨-, S, rfl⟩, hzQ⟩
      exact atomPiece_subset n P S hzQ
    · let S : (Finset ℕ × Finset ℕ) → Bool := fun pq ↦ decide (z ∈ QSet n P pq.1 pq.2)
      have hzS : z ∈ atomPiece n P S := by
        rw [mem_atomPiece_iff]
        refine ⟨hz, fun p _ q _ ↦ ?_⟩
        simp [S]
      exact ⟨atomPiece n P S, ⟨⟨z, hzS⟩, S, rfl⟩, hzS⟩
  · rintro Q₁ ⟨⟨z, hz₁⟩, S₁, rfl⟩ Q₂ ⟨-, S₂, rfl⟩ hne
    rw [Function.onFun, Set.disjoint_iff_inter_eq_empty]
    ext w
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hw₁ hw₂
    apply hne
    refine atomPiece_eq_of_eqOn fun p hp q hq ↦ ?_
    have h1 := ((mem_atomPiece_iff.mp hw₁).2 p hp q hq)
    have h2 := ((mem_atomPiece_iff.mp hw₂).2 p hp q hq)
    exact Bool.eq_iff_iff.mpr (h1.trans h2.symm)

/-- Cardinality bound for `canonPartition n P`: when `P` is a partition of
`Finset.kSubsets Set.univ n`, `(canonPartition n P).ncard ≤ 2 ^ (C(2n, n) * (C(2n, n) - 1) / 2)`. -/
theorem ncard_canonPartition_le {n : ℕ} {P : Set (Set (Finset ℕ))}
    (hP : IsPartition P (Finset.kSubsets Set.univ n)) :
    (canonPartition n P).ncard ≤
      2 ^ (Nat.choose (2 * n) n * (Nat.choose (2 * n) n - 1) / 2) := by
  classical
  let K : Finset (Finset ℕ) := (Finset.range (2 * n)).powersetCard n
  let E : Finset (Finset (Finset ℕ)) := K.powersetCard 2
  let φ : Set (Finset ℕ) → (↥E → Bool) := fun Q e ↦
    decide (∃ p ∈ e.1, ∃ q ∈ e.1, p ≠ q ∧ Q ⊆ QSet n P p q)
  have hinj : (canonPartition n P).InjOn φ := by
    rintro Q₁ ⟨⟨z₁, hz₁⟩, S₁, rfl⟩ Q₂ ⟨⟨z₂, hz₂⟩, S₂, rfl⟩ heq
    refine atomPiece_eq_of_eqOn fun p hp q hq ↦ ?_
    have h1 := (mem_atomPiece_iff.mp hz₁).2 p hp q hq
    have h2 := (mem_atomPiece_iff.mp hz₂).2 p hp q hq
    rcases eq_or_ne p q with rfl | hpq
    · have hz1_mem : z₁ ∈ QSet n P p p := by
        rw [QSet_self hP hp]
        exact atomPiece_subset n P S₁ hz₁
      have hz2_mem : z₂ ∈ QSet n P p p := by
        rw [QSet_self hP hp]
        exact atomPiece_subset n P S₂ hz₂
      rw [Bool.eq_iff_iff, h1, h2]
      exact iff_of_true hz1_mem hz2_mem
    · have heE : ({p, q} : Finset (Finset ℕ)) ∈ E := by
        rw [Finset.mem_powersetCard]
        refine ⟨?_, Finset.card_pair hpq⟩
        intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact mem_kSubsets_Iio_iff.mp hp
        · obtain rfl := Finset.mem_singleton.mp hr'
          exact mem_kSubsets_Iio_iff.mp hq
      have hpair : ∀ (S : (Finset ℕ × Finset ℕ) → Bool),
          (∃ p' ∈ ({p, q} : Finset (Finset ℕ)), ∃ q' ∈ ({p, q} : Finset (Finset ℕ)),
            p' ≠ q' ∧ atomPiece n P S ⊆ QSet n P p' q') ↔
            atomPiece n P S ⊆ QSet n P p q := by
        intro S
        refine ⟨?_, fun hsub ↦ ⟨p, by simp, q, by simp, hpq, hsub⟩⟩
        rintro ⟨p', hp', q', hq', hpq', hsub⟩
        rcases Finset.mem_insert.mp hp' with rfl | hp'' <;>
          rcases Finset.mem_insert.mp hq' with rfl | hq''
        · exact (hpq' rfl).elim
        · obtain rfl := Finset.mem_singleton.mp hq''
          exact hsub
        · obtain rfl := Finset.mem_singleton.mp hp''
          rwa [QSet_comm] at hsub
        · obtain rfl := Finset.mem_singleton.mp hp''
          obtain rfl := Finset.mem_singleton.mp hq''
          exact (hpq' rfl).elim
      have hphi := congrFun heq ⟨{p, q}, heE⟩
      simp only [φ, decide_eq_decide, hpair] at hphi
      have hsub1 : atomPiece n P S₁ ⊆ QSet n P p q ↔ S₁ (p, q) = true := by
        refine ⟨fun hsub ↦ h1.mpr (hsub hz₁), fun htrue w hw ↦ ?_⟩
        exact ((mem_atomPiece_iff.mp hw).2 p hp q hq).mp htrue
      have hsub2 : atomPiece n P S₂ ⊆ QSet n P p q ↔ S₂ (p, q) = true := by
        refine ⟨fun hsub ↦ h2.mpr (hsub hz₂), fun htrue w hw ↦ ?_⟩
        exact ((mem_atomPiece_iff.mp hw).2 p hp q hq).mp htrue
      rw [Bool.eq_iff_iff, ← hsub1, ← hsub2]
      exact hphi
  have hle : (canonPartition n P).ncard ≤ (Set.univ : Set (↥E → Bool)).ncard :=
    Set.ncard_le_ncard_of_injOn φ (fun _ _ ↦ Set.mem_univ _) hinj Set.finite_univ
  have hcardE : E.card = Nat.choose (2 * n) n * (Nat.choose (2 * n) n - 1) / 2 := by
    have hK : K.card = Nat.choose (2 * n) n := by
      simp [K, Finset.card_powersetCard, Finset.card_range]
    rw [Finset.card_powersetCard, hK, Nat.choose_two_right]
  have huniv : (Set.univ : Set (↥E → Bool)).ncard = 2 ^ E.card := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe]
  exact hle.trans_eq (huniv.trans (congrArg (2 ^ ·) hcardE))

end CanonicalPartition

/-! ### 5. Concrete Positive and Negative Witnesses on `[ℕ]^2` -/

section ConcreteWitnesses

/-- Partition of `Finset.kSubsets Set.univ 2` grouping pairs `{a, b}` by their minimum element
`a = finsetNth {a, b} 0`. -/
def minPart2 : Set (Set (Finset ℕ)) :=
  Set.range (fun k : ℕ ↦ {e : Finset ℕ | e ∈ Finset.kSubsets Set.univ 2 ∧ finsetNth e 0 = k})

/-- `minPart2` is a genuine partition of `Finset.kSubsets Set.univ 2`. -/
theorem isPartition_minPart2 : IsPartition minPart2 (Finset.kSubsets Set.univ 2) := by
  refine ⟨?_, ?_⟩
  · ext e
    simp only [Set.mem_sUnion, minPart2, Set.mem_range]
    refine ⟨?_, fun he ↦ ⟨_, ⟨finsetNth e 0, rfl⟩, he, rfl⟩⟩
    rintro ⟨_, ⟨k, rfl⟩, he, -⟩
    exact he
  · rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne
    rw [Function.onFun, Set.disjoint_iff_inter_eq_empty]
    ext e
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨-, rfl⟩ ⟨-, rfl⟩
    exact hne rfl

/-- `Set.univ` is `{0}`-canonical for `minPart2`. -/
theorem isICanonical_minPart2 : IsICanonical 2 minPart2 {0} Set.univ := by
  intro p hp q hq
  simp only [partEquiv_iff, minPart2, Set.mem_range, Set.mem_singleton_iff,
    forall_eq, Fin.val_zero]
  refine ⟨?_, fun heq ↦ ?_⟩
  · rintro ⟨_, ⟨k, rfl⟩, ⟨-, hpk⟩, ⟨-, hqk⟩⟩
    exact hpk.trans hqk.symm
  · exact ⟨_, ⟨finsetNth p 0, rfl⟩, ⟨Finset.kSubsets_mono (Set.subset_univ _) hp, rfl⟩,
      ⟨Finset.kSubsets_mono (Set.subset_univ _) hq, heq.symm⟩⟩

/-- Positive witness: `Set.univ` is canonical for the partition `minPart2` of `[ℕ]^2`. -/
theorem isCanonical_minPart2 : IsCanonical 2 minPart2 Set.univ :=
  ⟨{0}, isICanonical_minPart2⟩

/-- `Set.univ` is not `∅`-canonical (homogeneous) for `minPart2`. -/
theorem not_isICanonical_empty_minPart2 : ¬ IsICanonical 2 minPart2 ∅ Set.univ := by
  intro hcan
  have h01 : ({0, 1} : Finset ℕ) ∈ Finset.kSubsets Set.univ 2 := by
    simp [Finset.mem_kSubsets]
  have h12 : ({1, 2} : Finset ℕ) ∈ Finset.kSubsets Set.univ 2 := by
    simp [Finset.mem_kSubsets]
  obtain ⟨_, ⟨k, rfl⟩, ⟨-, h01k⟩, ⟨-, h12k⟩⟩ :=
    (hcan {0, 1} h01 {1, 2} h12).mpr (fun _ hi ↦ False.elim hi)
  rw [finsetNth_pair_zero (by omega)] at h01k h12k
  omega

/-- Two-part partition of `Finset.kSubsets Set.univ 2` separating consecutive pairs `{a, a + 1}`
from non-consecutive pairs. -/
def consecPart2 : Set (Set (Finset ℕ)) :=
  { {e ∈ Finset.kSubsets Set.univ 2 | finsetNth e 0 + 1 = finsetNth e 1},
    {e ∈ Finset.kSubsets Set.univ 2 | finsetNth e 0 + 1 ≠ finsetNth e 1} }

/-- `consecPart2` is a genuine partition of `Finset.kSubsets Set.univ 2`. -/
theorem isPartition_consecPart2 : IsPartition consecPart2 (Finset.kSubsets Set.univ 2) := by
  refine ⟨?_, ?_⟩
  · ext e
    simp only [consecPart2, Set.sUnion_insert, Set.sUnion_singleton, Set.mem_union,
      Set.mem_ofPred_eq]
    refine ⟨fun he ↦ he.elim And.left And.left, fun he ↦ ?_⟩
    by_cases hcon : finsetNth e 0 + 1 = finsetNth e 1
    · exact Or.inl ⟨he, hcon⟩
    · exact Or.inr ⟨he, hcon⟩
  · intro S hS T hT hne
    rw [Function.onFun, Set.disjoint_iff_inter_eq_empty]
    rcases Set.mem_insert_iff.mp hS with rfl | hS' <;>
      rcases Set.mem_insert_iff.mp hT with rfl | hT'
    · exact (hne rfl).elim
    · obtain rfl := Set.mem_singleton_iff.mp hT'
      ext e
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro ⟨_, h1⟩ ⟨_, h2⟩
      exact h2 h1
    · obtain rfl := Set.mem_singleton_iff.mp hS'
      ext e
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro ⟨_, h1⟩ ⟨_, h2⟩
      exact h1 h2
    · obtain rfl := Set.mem_singleton_iff.mp hS'
      obtain rfl := Set.mem_singleton_iff.mp hT'
      exact (hne rfl).elim

/-- No index set `I : Set (Fin 2)` makes `{0, 1, 2}` `I`-canonical for `consecPart2`. -/
theorem not_isICanonical_consecPart2_triple (I : Set (Fin 2)) :
    ¬ IsICanonical 2 consecPart2 I {0, 1, 2} := by
  intro hcan
  have h01 : ({0, 1} : Finset ℕ) ∈ Finset.kSubsets ({0, 1, 2} : Set ℕ) 2 := by
    simp [Finset.mem_kSubsets, Set.subset_def]
  have h12 : ({1, 2} : Finset ℕ) ∈ Finset.kSubsets ({0, 1, 2} : Set ℕ) 2 := by
    simp [Finset.mem_kSubsets, Set.subset_def]
  have h02 : ({0, 2} : Finset ℕ) ∈ Finset.kSubsets ({0, 1, 2} : Set ℕ) 2 := by
    simp [Finset.mem_kSubsets, Set.subset_def]
  have heq01_12 : partEquiv consecPart2 {0, 1} {1, 2} := by
    refine ⟨{e ∈ Finset.kSubsets Set.univ 2 | finsetNth e 0 + 1 = finsetNth e 1},
      Set.mem_insert _ _, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp [Finset.mem_kSubsets]
    · rw [finsetNth_pair_zero (by omega), finsetNth_pair_one (by omega)]
    · simp [Finset.mem_kSubsets]
    · rw [finsetNth_pair_zero (by omega), finsetNth_pair_one (by omega)]
  have hI : ∀ i ∈ I, finsetNth ({0, 1} : Finset ℕ) i.1 = finsetNth ({1, 2} : Finset ℕ) i.1 :=
    (hcan {0, 1} h01 {1, 2} h12).mp heq01_12
  have h0_not : (0 : Fin 2) ∉ I := by
    intro h0
    have h := hI 0 h0
    rw [Fin.val_zero, finsetNth_pair_zero (by omega), finsetNth_pair_zero (by omega)] at h
    omega
  have h1_not : (1 : Fin 2) ∉ I := by
    intro h1
    have h := hI 1 h1
    change finsetNth ({0, 1} : Finset ℕ) 1 = finsetNth ({1, 2} : Finset ℕ) 1 at h
    rw [finsetNth_pair_one (by omega), finsetNth_pair_one (by omega)] at h
    omega
  have hI_empty : I = ∅ := by
    ext i
    simp only [Set.mem_empty_iff_false, iff_false]
    fin_cases i
    · exact h0_not
    · exact h1_not
  have heq01_02 : partEquiv consecPart2 {0, 1} {0, 2} :=
    (hcan {0, 1} h01 {0, 2} h02).mpr fun i hi ↦ False.elim (by rw [hI_empty] at hi; exact hi)
  obtain ⟨S, hS, hS01, hS02⟩ := heq01_02
  rcases Set.mem_insert_iff.mp hS with rfl | hS'
  · have h := hS02.2
    rw [finsetNth_pair_zero (by omega), finsetNth_pair_one (by omega)] at h
    omega
  · obtain rfl := Set.mem_singleton_iff.mp hS'
    have h := hS01.2
    rw [finsetNth_pair_zero (by omega), finsetNth_pair_one (by omega)] at h
    omega

/-- Negative witness on a finite set: `{0, 1, 2}` is not canonical for `consecPart2`. -/
theorem not_isCanonical_consecPart2_triple : ¬ IsCanonical 2 consecPart2 {0, 1, 2} :=
  fun ⟨I, hI⟩ ↦ not_isICanonical_consecPart2_triple I hI

/-- Negative witness on `Set.univ`: `Set.univ` is not canonical for `consecPart2`. -/
theorem not_isCanonical_consecPart2_univ : ¬ IsCanonical 2 consecPart2 Set.univ :=
  fun hcan ↦ not_isCanonical_consecPart2_triple (hcan.subset (Set.subset_univ _))

end ConcreteWitnesses

end Papers.arxiv_2203_10293
