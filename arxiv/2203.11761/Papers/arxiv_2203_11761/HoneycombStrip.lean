module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tomislav Došlić, Luka Podrug, "Tilings of a Honeycomb Strip and Higher Order Fibonacci Numbers",
arXiv:2203.11761 (v1), https://arxiv.org/abs/2203.11761. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Nat.Dist
public import Mathlib.Order.Partition.Finpartition

/-!
# Honeycomb Strip Monomer-Dimer Tilings and Inner Dual Graphs

Combinatorial model of the honeycomb strip $H_n$ of length $n$ (hexagons labeled
$1, \dots, n$, represented canonically by `Finset.Icc 1 n`), monomer and dimer tiles,
monomer-dimer tilings, tile counts $c_{n,k}$ and $h_n$, and the inner dual graph $P_n^2$
(`stripGraph n`) with its explicit matching bijection (`mdTilingEquivMatching n`).

## Main declarations

* `IsMonomer`, `IsSlantedDimer`, `IsHorizDimer`, `IsDimer`, `IsMDTile`, `IsMDTiling`:
  monomer and dimer tiles and monomer-dimer tilings of $H_n$.
* `dimerCount`, `monomerCount`, `mdTilings`, `mdTilingsWithDimers`, `mdTilingCount`,
  `totalMDTilingCount`: tile counts and enumerating functions $c_{n,k}$ and $h_n$.
* `stripGraph`, `matchingOfMDTiling`, `mdTilingOfMatching`, `mdTilingEquivMatching`,
  `dimerCount_eq_ncard_edgeSet`, `monomerCount_eq_zero_iff_isPerfectMatching`:
  inner dual graph $P_n^2$ and explicit bijection with matchings.

## Source correspondence

Source: Tomislav Došlić, Luka Podrug, *Tilings of a Honeycomb Strip and Higher Order Fibonacci
Numbers*, arXiv:2203.11761v1:
* Introduction & Figures `\ref{grid1}`, `\ref{Dual}` (lines 132–268, 485–536): `stripGraph`,
  `mdTilingEquivMatching`, `dimerCount_eq_ncard_edgeSet`,
  `monomerCount_eq_zero_iff_isPerfectMatching`.
* Section 2 & Figure `\ref{tiles}` (lines 298–355): `IsMonomer`, `IsSlantedDimer`, `IsHorizDimer`,
  `IsDimer`, `IsMDTile`, `IsMDTiling`, `dimerCount`, `monomerCount`, `mdTilings`,
  `mdTilingsWithDimers`, `mdTilingCount`, `totalMDTilingCount`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_11761

open Finset

private lemma eq_of_parts_subset {α : Type*} [DecidableEq α] {s : Finset α}
    {P Q : Finpartition s} (hPQ : P.parts ⊆ Q.parts) : P = Q := by
  ext I; refine ⟨fun hI ↦ hPQ hI, fun hI ↦ ?_⟩
  rcases Q.nonempty_of_mem_parts hI with ⟨x, hx⟩
  rcases P.exists_mem (Q.subset hI hx) with ⟨J, hJ, hxJ⟩
  exact Q.eq_of_mem_parts (hPQ hJ) hI hxJ hx ▸ hJ

private lemma iff_min'_of_tile_shape {P : Finset ℕ → Prop} (f : ℕ → Finset ℕ)
    (hP : ∀ I, P I ↔ ∃ i, 1 ≤ i ∧ I = f i) (hmem : ∀ i, i ∈ f i)
    (hle : ∀ i x, x ∈ f i → i ≤ x) {I : Finset ℕ} (hI : I.Nonempty) :
    (1 ≤ I.min' hI ∧ I = f (I.min' hI)) ↔ P I :=
  ⟨fun ⟨h1, heq⟩ ↦ (hP I).mpr ⟨I.min' hI, h1, heq⟩, fun h ↦ by
    rcases (hP I).mp h with ⟨i, h1, heq⟩
    have hmin : I.min' hI = i := le_antisymm
      (Finset.min'_le I i (heq ▸ hmem i)) (hle i _ (heq ▸ Finset.min'_mem I hI))
    rw [hmin]; exact ⟨h1, heq⟩⟩

/-! ### 1. Monomer-Dimer Tiles and Tilings of $H_n$ -/

section MonomerDimerTiles

/-- A single-hexagon monomer tile `{i}` with `1 ≤ i`. -/
def IsMonomer (I : Finset ℕ) : Prop := ∃ i, 1 ≤ i ∧ I = {i}

/-- Definitional unfolding of `IsMonomer`. -/
theorem isMonomer_def (I : Finset ℕ) : IsMonomer I = ∃ i, 1 ≤ i ∧ I = {i} := by rfl

@[simp, grind =] theorem isMonomer_iff {I : Finset ℕ} : IsMonomer I ↔ ∃ i, 1 ≤ i ∧ I = {i} := by
  rfl

/-- A slanted dimer tile `{i, i + 1}` with `1 ≤ i`. -/
def IsSlantedDimer (I : Finset ℕ) : Prop := ∃ i, 1 ≤ i ∧ I = {i, i + 1}

/-- Definitional unfolding of `IsSlantedDimer`. -/
theorem isSlantedDimer_def (I : Finset ℕ) : IsSlantedDimer I = ∃ i, 1 ≤ i ∧ I = {i, i + 1} := by
  rfl

@[simp, grind =] theorem isSlantedDimer_iff {I : Finset ℕ} :
    IsSlantedDimer I ↔ ∃ i, 1 ≤ i ∧ I = {i, i + 1} := by rfl

/-- A horizontal dimer tile `{i, i + 2}` with `1 ≤ i`. -/
def IsHorizDimer (I : Finset ℕ) : Prop := ∃ i, 1 ≤ i ∧ I = {i, i + 2}

/-- Definitional unfolding of `IsHorizDimer`. -/
theorem isHorizDimer_def (I : Finset ℕ) : IsHorizDimer I = ∃ i, 1 ≤ i ∧ I = {i, i + 2} := by rfl

@[simp, grind =] theorem isHorizDimer_iff {I : Finset ℕ} :
    IsHorizDimer I ↔ ∃ i, 1 ≤ i ∧ I = {i, i + 2} := by rfl

/-- A dimer tile in $H_n$: either a slanted dimer or a horizontal dimer. -/
def IsDimer (I : Finset ℕ) : Prop := IsSlantedDimer I ∨ IsHorizDimer I

/-- Definitional unfolding of `IsDimer`. -/
theorem isDimer_def (I : Finset ℕ) : IsDimer I = (IsSlantedDimer I ∨ IsHorizDimer I) := by rfl

@[simp, grind =] theorem isDimer_iff {I : Finset ℕ} :
    IsDimer I ↔ IsSlantedDimer I ∨ IsHorizDimer I := by rfl

/-- An allowed monomer-dimer tile: either a monomer or a dimer. -/
def IsMDTile (I : Finset ℕ) : Prop := IsMonomer I ∨ IsDimer I

/-- Definitional unfolding of `IsMDTile`. -/
theorem isMDTile_def (I : Finset ℕ) : IsMDTile I = (IsMonomer I ∨ IsDimer I) := by rfl

@[simp, grind =] theorem isMDTile_iff {I : Finset ℕ} : IsMDTile I ↔ IsMonomer I ∨ IsDimer I := by
  rfl

/-- Decidability of `IsMonomer`. -/
instance instDecidablePredIsMonomer : DecidablePred IsMonomer := fun I ↦
  if hI : I.Nonempty then decidable_of_iff (1 ≤ I.min' hI ∧ I = {I.min' hI}) (by
    exact iff_min'_of_tile_shape (fun i ↦ {i}) (fun _ ↦ isMonomer_iff) (by simp)
      (fun _ _ hx ↦ by simp only [Finset.mem_singleton] at hx; omega) hI)
  else isFalse fun h ↦ by rcases isMonomer_iff.mp h with ⟨i, _, rfl⟩; exact hI ⟨i, by simp⟩

/-- Decidability of `IsSlantedDimer`. -/
instance instDecidablePredIsSlantedDimer : DecidablePred IsSlantedDimer := fun I ↦
  if hI : I.Nonempty then decidable_of_iff (1 ≤ I.min' hI ∧ I = {I.min' hI, I.min' hI + 1}) (by
    exact iff_min'_of_tile_shape (fun i ↦ {i, i + 1}) (fun _ ↦ isSlantedDimer_iff) (by simp)
      (fun _ _ hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega) hI)
  else isFalse fun h ↦ by rcases isSlantedDimer_iff.mp h with ⟨i, _, rfl⟩; exact hI ⟨i, by simp⟩

/-- Decidability of `IsHorizDimer`. -/
instance instDecidablePredIsHorizDimer : DecidablePred IsHorizDimer := fun I ↦
  if hI : I.Nonempty then decidable_of_iff (1 ≤ I.min' hI ∧ I = {I.min' hI, I.min' hI + 2}) (by
    exact iff_min'_of_tile_shape (fun i ↦ {i, i + 2}) (fun _ ↦ isHorizDimer_iff) (by simp)
      (fun _ _ hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega) hI)
  else isFalse fun h ↦ by rcases isHorizDimer_iff.mp h with ⟨i, _, rfl⟩; exact hI ⟨i, by simp⟩

/-- Decidability of `IsDimer`. -/
instance instDecidablePredIsDimer : DecidablePred IsDimer := fun I ↦
  decidable_of_iff (IsSlantedDimer I ∨ IsHorizDimer I) isDimer_iff.symm

/-- Decidability of `IsMDTile`. -/
instance instDecidablePredIsMDTile : DecidablePred IsMDTile := fun I ↦
  decidable_of_iff (IsMonomer I ∨ IsDimer I) isMDTile_iff.symm

/-- Every monomer tile has cardinality `1`. -/
theorem IsMonomer.card_eq_one {I : Finset ℕ} (h : IsMonomer I) : #I = 1 := by
  rcases h with ⟨i, _, rfl⟩; exact Finset.card_singleton i

/-- Every dimer tile has cardinality `2`. -/
theorem IsDimer.card_eq_two {I : Finset ℕ} (h : IsDimer I) : #I = 2 := by
  rcases h with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ <;> exact Finset.card_pair (by omega)

/-- Every monomer-dimer tile has cardinality `1` or `2`. -/
theorem IsMDTile.card_eq_one_or_two {I : Finset ℕ} (h : IsMDTile I) : #I = 1 ∨ #I = 2 :=
  h.imp IsMonomer.card_eq_one IsDimer.card_eq_two

/-- A monomer-dimer tile has cardinality `1` iff it is a monomer. -/
theorem IsMDTile.card_eq_one_iff {I : Finset ℕ} (h : IsMDTile I) : #I = 1 ↔ IsMonomer I :=
  ⟨fun hc ↦ h.elim id fun hd ↦ by have := hd.card_eq_two; omega, IsMonomer.card_eq_one⟩

/-- A monomer-dimer tile has cardinality `2` iff it is a dimer. -/
theorem IsMDTile.card_eq_two_iff {I : Finset ℕ} (h : IsMDTile I) : #I = 2 ↔ IsDimer I :=
  ⟨fun hc ↦ h.elim (fun hm ↦ by have := hm.card_eq_one; omega) id, IsDimer.card_eq_two⟩

/-- A partition `T` of `Finset.Icc 1 n` is a monomer-dimer tiling of $H_n$ if every block is a
monomer or a dimer. -/
def IsMDTiling {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) : Prop := ∀ I ∈ T.parts, IsMDTile I

/-- Definitional unfolding of `IsMDTiling`. -/
theorem isMDTiling_def {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) :
    IsMDTiling T = ∀ I ∈ T.parts, IsMDTile I := by rfl

@[simp, grind =] theorem isMDTiling_iff {n : ℕ} {T : Finpartition (Finset.Icc 1 n)} :
    IsMDTiling T ↔ ∀ I ∈ T.parts, IsMDTile I := by rfl

/-- Decidability of `IsMDTiling`. -/
instance instDecidableIsMDTiling {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) :
    Decidable (IsMDTiling T) := decidable_of_iff (∀ I ∈ T.parts, IsMDTile I) isMDTiling_iff.symm

/-- Number of dimer tiles (blocks of cardinality `2`) in a partition of `Finset.Icc 1 n`. -/
def dimerCount {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) : ℕ := #(T.parts.filter (#· = 2))

/-- Definitional unfolding of `dimerCount`. -/
theorem dimerCount_def {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) :
    dimerCount T = #(T.parts.filter (#· = 2)) := by rfl

/-- Number of monomer tiles (blocks of cardinality `1`) in a partition of `Finset.Icc 1 n`. -/
def monomerCount {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) : ℕ := #(T.parts.filter (#· = 1))

/-- Definitional unfolding of `monomerCount`. -/
theorem monomerCount_def {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) :
    monomerCount T = #(T.parts.filter (#· = 1)) := by rfl

/-- In any monomer-dimer tiling of $H_n$, `monomerCount T + 2 * dimerCount T = n`. -/
theorem monomerCount_add_two_mul_dimerCount {n : ℕ} {T : Finpartition (Finset.Icc 1 n)}
    (hT : IsMDTiling T) : monomerCount T + 2 * dimerCount T = n := by
  have hsum := T.sum_card_parts; rw [Nat.card_Icc] at hsum
  have hsplit : T.parts = (T.parts.filter fun I ↦ #I = 1) ∪ (T.parts.filter fun I ↦ #I = 2) := by
    ext I; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hI ↦ (hT I hI).card_eq_one_or_two.imp (fun h ↦ ⟨hI, h⟩) (fun h ↦ ⟨hI, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint (T.parts.filter fun I ↦ #I = 1) (T.parts.filter fun I ↦ #I = 2) := by
    rw [Finset.disjoint_left]; intro I h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj] at hsum
  have h1 : ∑ I ∈ T.parts.filter (fun I ↦ #I = 1), #I = monomerCount T := by
    rw [monomerCount, Finset.sum_congr rfl (fun I hI ↦ (Finset.mem_filter.mp hI).2)]; simp
  have h2 : ∑ I ∈ T.parts.filter (fun I ↦ #I = 2), #I = 2 * dimerCount T := by
    rw [dimerCount, Finset.sum_congr rfl (fun I hI ↦ (Finset.mem_filter.mp hI).2)]; simp [mul_comm]
  omega

/-- The finite set of all monomer-dimer tilings of $H_n$. -/
def mdTilings (n : ℕ) : Finset (Finpartition (Finset.Icc 1 n)) := Finset.univ.filter IsMDTiling

/-- Definitional unfolding of `mdTilings`. -/
theorem mdTilings_def (n : ℕ) : mdTilings n = Finset.univ.filter IsMDTiling := by rfl

@[simp, grind =] theorem mem_mdTilings_iff {n : ℕ} {T : Finpartition (Finset.Icc 1 n)} :
    T ∈ mdTilings n ↔ IsMDTiling T := by simp [mdTilings]

/-- The finite set of monomer-dimer tilings of $H_n$ using exactly `k` dimers. -/
def mdTilingsWithDimers (n k : ℕ) : Finset (Finpartition (Finset.Icc 1 n)) :=
  (mdTilings n).filter fun T ↦ dimerCount T = k

/-- Definitional unfolding of `mdTilingsWithDimers`. -/
theorem mdTilingsWithDimers_def (n k : ℕ) :
    mdTilingsWithDimers n k = (mdTilings n).filter fun T ↦ dimerCount T = k := by rfl

@[simp, grind =] theorem mem_mdTilingsWithDimers_iff {n k : ℕ} {T : Finpartition (Finset.Icc 1 n)} :
    T ∈ mdTilingsWithDimers n k ↔ IsMDTiling T ∧ dimerCount T = k := by simp [mdTilingsWithDimers]

/-- The number $c_{n,k}$ of monomer-dimer tilings of $H_n$ using exactly `k` dimers. -/
def mdTilingCount (n k : ℕ) : ℕ := #(mdTilingsWithDimers n k)

/-- Definitional unfolding of `mdTilingCount`. -/
theorem mdTilingCount_def (n k : ℕ) : mdTilingCount n k = #(mdTilingsWithDimers n k) := by rfl

/-- The total number $h_n$ of monomer-dimer tilings of $H_n$. -/
def totalMDTilingCount (n : ℕ) : ℕ := #(mdTilings n)

/-- Definitional unfolding of `totalMDTilingCount`. -/
theorem totalMDTilingCount_def (n : ℕ) : totalMDTilingCount n = #(mdTilings n) := by rfl

end MonomerDimerTiles

/-! ### 2. Inner Dual Graph $P_n^2$ and Matching Bijection -/

section InnerDualGraph

/-- The inner dual graph $P_n^2$ of $H_n$: vertices are `Fin n` (hexagons `1, ..., n` via
`u ↦ u.val + 1`), with an edge between distinct vertices at distance at most `2`. -/
def stripGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ Nat.dist u.val v.val ≤ 2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Nat.dist_comm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization in the inner dual graph `stripGraph n`. -/
@[simp, grind =] theorem stripGraph_adj_iff {n : ℕ} {u v : Fin n} :
    (stripGraph n).Adj u v ↔ u ≠ v ∧ Nat.dist u.val v.val ≤ 2 := by rfl

private lemma stripGraph_adj_iff_dimer {n : ℕ} {u v : Fin n} :
    (stripGraph n).Adj u v ↔ IsDimer ({u.val + 1, v.val + 1} : Finset ℕ) := by
  rw [stripGraph_adj_iff, isDimer_iff, isSlantedDimer_iff, isHorizDimer_iff]
  refine ⟨fun ⟨hne, hdist⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases lt_or_gt_of_ne (fun h : u.val = v.val ↦ hne (Fin.ext h)) with hlt | hgt <;>
      rw [Nat.dist_eq_max_sub_min] at hdist
    · exact (show v.val - u.val = 1 ∨ v.val - u.val = 2 by omega).imp
        (fun _ ↦ ⟨u.val + 1, by omega, by ext x; simp; omega⟩)
        (fun _ ↦ ⟨u.val + 1, by omega, by ext x; simp; omega⟩)
    · exact (show u.val - v.val = 1 ∨ u.val - v.val = 2 by omega).imp
        (fun _ ↦ ⟨v.val + 1, by omega, by ext x; simp; omega⟩)
        (fun _ ↦ ⟨v.val + 1, by omega, by ext x; simp; omega⟩)
  · have hstep : ∀ d : ℕ, (d = 1 ∨ d = 2) → ∀ i : ℕ, ({u.val + 1, v.val + 1} : Finset ℕ) =
        {i, i + d} → u ≠ v ∧ Nat.dist u.val v.val ≤ 2 := fun d hd i heq ↦ by
      have hu := Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self (u.val + 1) _)
      have hv := Finset.mem_insert.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hi1 := Finset.mem_insert.mp (heq.symm ▸ Finset.mem_insert_self i _)
      have hi2 := Finset.mem_insert.mp
        (heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self (i + d)))
      simp only [Finset.mem_singleton] at hu hv hi1 hi2
      exact ⟨fun h ↦ by have := congrArg Fin.val h; omega, by rw [Nat.dist_eq_max_sub_min]; omega⟩
    exact h.elim (fun ⟨i, _, heq⟩ ↦ hstep 1 (Or.inl rfl) i heq)
      (fun ⟨i, _, heq⟩ ↦ hstep 2 (Or.inr rfl) i heq)

/-- The matching subgraph of `stripGraph n` associated with a monomer-dimer tiling of $H_n$. -/
def matchingOfMDTiling {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) (hT : IsMDTiling T) :
    (stripGraph n).Subgraph where
  verts := {u : Fin n | ∃ v : Fin n, u ≠ v ∧ ({u.val + 1, v.val + 1} : Finset ℕ) ∈ T.parts}
  Adj u v := u ≠ v ∧ ({u.val + 1, v.val + 1} : Finset ℕ) ∈ T.parts
  adj_sub h := stripGraph_adj_iff_dimer.mpr <|
    (hT _ h.2).card_eq_two_iff.mp (Finset.card_pair fun heq ↦ h.1 (Fin.ext (by omega)))
  edge_vert h := ⟨_, h.1, h.2⟩
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩

/-- `matchingOfMDTiling` produces a matching in `stripGraph n`. -/
theorem isMatching_matchingOfMDTiling {n : ℕ} {T : Finpartition (Finset.Icc 1 n)}
    (hT : IsMDTiling T) : (matchingOfMDTiling T hT).IsMatching := by
  intro u ⟨v, huv, hmem⟩
  refine ⟨v, ⟨huv, hmem⟩, fun w ⟨huw, hmem'⟩ ↦ ?_⟩
  have heq := T.eq_of_mem_parts hmem' hmem (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
  have hw := Finset.mem_insert.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  simp only [Finset.mem_singleton] at hw
  exact hw.elim (fun _ ↦ (huw (Fin.ext (by omega)).symm).elim) (fun _ ↦ Fin.ext (by omega))

private noncomputable def partsOfMatching {n : ℕ} (M : (stripGraph n).Subgraph)
    (hM : M.IsMatching) : Finset (Finset ℕ) := by
  classical
  exact ((Finset.univ.filter fun u : Fin n ↦ u ∈ M.verts).image fun u ↦
      if hu : u ∈ M.verts then {u.val + 1, (hM hu).choose.val + 1} else ∅) ∪
    ((Finset.univ.filter fun u : Fin n ↦ u ∉ M.verts).image fun u ↦ {u.val + 1})

private lemma mem_partsOfMatching_iff {n : ℕ} {M : (stripGraph n).Subgraph}
    (hM : M.IsMatching) {I : Finset ℕ} :
    I ∈ partsOfMatching M hM ↔
      (∃ u v : Fin n, M.Adj u v ∧ I = {u.val + 1, v.val + 1}) ∨
      (∃ u : Fin n, u ∉ M.verts ∧ I = {u.val + 1}) := by
  classical
  simp only [partsOfMatching, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · simp only [dite_eq_left, hu]; exact Or.inl ⟨u, (hM hu).choose, (hM hu).choose_spec.1, rfl⟩
    · exact Or.inr ⟨u, hu, rfl⟩
  · rcases h with ⟨u, v, huv, rfl⟩ | ⟨u, hu, rfl⟩
    · have hu := M.edge_vert huv
      exact Or.inl ⟨u, hu, by simp [hu, ((hM hu).choose_spec.2 v huv).symm]⟩
    · exact Or.inr ⟨u, hu, rfl⟩

/-- The monomer-dimer tiling of $H_n$ associated with a matching `M` in `stripGraph n`. -/
noncomputable def mdTilingOfMatching {n : ℕ} (M : (stripGraph n).Subgraph)
    (hM : M.IsMatching) : Finpartition (Finset.Icc 1 n) where
  parts := partsOfMatching M hM
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]; intro A hA B hB hAB
    change Disjoint A B; rw [Finset.disjoint_left]; intro x hxA hxB
    rcases (mem_partsOfMatching_iff hM).mp hA with ⟨u, v, huv, rfl⟩ | ⟨u, hu, rfl⟩ <;>
      rcases (mem_partsOfMatching_iff hM).mp hB with ⟨a, b, hab, rfl⟩ | ⟨a, ha, rfl⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hxA hxB
      apply hAB; rcases hxA with rfl | rfl <;> rcases hxB with h1 | h2
      · have hua : u = a := Fin.ext (by omega); subst hua; rw [hM.eq_of_adj_left huv hab]
      · have hub : u = b := Fin.ext (by omega)
        subst hub; rw [hM.eq_of_adj_left huv hab.symm, Finset.pair_comm]
      · have hva : v = a := Fin.ext (by omega)
        subst hva; rw [hM.eq_of_adj_left huv.symm hab, Finset.pair_comm]
      · have hvb : v = b := Fin.ext (by omega); subst hvb; rw [hM.eq_of_adj_left huv.symm hab.symm]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hxA hxB
      exact hxA.elim (fun _ ↦ ha ((show a = u from Fin.ext (by omega)) ▸ M.edge_vert huv))
        (fun _ ↦ ha ((show a = v from Fin.ext (by omega)) ▸ M.edge_vert huv.symm))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hxA hxB
      exact hxB.elim (fun _ ↦ hu ((show u = a from Fin.ext (by omega)) ▸ M.edge_vert hab))
        (fun _ ↦ hu ((show u = b from Fin.ext (by omega)) ▸ M.edge_vert hab.symm))
    · simp only [Finset.mem_singleton] at hxA hxB; exact hAB (by congr 1; omega)
  sup_parts := by
    rw [Finset.sup_eq_biUnion]; ext x; simp only [Finset.mem_biUnion, id_eq, Finset.mem_Icc]
    refine ⟨fun ⟨A, hA, hx⟩ ↦ ?_, fun ⟨hx1, hxn⟩ ↦ ?_⟩
    · rcases (mem_partsOfMatching_iff hM).mp hA with ⟨u, v, _, rfl⟩ | ⟨u, _, rfl⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact ⟨by omega, by omega⟩
      · simp only [Finset.mem_singleton] at hx; subst hx; exact ⟨by omega, by omega⟩
    · let u : Fin n := ⟨x - 1, by omega⟩
      by_cases hu : u ∈ M.verts
      · rcases hM hu with ⟨v, huv, _⟩
        exact ⟨{u.val + 1, v.val + 1}, (mem_partsOfMatching_iff hM).mpr (Or.inl ⟨u, v, huv, rfl⟩),
          Finset.mem_insert.mpr (Or.inl (by dsimp [u]; omega))⟩
      · exact ⟨{u.val + 1}, (mem_partsOfMatching_iff hM).mpr (Or.inr ⟨u, hu, rfl⟩),
          Finset.mem_singleton.mpr (by dsimp [u]; omega)⟩
  bot_notMem := fun hbot ↦
    ((mem_partsOfMatching_iff hM).mp hbot).elim (fun ⟨_, _, _, heq⟩ ↦
      Finset.insert_ne_empty _ _ heq.symm) (fun ⟨_, _, heq⟩ ↦ Finset.singleton_ne_empty _ heq.symm)

/-- `mdTilingOfMatching` always produces a monomer-dimer tiling of $H_n$. -/
theorem isMDTiling_mdTilingOfMatching {n : ℕ} {M : (stripGraph n).Subgraph}
    (hM : M.IsMatching) : IsMDTiling (mdTilingOfMatching M hM) := fun I hI ↦ by
  rcases (mem_partsOfMatching_iff hM).mp hI with ⟨_, _, huv, rfl⟩ | ⟨u, _, rfl⟩
  · exact Or.inr (stripGraph_adj_iff_dimer.mp (M.adj_sub huv))
  · exact Or.inl ⟨u.val + 1, by omega, rfl⟩

private lemma exists_partner_of_card_part_eq_two {n : ℕ} {T : Finpartition (Finset.Icc 1 n)}
    {u : Fin n} (hcard : #(T.part (u.val + 1)) = 2) :
    ∃ v : Fin n, u ≠ v ∧ ({u.val + 1, v.val + 1} : Finset ℕ) ∈ T.parts := by
  have hu : u.val + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hpart := T.part_mem.mpr hu; have hself := T.mem_part_self.mpr hu
  rcases Finset.card_eq_two.mp hcard with ⟨a, b, hab, heq⟩
  rw [heq] at hself; simp only [Finset.mem_insert, Finset.mem_singleton] at hself
  rcases hself with h1 | h2
  · have hb := Finset.mem_Icc.mp
      (T.part_subset (u.val + 1) (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
    refine ⟨⟨b - 1, by omega⟩, fun h ↦ by have hv : u.val = b - 1 := congrArg Fin.val h; omega, ?_⟩
    have : ({u.val + 1, b - 1 + 1} : Finset ℕ) = {a, b} := by rw [← h1, Nat.sub_add_cancel hb.1]
    exact this.symm ▸ heq ▸ hpart
  · have ha := Finset.mem_Icc.mp (T.part_subset (u.val + 1) (heq ▸ Finset.mem_insert_self a _))
    refine ⟨⟨a - 1, by omega⟩, fun h ↦ by have hv : u.val = a - 1 := congrArg Fin.val h; omega, ?_⟩
    have : ({u.val + 1, a - 1 + 1} : Finset ℕ) = {a, b} := by
      rw [← h2, Nat.sub_add_cancel ha.1, Finset.pair_comm]
    exact this.symm ▸ heq ▸ hpart

/-- Explicit bijection between monomer-dimer tilings of $H_n$ and matchings in the inner dual
graph $P_n^2$ (`stripGraph n`). -/
noncomputable def mdTilingEquivMatching (n : ℕ) :
    {T : Finpartition (Finset.Icc 1 n) // IsMDTiling T} ≃
      {M : (stripGraph n).Subgraph // M.IsMatching} where
  toFun T := ⟨matchingOfMDTiling T.1 T.2, isMatching_matchingOfMDTiling T.2⟩
  invFun M := ⟨mdTilingOfMatching M.1 M.2, isMDTiling_mdTilingOfMatching M.2⟩
  left_inv T := Subtype.ext <| eq_of_parts_subset fun I hI ↦ by
    rcases (mem_partsOfMatching_iff (isMatching_matchingOfMDTiling T.2)).mp hI with
      ⟨_, _, huv, rfl⟩ | ⟨u, hu, rfl⟩
    · exact huv.2
    · have hu_mem : u.val + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hpart := T.1.part_mem.mpr hu_mem
      rcases (T.2 _ hpart).card_eq_one_or_two with h1 | h2
      · rcases Finset.card_eq_one.mp h1 with ⟨a, ha⟩
        have hau : a = u.val + 1 := by
          have := T.1.mem_part_self.mpr hu_mem; rw [ha] at this
          exact (Finset.mem_singleton.mp this).symm
        exact hau ▸ ha ▸ hpart
      · exact (hu (exists_partner_of_card_part_eq_two h2)).elim
  right_inv M := Subtype.ext <| by
    have hadj : ∀ u v : Fin n,
        (matchingOfMDTiling (mdTilingOfMatching M.1 M.2)
          (isMDTiling_mdTilingOfMatching M.2)).Adj u v ↔ M.1.Adj u v := fun u v ↦ by
      change (u ≠ v ∧ ({u.val + 1, v.val + 1} : Finset ℕ) ∈ partsOfMatching M.1 M.2) ↔ _
      rw [mem_partsOfMatching_iff]
      refine ⟨fun ⟨hne, h⟩ ↦ ?_, fun huv ↦ ⟨(M.1.adj_sub huv).ne, Or.inl ⟨u, v, huv, rfl⟩⟩⟩
      rcases h with ⟨a, b, hab, heq⟩ | ⟨a, _, heq⟩
      · have h1 := Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self (u.val + 1) _)
        have h2 := Finset.mem_insert.mp
          (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self (v.val + 1)))
        simp only [Finset.mem_singleton] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact (hne (Fin.ext (by omega))).elim
        · have hua : u = a := Fin.ext (by omega); have hvb : v = b := Fin.ext (by omega)
          rwa [hua, hvb]
        · have hub : u = b := Fin.ext (by omega); have hva : v = a := Fin.ext (by omega)
          rw [hub, hva]; exact hab.symm
        · exact (hne (Fin.ext (by omega))).elim
      · have hc := congrArg Finset.card heq
        rw [Finset.card_pair (fun h ↦ hne (Fin.ext (by omega))), Finset.card_singleton] at hc; omega
    refine SimpleGraph.Subgraph.ext ?_ (funext fun u ↦ funext fun v ↦ propext (hadj u v))
    ext u
    have hv2 : u ∈ M.1.verts ↔ ∃ v, M.1.Adj u v :=
      ⟨fun hu ↦ let ⟨v, hv, _⟩ := M.2 hu; ⟨v, hv⟩, fun ⟨_, hv⟩ ↦ M.1.edge_vert hv⟩
    rw [hv2]; exact exists_congr fun v ↦ hadj u v

@[simp] theorem coe_mdTilingEquivMatching_apply {n : ℕ}
    (T : {T : Finpartition (Finset.Icc 1 n) // IsMDTiling T}) :
    (mdTilingEquivMatching n T : (stripGraph n).Subgraph) = matchingOfMDTiling T.1 T.2 := by rfl

@[simp] theorem coe_mdTilingEquivMatching_symm_apply {n : ℕ}
    (M : {M : (stripGraph n).Subgraph // M.IsMatching}) :
    ((mdTilingEquivMatching n).symm M : Finpartition (Finset.Icc 1 n)) =
      mdTilingOfMatching M.1 M.2 := by rfl

/-- The number of dimers in a monomer-dimer tiling of $H_n$ equals the number of edges in the
corresponding matching of $P_n^2$. -/
theorem dimerCount_eq_ncard_edgeSet {n : ℕ} {T : Finpartition (Finset.Icc 1 n)}
    (hT : IsMDTiling T) :
    dimerCount T = (mdTilingEquivMatching n ⟨T, hT⟩).1.edgeSet.ncard := by
  classical
  let M := (mdTilingEquivMatching n ⟨T, hT⟩).1
  have hM := (mdTilingEquivMatching n ⟨T, hT⟩).2
  have hrel := monomerCount_add_two_mul_dimerCount hT
  have hcomp : #(Finset.univ.filter fun u : Fin n ↦ u ∉ M.verts) = monomerCount T := by
    rw [monomerCount]
    refine Finset.card_bij (fun u _ ↦ ({u.val + 1} : Finset ℕ)) ?_
      (fun _ _ _ _ h ↦ Fin.ext (Nat.add_right_cancel (Finset.singleton_injective h))) ?_
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have hu_mem : u.val + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hpart := T.part_mem.mpr hu_mem
      rcases (hT _ hpart).card_eq_one_or_two with h1 | h2
      · rcases Finset.card_eq_one.mp h1 with ⟨a, ha⟩
        have hau : a = u.val + 1 := by
          have := T.mem_part_self.mpr hu_mem; rw [ha] at this
          exact (Finset.mem_singleton.mp this).symm
        exact ⟨hau ▸ ha ▸ hpart, Finset.card_singleton _⟩
      · exact (hu (exists_partner_of_card_part_eq_two h2)).elim
    · intro I hI; simp only [Finset.mem_filter] at hI
      rcases Finset.card_eq_one.mp hI.2 with ⟨a, rfl⟩
      have ha := Finset.mem_Icc.mp (T.subset hI.1 (Finset.mem_singleton_self a))
      refine ⟨⟨a - 1, by omega⟩, ?_, by simp [Nat.sub_add_cancel ha.1]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rintro ⟨v, huv, hmem⟩
      have hc := congrArg Finset.card (T.eq_of_mem_parts hI.1 hmem (Finset.mem_singleton_self a)
        (by simp [Nat.sub_add_cancel ha.1]))
      have hne : a - 1 + 1 ≠ v.val + 1 := fun heq ↦ huv (Fin.ext (Nat.add_right_cancel heq))
      rw [Finset.card_singleton, Finset.card_pair hne] at hc; omega
  have htot :=
    Finset.card_filter_add_card_filter_not (fun u : Fin n ↦ u ∈ M.verts) (s := Finset.univ)
  rw [Finset.card_fin, hcomp] at htot
  have hbij : #(Finset.univ.filter fun u : Fin n ↦ u ∈ M.verts) = 2 * M.edgeSet.ncard := by
    rw [Set.ncard_eq_toFinset_card' M.edgeSet]
    have heq_f : #(Finset.univ.filter fun u : Fin n ↦ u ∈ M.verts) =
        ∑ e ∈ M.edgeSet.toFinset, #(Finset.univ.filter fun u : Fin n ↦ u ∈ e) := by
      have hbi : (Finset.univ.filter fun u : Fin n ↦ u ∈ M.verts) =
          M.edgeSet.toFinset.biUnion fun e ↦ Finset.univ.filter fun u : Fin n ↦ u ∈ e := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Set.mem_toFinset]
        exact ⟨fun hu ↦ let ⟨v, huv, _⟩ := hM hu; ⟨s(u, v), huv, Sym2.mem_mk_left u v⟩,
          fun ⟨e, he, hue⟩ ↦ M.mem_verts_of_mem_edge he hue⟩
      rw [hbi, Finset.card_biUnion fun e₁ he₁ e₂ he₂ hne ↦ Finset.disjoint_left.mpr fun u h1 h2 ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        simp only [Finset.mem_coe, Set.mem_toFinset] at he₁ he₂
        induction e₁ using Sym2.ind with | _ a b =>
        induction e₂ using Sym2.ind with | _ c d =>
        have hab : M.Adj a b := he₁; have hcd : M.Adj c d := he₂
        rcases Sym2.mem_iff.mp h1 with rfl | rfl <;> rcases Sym2.mem_iff.mp h2 with rfl | rfl
        · exact hne (by rw [hM.eq_of_adj_left hab hcd])
        · exact hne (by rw [hM.eq_of_adj_left hab hcd.symm, Sym2.eq_swap])
        · exact hne (by rw [hM.eq_of_adj_left hab.symm hcd, Sym2.eq_swap])
        · exact hne (by rw [hM.eq_of_adj_left hab.symm hcd.symm])]
    have hc2 : ∀ e ∈ M.edgeSet.toFinset, #(Finset.univ.filter fun u : Fin n ↦ u ∈ e) = 2 := by
      intro e he; rw [Set.mem_toFinset] at he
      induction e using Sym2.ind with | _ u v =>
      have hs : (Finset.univ.filter fun x : Fin n ↦ x ∈ s(u, v)) = {u, v} := by
        ext x; simp [Sym2.mem_iff]
      rw [hs, Finset.card_pair (M.adj_sub he).ne]
    rw [heq_f, Finset.sum_congr rfl hc2, Finset.sum_const, smul_eq_mul, mul_comm]
  change dimerCount T = M.edgeSet.ncard; omega

/-- A monomer-dimer tiling of $H_n$ has zero monomers iff the corresponding matching in $P_n^2$
is a perfect matching. -/
theorem monomerCount_eq_zero_iff_isPerfectMatching {n : ℕ} {T : Finpartition (Finset.Icc 1 n)}
    (hT : IsMDTiling T) :
    monomerCount T = 0 ↔ (mdTilingEquivMatching n ⟨T, hT⟩).1.IsPerfectMatching := by
  have hM := (mdTilingEquivMatching n ⟨T, hT⟩).2
  rw [SimpleGraph.Subgraph.IsPerfectMatching, and_iff_right hM]
  simp only [monomerCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    SimpleGraph.Subgraph.IsSpanning]
  refine ⟨fun h u ↦ ?_, fun h I hI hcard ↦ ?_⟩
  · have hu : u.val + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hpart := T.part_mem.mpr hu
    exact exists_partner_of_card_part_eq_two
      ((hT _ hpart).card_eq_one_or_two.resolve_left (h hpart))
  · rcases Finset.card_eq_one.mp hcard with ⟨a, rfl⟩
    have ha := Finset.mem_Icc.mp (T.subset hI (Finset.mem_singleton_self a))
    let u : Fin n := ⟨a - 1, by omega⟩
    rcases h u with ⟨v, huv, hmem⟩
    have hc := congrArg Finset.card (T.eq_of_mem_parts hI hmem (Finset.mem_singleton_self a)
      (by simp [u, Nat.sub_add_cancel ha.1]))
    have hne : u.val + 1 ≠ v.val + 1 := fun heq ↦ huv (Fin.ext (Nat.add_right_cancel heq))
    rw [Finset.card_singleton, Finset.card_pair hne] at hc; omega

end InnerDualGraph

end Papers.arxiv_2203_11761
