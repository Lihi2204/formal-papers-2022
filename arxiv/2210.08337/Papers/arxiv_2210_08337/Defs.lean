/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Damnjanović, Slobodan Filipovski,
   Dragan Stevanović, "Spectral properties of balanced trees and dendrimers", arXiv:2210.08337
   (v1), https://arxiv.org/abs/2210.08337, DOI: https://doi.org/10.1016/j.laa.2022.10.020.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Energy
public import PaperLib.Combinatorics.SpectralGraph.BalancedTree
public import TauCeti.RingTheory.Polynomial.Dickson

/-!
# Dendrimers, Recurrence Polynomials, Geronimus Polynomials, and Root-Absolute-Value Sums

Formalizes the foundational objects and structural properties for the spectral analysis of
dendrimers from Damnjanović–Filipovski–Stevanović (`arXiv:2210.08337 (v1)`), building on
`PaperLib.Combinatorics.SpectralGraph.BalancedTree`,
`PaperLib.Combinatorics.SimpleGraph.Energy`, and `TauCeti.RingTheory.Polynomial.Dickson`.
All declarations live inside `namespace Papers.arxiv_2210_08337`.

## Main declarations

- **Dendrimer branching vectors, canonical dendrimers, and `IsDendrimer`**:
  `dendrimerBranching`, `dendrimerBranching_def`, `dendrimerBranching_zero`,
  `dendrimerBranching_of_pos`, `dendrimerBranching_val_ne_one`,
  `levelCard_dendrimerBranching_zero`, `levelCard_dendrimerBranching_pos`,
  `balancedTreeExp_dendrimerBranching_succ`, `balancedTreeExp_dendrimerBranching_self`,
  `balancedTreeExp_dendrimerBranching_of_lt`, `balancedTreeActiveLevels_dendrimerBranching`,
  `balancedTreeActiveLevels_dendrimerBranching_two`, `dendrimer`, `dendrimer_def`,
  `instDecidableRelDendrimerAdj`, `dendrimer_isTree`, `dendrimerRoot`, `dendrimerRoot_def`,
  `card_dendrimerVertex`, `IsDendrimer`, `isDendrimer_def`, `isDendrimer_iff_isBalancedTree`,
  `isDendrimer_dendrimer`, `isDendrimer_iff_degree`, `iso_isDendrimer_iff`,
  `nonempty_iso_dendrimer_of_isDendrimer`, `dendrimerIsoPathGraph`,
  `energy_dendrimer_two_eq_energy_pathGraph`.
- **Dendrimer recurrence polynomials `W_{l, j}`**:
  `dendrimerPoly`, `dendrimerPoly_def`, `dendrimerPoly_zero`, `dendrimerPoly_one`,
  `dendrimerPoly_add_two_of_le`, `dendrimerPoly_succ`, `dendrimerPoly_add_two_of_lt`,
  `balancedTreePoly_dendrimerBranching`, `map_dendrimerPoly`, `monic_dendrimerPoly`,
  `natDegree_dendrimerPoly`, `dendrimerPoly_ne_zero`, `dendrimerPoly_eq_dickson`,
  `isEven_dendrimerPoly`, `isOdd_dendrimerPoly`.
- **Geronimus polynomials `G_j`**:
  `geronimusPoly`, `geronimusPoly_def`, `geronimusPoly_zero`, `geronimusPoly_one`,
  `geronimusPoly_two`, `geronimusPoly_add_three`, `map_geronimusPoly`,
  `geronimusPoly_eq_dickson_sub`, `dendrimerPoly_succ_eq_geronimusPoly`,
  `monic_geronimusPoly`, `natDegree_geronimusPoly`, `geronimusPoly_ne_zero`,
  `isEven_geronimusPoly`, `isOdd_geronimusPoly`.
- **Root-absolute-value sums and graph energy bridge**:
  `absRootsSum`, `absRootsSum_def`, `absRootsSum_nonneg`, `absRootsSum_one`, `absRootsSum_C`,
  `absRootsSum_X`, `absRootsSum_mul`, `absRootsSum_pow`, `absRootsSum_prod`,
  `energy_eq_absRootsSum_charpoly`.
- **Witnesses**:
  `isDendrimer_dendrimer_one_three`, `isTree_pathGraph_three`, `isDendrimer_pathGraph_three_one`,
  `not_isDendrimer_pathGraph_four_one`, `dendrimerPoly_two_three`, `dendrimerPoly_three_four`,
  `geronimusPoly_three`, `geronimusPoly_four`, `absRootsSum_geronimusPoly_two_four`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (`\section{Introduction}`): `dendrimer`, `IsDendrimer`, `isDendrimer_iff_degree`,
  `energy_eq_absRootsSum_charpoly`.
- Section 3:
  `dendrimerBranching`, `card_dendrimerVertex`, `dendrimerPoly`,
  `balancedTreePoly_dendrimerBranching`.
- Section 4:
  `dendrimerIsoPathGraph`, `energy_dendrimer_two_eq_energy_pathGraph`,
  `dendrimerPoly_eq_dickson`, `geronimusPoly`, `geronimusPoly_eq_dickson_sub`,
  `dendrimerPoly_succ_eq_geronimusPoly`, `isEven_geronimusPoly`, `isOdd_geronimusPoly`.
- Section 5:
  `absRootsSum` and its multiplicative/power/product API.

## Formalization Notes

- In `main.tex` (line 420), the three-term recurrence for
  Geronimus polynomials prints `(a - 1) G_{j-2}(x, c)` with a stray parameter `c`; the actual
  parameter is `a`, formalized in `geronimusPoly_add_three`.
-/

public section

namespace Papers.arxiv_2210_08337

open SimpleGraph Polynomial
open scoped Polynomial

/-! ### 1. Dendrimer Branching Vectors, Canonical Dendrimers, and `IsDendrimer` -/

section DendrimerBranching

/-- Branching vector `(k, k - 1, …, k - 1)` of length `l` for a dendrimer of height `l` and
internal degree `k ≥ 2`. -/
@[expose] def dendrimerBranching (l k : ℕ) (hk : 2 ≤ k) : Fin l → ℕ+ :=
  fun j ↦ if j.val = 0 then ⟨k, by omega⟩ else ⟨k - 1, by omega⟩

/-- Definitional expansion of `dendrimerBranching`. -/
theorem dendrimerBranching_def (l k : ℕ) (hk : 2 ≤ k) :
    dendrimerBranching l k hk = fun j ↦ if j.val = 0 then ⟨k, by omega⟩ else ⟨k - 1, by omega⟩ :=
  rfl

/-- At level `0`, the dendrimer branching factor equals `k`. -/
@[simp]
theorem dendrimerBranching_zero {l k : ℕ} (hk : 2 ≤ k) {j : Fin l} (hj : j.val = 0) :
    (dendrimerBranching l k hk j : ℕ) = k := by
  simp [dendrimerBranching_def, hj]

/-- At positive internal levels `0 < j`, the dendrimer branching factor equals `k - 1`. -/
@[simp]
theorem dendrimerBranching_of_pos {l k : ℕ} (hk : 2 ≤ k) {j : Fin l} (hj : 0 < j.val) :
    (dendrimerBranching l k hk j : ℕ) = k - 1 := by
  simp [dendrimerBranching_def, hj.ne']

/-- When `3 ≤ k`, every branching factor of `dendrimerBranching l k hk` is distinct from `1`. -/
theorem dendrimerBranching_val_ne_one {l k : ℕ} {hk : 2 ≤ k} (hk3 : 3 ≤ k) (j : Fin l) :
    (dendrimerBranching l k hk j : ℕ) ≠ 1 := by
  rcases Nat.eq_zero_or_pos j.val with hj | hj
  · rw [dendrimerBranching_zero hk hj]; omega
  · rw [dendrimerBranching_of_pos hk hj]; omega

/-- At depth `0`, the dendrimer level cardinality equals `1`. -/
theorem levelCard_dendrimerBranching_zero (l k : ℕ) (hk : 2 ≤ k) :
    levelCard l (dendrimerBranching l k hk) 0 = 1 :=
  levelCard_zero l _

/-- At depth `1 ≤ j ≤ l`, the dendrimer level cardinality equals `k * (k - 1) ^ (j - 1)`. -/
theorem levelCard_dendrimerBranching_pos {l k : ℕ} (hk : 2 ≤ k) {j : ℕ} (hj1 : 1 ≤ j)
    (hjl : j ≤ l) :
    levelCard l (dendrimerBranching l k hk) j = k * (k - 1) ^ (j - 1) := by
  induction j with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [levelCard_succ_of_lt hjl, levelCard_zero, dendrimerBranching_zero hk rfl]
      simp
    · rw [levelCard_succ_of_lt (Nat.lt_of_succ_le hjl), ih hm (Nat.le_of_succ_le hjl),
        dendrimerBranching_of_pos hk hm, Nat.succ_sub_one, mul_assoc,
        ← pow_succ, show m - 1 + 1 = m by omega]

/-- The top Rojo–Soto multiplicity exponent of a dendrimer is `1`. -/
theorem balancedTreeExp_dendrimerBranching_succ (l k : ℕ) (hk : 2 ≤ k) :
    balancedTreeExp l (dendrimerBranching l k hk) (l + 1) = 1 :=
  balancedTreeExp_succ_self l _

/-- For `1 ≤ l`, the `l`-th Rojo–Soto multiplicity exponent of a dendrimer equals `k - 1`. -/
theorem balancedTreeExp_dendrimerBranching_self {l k : ℕ} (hk : 2 ≤ k) (hl : 1 ≤ l) :
    balancedTreeExp l (dendrimerBranching l k hk) l = k - 1 := by
  simp [balancedTreeExp_eq_mul hl le_rfl]

/-- For `1 ≤ j < l`, the `j`-th Rojo–Soto multiplicity exponent of a dendrimer equals
`k * (k - 2) * (k - 1) ^ (l - 1 - j)`. -/
theorem balancedTreeExp_dendrimerBranching_of_lt {l k : ℕ} (hk : 2 ≤ k) {j : ℕ} (hj1 : 1 ≤ j)
    (hjl : j < l) :
    balancedTreeExp l (dendrimerBranching l k hk) j = k * (k - 2) * (k - 1) ^ (l - 1 - j) := by
  have hpos : 0 < (⟨l - j, by omega⟩ : Fin l).val := by dsimp; omega
  rw [balancedTreeExp_eq_mul hj1 hjl.le,
    levelCard_dendrimerBranching_pos hk (show 1 ≤ l - j by omega) (Nat.sub_le l j),
    dendrimerBranching_of_pos hk hpos,
    show l - j - 1 = l - 1 - j by omega,
    show k - 1 - 1 = k - 2 by omega]
  ring

/-- For `3 ≤ k`, all polynomial indices `1 ≤ j ≤ l + 1` are active in a dendrimer. -/
theorem balancedTreeActiveLevels_dendrimerBranching (l : ℕ) {k : ℕ} {hk : 2 ≤ k} (hk3 : 3 ≤ k) :
    balancedTreeActiveLevels l (dendrimerBranching l k hk) = Finset.Icc 1 (l + 1) := by
  ext j
  simp only [mem_balancedTreeActiveLevels_iff, Finset.mem_Icc]
  refine ⟨fun ⟨hj1, hj2, _⟩ ↦ ⟨hj1, hj2⟩, fun ⟨hj1, hj2⟩ ↦ ⟨hj1, hj2, ?_⟩⟩
  rw [balancedTreeExp_pos_iff]
  rcases eq_or_lt_of_le hj2 with rfl | hjl
  · exact Or.inl rfl
  · exact Or.inr ⟨⟨hj1, Nat.lt_succ_iff.mp hjl⟩, dendrimerBranching_val_ne_one hk3 _⟩

/-- For `k = 2` and `1 ≤ l`, only the top two indices `{l, l + 1}` are active in a dendrimer. -/
theorem balancedTreeActiveLevels_dendrimerBranching_two {l : ℕ} (hl : 1 ≤ l) :
    balancedTreeActiveLevels l (dendrimerBranching l 2 (by omega)) = {l, l + 1} := by
  ext j
  simp only [mem_balancedTreeActiveLevels_iff, balancedTreeExp_pos_iff, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hj1, hj2, rfl | ⟨⟨_, hjl⟩, hne⟩⟩
    · exact Or.inr rfl
    · refine Or.inl ?_
      by_contra hne_l
      have hpos : 0 < (⟨l - j, by omega⟩ : Fin l).val := by dsimp; omega
      rw [dendrimerBranching_of_pos (by omega) hpos] at hne
      omega
  · rintro (rfl | rfl)
    · refine ⟨hl, by omega, Or.inr ⟨⟨hl, le_rfl⟩, ?_⟩⟩
      have h0 : (⟨j - j, by omega⟩ : Fin j).val = 0 := Nat.sub_self j
      rw [dendrimerBranching_zero (by omega) h0]
      omega
    · exact ⟨by omega, le_rfl, Or.inl rfl⟩

end DendrimerBranching

section CanonicalDendrimer

/-- Canonical dendrimer `d(l, k)` of height `l` and internal degree `k ≥ 2`, defined as
`SimpleGraph.balancedTree l (dendrimerBranching l k hk)`. -/
@[expose] def dendrimer (l k : ℕ) (hk : 2 ≤ k) :
    SimpleGraph (BalancedTreeVertex l (dendrimerBranching l k hk)) :=
  balancedTree l (dendrimerBranching l k hk)

/-- Definitional expansion of `dendrimer`. -/
theorem dendrimer_def (l k : ℕ) (hk : 2 ≤ k) :
    dendrimer l k hk = balancedTree l (dendrimerBranching l k hk) := rfl

instance instDecidableRelDendrimerAdj (l k : ℕ) (hk : 2 ≤ k) :
    DecidableRel (dendrimer l k hk).Adj :=
  inferInstanceAs (DecidableRel (balancedTree l (dendrimerBranching l k hk)).Adj)

/-- Every canonical dendrimer `dendrimer l k hk` is a tree. -/
theorem dendrimer_isTree (l k : ℕ) (hk : 2 ≤ k) : (dendrimer l k hk).IsTree :=
  balancedTree_isTree l (dendrimerBranching l k hk)

/-- Canonical root vertex of `dendrimer l k hk`. -/
@[expose] def dendrimerRoot (l k : ℕ) (hk : 2 ≤ k) :
    BalancedTreeVertex l (dendrimerBranching l k hk) :=
  balancedTreeRoot l (dendrimerBranching l k hk)

/-- Definitional expansion of `dendrimerRoot`. -/
theorem dendrimerRoot_def (l k : ℕ) (hk : 2 ≤ k) :
    dendrimerRoot l k hk = balancedTreeRoot l (dendrimerBranching l k hk) := rfl

/-- Total vertex count of `dendrimer l k hk`:
`1 + ∑ j ∈ Finset.Icc 1 l, k * (k - 1) ^ (j - 1)`. -/
theorem card_dendrimerVertex (l : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card (BalancedTreeVertex l (dendrimerBranching l k hk)) =
      1 + ∑ j ∈ Finset.Icc 1 l, k * (k - 1) ^ (j - 1) := by
  rw [card_balancedTreeVertex_eq_sum_range, Finset.sum_range_succ', levelCard_zero, add_comm]
  congr 1
  rw [Finset.range_eq_Ico]
  refine Finset.sum_bij (fun j _ ↦ j + 1)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨by simp, Nat.succ_le_of_lt (Finset.mem_Ico.mp hj).2⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ ⟨j - 1, Finset.mem_Ico.mpr ⟨Nat.zero_le _, by
      have := Finset.mem_Icc.mp hj; omega⟩, by have := Finset.mem_Icc.mp hj; omega⟩)
    fun j hj ↦ ?_
  have hj_lt : j < l := (Finset.mem_Ico.mp hj).2
  exact levelCard_dendrimerBranching_pos hk (by omega) (by omega)

end CanonicalDendrimer

section IsDendrimer

/-- Intrinsic characterization of a rooted tree `(G, hG, o)` being a dendrimer of height `l` and
internal degree `k`: every vertex has distance at most `l` from `o`, the root has `k` children
whenever `l ≠ 0`, and every strict interior vertex `0 < G.vertexLength o v < l` has `k - 1`
children (expressed additively as `ncard + 1 = k`). -/
@[expose] def IsDendrimer {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V) (l k : ℕ) :
    Prop :=
  (∀ v : V, G.vertexLength o v ≤ l) ∧
    (l ≠ 0 → (hG.children o o).Finite ∧ (hG.children o o).ncard = k) ∧
    ∀ v : V, 0 < G.vertexLength o v → G.vertexLength o v < l →
      (hG.children o v).Finite ∧ (hG.children o v).ncard + 1 = k

/-- Definitional expansion of `IsDendrimer`. -/
theorem isDendrimer_def {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V)
    (l k : ℕ) :
    IsDendrimer hG o l k ↔
      (∀ v : V, G.vertexLength o v ≤ l) ∧
        (l ≠ 0 → (hG.children o o).Finite ∧ (hG.children o o).ncard = k) ∧
        ∀ v : V, 0 < G.vertexLength o v → G.vertexLength o v < l →
          (hG.children o v).Finite ∧ (hG.children o v).ncard + 1 = k := Iff.rfl

/-- For `2 ≤ k`, `IsDendrimer hG o l k` is equivalent to `hG.IsBalancedTree o l
(dendrimerBranching l k hk)`. -/
theorem isDendrimer_iff_isBalancedTree {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    (o : V) (l : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    IsDendrimer hG o l k ↔ hG.IsBalancedTree o l (dendrimerBranching l k hk) := by
  rw [isDendrimer_def, IsTree.isBalancedTree_def]
  constructor
  · rintro ⟨hle, hroot, hint⟩
    refine ⟨hle, fun j v hv ↦ ?_⟩
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · have hvo : v = o := hG.vertexLength_eq_zero_iff.mp (hv.trans hj0)
      subst hvo
      obtain ⟨hfin, hcard⟩ := hroot (Nat.ne_of_gt j.pos)
      exact ⟨hfin, hcard.trans (dendrimerBranching_zero hk hj0).symm⟩
    · obtain ⟨hfin, hcard⟩ := hint v (hv ▸ hjpos) (hv ▸ j.isLt)
      exact ⟨hfin, by rw [dendrimerBranching_of_pos hk hjpos]; omega⟩
  · rintro ⟨hle, hch⟩
    refine ⟨hle, fun hl ↦ ?_, fun v hv0 hvl ↦ ?_⟩
    · have hlpos : 0 < l := Nat.pos_of_ne_zero hl
      obtain ⟨hfin, hcard⟩ := hch ⟨0, hlpos⟩ o (vertexLength_self G o)
      exact ⟨hfin, hcard.trans (dendrimerBranching_zero hk rfl)⟩
    · obtain ⟨hfin, hcard⟩ := hch ⟨G.vertexLength o v, hvl⟩ v rfl
      refine ⟨hfin, ?_⟩
      rw [dendrimerBranching_of_pos hk (by exact hv0)] at hcard
      omega

/-- Every canonical dendrimer `(dendrimer l k hk, dendrimerRoot l k hk)` satisfies
`IsDendrimer`. -/
theorem isDendrimer_dendrimer (l k : ℕ) (hk : 2 ≤ k) :
    IsDendrimer (dendrimer_isTree l k hk) (dendrimerRoot l k hk) l k :=
  (isDendrimer_iff_isBalancedTree _ _ _ hk).mpr
    (IsTree.isBalancedTree_balancedTree l (dendrimerBranching l k hk))

private lemma degree_root_eq_ncard_children' {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) [G.LocallyFinite] (o : V) : G.degree o = (hG.children o o).ncard := by
  have hset : G.neighborFinset o = hG.childrenFinset o o := by
    ext w
    rw [mem_neighborFinset, IsTree.mem_childrenFinset_iff, hG.adj_iff_isChild_or_isChild]
    exact ⟨fun h ↦ h.elim id fun hwo ↦ False.elim (hwo.ne_root rfl), Or.inl⟩
  rw [← G.card_neighborFinset_eq_degree, hset, ← hG.coe_childrenFinset o o, Set.ncard_coe_finset]

private lemma degree_eq_ncard_children_add_one' {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) [G.LocallyFinite] {o v : V} (hv : v ≠ o) :
    G.degree v = (hG.children o v).ncard + 1 := by
  classical
  have hnot : hG.treeParent o v ∉ hG.childrenFinset o v := by
    intro hmem
    rw [IsTree.mem_childrenFinset_iff] at hmem
    have := hmem.vertexLength_eq
    have := hG.vertexLength_treeParent_add_one hv
    omega
  have hset : G.neighborFinset v = insert (hG.treeParent o v) (hG.childrenFinset o v) := by
    ext w
    rw [mem_neighborFinset, Finset.mem_insert, IsTree.mem_childrenFinset_iff,
      hG.adj_iff_isChild_or_isChild, ← hG.treeParent_eq_iff hv, eq_comm, or_comm]
  rw [← G.card_neighborFinset_eq_degree, hset, Finset.card_insert_of_notMem hnot,
    ← hG.coe_childrenFinset o v, Set.ncard_coe_finset]

/-- Degree characterization of `IsDendrimer` for locally finite trees of height `1 ≤ l`: the root
has degree `k`, every interior vertex `0 < G.vertexLength o v < l` has degree `k`, and every vertex
at depth `l` is a leaf (degree `1`). -/
theorem isDendrimer_iff_degree {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] {o : V} {l : ℕ} (hl : 1 ≤ l) (k : ℕ) :
    IsDendrimer hG o l k ↔
      G.degree o = k ∧
        (∀ v : V, 0 < G.vertexLength o v → G.vertexLength o v < l → G.degree v = k) ∧
        ∀ v : V, G.vertexLength o v = l → G.degree v = 1 := by
  rw [isDendrimer_def]
  constructor
  · rintro ⟨hle, hroot, hint⟩
    refine ⟨(degree_root_eq_ncard_children' hG o).trans (hroot (by omega)).2,
      fun v hv0 hvl ↦ ?_, fun v hv ↦ ?_⟩
    · have hvne : v ≠ o := fun hvo ↦ by rw [hvo, vertexLength_self] at hv0; omega
      rw [degree_eq_ncard_children_add_one' hG hvne, (hint v hv0 hvl).2]
    · have hvne : v ≠ o := fun hvo ↦ by rw [hvo, vertexLength_self] at hv; omega
      have hempty : hG.children o v = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
        have := (hG.mem_children_iff.mp hw).vertexLength_eq
        have := hle w
        omega
      rw [degree_eq_ncard_children_add_one' hG hvne, hempty, Set.ncard_empty]
  · rintro ⟨h0, hj, hl_deg⟩
    have hle : ∀ v : V, G.vertexLength o v ≤ l := by
      suffices hno : ∀ n (v : V), G.vertexLength o v = l + 1 + n → False by
        intro v
        by_contra hgt
        exact hno (G.vertexLength o v - (l + 1)) v (by omega)
      intro n
      induction n with
      | zero =>
        intro v hv
        have hvne : v ≠ o := fun hvo ↦ by rw [hvo, vertexLength_self] at hv; omega
        have hp_len : G.vertexLength o (hG.treeParent o v) = l := by
          have := hG.vertexLength_treeParent_add_one hvne; omega
        have hpne : hG.treeParent o v ≠ o := fun hpo ↦ by
          rw [hpo, vertexLength_self] at hp_len; omega
        have hp_deg := hl_deg (hG.treeParent o v) hp_len
        rw [degree_eq_ncard_children_add_one' hG hpne] at hp_deg
        have hpos : 0 < (hG.children o (hG.treeParent o v)).ncard :=
          (Set.ncard_pos (hG.finite_children o _)).mpr ⟨v, hG.isChild_treeParent hvne⟩
        omega
      | succ n ih =>
        intro v hv
        have hvne : v ≠ o := fun hvo ↦ by rw [hvo, vertexLength_self] at hv; omega
        have := hG.vertexLength_treeParent_add_one hvne
        exact ih (hG.treeParent o v) (by omega)
    refine ⟨hle, fun _ ↦ ⟨hG.finite_children o o, ?_⟩, fun v hv0 hvl ↦
      ⟨hG.finite_children o v, ?_⟩⟩
    · rw [← degree_root_eq_ncard_children' hG o]; exact h0
    · have hvne : v ≠ o := fun hvo ↦ by rw [hvo, vertexLength_self] at hv0; omega
      rw [← degree_eq_ncard_children_add_one' hG hvne]; exact hj v hv0 hvl

private lemma isChild_iff' {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.IsTree) (hH : H.IsTree) (o u v : V) :
    hH.IsChild (e o) (e u) (e v) ↔ hG.IsChild o u v := by
  rw [hH.isChild_iff_adj_and_dist_eq, hG.isChild_iff_adj_and_dist_eq,
    e.map_adj_iff, e.dist_eq, e.dist_eq]

/-- Graph isomorphisms preserve `IsDendrimer` along root transport. -/
theorem iso_isDendrimer_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.IsTree) (hH : H.IsTree) (o : V) (l k : ℕ) :
    IsDendrimer hG o l k ↔ IsDendrimer hH (e o) l k := by
  have himg (u : V) : hH.children (e o) (e u) = e '' (hG.children o u) := by
    ext w
    exact ⟨fun hw ↦ ⟨e.symm w, by
        rw [hG.mem_children_iff, ← isChild_iff' e hG hH o u (e.symm w), e.apply_symm_apply]
        exact hw,
      e.apply_symm_apply w⟩, fun ⟨v, hv, hvw⟩ ↦ hvw ▸ (isChild_iff' e hG hH o u v).mpr hv⟩
  rw [isDendrimer_def, isDendrimer_def]
  constructor
  · rintro ⟨hle, hroot, hint⟩
    refine ⟨fun w ↦ ?_, fun hl ↦ ?_, fun w hw0 hwl ↦ ?_⟩
    · rw [← e.apply_symm_apply w, vertexLength_def, e.dist_eq, ← vertexLength_def]
      exact hle (e.symm w)
    · obtain ⟨hfin, hcard⟩ := hroot hl
      rw [himg]
      exact ⟨hfin.image e, by rw [Set.ncard_image_of_injective _ e.injective, hcard]⟩
    · rw [← e.apply_symm_apply w, vertexLength_def, e.dist_eq, ← vertexLength_def] at hw0 hwl
      obtain ⟨hfin, hcard⟩ := hint (e.symm w) hw0 hwl
      rw [← e.apply_symm_apply w, himg]
      exact ⟨hfin.image e, by rw [Set.ncard_image_of_injective _ e.injective, hcard]⟩
  · rintro ⟨hle, hroot, hint⟩
    refine ⟨fun v ↦ ?_, fun hl ↦ ?_, fun v hv0 hvl ↦ ?_⟩
    · rw [vertexLength_def, ← e.dist_eq o v, ← vertexLength_def]; exact hle (e v)
    · obtain ⟨hfin, hcard⟩ := hroot hl
      rw [himg] at hfin hcard
      refine ⟨hfin.of_finite_image e.injective.injOn, ?_⟩
      rwa [Set.ncard_image_of_injective _ e.injective] at hcard
    · rw [vertexLength_def, ← e.dist_eq o v, ← vertexLength_def] at hv0 hvl
      obtain ⟨hfin, hcard⟩ := hint (e v) hv0 hvl
      rw [himg] at hfin hcard
      refine ⟨hfin.of_finite_image e.injective.injOn, ?_⟩
      rwa [Set.ncard_image_of_injective _ e.injective] at hcard

/-- Every finite dendrimer `(G, hG, o)` of height `l` and internal degree `2 ≤ k` is isomorphic to
the canonical dendrimer `dendrimer l k hk`. -/
theorem nonempty_iso_dendrimer_of_isDendrimer {V : Type*}
    {G : SimpleGraph V} {hG : G.IsTree} {o : V} {l k : ℕ} (hk : 2 ≤ k)
    (hden : IsDendrimer hG o l k) :
    Nonempty (G ≃g dendrimer l k hk) :=
  ((isDendrimer_iff_isBalancedTree hG o l hk).mp hden).nonempty_iso_balancedTree

end IsDendrimer

section DendrimerTwoPath

private lemma levelCard_dendrimer_two_le_two {l m : ℕ} (hm : m ≤ l) :
    levelCard l (dendrimerBranching l 2 (by omega)) m ≤ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · rw [levelCard_zero]; omega
  · rw [levelCard_dendrimerBranching_pos (by omega) hmpos hm]; norm_num

private lemma one_lt_levelCard_dendrimer_two {l m : ℕ} (hm1 : 1 ≤ m) (hml : m ≤ l) :
    1 < levelCard l (dendrimerBranching l 2 (by omega)) m := by
  rw [levelCard_dendrimerBranching_pos (by omega) hm1 hml]; norm_num

private lemma dendrimer_two_branch_adj_iff (l : ℕ)
    (u v : BalancedTreeVertex l (dendrimerBranching l 2 (by omega))) :
    (∃ _ : v.level.val = u.level.val + 1,
        v.idx.val / (dendrimerBranching l 2 (by omega)
          ⟨u.level.val, by have := v.level.isLt; omega⟩ : ℕ) = u.idx.val) ↔
      v.level.val = u.level.val + 1 ∧
        (u.level.val = 0 ∨ u.idx.val = v.idx.val) := by
  constructor
  · rintro ⟨hl, hdiv⟩
    refine ⟨hl, ?_⟩
    rcases Nat.eq_zero_or_pos u.level.val with hu0 | hupos
    · exact Or.inl hu0
    · have hpos : 0 < (⟨u.level.val, by omega⟩ : Fin l).val := hupos
      rw [dendrimerBranching_of_pos (by omega) hpos] at hdiv
      norm_num at hdiv
      exact Or.inr hdiv.symm
  · rintro ⟨hl, hcond⟩
    refine ⟨hl, ?_⟩
    have huv_lt : v.idx.val < 2 :=
      lt_of_lt_of_le v.idx.isLt (levelCard_dendrimer_two_le_two (Nat.lt_succ_iff.mp v.level.isLt))
    rcases hcond with hu0 | heq
    · have hu_idx : u.idx.val = 0 := by
        have h1 : u.idx.val < levelCard l (dendrimerBranching l 2 (by omega)) 0 := hu0 ▸ u.idx.isLt
        rw [levelCard_zero] at h1; omega
      have hj0 : (⟨u.level.val, by have := v.level.isLt; omega⟩ : Fin l).val = 0 := hu0
      rw [dendrimerBranching_zero (by omega) hj0, Nat.div_eq_of_lt huv_lt, hu_idx]
    · rcases Nat.eq_zero_or_pos u.level.val with hu0 | hupos
      · have hu_idx : u.idx.val = 0 := by
          have h1 : u.idx.val < levelCard l (dendrimerBranching l 2 (by omega)) 0 :=
            hu0 ▸ u.idx.isLt
          rw [levelCard_zero] at h1; omega
        have hj0 : (⟨u.level.val, by have := v.level.isLt; omega⟩ : Fin l).val = 0 := hu0
        rw [dendrimerBranching_zero (by omega) hj0, Nat.div_eq_of_lt huv_lt, hu_idx]
      · have hpos : 0 < (⟨u.level.val, by omega⟩ : Fin l).val := hupos
        rw [dendrimerBranching_of_pos (by omega) hpos]
        norm_num
        exact heq.symm

private lemma dite_idx_val {l : ℕ} {c : Fin l → ℕ+} (P : Prop) [inst : Decidable P]
    (a : P → BalancedTreeVertex l c) (b : ¬ P → BalancedTreeVertex l c) :
    (if h : P then a h else b h).idx.val =
      if h : P then (a h).idx.val else (b h).idx.val := by
  cases inst <;> rfl

/-- Graph isomorphism identifying the degree-`2` dendrimer `dendrimer l 2 _` with the path graph
`pathGraph (2 * l + 1)` on `2 * l + 1` vertices. -/
@[expose] def dendrimerIsoPathGraph (l : ℕ) : dendrimer l 2 (by omega) ≃g pathGraph (2 * l +
  1) where
  toFun v :=
    if v.idx.val = 0 then ⟨l - v.level.val, by omega⟩
    else ⟨l + v.level.val, by have := v.level.isLt; omega⟩
  invFun i :=
    if hi : i.val ≤ l then
      ⟨⟨l - i.val, by omega⟩, ⟨0, levelCard_pos (by omega)⟩⟩
    else
      ⟨⟨i.val - l, by have := i.isLt; omega⟩,
        ⟨1, by
          rw [levelCard_dendrimerBranching_pos (by omega) (show 1 ≤ i.val - l by omega)
            (show i.val - l ≤ l by have := i.isLt; omega)]
          norm_num⟩⟩
  left_inv v := by
    have hv_le : v.level.val ≤ l := Nat.lt_succ_iff.mp v.level.isLt
    have hv_idx_lt : v.idx.val < 2 :=
      lt_of_lt_of_le v.idx.isLt (levelCard_dendrimer_two_le_two hv_le)
    dsimp only
    by_cases h0 : v.idx.val = 0
    · have hto :
          (if v.idx.val = 0 then (⟨l - v.level.val, by omega⟩ : Fin (2 * l + 1))
            else ⟨l + v.level.val, by have := v.level.isLt; omega⟩) =
            ⟨l - v.level.val, by omega⟩ := by
        simp [h0]
      rw [hto]
      have hle : (⟨l - v.level.val, by omega⟩ : Fin (2 * l + 1)).val ≤ l := by dsimp; omega
      simp only [hle, ↓reduceDIte]
      exact BalancedTreeVertex.ext_iff_val.mpr ⟨Fin.ext (by dsimp; omega), h0.symm⟩
    · have hv_pos : 0 < v.level.val := by
        by_contra hle
        have hlv : v.level.val = 0 := by omega
        have h1 : v.idx.val < levelCard l (dendrimerBranching l 2 (by omega)) 0 := hlv ▸ v.idx.isLt
        rw [levelCard_zero] at h1; omega
      have hto :
          (if v.idx.val = 0 then (⟨l - v.level.val, by omega⟩ : Fin (2 * l + 1))
            else ⟨l + v.level.val, by have := v.level.isLt; omega⟩) =
            ⟨l + v.level.val, by have := v.level.isLt; omega⟩ := by
        simp [h0]
      rw [hto]
      have hgt :
          ¬ (⟨l + v.level.val, by have := v.level.isLt; omega⟩ : Fin (2 * l + 1)).val ≤ l := by
        dsimp; omega
      simp only [hgt, ↓reduceDIte]
      exact BalancedTreeVertex.ext_iff_val.mpr ⟨Fin.ext (by dsimp; omega), by dsimp; omega⟩
  right_inv i := by
    apply Fin.ext
    dsimp only
    rw [dite_idx_val]
    split_ifs <;> dsimp at * <;> omega
  map_rel_iff' := by
    intro u v
    dsimp only [Equiv.coe_fn_mk, dendrimer_def]
    rw [pathGraph_adj, balancedTree_adj_iff,
      dendrimer_two_branch_adj_iff l u v, dendrimer_two_branch_adj_iff l v u]
    have hval :
        ∀ w : BalancedTreeVertex l (dendrimerBranching l 2 (by omega)),
          (if w.idx.val = 0 then (⟨l - w.level.val, by omega⟩ : Fin (2 * l + 1))
            else ⟨l + w.level.val, by have := w.level.isLt; omega⟩).val =
            if w.idx.val = 0 then l - w.level.val else l + w.level.val := fun w ↦ by
      split_ifs <;> rfl
    rw [hval u, hval v]
    have hu_le : u.level.val ≤ l := Nat.lt_succ_iff.mp u.level.isLt
    have hv_le : v.level.val ≤ l := Nat.lt_succ_iff.mp v.level.isLt
    have hu_idx : u.idx.val < 2 :=
      lt_of_lt_of_le u.idx.isLt (levelCard_dendrimer_two_le_two hu_le)
    have hv_idx : v.idx.val < 2 :=
      lt_of_lt_of_le v.idx.isLt (levelCard_dendrimer_two_le_two hv_le)
    have hu0_idx : u.level.val = 0 → u.idx.val = 0 := fun h ↦ by
      have h1 : u.idx.val < levelCard l (dendrimerBranching l 2 (by omega)) 0 := h ▸ u.idx.isLt
      rw [levelCard_zero] at h1; omega
    have hv0_idx : v.level.val = 0 → v.idx.val = 0 := fun h ↦ by
      have h1 : v.idx.val < levelCard l (dendrimerBranching l 2 (by omega)) 0 := h ▸ v.idx.isLt
      rw [levelCard_zero] at h1; omega
    split_ifs <;> by_cases hu0 : u.level.val = 0 <;> by_cases hv0 : v.level.val = 0 <;> omega

/-- The graph energy of the degree-`2` dendrimer `dendrimer l 2 _` equals that of the path graph
`pathGraph (2 * l + 1)`. -/
theorem energy_dendrimer_two_eq_energy_pathGraph (l : ℕ) :
    (dendrimer l 2 (by omega)).energy = (pathGraph (2 * l + 1)).energy :=
  (dendrimerIsoPathGraph l).energy_eq

end DendrimerTwoPath

/-! ### 2. Dendrimer Recurrence Polynomials, Geronimus Polynomials, and `absRootsSum` -/

section DendrimerPoly

/-- Dendrimer recurrence polynomials `W_{l, j}(X, k)` over a commutative ring `R`, satisfying
`W_{l, 0} = 1`, `W_{l, 1} = X`, `W_{l, j + 2} = X * W_{l, j + 1} - (k - 1) * W_{l, j}` for
`j + 2 ≤ l`, `W_{l, l + 1} = X * W_{l, l} - k * W_{l, l - 1}` when `l ≥ 1`, and `0` above
`l + 1`. -/
@[expose] noncomputable def dendrimerPoly (R : Type*) [CommRing R] (l k : ℕ) : ℕ → R[X]
  | 0 => 1
  | 1 => X
  | j + 2 =>
    if j + 2 ≤ l then
      X * dendrimerPoly R l k (j + 1) - C ((k : R) - 1) * dendrimerPoly R l k j
    else if j + 2 = l + 1 then
      X * dendrimerPoly R l k (j + 1) - C (k : R) * dendrimerPoly R l k j
    else 0

/-- Definitional expansion of `dendrimerPoly`. -/
theorem dendrimerPoly_def (R : Type*) [CommRing R] (l k j : ℕ) :
    dendrimerPoly R l k j = match j with
      | 0 => 1
      | 1 => X
      | m + 2 =>
        if m + 2 ≤ l then
          X * dendrimerPoly R l k (m + 1) - C ((k : R) - 1) * dendrimerPoly R l k m
        else if m + 2 = l + 1 then
          X * dendrimerPoly R l k (m + 1) - C (k : R) * dendrimerPoly R l k m
        else 0 := by
  rcases j with _ | _ | m <;> rfl

/-- Base case `W_{l, 0} = 1` of `dendrimerPoly`. -/
@[simp]
theorem dendrimerPoly_zero (R : Type*) [CommRing R] (l k : ℕ) : dendrimerPoly R l k 0 = 1 := rfl

/-- Base case `W_{l, 1} = X` of `dendrimerPoly`. -/
@[simp]
theorem dendrimerPoly_one (R : Type*) [CommRing R] (l k : ℕ) : dendrimerPoly R l k 1 = X := rfl

/-- Interior three-term recurrence for `dendrimerPoly` when `j + 2 ≤ l`. -/
theorem dendrimerPoly_add_two_of_le (R : Type*) [CommRing R] {l : ℕ} (k : ℕ) {j : ℕ}
    (hj : j + 2 ≤ l) :
    dendrimerPoly R l k (j + 2) =
      X * dendrimerPoly R l k (j + 1) - C ((k : R) - 1) * dendrimerPoly R l k j := by
  rw [dendrimerPoly_def]
  simp [hj]

/-- Top recurrence for `dendrimerPoly R l k (l + 1)` when `1 ≤ l`. -/
theorem dendrimerPoly_succ (R : Type*) [CommRing R] {l : ℕ} (hl : 1 ≤ l) (k : ℕ) :
    dendrimerPoly R l k (l + 1) =
      X * dendrimerPoly R l k l - C (k : R) * dendrimerPoly R l k (l - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  rw [dendrimerPoly_def]
  simp

/-- Above index `l + 1`, `dendrimerPoly` vanishes. -/
theorem dendrimerPoly_add_two_of_lt (R : Type*) [CommRing R] {l : ℕ} (k : ℕ) {j : ℕ}
    (hj : l + 1 < j + 2) :
    dendrimerPoly R l k (j + 2) = 0 := by
  rw [dendrimerPoly_def]
  simp [show ¬ j + 2 ≤ l by omega, show j + 2 ≠ l + 1 by omega]

/-- For `2 ≤ k`, the Rojo–Soto recurrence polynomial `SimpleGraph.balancedTreePoly` for
`dendrimerBranching l k hk` agrees with `dendrimerPoly`. -/
theorem balancedTreePoly_dendrimerBranching (R : Type*) [CommRing R] (l k : ℕ) (hk : 2 ≤ k)
    (j : ℕ) :
    SimpleGraph.balancedTreePoly R l (dendrimerBranching l k hk) j =
      dendrimerPoly R l k j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 => rw [SimpleGraph.balancedTreePoly_zero, dendrimerPoly_zero]
    | 1 => rw [SimpleGraph.balancedTreePoly_one, dendrimerPoly_one]
    | m + 2 =>
      rcases lt_trichotomy (m + 2) (l + 1) with hlt | heq | hgt
      · have hml : m < l := by omega
        have hpos : 0 < (⟨l - 1 - m, by omega⟩ : Fin l).val := by dsimp; omega
        rw [SimpleGraph.balancedTreePoly_add_two R l _ hml,
          dendrimerBranching_of_pos hk hpos, Nat.cast_sub (by omega : 1 ≤ k),
          Nat.cast_one, dendrimerPoly_add_two_of_le R k (by omega),
          ih (m + 1) (by omega), ih m (by omega)]
      · have hl : l = m + 1 := by omega
        subst hl
        have hzero : (⟨m + 1 - 1 - m, by omega⟩ : Fin (m + 1)).val = 0 := by dsimp; omega
        rw [SimpleGraph.balancedTreePoly_add_two R (m + 1) _ (Nat.lt_succ_self m),
          dendrimerBranching_zero hk hzero,
          dendrimerPoly_succ R (Nat.succ_pos m) k, Nat.succ_sub_one, Nat.succ_eq_add_one,
          ih (m + 1) (by omega), ih m (by omega)]
      · rw [SimpleGraph.balancedTreePoly_add_two_of_le R l _ (by omega),
          dendrimerPoly_add_two_of_lt R k hgt]

/-- Base-change compatibility of `dendrimerPoly` along any ring homomorphism `f : R →+* S`. -/
@[simp]
theorem map_dendrimerPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (l k j : ℕ) :
    (dendrimerPoly R l k j).map f = dendrimerPoly S l k j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      rcases lt_trichotomy (m + 2) (l + 1) with hlt | heq | hgt
      · rw [dendrimerPoly_add_two_of_le R k (by omega), dendrimerPoly_add_two_of_le S k (by omega),
          Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_X,
          Polynomial.map_C, map_sub, map_natCast, map_one,
          ih (m + 1) (by omega), ih m (by omega)]
      · have hl : l = m + 1 := by omega
        subst hl
        rw [dendrimerPoly_succ R (Nat.succ_pos m) k, dendrimerPoly_succ S (Nat.succ_pos m) k,
          Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_X,
          Polynomial.map_C, map_natCast, Nat.succ_sub_one, Nat.succ_eq_add_one,
          ih (m + 1) (by omega), ih m (by omega)]
      · rw [dendrimerPoly_add_two_of_lt R k hgt, dendrimerPoly_add_two_of_lt S k hgt,
          Polynomial.map_zero]

private lemma monic_and_natDegree_dendrimerPoly (R : Type*) [CommRing R] (l k : ℕ) :
    ∀ j ≤ l + 1, (dendrimerPoly R l k j).Monic ∧
      (∀ [Nontrivial R], (dendrimerPoly R l k j).natDegree = j) := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 => exact ⟨monic_one, fun {_} ↦ natDegree_one⟩
    | 1 => exact ⟨monic_X, fun {_} ↦ natDegree_X⟩
    | m + 2 =>
      obtain ⟨h1m, h1d⟩ := ih (m + 1) (by omega) (by omega)
      obtain ⟨_, h0d⟩ := ih m (by omega) (by omega)
      have hstep : ∀ a : R,
          (X * dendrimerPoly R l k (m + 1) - C a * dendrimerPoly R l k m).Monic ∧
            (∀ [Nontrivial R],
              (X * dendrimerPoly R l k (m + 1) - C a * dendrimerPoly R l k m).natDegree = m + 2) :=
        fun a ↦ by
        have hdeg [Nontrivial R] :
            (C a * dendrimerPoly R l k m).natDegree <
              (X * dendrimerPoly R l k (m + 1)).natDegree := by
          rw [natDegree_X_mul h1m.ne_zero, h1d]
          exact ((natDegree_C_mul_le a _).trans h0d.le).trans_lt (by omega)
        constructor
        · rcases subsingleton_or_nontrivial R with _ | hnt
          · exact monic_of_subsingleton _
          · exact (monic_X.mul h1m).sub_of_left (degree_lt_degree (@hdeg hnt))
        · intro _
          rw [natDegree_sub_eq_left_of_natDegree_lt hdeg, natDegree_X_mul h1m.ne_zero, h1d]
      rcases eq_or_lt_of_le hj with heq | hlt
      · have hl : l = m + 1 := by omega
        subst hl
        rw [dendrimerPoly_succ R (Nat.succ_pos m) k, Nat.succ_sub_one, Nat.succ_eq_add_one]
        exact hstep (k : R)
      · rw [dendrimerPoly_add_two_of_le R k (by omega)]
        exact hstep ((k : R) - 1)

/-- For every `j ≤ l + 1`, `dendrimerPoly R l k j` is monic. -/
theorem monic_dendrimerPoly (R : Type*) [CommRing R] {l : ℕ} (k : ℕ) {j : ℕ} (hj : j ≤ l + 1) :
    (dendrimerPoly R l k j).Monic :=
  (monic_and_natDegree_dendrimerPoly R l k j hj).1

/-- Over any nontrivial commutative ring `R`, `dendrimerPoly R l k j` has exact degree `j` for
all `j ≤ l + 1`. -/
theorem natDegree_dendrimerPoly (R : Type*) [CommRing R] [Nontrivial R] {l : ℕ} (k : ℕ) {j : ℕ}
    (hj : j ≤ l + 1) :
    (dendrimerPoly R l k j).natDegree = j :=
  (monic_and_natDegree_dendrimerPoly R l k j hj).2

/-- Over any nontrivial commutative ring `R`, `dendrimerPoly R l k j` is nonzero for all
`j ≤ l + 1`. -/
theorem dendrimerPoly_ne_zero (R : Type*) [CommRing R] [Nontrivial R] {l : ℕ} (k : ℕ) {j : ℕ}
    (hj : j ≤ l + 1) :
    dendrimerPoly R l k j ≠ 0 :=
  (monic_dendrimerPoly R k hj).ne_zero

/-- For `j ≤ l`, `dendrimerPoly R l k j` coincides with the Dickson polynomial of the second kind
`Polynomial.dickson 2 ((k : R) - 1) j`. -/
theorem dendrimerPoly_eq_dickson (R : Type*) [CommRing R] {l : ℕ} (k : ℕ) {j : ℕ}
    (hj : j ≤ l) :
    dendrimerPoly R l k j = dickson 2 ((k : R) - 1) j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 => rw [dendrimerPoly_zero, dickson_zero]; norm_num
    | 1 => rw [dendrimerPoly_one, dickson_one]
    | m + 2 =>
      rw [dendrimerPoly_add_two_of_le R k hj, dickson_add_two,
        ih (m + 1) (by omega) (by omega), ih m (by omega) (by omega)]

private lemma parity_dendrimerPoly (R : Type*) [CommRing R] (l k j : ℕ) :
    (Even j → (dendrimerPoly R l k j).IsEven) ∧
      (Odd j → (dendrimerPoly R l k j).IsOdd) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 => exact ⟨fun _ ↦ by rw [dendrimerPoly_zero]; exact isEven_one, fun h ↦ absurd h (by simp)⟩
    | 1 => exact ⟨fun h ↦ absurd h (by simp), fun _ ↦ by rw [dendrimerPoly_one]; exact isOdd_X⟩
    | m + 2 =>
      have hstep : ∀ a : R,
          (Even (m + 2) → (X * dendrimerPoly R l k (m + 1) - C a * dendrimerPoly R l k m).IsEven) ∧
          (Odd (m + 2) → (X * dendrimerPoly R l k (m + 1) - C a * dendrimerPoly R l k m).IsOdd) :=
        fun a ↦ ⟨fun hm2 ↦ by
          have hm : Even m := (Nat.even_add.mp hm2).mpr even_two
          exact ((ih (m + 1) (by omega)).2 (hm.add_odd odd_one)).X_mul.sub
            ((isEven_C a).mul ((ih m (by omega)).1 hm)),
        fun hm2 ↦ by
          have hm : Odd m := (Nat.even_or_odd m).resolve_left fun he ↦
            Nat.not_even_iff_odd.mpr hm2 (he.add even_two)
          exact ((ih (m + 1) (by omega)).1 (hm.add_odd odd_one)).X_mul.sub
            ((isEven_C a).mul_isOdd ((ih m (by omega)).2 hm))⟩
      rcases lt_trichotomy (m + 2) (l + 1) with hlt | heq | hgt
      · rw [dendrimerPoly_add_two_of_le R k (by omega)]; exact hstep ((k : R) - 1)
      · have hl : l = m + 1 := by omega
        subst hl
        rw [dendrimerPoly_succ R (Nat.succ_pos m) k, Nat.succ_sub_one, Nat.succ_eq_add_one]
        exact hstep (k : R)
      · rw [dendrimerPoly_add_two_of_lt R k hgt]
        exact ⟨fun _ ↦ IsEven.zero, fun _ ↦ IsOdd.zero⟩

/-- For even `j`, `dendrimerPoly R l k j` is an even polynomial. -/
theorem isEven_dendrimerPoly (R : Type*) [CommRing R] (l k : ℕ) {j : ℕ} (hj : Even j) :
    (dendrimerPoly R l k j).IsEven :=
  (parity_dendrimerPoly R l k j).1 hj

/-- For odd `j`, `dendrimerPoly R l k j` is an odd polynomial. -/
theorem isOdd_dendrimerPoly (R : Type*) [CommRing R] (l k : ℕ) {j : ℕ} (hj : Odd j) :
    (dendrimerPoly R l k j).IsOdd :=
  (parity_dendrimerPoly R l k j).2 hj

end DendrimerPoly

section GeronimusPoly

/-- Geronimus polynomials `G_j(X, a)` over a commutative ring `R`, satisfying `G_0 = 1`, `G_1 = X`,
`G_2 = X^2 - a`, and `G_{j + 3} = X * G_{j + 2} - (a - 1) * G_{j + 1}`. -/
@[expose] noncomputable def geronimusPoly (R : Type*) [CommRing R] (a : R) : ℕ → R[X]
  | 0 => 1
  | 1 => X
  | 2 => X ^ 2 - C a
  | j + 3 => X * geronimusPoly R a (j + 2) - C (a - 1) * geronimusPoly R a (j + 1)

/-- Definitional expansion of `geronimusPoly`. -/
theorem geronimusPoly_def (R : Type*) [CommRing R] (a : R) (j : ℕ) :
    geronimusPoly R a j = match j with
      | 0 => 1
      | 1 => X
      | 2 => X ^ 2 - C a
      | m + 3 => X * geronimusPoly R a (m + 2) - C (a - 1) * geronimusPoly R a (m + 1) := by
  rcases j with _ | _ | _ | m <;> rfl

/-- Base case `G_0 = 1` of `geronimusPoly`. -/
@[simp]
theorem geronimusPoly_zero (R : Type*) [CommRing R] (a : R) : geronimusPoly R a 0 = 1 := rfl

/-- Base case `G_1 = X` of `geronimusPoly`. -/
@[simp]
theorem geronimusPoly_one (R : Type*) [CommRing R] (a : R) : geronimusPoly R a 1 = X := rfl

/-- Base case `G_2 = X ^ 2 - C a` of `geronimusPoly`. -/
theorem geronimusPoly_two (R : Type*) [CommRing R] (a : R) :
    geronimusPoly R a 2 = X ^ 2 - C a := rfl

/-- Three-term recurrence for `geronimusPoly R a (j + 3)`. -/
theorem geronimusPoly_add_three (R : Type*) [CommRing R] (a : R) (j : ℕ) :
    geronimusPoly R a (j + 3) =
      X * geronimusPoly R a (j + 2) - C (a - 1) * geronimusPoly R a (j + 1) := rfl

/-- Base-change compatibility of `geronimusPoly` along any ring homomorphism `f : R →+* S`. -/
@[simp]
theorem map_geronimusPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : R) (j : ℕ) :
    (geronimusPoly R a j).map f = geronimusPoly S (f a) j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 => simp
    | 1 => simp
    | 2 =>
      rw [geronimusPoly_two, geronimusPoly_two, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C]
    | m + 3 =>
      rw [geronimusPoly_add_three, geronimusPoly_add_three, Polynomial.map_sub,
        Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
        map_sub, map_one, ih (m + 2) (by omega), ih (m + 1) (by omega)]

/-- Dickson-difference representation of `geronimusPoly`: for every `j ≥ 2`,
`G_j(X, a) = E_j(X, a - 1) - E_{j - 2}(X, a - 1)`. -/
theorem geronimusPoly_eq_dickson_sub (R : Type*) [CommRing R] (a : R) {j : ℕ} (hj : 2 ≤ j) :
    geronimusPoly R a j = dickson 2 (a - 1) j - dickson 2 (a - 1) (j - 2) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 | 1 => omega
    | 2 =>
      rw [geronimusPoly_two, Nat.sub_self, dickson_two, dickson_zero]
      norm_num
      ring
    | 3 =>
      rw [geronimusPoly_add_three, geronimusPoly_two, geronimusPoly_one,
        show 3 - 2 = 1 by rfl, dickson_add_two, dickson_two, dickson_one]
      norm_num
      ring
    | m + 4 =>
      have ih1 := ih (m + 3) (by omega) (by omega)
      have ih0 := ih (m + 2) (by omega) (by omega)
      rw [geronimusPoly_add_three, ih1, ih0, show m + 4 - 2 = m + 2 by omega,
        show m + 3 - 2 = m + 1 by omega, show m + 2 - 2 = m by omega,
        dickson_add_two 2 (a - 1) (m + 2), dickson_add_two 2 (a - 1) m]
      ring

/-- For all `l, k : ℕ`, the top dendrimer polynomial `W_{l, l + 1}(X, k)` coincides with the
Geronimus polynomial `G_{l + 1}(X, k)`. -/
theorem dendrimerPoly_succ_eq_geronimusPoly (R : Type*) [CommRing R] (l k : ℕ) :
    dendrimerPoly R l k (l + 1) = geronimusPoly R (k : R) (l + 1) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [zero_add, dendrimerPoly_one, geronimusPoly_one]
  · rw [dendrimerPoly_succ R hl k, dendrimerPoly_eq_dickson R k le_rfl,
      dendrimerPoly_eq_dickson R k (Nat.sub_le l 1),
      geronimusPoly_eq_dickson_sub R (k : R) (by omega),
      show l + 1 - 2 = l - 1 by omega, show l + 1 = (l - 1) + 2 by omega,
      dickson_add_two 2 ((k : R) - 1) (l - 1), show l - 1 + 1 = l by omega, map_sub, map_one]
    ring

private lemma monic_and_natDegree_geronimusPoly (R : Type*) [CommRing R] (a : R) :
    ∀ j : ℕ, (geronimusPoly R a j).Monic ∧
      (∀ [Nontrivial R], (geronimusPoly R a j).natDegree = j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 => exact ⟨monic_one, fun {_} ↦ natDegree_one⟩
    | 1 => exact ⟨monic_X, fun {_} ↦ natDegree_X⟩
    | 2 =>
      rw [geronimusPoly_two]
      have hdeg [Nontrivial R] : (C a).natDegree < (X ^ 2 : R[X]).natDegree := by
        rw [natDegree_C, natDegree_X_pow]; omega
      constructor
      · rcases subsingleton_or_nontrivial R with _ | hnt
        · exact monic_of_subsingleton _
        · exact (monic_X_pow 2).sub_of_left (degree_lt_degree (@hdeg hnt))
      · intro _
        rw [natDegree_sub_eq_left_of_natDegree_lt hdeg, natDegree_X_pow]
    | m + 3 =>
      obtain ⟨h2m, h2d⟩ := ih (m + 2) (by omega)
      obtain ⟨_, h1d⟩ := ih (m + 1) (by omega)
      rw [geronimusPoly_add_three]
      have hdeg [Nontrivial R] :
          (C (a - 1) * geronimusPoly R a (m + 1)).natDegree <
            (X * geronimusPoly R a (m + 2)).natDegree := by
        rw [natDegree_X_mul h2m.ne_zero, h2d]
        exact ((natDegree_C_mul_le (a - 1) _).trans h1d.le).trans_lt (by omega)
      constructor
      · rcases subsingleton_or_nontrivial R with _ | hnt
        · exact monic_of_subsingleton _
        · exact (monic_X.mul h2m).sub_of_left (degree_lt_degree (@hdeg hnt))
      · intro _
        rw [natDegree_sub_eq_left_of_natDegree_lt hdeg, natDegree_X_mul h2m.ne_zero, h2d]

/-- Every Geronimus polynomial `geronimusPoly R a j` is monic. -/
theorem monic_geronimusPoly (R : Type*) [CommRing R] (a : R) (j : ℕ) :
    (geronimusPoly R a j).Monic :=
  (monic_and_natDegree_geronimusPoly R a j).1

/-- Over any nontrivial commutative ring `R`, `geronimusPoly R a j` has exact degree `j`. -/
theorem natDegree_geronimusPoly (R : Type*) [CommRing R] [Nontrivial R] (a : R) (j : ℕ) :
    (geronimusPoly R a j).natDegree = j :=
  (monic_and_natDegree_geronimusPoly R a j).2

/-- Over any nontrivial commutative ring `R`, `geronimusPoly R a j` is nonzero. -/
theorem geronimusPoly_ne_zero (R : Type*) [CommRing R] [Nontrivial R] (a : R) (j : ℕ) :
    geronimusPoly R a j ≠ 0 :=
  (monic_geronimusPoly R a j).ne_zero

private lemma parity_geronimusPoly (R : Type*) [CommRing R] (a : R) (j : ℕ) :
    (Even j → (geronimusPoly R a j).IsEven) ∧ (Odd j → (geronimusPoly R a j).IsOdd) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 => exact ⟨fun _ ↦ by rw [geronimusPoly_zero]; exact isEven_one, fun h ↦ absurd h (by simp)⟩
    | 1 => exact ⟨fun h ↦ absurd h (by simp), fun _ ↦ by rw [geronimusPoly_one]; exact isOdd_X⟩
    | 2 =>
      exact ⟨fun _ ↦ by
        rw [geronimusPoly_two]
        exact IsEven.sub (isEven_X_pow_of_even even_two) (isEven_C a), fun h ↦ absurd h (by simp)⟩
    | m + 3 =>
      rw [geronimusPoly_add_three]
      refine ⟨fun hm3 ↦ ?_, fun hm3 ↦ ?_⟩
      · have hm1 : Even (m + 1) :=
          (Nat.even_add.mp (show Even ((m + 1) + 2) by rwa [add_assoc])).mpr even_two
        exact ((ih (m + 2) (by omega)).2 (hm1.add_odd odd_one)).X_mul.sub
          ((isEven_C (a - 1)).mul ((ih (m + 1) (by omega)).1 hm1))
      · have hm1 : Odd (m + 1) := (Nat.even_or_odd (m + 1)).resolve_left fun he ↦
          Nat.not_even_iff_odd.mpr (show Odd ((m + 1) + 2) by rwa [add_assoc]) (he.add even_two)
        exact ((ih (m + 2) (by omega)).1 (hm1.add_odd odd_one)).X_mul.sub
          ((isEven_C (a - 1)).mul_isOdd ((ih (m + 1) (by omega)).2 hm1))

/-- For even `j`, `geronimusPoly R a j` is an even polynomial. -/
theorem isEven_geronimusPoly (R : Type*) [CommRing R] (a : R) {j : ℕ} (hj : Even j) :
    (geronimusPoly R a j).IsEven :=
  (parity_geronimusPoly R a j).1 hj

/-- For odd `j`, `geronimusPoly R a j` is an odd polynomial. -/
theorem isOdd_geronimusPoly (R : Type*) [CommRing R] (a : R) {j : ℕ} (hj : Odd j) :
    (geronimusPoly R a j).IsOdd :=
  (parity_geronimusPoly R a j).2 hj

end GeronimusPoly

section AbsRootsSum

/-- The sum `Ψ(p) = ∑_{x ∈ roots p} |x|` of the absolute values of all real roots of `p : ℝ[X]`
counted with multiplicity. -/
@[expose] noncomputable def absRootsSum (p : ℝ[X]) : ℝ :=
  (p.roots.map fun x : ℝ ↦ |x|).sum

/-- Definitional expansion of `absRootsSum`. -/
theorem absRootsSum_def (p : ℝ[X]) : absRootsSum p = (p.roots.map fun x : ℝ ↦ |x|).sum := rfl

/-- `absRootsSum p` is always nonnegative. -/
theorem absRootsSum_nonneg (p : ℝ[X]) : 0 ≤ absRootsSum p := by
  rw [absRootsSum_def]
  exact Multiset.sum_nonneg fun y hy ↦ by
    obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hy
    exact abs_nonneg x

/-- The root-absolute-value sum of `1 : ℝ[X]` is `0`. -/
@[simp]
theorem absRootsSum_one : absRootsSum (1 : ℝ[X]) = 0 := by
  simp [absRootsSum_def]

/-- The root-absolute-value sum of any constant polynomial `C a : ℝ[X]` is `0`. -/
@[simp]
theorem absRootsSum_C (a : ℝ) : absRootsSum (C a) = 0 := by
  simp [absRootsSum_def]

/-- The root-absolute-value sum of `X : ℝ[X]` is `0`. -/
@[simp]
theorem absRootsSum_X : absRootsSum (X : ℝ[X]) = 0 := by
  simp [absRootsSum_def]

/-- For nonzero real polynomials `p` and `q`, `absRootsSum` is additive under multiplication. -/
theorem absRootsSum_mul {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    absRootsSum (p * q) = absRootsSum p + absRootsSum q := by
  rw [absRootsSum_def, absRootsSum_def, absRootsSum_def,
    roots_mul (mul_ne_zero hp hq), Multiset.map_add, Multiset.sum_add]

/-- For any `p : ℝ[X]` and `n : ℕ`, `absRootsSum (p ^ n) = n * absRootsSum p`. -/
theorem absRootsSum_pow (p : ℝ[X]) (n : ℕ) : absRootsSum (p ^ n) = n * absRootsSum p := by
  rw [absRootsSum_def, absRootsSum_def, roots_pow, Multiset.map_nsmul, Multiset.sum_nsmul,
    nsmul_eq_mul]

/-- Over any `Finset` of nonzero real polynomials, `absRootsSum` turns products into sums. -/
theorem absRootsSum_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (hf : ∀ i ∈ s, f i ≠ 0) :
    absRootsSum (∏ i ∈ s, f i) = ∑ i ∈ s, absRootsSum (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      absRootsSum_mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

end AbsRootsSum

/-! ### 3. Energy Bridge and Concrete Witnesses -/

/-- The graph energy of any finite simple graph `G` equals the root-absolute-value sum
`absRootsSum (G.adjMatrix ℝ).charpoly` of its real adjacency characteristic polynomial. -/
theorem energy_eq_absRootsSum_charpoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.energy = absRootsSum (G.adjMatrix ℝ).charpoly := by
  rw [energy_def, absRootsSum_def, G.roots_charpoly_adjMatrix_real, Multiset.map_map]
  rfl

section DendrimerWitnesses

/-- Positive witness: the canonical claw dendrimer `dendrimer 1 3 _` satisfies `IsDendrimer`. -/
theorem isDendrimer_dendrimer_one_three :
    IsDendrimer (dendrimer_isTree 1 3 (by omega)) (dendrimerRoot 1 3 (by omega)) 1 3 :=
  isDendrimer_dendrimer 1 3 (by omega)

/-- The `3`-vertex path graph `pathGraph 3` is a finite tree. -/
theorem isTree_pathGraph_three : (pathGraph 3).IsTree :=
  ⟨connected_pathGraph_add_one 2, isAcyclic_hasse_of_linearOrder (Fin 3)⟩

/-- Positive witness on an external carrier: `pathGraph 3` rooted at its center vertex `1` is a
dendrimer of height `1` and degree `2`. -/
theorem isDendrimer_pathGraph_three_one :
    IsDendrimer isTree_pathGraph_three (1 : Fin 3) 1 2 := by
  rw [isDendrimer_iff_degree isTree_pathGraph_three (by omega : 1 ≤ 1)]
  refine ⟨by decide, fun v hv0 hv1 ↦ absurd hv0 (by omega), fun v hv ↦ ?_⟩
  fin_cases v
  · decide
  · exfalso; simp [vertexLength_self] at hv
  · decide

/-- Negative witness: `pathGraph 4` rooted at vertex `1` is not a dendrimer for any height `l`
and internal degree `k`, since vertices `0` and `2` both lie at depth `1` (strictly below `l ≥ 2`
because `vertexLength 1 3 = 2`), yet have `0` and `1` children respectively. -/
theorem not_isDendrimer_pathGraph_four_one (l k : ℕ) :
    ¬ IsDendrimer isTree_pathGraph_four (1 : Fin 4) l k := by
  intro hden
  have hlen0 : (pathGraph 4).vertexLength 1 0 = 1 := by
    rw [vertexLength_def]; exact dist_eq_one_iff_adj.mpr (by simp [pathGraph_adj])
  have hlen2 : (pathGraph 4).vertexLength 1 2 = 1 := by
    rw [vertexLength_def]; exact dist_eq_one_iff_adj.mpr (by simp [pathGraph_adj])
  have hlen3 : (pathGraph 4).vertexLength 1 3 = 2 := by
    have h12 : (pathGraph 4).Adj 1 2 := by simp [pathGraph_adj]
    have h23 : (pathGraph 4).Adj 2 3 := by simp [pathGraph_adj]
    have hnot13 : ¬ (pathGraph 4).Adj 1 3 := by simp [pathGraph_adj]
    have hne13 : (1 : Fin 4) ≠ 3 := by decide
    have hle : (pathGraph 4).dist 1 3 ≤ 2 :=
      dist_le (Walk.cons h12 (Walk.cons h23 Walk.nil))
    have hge : 2 ≤ (pathGraph 4).dist 1 3 := by
      by_contra hlt
      rcases show (pathGraph 4).dist 1 3 = 0 ∨ (pathGraph 4).dist 1 3 = 1 by omega with h | h
      · exact hne13 ((connected_pathGraph_add_one 3).dist_eq_zero_iff.mp h)
      · exact hnot13 (dist_eq_one_iff_adj.mp h)
    rw [vertexLength_def]; omega
  have hl2 : 2 ≤ l := hlen3 ▸ hden.1 3
  have hch0 : isTree_pathGraph_four.children (1 : Fin 4) 0 = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro w hw
    have hadj : (pathGraph 4).Adj 0 w := hw.adj
    exact hw.ne_root (by fin_cases w <;> simp [pathGraph_adj] at hadj ⊢)
  have hch2 : isTree_pathGraph_four.children (1 : Fin 4) 2 = {3} := by
    ext w
    rw [IsTree.mem_children_iff, IsTree.isChild_iff_adj_and_dist_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hadj, hdist⟩
      fin_cases w <;> simp [pathGraph_adj] at hadj
      · simp only [Fin.reduceFinMk, ← vertexLength_def, vertexLength_self] at hdist
        omega
      · rfl
    · rintro rfl
      refine ⟨by simp [pathGraph_adj], ?_⟩
      rw [← vertexLength_def, ← vertexLength_def, hlen2, hlen3]
  have hk0 := (hden.2.2 0 (by omega) (by omega)).2
  have hk2 := (hden.2.2 2 (by omega) (by omega)).2
  rw [hch0, Set.ncard_empty] at hk0
  rw [hch2, Set.ncard_singleton] at hk2
  omega

end DendrimerWitnesses

section DendrimerPolyWitnesses

/-- Concrete closed form of `dendrimerPoly R 2 k 3` over any commutative ring `R`:
`X ^ 3 - C (2 * (k : R) - 1) * X`. -/
theorem dendrimerPoly_two_three (R : Type*) [CommRing R] (k : ℕ) :
    dendrimerPoly R 2 k 3 = X ^ 3 - C (2 * (k : R) - 1) * X := by
  rw [dendrimerPoly_succ R (by omega : 1 ≤ 2) k, dendrimerPoly_add_two_of_le R k (by omega),
    dendrimerPoly_one, dendrimerPoly_zero]
  simp only [map_sub, map_mul, map_ofNat, map_one]
  ring

/-- Concrete closed form of `dendrimerPoly R 3 k 4` over any commutative ring `R`:
`X ^ 4 - C (3 * (k : R) - 2) * X ^ 2 + C ((k : R) * ((k : R) - 1))`. -/
theorem dendrimerPoly_three_four (R : Type*) [CommRing R] (k : ℕ) :
    dendrimerPoly R 3 k 4 =
      X ^ 4 - C (3 * (k : R) - 2) * X ^ 2 + C ((k : R) * ((k : R) - 1)) := by
  rw [dendrimerPoly_succ R (by omega : 1 ≤ 3) k,
    dendrimerPoly_add_two_of_le R k (by omega : 1 + 2 ≤ 3),
    dendrimerPoly_add_two_of_le R k (by omega : 0 + 2 ≤ 3),
    dendrimerPoly_one, dendrimerPoly_zero]
  simp only [map_sub, map_mul, map_ofNat, map_one]
  ring

/-- Concrete closed form `G_3(X, a) = X ^ 3 - C (2 * a - 1) * X` over any commutative ring `R`.
-/
theorem geronimusPoly_three (R : Type*) [CommRing R] (a : R) :
    geronimusPoly R a 3 = X ^ 3 - C (2 * a - 1) * X := by
  rw [geronimusPoly_add_three, geronimusPoly_two, geronimusPoly_one]
  simp only [map_sub, map_mul, map_ofNat, map_one]
  ring

/-- Concrete closed form `G_4(X, a) = X ^ 4 - C (3 * a - 2) * X ^ 2 + C (a * (a - 1))` over any
commutative ring `R`. -/
theorem geronimusPoly_four (R : Type*) [CommRing R] (a : R) :
    geronimusPoly R a 4 = X ^ 4 - C (3 * a - 2) * X ^ 2 + C (a * (a - 1)) := by
  rw [geronimusPoly_add_three, geronimusPoly_three, geronimusPoly_two]
  simp only [map_sub, map_mul, map_ofNat, map_one]
  ring

/-- Concrete `absRootsSum` evaluation: `absRootsSum (geronimusPoly ℝ 4 2) = 4` (since
`G_2(X, 4) = X ^ 2 - 4 = (X - 2) * (X + 2)`). -/
theorem absRootsSum_geronimusPoly_two_four : absRootsSum (geronimusPoly ℝ 4 2) = 4 := by
  have hfac : geronimusPoly ℝ 4 2 = (X - C (2 : ℝ)) * (X + C (2 : ℝ)) := by
    rw [geronimusPoly_two, show (4 : ℝ) = 2 ^ 2 by norm_num, map_pow]
    ring
  have hne1 : (X - C (2 : ℝ)) ≠ 0 := X_sub_C_ne_zero 2
  have hne2 : (X + C (2 : ℝ)) ≠ 0 := by simpa using X_sub_C_ne_zero (-2 : ℝ)
  rw [hfac, absRootsSum_mul hne1 hne2, absRootsSum_def, absRootsSum_def,
    roots_X_sub_C, roots_X_add_C]
  norm_num

end DendrimerPolyWitnesses

end Papers.arxiv_2210_08337
