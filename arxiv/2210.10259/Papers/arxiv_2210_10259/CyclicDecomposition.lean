module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Enrico Celestino Colón, John Urschel, "Hamilton Powers of Eulerian Digraphs",
   arXiv:2210.10259, https://arxiv.org/abs/2210.10259, DOI: https://doi.org/10.37236/11905.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Combinatorics.Digraph.MinimallyEulerian
public import PaperLib.Combinatorics.Digraph.Power

import PaperLib.Combinatorics.HypergraphRegularity.AbsorbingHamiltonicity

/-!
# Cyclic Dipath Decompositions of Finite Digraphs

This module defines cyclic edge-disjoint directed-path decompositions of a finite digraph `D`
together with their descending-sorted path-length profiles and lexicographic minimality predicate,
providing the shared carrier and bridge to `Digraph.powerGraph` used in the proof of the main
decomposition theorem (`arXiv:2210.10259`, Section 2):

1. **Cyclic index successor/predecessor (`cyclicNext`, `cyclicPrev`, `cyclicNextEquiv`)**:
   modular shift `i ↦ (i + 1) mod n` on `Fin n`, with fixed-point freeness for `1 < n`.
2. **Cyclic dipath decomposition (`CyclicDipathDecomposition`)**:
   a vertex ordering `order : Fin (Fintype.card V) ≃ V` paired with pairwise arrow-disjoint simple
   directed paths `path i` from `order i` to `order (cyclicNext i)` covering every arc of `D`.
3. **Sorted length profile and lexicographic minimality (`sortedLengths`, `IsLexMinimal`)** and
   the bridge `CyclicDipathDecomposition.hasDirectedHamiltonCycle_powerGraph` producing a
   directed Hamilton cycle in `D.powerGraph k` whenever all paths have length at most `k`, plus an
   explicit witness on `Digraph.directedCycle 3`.

## Main declarations

- `cyclicNext`, `cyclicNext_def`, `cyclicNext_val`, `cyclicPrev`, `cyclicPrev_def`,
  `cyclicPrev_val`, `cyclicNext_cyclicPrev`, `cyclicPrev_cyclicNext`, `cyclicNextEquiv`,
  `cyclicNext_ne_self`
- `CyclicDipathDecomposition`, `CyclicDipathDecomposition.lengthList`,
  `CyclicDipathDecomposition.sortedLengths`, `CyclicDipathDecomposition.IsLexMinimal`,
  `CyclicDipathDecomposition.isLexMinimal_iff`
- `CyclicDipathDecomposition.length_pos`, `CyclicDipathDecomposition.length_le_card_sub_one`,
  `CyclicDipathDecomposition.sum_length_eq_arcCount`,
  `CyclicDipathDecomposition.hasDirectedHamiltonCycle_powerGraph`,
  `cyclicDipathDecompositionDirectedCycle3`

## Source correspondence

- `main.tex` (`arXiv:2210.10259`):
  -  (cyclic `n`-dipath edge-disjoint decomposition and lexicographic
    minimality setup, lines 147–154): `CyclicDipathDecomposition`,
    `CyclicDipathDecomposition.sortedLengths`, `CyclicDipathDecomposition.IsLexMinimal`,
    `CyclicDipathDecomposition.hasDirectedHamiltonCycle_powerGraph`.

## Formalization Notes

None. All results in this module are proved under standard Lean axioms.
-/

public section

open Finset Function

namespace Papers.arxiv_2210_10259

section CyclicIndex

/-- Cyclic successor `(i + 1) mod n` on `Fin n`. -/
def cyclicNext {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩

/-- Definitional unfolding of `cyclicNext`. -/
lemma cyclicNext_def {n : ℕ} (i : Fin n) :
    cyclicNext i = ⟨(i.val + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩ := by rfl

/-- Underlying value of `cyclicNext i`. -/
@[simp] theorem cyclicNext_val {n : ℕ} (i : Fin n) :
    (cyclicNext i).val = (i.val + 1) % n := by rfl

/-- Cyclic predecessor `(i + n - 1) mod n` on `Fin n`. -/
def cyclicPrev {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (Fin.pos i)⟩

/-- Definitional unfolding of `cyclicPrev`. -/
lemma cyclicPrev_def {n : ℕ} (i : Fin n) :
    cyclicPrev i = ⟨(i.val + n - 1) % n, Nat.mod_lt _ (Fin.pos i)⟩ := by rfl

/-- Underlying value of `cyclicPrev i`. -/
@[simp] theorem cyclicPrev_val {n : ℕ} (i : Fin n) :
    (cyclicPrev i).val = (i.val + n - 1) % n := by rfl

/-- `cyclicNext` is right-inverse to `cyclicPrev`. -/
@[simp] theorem cyclicNext_cyclicPrev {n : ℕ} (i : Fin n) :
    cyclicNext (cyclicPrev i) = i := by
  have hi := i.isLt
  ext
  simp only [cyclicNext_val, cyclicPrev_val]
  by_cases h0 : i.val = 0
  · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n),
      show n - 1 + 1 = n by omega, Nat.mod_self]
  · rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : i.val - 1 < n),
      show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]

/-- `cyclicPrev` is left-inverse to `cyclicNext`. -/
@[simp] theorem cyclicPrev_cyclicNext {n : ℕ} (i : Fin n) :
    cyclicPrev (cyclicNext i) = i := by
  have hi := i.isLt
  ext
  simp only [cyclicPrev_val, cyclicNext_val]
  by_cases hlast : i.val + 1 = n
  · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < n),
      show i.val + 1 + n - 1 = i.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

/-- Cyclic successor on `Fin n` as a permutation. -/
def cyclicNextEquiv (n : ℕ) : Fin n ≃ Fin n where
  toFun := cyclicNext
  invFun := cyclicPrev
  left_inv := cyclicPrev_cyclicNext
  right_inv := cyclicNext_cyclicPrev

@[simp] theorem cyclicNextEquiv_apply {n : ℕ} (i : Fin n) :
    cyclicNextEquiv n i = cyclicNext i := by rfl

@[simp] theorem cyclicNextEquiv_symm_apply {n : ℕ} (i : Fin n) :
    (cyclicNextEquiv n).symm i = cyclicPrev i := by rfl

/-- For `1 < n`, `cyclicNext i` is never equal to `i`. -/
theorem cyclicNext_ne_self {n : ℕ} (hn : 1 < n) (i : Fin n) :
    cyclicNext i ≠ i := by
  intro hEq
  have hv : (i.val + 1) % n = i.val := congrArg Fin.val hEq
  have hi := i.isLt
  by_cases hlast : i.val + 1 = n
  · rw [hlast, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < n)] at hv; omega

end CyclicIndex

section Decomposition

/-- An `n`-dipath arc-disjoint cyclic decomposition of a finite digraph `D`: an ordering
`order : Fin (Fintype.card V) ≃ V` together with pairwise arrow-disjoint simple directed paths
`path i` from `order i` to `order (cyclicNext i)` partitioning the arcs of `D`. -/
structure CyclicDipathDecomposition {V : Type*} [Fintype V] (D : Digraph V) where
  /-- Bijective vertex ordering `v_0, ..., v_{n-1}` of `V`. -/
  order : Fin (Fintype.card V) ≃ V
  /-- Directed walk `P_i` from `v_i` to `v_{(i+1) mod n}`. -/
  path : ∀ i : Fin (Fintype.card V),
    TauCeti.ArrowWalk D.AdjHom (order i) (order (cyclicNext i))
  /-- Every `P_i` is a simple directed path (`Nodup` vertices). -/
  isPath : ∀ i : Fin (Fintype.card V), (path i).IsPath
  /-- Distinct `P_i` and `P_j` traverse disjoint sets of arrows. -/
  pairwise_disjoint : Pairwise fun i j ↦ (path i).arrows.Disjoint (path j).arrows
  /-- Every arrow of `D` belongs to some `P_i`. -/
  mem_arrows : ∀ a : Σ x y, D.AdjHom x y, ∃ i : Fin (Fintype.card V), a ∈ (path i).arrows

namespace CyclicDipathDecomposition

variable {V : Type*} [Fintype V] {D : Digraph V}

/-- Every path in a cyclic dipath decomposition has duplicate-free vertices. -/
theorem nodup_vertices (d : CyclicDipathDecomposition D) (i : Fin (Fintype.card V)) :
    (d.path i).vertices.Nodup :=
  (TauCeti.ArrowWalk.isPath_def (d.path i)).mp (d.isPath i)

/-- Every path in a cyclic dipath decomposition has duplicate-free arrows. -/
theorem nodup_arrows (d : CyclicDipathDecomposition D) (i : Fin (Fintype.card V)) :
    (d.path i).arrows.Nodup :=
  (d.isPath i).nodup_arrows

/-- When `1 < Fintype.card V`, each path `d.path i` has distinct endpoints. -/
theorem order_ne_cyclicNext (d : CyclicDipathDecomposition D) (hn : 1 < Fintype.card V)
    (i : Fin (Fintype.card V)) :
    d.order i ≠ d.order (cyclicNext i) :=
  fun hEq ↦ cyclicNext_ne_self hn i (d.order.injective hEq.symm)

/-- When `1 < Fintype.card V`, every path `d.path i` has positive length. -/
theorem length_pos (d : CyclicDipathDecomposition D) (hn : 1 < Fintype.card V)
    (i : Fin (Fintype.card V)) :
    0 < (d.path i).length :=
  Nat.pos_of_ne_zero fun h0 ↦
    d.order_ne_cyclicNext hn i
      (@Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ _ _ (d.path i) h0)

/-- The vertex list of `d.path i` has length `(d.path i).length + 1`. -/
theorem length_vertices (d : CyclicDipathDecomposition D) (i : Fin (Fintype.card V)) :
    (d.path i).vertices.length = (d.path i).length + 1 := by
  rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons, List.length_map,
    TauCeti.ArrowWalk.length_arrows]

/-- Every simple path `d.path i` has length at most `Fintype.card V - 1`. -/
theorem length_le_card_sub_one (d : CyclicDipathDecomposition D) (i : Fin (Fintype.card V)) :
    (d.path i).length ≤ Fintype.card V - 1 := by
  have h1 := (d.nodup_vertices i).length_le_card
  have h2 := d.length_vertices i
  omega

/-- Each arrow of `D` belongs to `d.path i` for a unique index `i`. -/
theorem eq_of_mem_arrows (d : CyclicDipathDecomposition D) {i j : Fin (Fintype.card V)}
    {a : Σ x y, D.AdjHom x y} (hi : a ∈ (d.path i).arrows) (hj : a ∈ (d.path j).arrows) :
    i = j := by
  by_contra hne
  exact d.pairwise_disjoint hne hi hj

/-- The sum of the lengths of all paths in `d` equals `D.arcCount`. -/
theorem sum_length_eq_arcCount (d : CyclicDipathDecomposition D) :
    ∑ i : Fin (Fintype.card V), (d.path i).length = D.arcCount := by
  classical
  let L : List (Σ x y, D.AdjHom x y) :=
    (List.finRange (Fintype.card V)).flatMap fun i ↦ (d.path i).arrows
  have hLnd : L.Nodup := by
    dsimp only [L]
    rw [List.nodup_flatMap]
    refine ⟨fun i _ ↦ d.nodup_arrows i, ?_⟩
    exact (List.nodup_finRange (Fintype.card V)).pairwise_of_forall_ne fun i _ j _ hne ↦
      d.pairwise_disjoint hne
  have hLuniv : L.toFinset = Finset.univ := by
    ext a
    simp only [L, List.mem_toFinset, List.mem_flatMap, List.mem_finRange, true_and,
      Finset.mem_univ, iff_true]
    exact d.mem_arrows a
  have hlen : L.length = ∑ i : Fin (Fintype.card V), (d.path i).length := by
    simp only [L, List.length_flatMap, TauCeti.ArrowWalk.length_arrows, Fin.sum_univ_def]
  calc
    ∑ i : Fin (Fintype.card V), (d.path i).length
        = L.length := hlen.symm
    _ = #L.toFinset := (List.toFinset_card_of_nodup hLnd).symm
    _ = #(Finset.univ : Finset (Σ u v, D.AdjHom u v)) := by rw [hLuniv]
    _ = Fintype.card (Σ u v, D.AdjHom u v) := Finset.card_univ
    _ = D.arcCount := by rw [Digraph.arcCount_eq_card_sigmaAdjHom, Nat.card_eq_fintype_card]

/-- Unsorted list of path lengths `[(d.path 0).length, ..., (d.path (n - 1)).length]`. -/
def lengthList (d : CyclicDipathDecomposition D) : List ℕ :=
  (List.finRange (Fintype.card V)).map fun i ↦ (d.path i).length

/-- Definitional unfolding of `lengthList`. -/
lemma lengthList_def (d : CyclicDipathDecomposition D) :
    d.lengthList = (List.finRange (Fintype.card V)).map fun i ↦ (d.path i).length := by rfl

/-- Non-increasing sorted list of path lengths of `d`. -/
def sortedLengths (d : CyclicDipathDecomposition D) : List ℕ :=
  d.lengthList.mergeSort (fun a b ↦ decide (b ≤ a))

/-- Definitional unfolding of `sortedLengths`. -/
lemma sortedLengths_def (d : CyclicDipathDecomposition D) :
    d.sortedLengths = d.lengthList.mergeSort (fun a b ↦ decide (b ≤ a)) := by rfl

/-- `sortedLengths` has length `Fintype.card V`. -/
@[simp] theorem length_sortedLengths (d : CyclicDipathDecomposition D) :
    d.sortedLengths.length = Fintype.card V := by
  rw [sortedLengths_def, List.length_mergeSort, lengthList_def, List.length_map,
    List.length_finRange]

/-- `sortedLengths` is a permutation of `lengthList`. -/
theorem sortedLengths_perm_lengthList (d : CyclicDipathDecomposition D) :
    List.Perm d.sortedLengths d.lengthList := by
  rw [sortedLengths_def]
  exact List.mergeSort_perm d.lengthList _

/-- `sortedLengths` is sorted in non-increasing order (`≥`). -/
theorem pairwise_ge_sortedLengths (d : CyclicDipathDecomposition D) :
    d.sortedLengths.Pairwise (· ≥ ·) := by
  rw [sortedLengths_def]
  have hp := List.pairwise_mergeSort (le := fun a b : ℕ ↦ decide (b ≤ a))
    (fun a b c h₁ h₂ ↦ decide_eq_true_eq.mpr ((decide_eq_true_eq.mp h₂).trans
      (decide_eq_true_eq.mp h₁)))
    (fun a b ↦ by simp [le_total]) d.lengthList
  exact hp.imp fun h ↦ decide_eq_true_eq.mp h

/-- A cyclic dipath decomposition `d` is lexicographically minimal if no cyclic dipath
decomposition of `D` has a strictly smaller `sortedLengths` under `List.Lex (· < ·)`. -/
def IsLexMinimal (d : CyclicDipathDecomposition D) : Prop :=
  ∀ d' : CyclicDipathDecomposition D, ¬ List.Lex (· < ·) d'.sortedLengths d.sortedLengths

/-- Characterization of `IsLexMinimal`. -/
@[simp] theorem isLexMinimal_iff (d : CyclicDipathDecomposition D) :
    d.IsLexMinimal ↔
      ∀ d' : CyclicDipathDecomposition D, ¬ List.Lex (· < ·) d'.sortedLengths d.sortedLengths := by
  rfl

/-- If every path in `d` has length at most `k` and `1 < Fintype.card V`, then `D.powerGraph k`
contains a directed Hamilton cycle following `d.order`. -/
theorem hasDirectedHamiltonCycle_powerGraph (d : CyclicDipathDecomposition D)
    (hn : 1 < Fintype.card V) {k : ℕ}
    (hk : ∀ i : Fin (Fintype.card V), (d.path i).length ≤ k) :
    (D.powerGraph k).HasDirectedHamiltonCycle := by
  let n := Fintype.card V
  have hne0 : NeZero n := ⟨by omega⟩
  have hfact : Fact (1 < n) := ⟨hn⟩
  let eZ : ZMod n ≃ Fin n :=
    { toFun := fun t ↦ ⟨ZMod.val t, ZMod.val_lt t⟩
      invFun := fun i ↦ (i.val : ZMod n)
      left_inv := fun t ↦ ZMod.natCast_zmod_val t
      right_inv := fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.isLt) }
  refine Digraph.hasDirectedHamiltonCycle_iff.mpr ⟨eZ.trans d.order, fun t ↦ ?_⟩
  simp only [Equiv.trans_apply, Digraph.powerGraph_adj]
  have hnext : eZ (t + 1) = cyclicNext (eZ t) := by
    ext
    change (t + 1).val = (t.val + 1) % n
    rw [ZMod.val_add t 1, ZMod.val_one]
  rw [hnext]
  refine ⟨d.order_ne_cyclicNext hn (eZ t), ?_⟩
  exact (Digraph.edist_le_length (d.path (eZ t))).trans (Nat.cast_le.mpr (hk (eZ t)))

end CyclicDipathDecomposition

/-- Explicit non-vacuity witness: the directed `3`-cycle decomposes into three unit-length
simple directed paths along the canonical vertex ordering. -/
def cyclicDipathDecompositionDirectedCycle3 :
    CyclicDipathDecomposition (Digraph.directedCycle 3) where
  order := finCongr (Fintype.card_fin 3)
  path i :=
    (TauCeti.ArrowWalk.nil (finCongr (Fintype.card_fin 3) i)).cons
      ⟨(Digraph.directedCycle_adj _ _).mpr rfl⟩
  isPath i := by
    let e := finCongr (Fintype.card_fin 3)
    have hne : e i ≠ e (cyclicNext i) :=
      fun h ↦ cyclicNext_ne_self (by decide) i (e.injective h.symm)
    rw [TauCeti.ArrowWalk.isPath_def]
    change [e i, e (cyclicNext i)].Nodup
    simpa using hne
  pairwise_disjoint i j hij a hai haj := by
    rw [TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil, List.nil_append,
      List.mem_singleton] at hai haj
    have hEq : (finCongr (Fintype.card_fin 3)) i = (finCongr (Fintype.card_fin 3)) j :=
      (Sigma.mk.inj_iff.mp (hai.symm.trans haj)).1
    exact hij ((finCongr (Fintype.card_fin 3)).injective hEq)
  mem_arrows := by
    rintro ⟨u, v, he⟩
    let e := finCongr (Fintype.card_fin 3)
    obtain ⟨i, rfl⟩ := e.surjective u
    have hv : v = e (cyclicNext i) := by
      ext
      have hadj := (Digraph.directedCycle_adj (e i) v).mp he.down
      simpa [e, cyclicNext_val] using hadj.symm
    subst hv
    refine ⟨i, ?_⟩
    rw [TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil, List.nil_append,
      List.mem_singleton]

end Decomposition

end Papers.arxiv_2210_10259
