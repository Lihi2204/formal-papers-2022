module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Lebedeva, Anton Petrunin, "Graph
   comparison meets Alexandrov", arXiv:2212.08016, https://arxiv.org/abs/2212.08016, DOI:
   https://doi.org/10.1134/S0037446623030102. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Equiv.Fintype

/-!
# Multipaths, Level Sequences, and Attached Path-Clique Graphs

This module develops the combinatorial graph families underlying the characterization of trivial
graph comparisons in Nina Lebedeva and Anton Petrunin, *"Graph comparison meets Alexandrov"*
(`arXiv:2212.08016v1`, `graph-alexandrov-en.tex`):

1. **Multipaths and integer level functions**: `Papers.arxiv_2212_08016.IsMultipathLevel`
characterizes graphs
   admitting a vertex level map `ℓ : V → ℤ` for which distinct vertices are adjacent if and only if
   their levels differ by at most `1`, together with clique fibers, affine level symmetries, a
   discrete intermediate-value property along walks, and the connected-graph predicate
   `Papers.arxiv_2212_08016.IsMultipath`.
2. **Canonical sequence multipaths and trivial comparison sequences**:
`Papers.arxiv_2212_08016.multipathOfSeq`
   realizes the multipath on `Σ i : Fin (m + 1), Fin (k i)` with `k i` vertices at level `i`,
   `Papers.arxiv_2212_08016.IsMultipathWithSeq` records isomorphism to `multipathOfSeq k` with
   positive level
   sizes, `Papers.arxiv_2212_08016.exists_isMultipathWithSeq_of_isMultipath` classifies every
   finite multipath
   by a positive level sequence, and `Papers.arxiv_2212_08016.IsTrivialMultipathSeq` encodes
   the interior
   unit-fiber conditions characterizing multipaths without $C_4$ or $T_3$ vertex-fusion minors.
3. **5-array attached path-clique graphs**: `Papers.arxiv_2212_08016.attachedPathCliqueGraph`
constructs the
   graph obtained from a path $P_\ell$ on `Fin (ℓ + 1)` and two complete graphs $K_{m_1}$,
   $K_{m_2}$ by attaching $k_1$ vertices of $K_{m_1}$ to `0` and $k_2$ vertices of $K_{m_2}$ to
   `Fin.last ℓ`, alongside `Papers.arxiv_2212_08016.attachedPathCliqueGraphOfFinsets`
   establishing invariance up
   to graph isomorphism with respect to the chosen $k_1$- and $k_2$-element subsets, parameter
   validity `Papers.arxiv_2212_08016.IsValidPathCliqueParams`, and the two-way equivalence
   between valid
   attached path-clique graphs and multipaths with trivial level sequences.

## Main declarations

* `Papers.arxiv_2212_08016.IsMultipathLevel`,
  `Papers.arxiv_2212_08016.IsMultipathLevel.exists_mem_support_eq_of_between`,
  `Papers.arxiv_2212_08016.IsMultipathLevel.isoOfEquiv`
* `Papers.arxiv_2212_08016.IsMultipath`, `Papers.arxiv_2212_08016.Iso.isMultipath_iff`,
  `Papers.arxiv_2212_08016.isMultipath_top`
* `Papers.arxiv_2212_08016.multipathOfSeq`,
  `Papers.arxiv_2212_08016.IsMultipathWithSeq`,
  `Papers.arxiv_2212_08016.exists_isMultipathWithSeq_of_isMultipath`,
  `Papers.arxiv_2212_08016.IsTrivialMultipathSeq`
* `Papers.arxiv_2212_08016.attachedPathCliqueGraph`,
  `Papers.arxiv_2212_08016.attachedPathCliqueGraphOfFinsets`,
  `Papers.arxiv_2212_08016.nonempty_iso_attachedPathCliqueGraphOfFinsets`,
  `Papers.arxiv_2212_08016.IsValidPathCliqueParams`
* `Papers.arxiv_2212_08016.isMultipath_attachedPathCliqueGraph`,
  `Papers.arxiv_2212_08016.exists_isTrivialMultipathSeq_attachedPathCliqueGraph`,
  `Papers.arxiv_2212_08016.exists_attachedPathCliqueGraph_iso_of_isTrivialMultipathSeq`

## Source correspondence

* `graph-alexandrov-en.tex` (`arXiv:2212.08016v1`):
  * Corollary and 5-array $(m_1, k_1, \ell, k_2, m_2)$ description (lines 188–200):
    `Papers.arxiv_2212_08016.attachedPathCliqueGraph`,
    `Papers.arxiv_2212_08016.attachedPathCliqueGraphOfFinsets`,
    `Papers.arxiv_2212_08016.IsValidPathCliqueParams`,
    `Papers.arxiv_2212_08016.exists_isTrivialMultipathSeq_attachedPathCliqueGraph`,
    `Papers.arxiv_2212_08016.exists_attachedPathCliqueGraph_iso_of_isTrivialMultipathSeq`.
  * Definition of multipaths, levels, and level sequences (lines 243–256):
    `Papers.arxiv_2212_08016.IsMultipathLevel`, `Papers.arxiv_2212_08016.IsMultipath`,
    `Papers.arxiv_2212_08016.multipathOfSeq`,
    `Papers.arxiv_2212_08016.IsMultipathWithSeq`,
    `Papers.arxiv_2212_08016.exists_isMultipathWithSeq_of_isMultipath`.
  * Proposition conditions , ,
     on multipath level sequences (lines 361–372):
    `Papers.arxiv_2212_08016.IsTrivialMultipathSeq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_08016

open SimpleGraph

/-! ### Multipaths and integer level functions -/

section MultipathLevel

/-- An integer-valued function `ℓ : V → ℤ` is a multipath level function for `G` if two distinct
vertices are adjacent precisely when their levels differ by at most `1`. -/
def IsMultipathLevel {V : Type*} (G : SimpleGraph V) (ℓ : V → ℤ) : Prop :=
  ∀ u v, u ≠ v → (G.Adj u v ↔ |ℓ u - ℓ v| ≤ 1)

/-- Explicit unfolding of `Papers.arxiv_2212_08016.IsMultipathLevel`. -/
theorem isMultipathLevel_def {V : Type*} (G : SimpleGraph V) (ℓ : V → ℤ) :
    (IsMultipathLevel G) ℓ ↔ ∀ u v, u ≠ v → (G.Adj u v ↔ |ℓ u - ℓ v| ≤ 1) := by
  rfl

@[simp, grind =]
theorem isMultipathLevel_iff {V : Type*} {G : SimpleGraph V} {ℓ : V → ℤ} :
    (IsMultipathLevel G) ℓ ↔ ∀ u v, u ≠ v → (G.Adj u v ↔ |ℓ u - ℓ v| ≤ 1) := by
  rfl

/-- Adjacent vertices in a graph with multipath level function `ℓ` have levels differing by at
most `1`. -/
theorem IsMultipathLevel.abs_sub_le_one_of_adj {V : Type*} {G : SimpleGraph V} {ℓ : V → ℤ}
    (hℓ : (IsMultipathLevel G) ℓ) {u v : V} (hadj : G.Adj u v) : |ℓ u - ℓ v| ≤ 1 :=
  (hℓ u v hadj.ne).mp hadj

/-- Distinct vertices whose levels under `ℓ` differ by at most `1` are adjacent. -/
theorem IsMultipathLevel.adj_of_abs_sub_le_one {V : Type*} {G : SimpleGraph V} {ℓ : V → ℤ}
    (hℓ : (IsMultipathLevel G) ℓ) {u v : V} (hne : u ≠ v) (hle : |ℓ u - ℓ v| ≤ 1) : G.Adj u v :=
  (hℓ u v hne).mpr hle

/-- Every level fiber `{v | ℓ v = z}` of a multipath level function forms a clique in `G`. -/
theorem IsMultipathLevel.isClique_fiber {V : Type*} {G : SimpleGraph V} {ℓ : V → ℤ}
    (hℓ : (IsMultipathLevel G) ℓ) (z : ℤ) : G.IsClique {v | ℓ v = z} := by
  intro u hu v hv hne
  apply hℓ.adj_of_abs_sub_le_one hne
  rw [Set.mem_ofPred_eq] at hu hv
  simp [hu, hv]

/-- Translating a multipath level function by an integer constant preserves `IsMultipathLevel`. -/
theorem IsMultipathLevel.add_const {V : Type*} {G : SimpleGraph V} {ℓ : V → ℤ}
    (hℓ : (IsMultipathLevel G) ℓ) (c : ℤ) : (IsMultipathLevel G) (fun v ↦ ℓ v + c) := by
  intro u v hne
  rw [hℓ u v hne, add_sub_add_right_eq_sub]

/-- Negating a multipath level function preserves `IsMultipathLevel`. -/
theorem IsMultipathLevel.neg {V : Type*} {G : SimpleGraph V} {ℓ : V → ℤ}
    (hℓ : (IsMultipathLevel G) ℓ) : (IsMultipathLevel G) (fun v ↦ -ℓ v) := by
  intro u v hne
  rw [hℓ u v hne, ← neg_sub', abs_neg]

/-- Pulling back a multipath level function along a graph isomorphism preserves
`IsMultipathLevel`. -/
theorem IsMultipathLevel.comp_iso {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {ℓ' : V' → ℤ} (hℓ' : (IsMultipathLevel G') ℓ') (e : G ≃g G') :
    (IsMultipathLevel G) (fun v ↦ ℓ' (e v)) := by
  intro u v hne
  rw [← e.map_adj_iff, hℓ' (e u) (e v) (e.injective.ne hne)]

/-- An equivalence of vertex types that shifts a multipath level function by a fixed integer
constant `c` upgrades to a graph isomorphism. -/
def IsMultipathLevel.isoOfEquiv {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {ℓ₁ : V₁ → ℤ} {ℓ₂ : V₂ → ℤ} (hℓ₁ : (IsMultipathLevel G₁) ℓ₁)
    (hℓ₂ : (IsMultipathLevel G₂) ℓ₂) (e : V₁ ≃ V₂) {c : ℤ}
    (he : ∀ v, ℓ₂ (e v) = ℓ₁ v + c) : G₁ ≃g G₂ where
  toEquiv := e
  map_rel_iff' := by
    intro u v
    by_cases hne : u = v
    · subst hne; simp
    · rw [hℓ₂ (e u) (e v) (e.injective.ne hne), hℓ₁ u v hne, he u, he v, add_sub_add_right_eq_sub]

@[simp, grind =]
theorem IsMultipathLevel.isoOfEquiv_apply {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {ℓ₁ : V₁ → ℤ} {ℓ₂ : V₂ → ℤ} (hℓ₁ : (IsMultipathLevel G₁) ℓ₁)
    (hℓ₂ : (IsMultipathLevel G₂) ℓ₂) (e : V₁ ≃ V₂) {c : ℤ}
    (he : ∀ v, ℓ₂ (e v) = ℓ₁ v + c) (v : V₁) :
    hℓ₁.isoOfEquiv hℓ₂ e he v = e v := by
  rfl

@[simp, grind =]
theorem IsMultipathLevel.isoOfEquiv_symm_apply {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {ℓ₁ : V₁ → ℤ} {ℓ₂ : V₂ → ℤ} (hℓ₁ : (IsMultipathLevel G₁) ℓ₁)
    (hℓ₂ : (IsMultipathLevel G₂) ℓ₂) (e : V₁ ≃ V₂) {c : ℤ}
    (he : ∀ v, ℓ₂ (e v) = ℓ₁ v + c) (w : V₂) :
    (hℓ₁.isoOfEquiv hℓ₂ e he).symm w = e.symm w := by
  rfl

/-- Discrete intermediate-value theorem for multipath level functions: every walk visits at least
one vertex of each integer level between the levels of its endpoints. -/
theorem IsMultipathLevel.exists_mem_support_eq_of_between {V : Type*} {G : SimpleGraph V}
    {ℓ : V → ℤ} (hℓ : (IsMultipathLevel G) ℓ) {u v : V} (p : G.Walk u v) {z : ℤ}
    (hmin : min (ℓ u) (ℓ v) ≤ z) (hmax : z ≤ max (ℓ u) (ℓ v)) :
    ∃ w ∈ p.support, ℓ w = z := by
  induction p with
  | @nil u =>
    refine ⟨u, by simp, ?_⟩
    simp only [min_self, max_self] at hmin hmax
    omega
  | @cons u u' v hadj q ih =>
    by_cases huz : ℓ u = z
    · exact ⟨u, Walk.start_mem_support (Walk.cons hadj q), huz⟩
    · have hstep : -1 ≤ ℓ u - ℓ u' ∧ ℓ u - ℓ u' ≤ 1 := abs_le.mp (hℓ.abs_sub_le_one_of_adj hadj)
      have hmin' : min (ℓ u') (ℓ v) ≤ z := by
        rw [min_le_iff] at hmin ⊢
        omega
      have hmax' : z ≤ max (ℓ u') (ℓ v) := by
        rw [le_max_iff] at hmax ⊢
        omega
      obtain ⟨w, hw, hwz⟩ := ih hmin' hmax'
      exact ⟨w, List.mem_cons_of_mem _ hw, hwz⟩

/-- A simple graph is a multipath if it is connected and admits an integer multipath level
function. -/
def IsMultipath {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∃ ℓ : V → ℤ, (IsMultipathLevel G) ℓ

/-- Explicit unfolding of `Papers.arxiv_2212_08016.IsMultipath`. -/
theorem isMultipath_def {V : Type*} (G : SimpleGraph V) :
    (IsMultipath G) ↔ G.Connected ∧ ∃ ℓ : V → ℤ, (IsMultipathLevel G) ℓ := by
  rfl

@[simp, grind =]
theorem isMultipath_iff {V : Type*} {G : SimpleGraph V} :
    (IsMultipath G) ↔ G.Connected ∧ ∃ ℓ : V → ℤ, (IsMultipathLevel G) ℓ := by
  rfl

/-- Every multipath is connected. -/
theorem IsMultipath.connected {V : Type*} {G : SimpleGraph V} (h : (IsMultipath G)) : G.Connected :=
  h.1

/-- Graph isomorphisms preserve the multipath property. -/
theorem Iso.isMultipath_iff {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') : (IsMultipath G) ↔ (IsMultipath G') := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hconn, ℓ, hℓ⟩
    exact ⟨e.connected_iff.mp hconn, _, hℓ.comp_iso e.symm⟩
  · rintro ⟨hconn, ℓ', hℓ'⟩
    exact ⟨e.connected_iff.mpr hconn, _, hℓ'.comp_iso e⟩

/-- Every complete graph on a nonempty vertex type is a multipath (with constant level `0`). -/
theorem isMultipath_top {V : Type*} [Nonempty V] : (IsMultipath (⊤ : SimpleGraph V)) := by
  refine ⟨connected_top, fun _ ↦ 0, fun u v hne ↦ ?_⟩
  simp [hne]

end MultipathLevel

/-! ### Canonical sequence multipaths and level-sequence characterization -/

section MultipathOfSeq

/-- If two finite graphs carry multipath level functions whose shifted level fibers have equal
cardinalities at every integer level, then the graphs are isomorphic. -/
private lemma nonempty_iso_of_card_fiber_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {ℓ₁ : V₁ → ℤ} {ℓ₂ : V₂ → ℤ}
    (hℓ₁ : (IsMultipathLevel G₁) ℓ₁) (hℓ₂ : (IsMultipathLevel G₂) ℓ₂) (c : ℤ)
    (hcard : ∀ z : ℤ, Fintype.card {v : V₁ // ℓ₁ v = z} = Fintype.card {w : V₂ // ℓ₂ w = z + c}) :
    Nonempty (G₁ ≃g G₂) := by
  let e₁ : V₁ ≃ Σ z : ℤ, {v : V₁ // ℓ₁ v = z} := (Equiv.sigmaFiberEquiv ℓ₁).symm
  let e₂ : (Σ z : ℤ, {v : V₁ // ℓ₁ v = z}) ≃ (Σ z : ℤ, {w : V₂ // ℓ₂ w = z + c}) :=
    Equiv.sigmaCongrRight (fun z ↦ Fintype.equivOfCardEq (hcard z))
  let e₃ : (Σ z : ℤ, {w : V₂ // ℓ₂ w = z + c}) ≃ V₂ :=
    { toFun := fun x ↦ x.2.1
      invFun := fun w ↦ ⟨ℓ₂ w - c, ⟨w, by omega⟩⟩
      left_inv := fun ⟨z, ⟨w, hw⟩⟩ ↦ by
        have hz : ℓ₂ w - c = z := by omega
        cases hz
        rfl
      right_inv := fun _ ↦ rfl }
  exact ⟨hℓ₁.isoOfEquiv hℓ₂ ((e₁.trans e₂).trans e₃)
    (fun v ↦ (Fintype.equivOfCardEq (hcard (ℓ₁ v)) ⟨v, rfl⟩).2)⟩

/-- If all vertices of `G` have multipath levels differing pairwise by at most `1`, then `G` is the
complete graph `⊤`. -/
private lemma eq_top_of_isMultipathLevel_of_abs_sub_le_one {V : Type*} {G : SimpleGraph V}
    {ℓ : V → ℤ} (hℓ : (IsMultipathLevel G) ℓ) (hbdd : ∀ u v, |ℓ u - ℓ v| ≤ 1) :
    G = ⊤ := by
  ext u v
  simp only [top_adj]
  exact ⟨Adj.ne, fun hne ↦ hℓ.adj_of_abs_sub_le_one hne (hbdd u v)⟩

/-- The canonical multipath associated with a level-size sequence `k : Fin (m + 1) → ℕ`, having
`k i` vertices at integer level `i` and joining distinct vertices whose levels differ by at
most `1`. -/
def multipathOfSeq {m : ℕ} (k : Fin (m + 1) → ℕ) :
    SimpleGraph (Σ i : Fin (m + 1), Fin (k i)) where
  Adj a b := a ≠ b ∧ |(a.1.val : ℤ) - (b.1.val : ℤ)| ≤ 1
  symm := ⟨fun _ _ ⟨hne, hle⟩ ↦ ⟨hne.symm, by rwa [abs_sub_comm]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Explicit characterization of `Papers.arxiv_2212_08016.multipathOfSeq` via
`SimpleGraph.fromRel`. -/
theorem multipathOfSeq_def {m : ℕ} (k : Fin (m + 1) → ℕ) :
    multipathOfSeq k =
      SimpleGraph.fromRel (fun a b : Σ i : Fin (m + 1), Fin (k i) ↦
        |(a.1.val : ℤ) - (b.1.val : ℤ)| ≤ 1) := by
  ext a b
  simp [multipathOfSeq, abs_sub_comm]

@[simp, grind =]
theorem multipathOfSeq_adj {m : ℕ} {k : Fin (m + 1) → ℕ}
    {a b : Σ i : Fin (m + 1), Fin (k i)} :
    (multipathOfSeq k).Adj a b ↔ a ≠ b ∧ |(a.1.val : ℤ) - (b.1.val : ℤ)| ≤ 1 := by
  rfl

/-- Adjacency in `Papers.arxiv_2212_08016.multipathOfSeq k` is decidable. -/
instance instDecidableRelMultipathOfSeqAdj {m : ℕ} (k : Fin (m + 1) → ℕ) :
    DecidableRel (multipathOfSeq k).Adj :=
  fun _ _ ↦ decidable_of_iff' _ multipathOfSeq_adj

/-- The first-projection level function `a ↦ (a.1.val : ℤ)` is a multipath level function on
`Papers.arxiv_2212_08016.multipathOfSeq k`. -/
theorem isMultipathLevel_multipathOfSeq {m : ℕ} (k : Fin (m + 1) → ℕ) :
    (IsMultipathLevel (multipathOfSeq k)) (fun a ↦ (a.1.val : ℤ)) := by
  intro a b hne
  simp [hne]

/-- When every level size `k i` is positive, `Papers.arxiv_2212_08016.multipathOfSeq k` is
connected. -/
theorem connected_multipathOfSeq {m : ℕ} {k : Fin (m + 1) → ℕ} (hk : ∀ i, 0 < k i) :
    (multipathOfSeq k).Connected := by
  rw [connected_iff_exists_forall_reachable]
  let base : Fin (m + 1) → Σ i : Fin (m + 1), Fin (k i) := fun i ↦ ⟨i, ⟨0, hk i⟩⟩
  have hbase : ∀ (n : ℕ) (hn : n < m + 1),
      (multipathOfSeq k).Reachable (base 0) (base ⟨n, hn⟩) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact Reachable.refl _
    | succ n ih =>
      intro hn
      have hn' : n < m + 1 := Nat.lt_of_succ_lt hn
      refine (ih hn').trans (Adj.reachable ?_)
      rw [multipathOfSeq_adj]
      refine ⟨fun h ↦ ?_, ?_⟩
      · have hval := congrArg (fun x : Σ i : Fin (m + 1), Fin (k i) ↦ x.1.val) h
        dsimp [base] at hval
        omega
      · dsimp [base]
        rw [abs_le]
        omega
  refine ⟨base 0, fun ⟨i, j⟩ ↦ (hbase i.val i.isLt).trans ?_⟩
  by_cases h : base i = ⟨i, j⟩
  · rw [h]
  · refine Adj.reachable ?_
    rw [multipathOfSeq_adj]
    exact ⟨h, by simp [base]⟩

/-- When every level size `k i` is positive, `Papers.arxiv_2212_08016.multipathOfSeq k` is
a multipath. -/
theorem isMultipath_multipathOfSeq {m : ℕ} {k : Fin (m + 1) → ℕ} (hk : ∀ i, 0 < k i) :
    (IsMultipath (multipathOfSeq k)) :=
  ⟨connected_multipathOfSeq hk, _, isMultipathLevel_multipathOfSeq k⟩

/-- Fiber cardinality of the canonical level function on
`Papers.arxiv_2212_08016.multipathOfSeq k`. -/
private lemma card_fiber_multipathOfSeq {m : ℕ} (k : Fin (m + 1) → ℕ) (z : ℤ) :
    Fintype.card {a : Σ i : Fin (m + 1), Fin (k i) // (a.1.val : ℤ) = z} =
      if h : 0 ≤ z ∧ z ≤ (m : ℤ) then k ⟨z.toNat, by omega⟩ else 0 := by
  split_ifs with h
  · let i₀ : Fin (m + 1) := ⟨z.toNat, by omega⟩
    have heq : {a : Σ i : Fin (m + 1), Fin (k i) // (a.1.val : ℤ) = z} ≃ Fin (k i₀) :=
      { toFun := fun ⟨⟨i, j⟩, hi⟩ ↦
          Fin.cast (congrArg k (Fin.ext (by dsimp [i₀] at hi ⊢; omega))) j
        invFun := fun j ↦ ⟨⟨i₀, j⟩, by dsimp [i₀]; omega⟩
        left_inv := fun ⟨⟨i, j⟩, hi⟩ ↦ by
          have hii : i = i₀ := Fin.ext (by dsimp [i₀] at hi ⊢; omega)
          subst hii
          rfl
        right_inv := fun _ ↦ rfl }
    simpa [i₀] using Fintype.card_congr heq
  · rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨⟨i, _⟩, hi⟩ ↦ h ⟨by omega, by omega⟩⟩

/-- A graph `G` is a multipath with level-size sequence `k : Fin (m + 1) → ℕ` if every `k i` is
positive and `G` is isomorphic to `Papers.arxiv_2212_08016.multipathOfSeq k`. -/
def IsMultipathWithSeq {V : Type*} (G : SimpleGraph V) {m : ℕ} (k : Fin (m + 1) → ℕ) : Prop :=
  (∀ i, 0 < k i) ∧ Nonempty (G ≃g multipathOfSeq k)

/-- Explicit unfolding of `Papers.arxiv_2212_08016.IsMultipathWithSeq`. -/
theorem isMultipathWithSeq_def {V : Type*} (G : SimpleGraph V) {m : ℕ} (k : Fin (m + 1) → ℕ) :
    (IsMultipathWithSeq G) k ↔ (∀ i, 0 < k i) ∧ Nonempty (G ≃g multipathOfSeq k) := by
  rfl

@[simp, grind =]
theorem isMultipathWithSeq_iff {V : Type*} {G : SimpleGraph V} {m : ℕ} {k : Fin (m + 1) → ℕ} :
    (IsMultipathWithSeq G) k ↔ (∀ i, 0 < k i) ∧ Nonempty (G ≃g multipathOfSeq k) := by
  rfl

/-- Any graph admitting a positive multipath level sequence is a multipath. -/
theorem IsMultipathWithSeq.isMultipath {V : Type*} {G : SimpleGraph V} {m : ℕ}
    {k : Fin (m + 1) → ℕ} (h : (IsMultipathWithSeq G) k) : (IsMultipath G) := by
  obtain ⟨hk, ⟨e⟩⟩ := h
  exact (Iso.isMultipath_iff e).mpr (isMultipath_multipathOfSeq hk)

/-- Graph isomorphisms preserve `Papers.arxiv_2212_08016.IsMultipathWithSeq`. -/
theorem Iso.isMultipathWithSeq_iff {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') {m : ℕ} {k : Fin (m + 1) → ℕ} :
    (IsMultipathWithSeq G) k ↔ (IsMultipathWithSeq G') k := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hk, ⟨f⟩⟩
    exact ⟨hk, ⟨e.symm.trans f⟩⟩
  · rintro ⟨hk, ⟨f⟩⟩
    exact ⟨hk, ⟨e.trans f⟩⟩

/-- Constructs a canonical positive level sequence from a connected finite graph equipped with a
multipath level function `ℓ`, recording its minimum and maximum levels `a`, `b` and explicit fiber
cardinalities. -/
private lemma exists_seq_of_connected_isMultipathLevel {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) {ℓ : V → ℤ} (hℓ : (IsMultipathLevel G) ℓ) :
    ∃ a b : ℤ, a ≤ b ∧
      (∀ v : V, a ≤ ℓ v ∧ ℓ v ≤ b) ∧
      (∃ u, ℓ u = a) ∧
      (∃ u, ℓ u = b) ∧
      IsMultipathWithSeq (m := (b - a).toNat) G
        (fun i ↦ Fintype.card {v : V // ℓ v = a + (i.val : ℤ)}) := by
  have : Nonempty V := hconn.nonempty
  let S : Finset ℤ := Finset.univ.image ℓ
  have hS : S.Nonempty := Finset.univ_nonempty.image ℓ
  let a : ℤ := S.min' hS
  let b : ℤ := S.max' hS
  have hbnds : ∀ v : V, a ≤ ℓ v ∧ ℓ v ≤ b := fun v ↦
    ⟨S.min'_le (ℓ v) (Finset.mem_image_of_mem ℓ (Finset.mem_univ v)),
      S.le_max' (ℓ v) (Finset.mem_image_of_mem ℓ (Finset.mem_univ v))⟩
  obtain ⟨ua, -, hua⟩ := Finset.mem_image.mp (S.min'_mem hS)
  obtain ⟨ub, -, hub⟩ := Finset.mem_image.mp (S.max'_mem hS)
  have hab : a ≤ b := S.min'_le_max' hS
  let m : ℕ := (b - a).toNat
  have hm : (m : ℤ) = b - a := Int.toNat_of_nonneg (sub_nonneg.mpr hab)
  let k : Fin (m + 1) → ℕ := fun i ↦ Fintype.card {v : V // ℓ v = a + (i.val : ℤ)}
  have hk : ∀ i, 0 < k i := by
    intro i
    obtain ⟨w, -, hw⟩ := hℓ.exists_mem_support_eq_of_between (hconn ua ub).some
      (z := a + (i.val : ℤ)) (by rw [hua, hub, min_eq_left hab]; omega)
      (by rw [hua, hub, max_eq_right hab]; omega)
    exact @Fintype.card_pos _ _ ⟨⟨w, hw⟩⟩
  have hiso : Nonempty (G ≃g multipathOfSeq k) := by
    refine nonempty_iso_of_card_fiber_eq hℓ (isMultipathLevel_multipathOfSeq k) (-a) (fun z ↦ ?_)
    rw [card_fiber_multipathOfSeq]
    split_ifs with hz
    · dsimp [k]
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun v ↦ ?_)
      omega
    · rw [Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨v, hv⟩ ↦ hz ?_⟩
      have hv' := hbnds v
      omega
  exact ⟨a, b, hab, hbnds, ⟨ua, hua⟩, ⟨ub, hub⟩, hk, hiso⟩

/-- Every finite multipath is isomorphic to `Papers.arxiv_2212_08016.multipathOfSeq k` for
some positive
level-size sequence `k : Fin (m + 1) → ℕ`. -/
theorem exists_isMultipathWithSeq_of_isMultipath {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : (IsMultipath G)) : ∃ (m : ℕ) (k : Fin (m + 1) → ℕ), (IsMultipathWithSeq G) k := by
  cases nonempty_fintype V
  obtain ⟨hconn, ℓ, hℓ⟩ := hG
  obtain ⟨a, b, -, -, -, -, hseq⟩ := exists_seq_of_connected_isMultipathLevel hconn hℓ
  exact ⟨(b - a).toNat, _, hseq⟩

/-- Level-sequence conditions characterizing multipaths with trivial metric graph comparison:
(a) for `m ≥ 4`, all interior levels `2 ≤ i ≤ m - 2` have size `1`;
(b) for `m = 3`, either `k 1 = 1` or `k 2 = 1`;
(c) for `m = 2`, at least one of `k 0`, `k 1`, `k 2` equals `1`. -/
def IsTrivialMultipathSeq {m : ℕ} (k : Fin (m + 1) → ℕ) : Prop :=
  (4 ≤ m → ∀ i : Fin (m + 1), 2 ≤ i.val → i.val ≤ m - 2 → k i = 1) ∧
    (∀ h : m = 3, k ⟨1, by omega⟩ = 1 ∨ k ⟨2, by omega⟩ = 1) ∧
    (∀ h : m = 2, k ⟨0, by omega⟩ = 1 ∨ k ⟨1, by omega⟩ = 1 ∨ k ⟨2, by omega⟩ = 1)

/-- Explicit unfolding of `Papers.arxiv_2212_08016.IsTrivialMultipathSeq`. -/
theorem isTrivialMultipathSeq_def {m : ℕ} (k : Fin (m + 1) → ℕ) :
    IsTrivialMultipathSeq k ↔
      (4 ≤ m → ∀ i : Fin (m + 1), 2 ≤ i.val → i.val ≤ m - 2 → k i = 1) ∧
        (∀ h : m = 3, k ⟨1, by omega⟩ = 1 ∨ k ⟨2, by omega⟩ = 1) ∧
        (∀ h : m = 2, k ⟨0, by omega⟩ = 1 ∨ k ⟨1, by omega⟩ = 1 ∨ k ⟨2, by omega⟩ = 1) := by
  rfl

@[simp, grind =]
theorem isTrivialMultipathSeq_iff {m : ℕ} {k : Fin (m + 1) → ℕ} :
    IsTrivialMultipathSeq k ↔
      (4 ≤ m → ∀ i : Fin (m + 1), 2 ≤ i.val → i.val ≤ m - 2 → k i = 1) ∧
        (∀ h : m = 3, k ⟨1, by omega⟩ = 1 ∨ k ⟨2, by omega⟩ = 1) ∧
        (∀ h : m = 2, k ⟨0, by omega⟩ = 1 ∨ k ⟨1, by omega⟩ = 1 ∨ k ⟨2, by omega⟩ = 1) := by
  rfl

end MultipathOfSeq

/-! ### 5-array attached path-clique graphs -/

section AttachedPathClique

/-- Adjacency relation for `Papers.arxiv_2212_08016.attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂`. -/
private def attachedPathCliqueAdj (m₁ k₁ ℓ k₂ m₂ : ℕ) :
    (Fin m₁ ⊕ Fin (ℓ + 1) ⊕ Fin m₂) → (Fin m₁ ⊕ Fin (ℓ + 1) ⊕ Fin m₂) → Prop
  | Sum.inl a, Sum.inl b => a ≠ b
  | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => (pathGraph (ℓ + 1)).Adj i j
  | Sum.inr (Sum.inr a), Sum.inr (Sum.inr b) => a ≠ b
  | Sum.inl a, Sum.inr (Sum.inl i) => i = 0 ∧ a.val < k₁
  | Sum.inr (Sum.inl i), Sum.inl a => i = 0 ∧ a.val < k₁
  | Sum.inr (Sum.inl i), Sum.inr (Sum.inr b) => i = Fin.last ℓ ∧ b.val < k₂
  | Sum.inr (Sum.inr b), Sum.inr (Sum.inl i) => i = Fin.last ℓ ∧ b.val < k₂
  | Sum.inl _, Sum.inr (Sum.inr _) => False
  | Sum.inr (Sum.inr _), Sum.inl _ => False

/-- The graph formed from a path `pathGraph (ℓ + 1)` of length `ℓ ≥ 0` and two complete graphs on
`Fin m₁` and `Fin m₂` by joining the first `k₁` vertices of `Fin m₁` to the left endpoint `0` of
the path and the first `k₂` vertices of `Fin m₂` to the right endpoint `Fin.last ℓ` of the path. -/
def attachedPathCliqueGraph (m₁ k₁ ℓ k₂ m₂ : ℕ) :
    SimpleGraph (Fin m₁ ⊕ Fin (ℓ + 1) ⊕ Fin m₂) where
  Adj := attachedPathCliqueAdj m₁ k₁ ℓ k₂ m₂
  symm := ⟨fun u v ↦ by
    rcases u with a | (i | b) <;> rcases v with a' | (j | b') <;>
      simp [attachedPathCliqueAdj, ne_comm, adj_comm]⟩
  loopless := ⟨fun u ↦ by rcases u with a | (i | b) <;> simp [attachedPathCliqueAdj]⟩

/-- Explicit case-split characterization of adjacency in
`Papers.arxiv_2212_08016.attachedPathCliqueGraph`. -/
theorem attachedPathCliqueGraph_def (m₁ k₁ ℓ k₂ m₂ : ℕ)
    (u v : Fin m₁ ⊕ Fin (ℓ + 1) ⊕ Fin m₂) :
    (attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂).Adj u v ↔
      (∃ a b, u = Sum.inl a ∧ v = Sum.inl b ∧ a ≠ b) ∨
      (∃ i j, u = Sum.inr (Sum.inl i) ∧ v = Sum.inr (Sum.inl j) ∧
        (pathGraph (ℓ + 1)).Adj i j) ∨
      (∃ a b, u = Sum.inr (Sum.inr a) ∧ v = Sum.inr (Sum.inr b) ∧ a ≠ b) ∨
      (∃ a i, ((u = Sum.inl a ∧ v = Sum.inr (Sum.inl i)) ∨
        (u = Sum.inr (Sum.inl i) ∧ v = Sum.inl a)) ∧ i = 0 ∧ a.val < k₁) ∨
      (∃ i b, ((u = Sum.inr (Sum.inl i) ∧ v = Sum.inr (Sum.inr b)) ∨
        (u = Sum.inr (Sum.inr b) ∧ v = Sum.inr (Sum.inl i))) ∧
        i = Fin.last ℓ ∧ b.val < k₂) := by
  rcases u with a | (i | b) <;> rcases v with a' | (j | b') <;>
    simp [attachedPathCliqueGraph, attachedPathCliqueAdj]

@[simp, grind =]
theorem attachedPathCliqueGraph_adj_inl_inl {m₁ k₁ ℓ k₂ m₂ : ℕ} {a b : Fin m₁} :
    (attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂).Adj (Sum.inl a) (Sum.inl b) ↔ a ≠ b := by
  rfl

@[simp, grind =]
theorem attachedPathCliqueGraph_adj_inr_inl_inr_inl {m₁ k₁ ℓ k₂ m₂ : ℕ}
    {i j : Fin (ℓ + 1)} :
    (attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂).Adj (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) ↔
      (pathGraph (ℓ + 1)).Adj i j := by
  rfl

@[simp, grind =]
theorem attachedPathCliqueGraph_adj_inr_inr_inr_inr {m₁ k₁ ℓ k₂ m₂ : ℕ} {a b : Fin m₂} :
    (attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂).Adj (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inr b)) ↔
      a ≠ b := by
  rfl

@[simp, grind =]
theorem attachedPathCliqueGraph_adj_inl_inr_inl {m₁ k₁ ℓ k₂ m₂ : ℕ} {a : Fin m₁}
    {i : Fin (ℓ + 1)} :
    (attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂).Adj (Sum.inl a) (Sum.inr (Sum.inl i)) ↔
      i = 0 ∧ a.val < k₁ := by
  rfl

@[simp, grind =]
theorem attachedPathCliqueGraph_adj_inr_inl_inl {m₁ k₁ ℓ k₂ m₂ : ℕ} {i : Fin (ℓ + 1)}
    {a : Fin m₁} :
    (attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂).Adj (Sum.inr (Sum.inl i)) (Sum.inl a) ↔
      i = 0 ∧ a.val < k₁ := by
  rfl

@[simp, grind =]
theorem attachedPathCliqueGraph_adj_inr_inl_inr_inr {m₁ k₁ ℓ k₂ m₂ : ℕ}
    {i : Fin (ℓ + 1)} {b : Fin m₂} :
    (attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂).Adj (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr b)) ↔
      i = Fin.last ℓ ∧ b.val < k₂ := by
  rfl

@[simp, grind =]
theorem attachedPathCliqueGraph_adj_inr_inr_inr_inl {m₁ k₁ ℓ k₂ m₂ : ℕ}
    {b : Fin m₂} {i : Fin (ℓ + 1)} :
    (attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂).Adj (Sum.inr (Sum.inr b)) (Sum.inr (Sum.inl i)) ↔
      i = Fin.last ℓ ∧ b.val < k₂ := by
  rfl

@[simp, grind =]
theorem attachedPathCliqueGraph_adj_inl_inr_inr {m₁ k₁ ℓ k₂ m₂ : ℕ} {a : Fin m₁}
    {b : Fin m₂} :
    (attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂).Adj (Sum.inl a) (Sum.inr (Sum.inr b)) ↔ False := by
  rfl

@[simp, grind =]
theorem attachedPathCliqueGraph_adj_inr_inr_inl {m₁ k₁ ℓ k₂ m₂ : ℕ} {b : Fin m₂}
    {a : Fin m₁} :
    (attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂).Adj (Sum.inr (Sum.inr b)) (Sum.inl a) ↔ False := by
  rfl

/-- Adjacency in `Papers.arxiv_2212_08016.attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂` is
decidable. -/
instance instDecidableRelAttachedPathCliqueGraphAdj (m₁ k₁ ℓ k₂ m₂ : ℕ) :
    DecidableRel (attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂).Adj
  | Sum.inl _, Sum.inl _ => decidable_of_iff' _ attachedPathCliqueGraph_adj_inl_inl
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) =>
      decidable_of_iff' _ attachedPathCliqueGraph_adj_inr_inl_inr_inl
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) =>
      decidable_of_iff' _ attachedPathCliqueGraph_adj_inr_inr_inr_inr
  | Sum.inl _, Sum.inr (Sum.inl _) => decidable_of_iff' _ attachedPathCliqueGraph_adj_inl_inr_inl
  | Sum.inr (Sum.inl _), Sum.inl _ => decidable_of_iff' _ attachedPathCliqueGraph_adj_inr_inl_inl
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) =>
      decidable_of_iff' _ attachedPathCliqueGraph_adj_inr_inl_inr_inr
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) =>
      decidable_of_iff' _ attachedPathCliqueGraph_adj_inr_inr_inr_inl
  | Sum.inl _, Sum.inr (Sum.inr _) => decidable_of_iff' _ attachedPathCliqueGraph_adj_inl_inr_inr
  | Sum.inr (Sum.inr _), Sum.inl _ => decidable_of_iff' _ attachedPathCliqueGraph_adj_inr_inr_inl

/-- Adjacency relation for `Papers.arxiv_2212_08016.attachedPathCliqueGraphOfFinsets`. -/
private def attachedPathCliqueFinsetsAdj {m₁ m₂ : ℕ} (s₁ : Finset (Fin m₁)) (ℓ : ℕ)
    (s₂ : Finset (Fin m₂)) :
    (Fin m₁ ⊕ Fin (ℓ + 1) ⊕ Fin m₂) → (Fin m₁ ⊕ Fin (ℓ + 1) ⊕ Fin m₂) → Prop
  | Sum.inl a, Sum.inl b => a ≠ b
  | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => (pathGraph (ℓ + 1)).Adj i j
  | Sum.inr (Sum.inr a), Sum.inr (Sum.inr b) => a ≠ b
  | Sum.inl a, Sum.inr (Sum.inl i) => i = 0 ∧ a ∈ s₁
  | Sum.inr (Sum.inl i), Sum.inl a => i = 0 ∧ a ∈ s₁
  | Sum.inr (Sum.inl i), Sum.inr (Sum.inr b) => i = Fin.last ℓ ∧ b ∈ s₂
  | Sum.inr (Sum.inr b), Sum.inr (Sum.inl i) => i = Fin.last ℓ ∧ b ∈ s₂
  | Sum.inl _, Sum.inr (Sum.inr _) => False
  | Sum.inr (Sum.inr _), Sum.inl _ => False

/-- General attached path-clique graph attaching arbitrary subsets `s₁ ⊆ Fin m₁` and `s₂ ⊆ Fin m₂`
of complete graphs $K_{m_1}$ and $K_{m_2}$ to the endpoints `0` and `Fin.last ℓ` of
`pathGraph (ℓ + 1)`. -/
def attachedPathCliqueGraphOfFinsets {m₁ m₂ : ℕ} (s₁ : Finset (Fin m₁)) (ℓ : ℕ)
    (s₂ : Finset (Fin m₂)) : SimpleGraph (Fin m₁ ⊕ Fin (ℓ + 1) ⊕ Fin m₂) where
  Adj := attachedPathCliqueFinsetsAdj s₁ ℓ s₂
  symm := ⟨fun u v ↦ by
    rcases u with a | (i | b) <;> rcases v with a' | (j | b') <;>
      simp [attachedPathCliqueFinsetsAdj, ne_comm, adj_comm]⟩
  loopless := ⟨fun u ↦ by rcases u with a | (i | b) <;> simp [attachedPathCliqueFinsetsAdj]⟩

/-- Explicit case-split characterization of adjacency in
`Papers.arxiv_2212_08016.attachedPathCliqueGraphOfFinsets`. -/
theorem attachedPathCliqueGraphOfFinsets_def {m₁ m₂ : ℕ} (s₁ : Finset (Fin m₁)) (ℓ : ℕ)
    (s₂ : Finset (Fin m₂)) (u v : Fin m₁ ⊕ Fin (ℓ + 1) ⊕ Fin m₂) :
    (attachedPathCliqueGraphOfFinsets s₁ ℓ s₂).Adj u v ↔
      (∃ a b, u = Sum.inl a ∧ v = Sum.inl b ∧ a ≠ b) ∨
      (∃ i j, u = Sum.inr (Sum.inl i) ∧ v = Sum.inr (Sum.inl j) ∧
        (pathGraph (ℓ + 1)).Adj i j) ∨
      (∃ a b, u = Sum.inr (Sum.inr a) ∧ v = Sum.inr (Sum.inr b) ∧ a ≠ b) ∨
      (∃ a i, ((u = Sum.inl a ∧ v = Sum.inr (Sum.inl i)) ∨
        (u = Sum.inr (Sum.inl i) ∧ v = Sum.inl a)) ∧ i = 0 ∧ a ∈ s₁) ∨
      (∃ i b, ((u = Sum.inr (Sum.inl i) ∧ v = Sum.inr (Sum.inr b)) ∨
        (u = Sum.inr (Sum.inr b) ∧ v = Sum.inr (Sum.inl i))) ∧
        i = Fin.last ℓ ∧ b ∈ s₂) := by
  rcases u with a | (i | b) <;> rcases v with a' | (j | b') <;>
    simp [attachedPathCliqueGraphOfFinsets, attachedPathCliqueFinsetsAdj]

@[simp, grind =]
theorem attachedPathCliqueGraphOfFinsets_adj_inl_inl {m₁ m₂ : ℕ} {s₁ : Finset (Fin m₁)} {ℓ : ℕ}
    {s₂ : Finset (Fin m₂)} {a b : Fin m₁} :
    (attachedPathCliqueGraphOfFinsets s₁ ℓ s₂).Adj (Sum.inl a) (Sum.inl b) ↔ a ≠ b := by
  rfl

@[simp, grind =]
theorem attachedPathCliqueGraphOfFinsets_adj_inr_inl_inr_inl {m₁ m₂ : ℕ}
    {s₁ : Finset (Fin m₁)} {ℓ : ℕ} {s₂ : Finset (Fin m₂)} {i j : Fin (ℓ + 1)} :
    (attachedPathCliqueGraphOfFinsets s₁ ℓ s₂).Adj (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) ↔
      (pathGraph (ℓ + 1)).Adj i j := by
  rfl

@[simp, grind =]
theorem attachedPathCliqueGraphOfFinsets_adj_inr_inr_inr_inr {m₁ m₂ : ℕ}
    {s₁ : Finset (Fin m₁)} {ℓ : ℕ} {s₂ : Finset (Fin m₂)} {a b : Fin m₂} :
    (attachedPathCliqueGraphOfFinsets s₁ ℓ s₂).Adj (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inr b)) ↔
      a ≠ b := by
  rfl

@[simp, grind =]
theorem attachedPathCliqueGraphOfFinsets_adj_inl_inr_inl {m₁ m₂ : ℕ} {s₁ : Finset (Fin m₁)}
    {ℓ : ℕ} {s₂ : Finset (Fin m₂)} {a : Fin m₁} {i : Fin (ℓ + 1)} :
    (attachedPathCliqueGraphOfFinsets s₁ ℓ s₂).Adj (Sum.inl a) (Sum.inr (Sum.inl i)) ↔
      i = 0 ∧ a ∈ s₁ := by
  rfl

@[simp, grind =]
theorem attachedPathCliqueGraphOfFinsets_adj_inr_inl_inl {m₁ m₂ : ℕ} {s₁ : Finset (Fin m₁)}
    {ℓ : ℕ} {s₂ : Finset (Fin m₂)} {i : Fin (ℓ + 1)} {a : Fin m₁} :
    (attachedPathCliqueGraphOfFinsets s₁ ℓ s₂).Adj (Sum.inr (Sum.inl i)) (Sum.inl a) ↔
      i = 0 ∧ a ∈ s₁ := by
  rfl

@[simp, grind =]
theorem attachedPathCliqueGraphOfFinsets_adj_inr_inl_inr_inr {m₁ m₂ : ℕ}
    {s₁ : Finset (Fin m₁)} {ℓ : ℕ} {s₂ : Finset (Fin m₂)} {i : Fin (ℓ + 1)} {b : Fin m₂} :
    (attachedPathCliqueGraphOfFinsets s₁ ℓ s₂).Adj (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr b)) ↔
      i = Fin.last ℓ ∧ b ∈ s₂ := by
  rfl

@[simp, grind =]
theorem attachedPathCliqueGraphOfFinsets_adj_inr_inr_inr_inl {m₁ m₂ : ℕ}
    {s₁ : Finset (Fin m₁)} {ℓ : ℕ} {s₂ : Finset (Fin m₂)} {b : Fin m₂} {i : Fin (ℓ + 1)} :
    (attachedPathCliqueGraphOfFinsets s₁ ℓ s₂).Adj (Sum.inr (Sum.inr b)) (Sum.inr (Sum.inl i)) ↔
      i = Fin.last ℓ ∧ b ∈ s₂ := by
  rfl

@[simp, grind =]
theorem attachedPathCliqueGraphOfFinsets_adj_inl_inr_inr {m₁ m₂ : ℕ} {s₁ : Finset (Fin m₁)}
    {ℓ : ℕ} {s₂ : Finset (Fin m₂)} {a : Fin m₁} {b : Fin m₂} :
    (attachedPathCliqueGraphOfFinsets s₁ ℓ s₂).Adj (Sum.inl a) (Sum.inr (Sum.inr b)) ↔ False := by
  rfl

@[simp, grind =]
theorem attachedPathCliqueGraphOfFinsets_adj_inr_inr_inl {m₁ m₂ : ℕ} {s₁ : Finset (Fin m₁)}
    {ℓ : ℕ} {s₂ : Finset (Fin m₂)} {b : Fin m₂} {a : Fin m₁} :
    (attachedPathCliqueGraphOfFinsets s₁ ℓ s₂).Adj (Sum.inr (Sum.inr b)) (Sum.inl a) ↔ False := by
  rfl

/-- Adjacency in `Papers.arxiv_2212_08016.attachedPathCliqueGraphOfFinsets s₁ ℓ s₂` is
decidable. -/
instance instDecidableRelAttachedPathCliqueGraphOfFinsetsAdj {m₁ m₂ : ℕ} (s₁ : Finset (Fin m₁))
    (ℓ : ℕ) (s₂ : Finset (Fin m₂)) :
    DecidableRel (attachedPathCliqueGraphOfFinsets s₁ ℓ s₂).Adj
  | Sum.inl _, Sum.inl _ =>
      decidable_of_iff' _ attachedPathCliqueGraphOfFinsets_adj_inl_inl
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) =>
      decidable_of_iff' _ attachedPathCliqueGraphOfFinsets_adj_inr_inl_inr_inl
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) =>
      decidable_of_iff' _ attachedPathCliqueGraphOfFinsets_adj_inr_inr_inr_inr
  | Sum.inl _, Sum.inr (Sum.inl _) =>
      decidable_of_iff' _ attachedPathCliqueGraphOfFinsets_adj_inl_inr_inl
  | Sum.inr (Sum.inl _), Sum.inl _ =>
      decidable_of_iff' _ attachedPathCliqueGraphOfFinsets_adj_inr_inl_inl
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) =>
      decidable_of_iff' _ attachedPathCliqueGraphOfFinsets_adj_inr_inl_inr_inr
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) =>
      decidable_of_iff' _ attachedPathCliqueGraphOfFinsets_adj_inr_inr_inr_inl
  | Sum.inl _, Sum.inr (Sum.inr _) =>
      decidable_of_iff' _ attachedPathCliqueGraphOfFinsets_adj_inl_inr_inr
  | Sum.inr (Sum.inr _), Sum.inl _ =>
      decidable_of_iff' _ attachedPathCliqueGraphOfFinsets_adj_inr_inr_inl

/-- Any `k`-element subset of `Fin m` is sent onto the initial segment `{a : Fin m | a.val < k}` by
a permutation of `Fin m`. -/
private lemma exists_perm_lt_iff_mem {m k : ℕ} (s : Finset (Fin m)) (hs : s.card = k) :
    ∃ σ : Equiv.Perm (Fin m), ∀ a : Fin m, (σ a).val < k ↔ a ∈ s := by
  have hk : k ≤ m := by
    simpa [← hs] using s.card_le_univ
  let t : Finset (Fin m) := Finset.univ.filter (fun a : Fin m ↦ a.val < k)
  have ht_card : t.card = k := by
    have heq : {a : Fin m // a ∈ t} ≃ Fin k :=
      { toFun := fun ⟨a, ha⟩ ↦ ⟨a.val, (Finset.mem_filter.mp ha).2⟩
        invFun := fun i ↦ ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    simpa [Fintype.card_coe] using Fintype.card_congr heq
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq s t (hs.trans ht_card.symm)
  refine ⟨σ, fun a ↦ ?_⟩
  have hmem : σ a ∈ t ↔ a ∈ s := by
    rw [← hσ, Finset.mem_map_equiv]
    simp
  simpa [t] using hmem

/-- Subset-choice invariance: attaching any `k₁`-element subset `s₁ ⊆ Fin m₁` and any `k₂`-element
subset `s₂ ⊆ Fin m₂` to the endpoints of `pathGraph (ℓ + 1)` yields a graph isomorphic to
`Papers.arxiv_2212_08016.attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂`. -/
theorem nonempty_iso_attachedPathCliqueGraphOfFinsets {m₁ k₁ ℓ k₂ m₂ : ℕ}
    (s₁ : Finset (Fin m₁)) (s₂ : Finset (Fin m₂)) (hs₁ : s₁.card = k₁) (hs₂ : s₂.card = k₂) :
    Nonempty (attachedPathCliqueGraphOfFinsets s₁ ℓ s₂ ≃g
      attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂) := by
  obtain ⟨σ₁, hσ₁⟩ := exists_perm_lt_iff_mem s₁ hs₁
  obtain ⟨σ₂, hσ₂⟩ := exists_perm_lt_iff_mem s₂ hs₂
  refine ⟨{ toEquiv := Equiv.sumCongr σ₁ (Equiv.sumCongr (Equiv.refl (Fin (ℓ + 1))) σ₂)
            map_rel_iff' := ?_ }⟩
  intro u v
  rcases u with a | (i | b) <;> rcases v with a' | (j | b') <;>
    simp [σ₁.injective.ne_iff, σ₂.injective.ne_iff, hσ₁, hσ₂]

/-- Any two choices of subsets `(s₁, s₂)` and `(s₁', s₂')` of equal cardinalities produce
isomorphic attached path-clique graphs. -/
theorem nonempty_iso_attachedPathCliqueGraphOfFinsets_of_card_eq {m₁ ℓ m₂ : ℕ}
    {s₁ s₁' : Finset (Fin m₁)} {s₂ s₂' : Finset (Fin m₂)}
    (hs₁ : s₁.card = s₁'.card) (hs₂ : s₂.card = s₂'.card) :
    Nonempty (attachedPathCliqueGraphOfFinsets s₁ ℓ s₂ ≃g
      attachedPathCliqueGraphOfFinsets s₁' ℓ s₂') := by
  obtain ⟨e₁⟩ := nonempty_iso_attachedPathCliqueGraphOfFinsets (ℓ := ℓ) s₁ s₂ rfl rfl
  obtain ⟨e₂⟩ := nonempty_iso_attachedPathCliqueGraphOfFinsets (ℓ := ℓ) s₁' s₂' hs₁.symm hs₂.symm
  exact ⟨e₁.trans e₂.symm⟩

/-- Parameter validity predicate for 5-arrays `(m₁, k₁, ℓ, k₂, m₂)` describing finite connected
graphs with trivial comparison: `k₁ ≤ m₁`, `k₂ ≤ m₂`, and `kᵢ > 0` whenever `mᵢ > 0`. -/
def IsValidPathCliqueParams (m₁ k₁ : ℕ) : ℕ → ℕ → ℕ → Prop :=
  fun _ k₂ m₂ ↦ k₁ ≤ m₁ ∧ k₂ ≤ m₂ ∧ (0 < m₁ → 0 < k₁) ∧ (0 < m₂ → 0 < k₂)

/-- Explicit unfolding of `Papers.arxiv_2212_08016.IsValidPathCliqueParams`. -/
theorem isValidPathCliqueParams_def (m₁ k₁ ℓ k₂ m₂ : ℕ) :
    IsValidPathCliqueParams m₁ k₁ ℓ k₂ m₂ ↔
      k₁ ≤ m₁ ∧ k₂ ≤ m₂ ∧ (0 < m₁ → 0 < k₁) ∧ (0 < m₂ → 0 < k₂) := by
  rfl

@[simp, grind =]
theorem isValidPathCliqueParams_iff {m₁ k₁ ℓ k₂ m₂ : ℕ} :
    IsValidPathCliqueParams m₁ k₁ ℓ k₂ m₂ ↔
      k₁ ≤ m₁ ∧ k₂ ≤ m₂ ∧ (0 < m₁ → 0 < k₁) ∧ (0 < m₂ → 0 < k₂) := by
  rfl

/-- Canonical multipath level function on `Papers.arxiv_2212_08016.attachedPathCliqueGraph m₁
k₁ ℓ k₂ m₂`,
mapping unattached left-clique vertices to `-1`, attached left-clique vertices to `0`, path
vertices `i : Fin (ℓ + 1)` to `1 + i`, attached right-clique vertices to `ℓ + 2`, and unattached
right-clique vertices to `ℓ + 3`. -/
def attachedPathCliqueLevel (m₁ k₁ ℓ k₂ m₂ : ℕ) :
    Fin m₁ ⊕ Fin (ℓ + 1) ⊕ Fin m₂ → ℤ
  | Sum.inl a => if a.val < k₁ then 0 else -1
  | Sum.inr (Sum.inl i) => 1 + (i.val : ℤ)
  | Sum.inr (Sum.inr b) => if b.val < k₂ then (ℓ : ℤ) + 2 else (ℓ : ℤ) + 3

/-- Explicit unfolding of `Papers.arxiv_2212_08016.attachedPathCliqueLevel`. -/
theorem attachedPathCliqueLevel_def (m₁ k₁ ℓ k₂ m₂ : ℕ)
    (u : Fin m₁ ⊕ Fin (ℓ + 1) ⊕ Fin m₂) :
    attachedPathCliqueLevel m₁ k₁ ℓ k₂ m₂ u =
      match u with
      | Sum.inl a => if a.val < k₁ then 0 else -1
      | Sum.inr (Sum.inl i) => 1 + (i.val : ℤ)
      | Sum.inr (Sum.inr b) => if b.val < k₂ then (ℓ : ℤ) + 2 else (ℓ : ℤ) + 3 := by
  rfl

@[simp, grind =]
theorem attachedPathCliqueLevel_inl {m₁ k₁ ℓ k₂ m₂ : ℕ} (a : Fin m₁) :
    attachedPathCliqueLevel m₁ k₁ ℓ k₂ m₂ (Sum.inl a) = if a.val < k₁ then 0 else -1 := by
  rfl

@[simp, grind =]
theorem attachedPathCliqueLevel_inr_inl {m₁ k₁ ℓ k₂ m₂ : ℕ} (i : Fin (ℓ + 1)) :
    attachedPathCliqueLevel m₁ k₁ ℓ k₂ m₂ (Sum.inr (Sum.inl i)) = 1 + (i.val : ℤ) := by
  rfl

@[simp, grind =]
theorem attachedPathCliqueLevel_inr_inr {m₁ k₁ ℓ k₂ m₂ : ℕ} (b : Fin m₂) :
    attachedPathCliqueLevel m₁ k₁ ℓ k₂ m₂ (Sum.inr (Sum.inr b)) =
      if b.val < k₂ then (ℓ : ℤ) + 2 else (ℓ : ℤ) + 3 := by
  rfl

/-- `Papers.arxiv_2212_08016.attachedPathCliqueLevel` is a multipath level function for
`Papers.arxiv_2212_08016.attachedPathCliqueGraph` for all parameter values. -/
theorem isMultipathLevel_attachedPathCliqueGraph (m₁ k₁ ℓ k₂ m₂ : ℕ) :
    (IsMultipathLevel (attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂))
      (attachedPathCliqueLevel m₁ k₁ ℓ k₂ m₂) := by
  intro u v hne
  rcases u with a | (i | b) <;> rcases v with a' | (j | b')
  · have hne' : a ≠ a' := fun h ↦ hne (congrArg Sum.inl h)
    rw [attachedPathCliqueGraph_adj_inl_inl, attachedPathCliqueLevel_inl,
      attachedPathCliqueLevel_inl]
    refine ⟨fun _ ↦ ?_, fun _ ↦ hne'⟩
    split_ifs <;> rw [abs_le] <;> omega
  · simp only [attachedPathCliqueGraph_adj_inl_inr_inl, attachedPathCliqueLevel_inl,
      attachedPathCliqueLevel_inr_inl, Fin.ext_iff, Fin.val_zero]
    split_ifs with ha <;> rw [abs_le] <;> omega
  · simp only [attachedPathCliqueGraph_adj_inl_inr_inr, attachedPathCliqueLevel_inl,
      attachedPathCliqueLevel_inr_inr, false_iff]
    split_ifs <;> rw [abs_le] <;> omega
  · simp only [attachedPathCliqueGraph_adj_inr_inl_inl, attachedPathCliqueLevel_inr_inl,
      attachedPathCliqueLevel_inl, Fin.ext_iff, Fin.val_zero]
    split_ifs with ha <;> rw [abs_le] <;> omega
  · simp only [ne_eq, Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff] at hne
    simp only [attachedPathCliqueGraph_adj_inr_inl_inr_inl, pathGraph_adj,
      attachedPathCliqueLevel_inr_inl, abs_le]
    omega
  · simp only [attachedPathCliqueGraph_adj_inr_inl_inr_inr, attachedPathCliqueLevel_inr_inl,
      attachedPathCliqueLevel_inr_inr, Fin.ext_iff, Fin.val_last]
    have hi : i.val ≤ ℓ := Nat.le_of_lt_succ i.isLt
    split_ifs with hb <;> rw [abs_le] <;> omega
  · simp only [attachedPathCliqueGraph_adj_inr_inr_inl, attachedPathCliqueLevel_inr_inr,
      attachedPathCliqueLevel_inl, false_iff]
    split_ifs <;> rw [abs_le] <;> omega
  · simp only [attachedPathCliqueGraph_adj_inr_inr_inr_inl, attachedPathCliqueLevel_inr_inr,
      attachedPathCliqueLevel_inr_inl, Fin.ext_iff, Fin.val_last]
    have hj : j.val ≤ ℓ := Nat.le_of_lt_succ j.isLt
    split_ifs with hb <;> rw [abs_le] <;> omega
  · have hne' : b ≠ b' := fun h ↦ hne (congrArg (Sum.inr ∘ Sum.inr) h)
    rw [attachedPathCliqueGraph_adj_inr_inr_inr_inr, attachedPathCliqueLevel_inr_inr,
      attachedPathCliqueLevel_inr_inr]
    refine ⟨fun _ ↦ ?_, fun _ ↦ hne'⟩
    split_ifs <;> rw [abs_le] <;> omega

/-- Under `Papers.arxiv_2212_08016.IsValidPathCliqueParams m₁ k₁ ℓ k₂ m₂`, the graph
`Papers.arxiv_2212_08016.attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂` is connected. -/
theorem connected_attachedPathCliqueGraph {m₁ k₁ ℓ k₂ m₂ : ℕ}
    (h : IsValidPathCliqueParams m₁ k₁ ℓ k₂ m₂) :
    (attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂).Connected := by
  obtain ⟨hk₁, hk₂, hm₁, hm₂⟩ := h
  rw [connected_iff_exists_forall_reachable]
  let pathHom : pathGraph (ℓ + 1) →g attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂ :=
    { toFun := fun i ↦ Sum.inr (Sum.inl i)
      map_rel' := id }
  have hpath : ∀ i : Fin (ℓ + 1),
      (attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂).Reachable
        (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inl i)) :=
    fun i ↦ Reachable.map pathHom (preconnected_pathGraph (ℓ + 1) 0 i)
  refine ⟨Sum.inr (Sum.inl 0), ?_⟩
  rintro (a | i | b)
  · have hk₁_pos : 0 < k₁ := hm₁ a.pos
    let a₀ : Fin m₁ := ⟨0, Nat.lt_of_lt_of_le hk₁_pos hk₁⟩
    have ha₀ : (attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂).Reachable
        (Sum.inr (Sum.inl 0)) (Sum.inl a₀) :=
      Adj.reachable (by simp [a₀, hk₁_pos])
    by_cases ha : a₀ = a
    · rwa [← ha]
    · exact ha₀.trans (Adj.reachable (by simp [ha]))
  · exact hpath i
  · have hk₂_pos : 0 < k₂ := hm₂ b.pos
    let b₀ : Fin m₂ := ⟨0, Nat.lt_of_lt_of_le hk₂_pos hk₂⟩
    have hb₀ : (attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂).Reachable
        (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inr b₀)) :=
      (hpath (Fin.last ℓ)).trans (Adj.reachable (by simp [b₀, hk₂_pos]))
    by_cases hb : b₀ = b
    · rwa [← hb]
    · exact hb₀.trans (Adj.reachable (by simp [hb]))

/-- Under `Papers.arxiv_2212_08016.IsValidPathCliqueParams m₁ k₁ ℓ k₂ m₂`, the graph
`Papers.arxiv_2212_08016.attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂` is a multipath. -/
theorem isMultipath_attachedPathCliqueGraph {m₁ k₁ ℓ k₂ m₂ : ℕ}
    (h : IsValidPathCliqueParams m₁ k₁ ℓ k₂ m₂) :
    (IsMultipath (attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂)) :=
  ⟨connected_attachedPathCliqueGraph h, _, isMultipathLevel_attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂⟩

/-- Equivalence decomposing a subtype of a disjoint union `α ⊕ β` into subtypes of each summand. -/
private def subtypeSumEquiv {α β : Type*} (P : α ⊕ β → Prop) :
    {u : α ⊕ β // P u} ≃ {a : α // P (Sum.inl a)} ⊕ {b : β // P (Sum.inr b)} where
  toFun
    | ⟨Sum.inl a, h⟩ => Sum.inl ⟨a, h⟩
    | ⟨Sum.inr b, h⟩ => Sum.inr ⟨b, h⟩
  invFun
    | Sum.inl ⟨a, h⟩ => ⟨Sum.inl a, h⟩
    | Sum.inr ⟨b, h⟩ => ⟨Sum.inr b, h⟩
  left_inv := fun ⟨u, _⟩ ↦ by cases u <;> rfl
  right_inv := fun u ↦ by rcases u with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

/-- Fiber cardinality on `Fin m` for a two-valued step function taking `c₁` on `{a | a.val < k}`
and `c₂` on `{a | k ≤ a.val}` when `k ≤ m` and `c₁ ≠ c₂`. -/
private lemma card_fiber_twoLevelFin {m k : ℕ} (hk : k ≤ m) {c₁ c₂ : ℤ} (hc : c₁ ≠ c₂) (z : ℤ) :
    Fintype.card {a : Fin m // (if a.val < k then c₁ else c₂) = z} =
      if z = c₁ then k else if z = c₂ then m - k else 0 := by
  by_cases hz₁ : z = c₁
  · subst z
    rw [ite_eq_left rfl]
    have heq : {a : Fin m // (if a.val < k then c₁ else c₂) = c₁} ≃ Fin k :=
      { toFun := fun ⟨a, ha⟩ ↦ ⟨a.val, by
          split_ifs at ha with h
          · exact h
          · exact absurd ha hc.symm⟩
        invFun := fun j ↦ ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩, by simp [j.isLt]⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    simpa using Fintype.card_congr heq
  by_cases hz₂ : z = c₂
  · subst z
    rw [ite_eq_right hz₁, ite_eq_left rfl]
    have heq : {a : Fin m // (if a.val < k then c₁ else c₂) = c₂} ≃ Fin (m - k) :=
      { toFun := fun ⟨a, ha⟩ ↦ ⟨a.val - k, by
          split_ifs at ha with h
          · exact absurd ha hc
          · omega⟩
        invFun := fun j ↦ ⟨⟨k + j.val, by omega⟩, by dsimp; split_ifs <;> omega⟩
        left_inv := fun ⟨a, ha⟩ ↦ by
          apply Subtype.ext; simp only [Fin.ext_iff]
          split_ifs at ha with h
          · exact absurd ha hc
          · omega
        right_inv := fun j ↦ by ext; dsimp; omega }
    simpa using Fintype.card_congr heq
  · rw [ite_eq_right hz₁, ite_eq_right hz₂, Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨a, ha⟩ ↦ by split_ifs at ha <;> [exact hz₁ ha.symm; exact hz₂ ha.symm]⟩

/-- Fiber cardinality of `i ↦ 1 + (i.val : ℤ)` on `Fin (ℓ + 1)`. -/
private lemma card_fiber_pathLevel (ℓ : ℕ) (z : ℤ) :
    Fintype.card {i : Fin (ℓ + 1) // 1 + (i.val : ℤ) = z} =
      if 1 ≤ z ∧ z ≤ (ℓ : ℤ) + 1 then 1 else 0 := by
  by_cases hz : 1 ≤ z ∧ z ≤ (ℓ : ℤ) + 1
  · rw [ite_eq_left hz]
    have heq : {i : Fin (ℓ + 1) // 1 + (i.val : ℤ) = z} ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ ⟨⟨(z - 1).toNat, by omega⟩, by dsimp; omega⟩
        left_inv := fun ⟨i, hi⟩ ↦ by ext; dsimp; omega
        right_inv := fun _ ↦ rfl }
    simpa using Fintype.card_congr heq
  · rw [ite_eq_right hz, Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ hz ⟨by omega, by have := i.isLt; omega⟩⟩

/-- Fiber cardinalities of `Papers.arxiv_2212_08016.attachedPathCliqueLevel` at every integer
level `z` when
`k₁ ≤ m₁` and `k₂ ≤ m₂`. -/
private lemma card_fiber_attachedPathCliqueLevel {m₁ k₁ ℓ k₂ m₂ : ℕ} (hk₁ : k₁ ≤ m₁)
    (hk₂ : k₂ ≤ m₂) (z : ℤ) :
    Fintype.card {u : Fin m₁ ⊕ Fin (ℓ + 1) ⊕ Fin m₂ //
        attachedPathCliqueLevel m₁ k₁ ℓ k₂ m₂ u = z} =
      if z = -1 then m₁ - k₁
      else if z = 0 then k₁
      else if 1 ≤ z ∧ z ≤ (ℓ : ℤ) + 1 then 1
      else if z = (ℓ : ℤ) + 2 then k₂
      else if z = (ℓ : ℤ) + 3 then m₂ - k₂
      else 0 := by
  rw [Fintype.card_congr (subtypeSumEquiv _), Fintype.card_sum,
    Fintype.card_congr (subtypeSumEquiv _), Fintype.card_sum]
  simp only [attachedPathCliqueLevel_inl, attachedPathCliqueLevel_inr_inl,
    attachedPathCliqueLevel_inr_inr]
  rw [card_fiber_twoLevelFin hk₁ (by omega), card_fiber_pathLevel ℓ,
    card_fiber_twoLevelFin hk₂ (by omega)]
  split_ifs <;> omega

/-- Every valid 5-array attached path-clique graph is a multipath admitting a trivial multipath
level sequence (`Papers.arxiv_2212_08016.IsTrivialMultipathSeq`). -/
theorem exists_isTrivialMultipathSeq_attachedPathCliqueGraph {m₁ k₁ ℓ k₂ m₂ : ℕ}
    (h : IsValidPathCliqueParams m₁ k₁ ℓ k₂ m₂) :
    ∃ (m : ℕ) (k : Fin (m + 1) → ℕ),
      (IsMultipathWithSeq (attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂)) k ∧ IsTrivialMultipathSeq k := by
  obtain ⟨a, b, hab, hbnds, ⟨ua, hua⟩, ⟨ub, hub⟩, hseq⟩ :=
    exists_seq_of_connected_isMultipathLevel (connected_attachedPathCliqueGraph h)
      (isMultipathLevel_attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂)
  let m : ℕ := (b - a).toNat
  have hm : (m : ℤ) = b - a := Int.toNat_of_nonneg (sub_nonneg.mpr hab)
  have ha_ge : -1 ≤ a := by
    rcases ua with x | (i | y) <;> simp only [attachedPathCliqueLevel_inl,
      attachedPathCliqueLevel_inr_inl, attachedPathCliqueLevel_inr_inr] at hua
    · split_ifs at hua <;> omega
    · omega
    · split_ifs at hua <;> omega
  have ha_le : a ≤ 1 := by
    have h0 := (hbnds (Sum.inr (Sum.inl 0))).1
    simpa using h0
  have hb_ge : (ℓ : ℤ) + 1 ≤ b := by
    have hlast := (hbnds (Sum.inr (Sum.inl (Fin.last ℓ)))).2
    simp only [attachedPathCliqueLevel_inr_inl, Fin.val_last] at hlast
    omega
  have hb_le : b ≤ (ℓ : ℤ) + 3 := by
    rcases ub with x | (i | y) <;> simp only [attachedPathCliqueLevel_inl,
      attachedPathCliqueLevel_inr_inl, attachedPathCliqueLevel_inr_inr] at hub
    · split_ifs at hub <;> omega
    · have := i.isLt; omega
    · split_ifs at hub <;> omega
  let k : Fin (m + 1) → ℕ := fun i ↦
    Fintype.card {u : Fin m₁ ⊕ Fin (ℓ + 1) ⊕ Fin m₂ //
      attachedPathCliqueLevel m₁ k₁ ℓ k₂ m₂ u = a + (i.val : ℤ)}
  have hk_one : ∀ i : Fin (m + 1), 1 ≤ a + (i.val : ℤ) → a + (i.val : ℤ) ≤ (ℓ : ℤ) + 1 →
      k i = 1 := by
    intro i h1 h2
    dsimp [k]
    rw [card_fiber_attachedPathCliqueLevel h.1 h.2.1]
    have hne1 : a + (i.val : ℤ) ≠ -1 := by omega
    have hne0 : a + (i.val : ℤ) ≠ 0 := by omega
    simp [hne1, hne0, h1, h2]
  refine ⟨m, k, hseq, ?_, ?_, ?_⟩
  · intro hm4 i hi_lo hi_hi
    exact hk_one i (by omega) (by omega)
  · intro hm3
    by_cases ha0 : 0 ≤ a
    · exact Or.inl (hk_one ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega))
    · exact Or.inr (hk_one ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega))
  · intro hm2
    by_cases ha1 : a = 1
    · exact Or.inl (hk_one ⟨0, by omega⟩ (by dsimp; omega) (by dsimp; omega))
    · by_cases ha0 : a = 0
      · exact Or.inr (Or.inl (hk_one ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)))
      · exact Or.inr (Or.inr (hk_one ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega)))

/-- Auxiliary realization lemma for `m ≥ 2`: if `m = r + ℓ + s` with `r ≤ 2`, `s ≤ 2`, and all
middle levels `r + j` (`j ≤ ℓ`) have size `1`, then `Papers.arxiv_2212_08016.multipathOfSeq k`
is isomorphic to
a valid `Papers.arxiv_2212_08016.attachedPathCliqueGraph`. -/
private lemma exists_attached_of_split {m : ℕ} {k : Fin (m + 1) → ℕ} (hk : ∀ i, 0 < k i)
    (r ℓ s : ℕ) (hr : r ≤ 2) (hs : s ≤ 2) (hm : r + ℓ + s = m)
    (hmid : ∀ j (hj : j ≤ ℓ), k ⟨r + j, by omega⟩ = 1) :
    ∃ m₁ k₁ ℓ' k₂ m₂ : ℕ, IsValidPathCliqueParams m₁ k₁ ℓ' k₂ m₂ ∧
      Nonempty (multipathOfSeq k ≃g attachedPathCliqueGraph m₁ k₁ ℓ' k₂ m₂) := by
  let m₁ : ℕ :=
    if hr0 : r = 0 then 0
    else if hr1 : r = 1 then k ⟨0, by omega⟩
    else k ⟨0, by omega⟩ + k ⟨1, by omega⟩
  let k₁ : ℕ :=
    if hr0 : r = 0 then 0
    else if hr1 : r = 1 then k ⟨0, by omega⟩
    else k ⟨1, by omega⟩
  let k₂ : ℕ :=
    if hs0 : s = 0 then 0
    else if hs1 : s = 1 then k ⟨m, by omega⟩
    else k ⟨m - 1, by omega⟩
  let m₂ : ℕ :=
    if hs0 : s = 0 then 0
    else if hs1 : s = 1 then k ⟨m, by omega⟩
    else k ⟨m - 1, by omega⟩ + k ⟨m, by omega⟩
  have hvalid : IsValidPathCliqueParams m₁ k₁ ℓ k₂ m₂ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [m₁, k₁]; split_ifs <;> omega
    · dsimp [m₂, k₂]; split_ifs <;> omega
    · dsimp [m₁, k₁]
      split_ifs with hr0 hr1
      · intro h; omega
      · exact id
      · have hk1 := hk ⟨1, by omega⟩
        intro _; exact hk1
    · dsimp [m₂, k₂]
      split_ifs with hs0 hs1
      · intro h; omega
      · exact id
      · have hkm1 := hk ⟨m - 1, by omega⟩
        intro _; exact hkm1
  refine ⟨m₁, k₁, ℓ, k₂, m₂, hvalid, ?_⟩
  refine nonempty_iso_of_card_fiber_eq (isMultipathLevel_multipathOfSeq k)
    (isMultipathLevel_attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂) (1 - (r : ℤ)) (fun z ↦ ?_)
  rw [card_fiber_multipathOfSeq, card_fiber_attachedPathCliqueLevel hvalid.1 hvalid.2.1]
  by_cases hz_m1 : z + (1 - (r : ℤ)) = -1
  · rw [ite_eq_left hz_m1]
    split_ifs with hz_in
    · rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
      · omega
      · omega
      · have hz0 : z.toNat = 0 := by omega
        simp [m₁, k₁, hz0]
    · rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
      · simp [m₁, k₁]
      · simp [m₁, k₁]
      · exfalso; omega
  by_cases hz_0 : z + (1 - (r : ℤ)) = 0
  · rw [ite_eq_right hz_m1, ite_eq_left hz_0]
    split_ifs with hz_in
    · rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
      · omega
      · have hz0 : z.toNat = 0 := by omega
        simp [k₁, hz0]
      · have hz1 : z.toNat = 1 := by omega
        simp [k₁, hz1]
    · rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
      · simp [k₁]
      · exfalso; omega
      · exfalso; omega
  by_cases hz_mid : 1 ≤ z + (1 - (r : ℤ)) ∧ z + (1 - (r : ℤ)) ≤ (ℓ : ℤ) + 1
  · rw [ite_eq_right hz_m1, ite_eq_right hz_0, ite_eq_left hz_mid]
    split_ifs with hz_in
    · let j : ℕ := (z - (r : ℤ)).toNat
      have hj : j ≤ ℓ := by omega
      have hzj : z.toNat = r + j := by omega
      simpa [hzj] using hmid j hj
    · exfalso; omega
  by_cases hz_r1 : z + (1 - (r : ℤ)) = (ℓ : ℤ) + 2
  · rw [ite_eq_right hz_m1, ite_eq_right hz_0, ite_eq_right hz_mid, ite_eq_left hz_r1]
    split_ifs with hz_in
    · rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl
      · omega
      · have hzm : z.toNat = m := by omega
        simp [k₂, hzm]
      · have hzm1 : z.toNat = m - 1 := by omega
        simp [k₂, hzm1]
    · rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl
      · simp [k₂]
      · exfalso; omega
      · exfalso; omega
  by_cases hz_r2 : z + (1 - (r : ℤ)) = (ℓ : ℤ) + 3
  · rw [ite_eq_right hz_m1, ite_eq_right hz_0, ite_eq_right hz_mid, ite_eq_right hz_r1,
      ite_eq_left hz_r2]
    split_ifs with hz_in
    · rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl
      · omega
      · omega
      · have hzm : z.toNat = m := by omega
        simp [m₂, k₂, hzm]
    · rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl
      · simp [m₂, k₂]
      · simp [m₂, k₂]
      · exfalso; omega
  · rw [ite_eq_right hz_m1, ite_eq_right hz_0, ite_eq_right hz_mid, ite_eq_right hz_r1,
      ite_eq_right hz_r2]
    split_ifs with hz_in
    · exfalso; omega
    · rfl

/-- Every positive multipath sequence satisfying
`Papers.arxiv_2212_08016.IsTrivialMultipathSeq k` is realized
up to graph isomorphism by `Papers.arxiv_2212_08016.attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂` for
valid
parameters `(m₁, k₁, ℓ, k₂, m₂)`. -/
theorem exists_attachedPathCliqueGraph_iso_of_isTrivialMultipathSeq {m : ℕ}
    {k : Fin (m + 1) → ℕ} (hk : ∀ i, 0 < k i) (htriv : IsTrivialMultipathSeq k) :
    ∃ m₁ k₁ ℓ k₂ m₂ : ℕ, IsValidPathCliqueParams m₁ k₁ ℓ k₂ m₂ ∧
      Nonempty (multipathOfSeq k ≃g attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂) := by
  by_cases hm1 : m ≤ 1
  · let n : ℕ := Fintype.card (Σ i : Fin (m + 1), Fin (k i))
    have hn : 0 < n := @Fintype.card_pos _ _ ⟨⟨0, ⟨0, hk 0⟩⟩⟩
    refine ⟨n - 1, n - 1, 0, 0, 0, by simp [isValidPathCliqueParams_iff], ?_⟩
    have htop₁ : multipathOfSeq k = ⊤ :=
      eq_top_of_isMultipathLevel_of_abs_sub_le_one (isMultipathLevel_multipathOfSeq k) (fun a b ↦ by
        have ha := a.1.isLt
        have hb := b.1.isLt
        rw [abs_le]
        omega)
    have htop₂ : attachedPathCliqueGraph (n - 1) (n - 1) 0 0 0 = ⊤ :=
      eq_top_of_isMultipathLevel_of_abs_sub_le_one
        (isMultipathLevel_attachedPathCliqueGraph (n - 1) (n - 1) 0 0 0) (fun u v ↦ by
          have h01 : ∀ w : Fin (n - 1) ⊕ Fin 1 ⊕ Fin 0,
              0 ≤ attachedPathCliqueLevel (n - 1) (n - 1) 0 0 0 w ∧
                attachedPathCliqueLevel (n - 1) (n - 1) 0 0 0 w ≤ 1 := by
            rintro (a | i | b)
            · simp [a.isLt]
            · simp
            · exact b.elim0
          have hu := h01 u
          have hv := h01 v
          rw [abs_le]
          omega)
    have hcard : n = Fintype.card (Fin (n - 1) ⊕ Fin 1 ⊕ Fin 0) := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    rw [htop₁, htop₂]
    exact ⟨{ toEquiv := Fintype.equivOfCardEq hcard
             map_rel_iff' := by
               intro a b
               simp [(Fintype.equivOfCardEq hcard).injective.ne_iff] }⟩
  · obtain ⟨hm4, hm3, hm2⟩ := htriv
    by_cases h2 : m = 2
    · rcases hm2 h2 with hk0 | hk1 | hk2
      · exact exists_attached_of_split hk 0 0 2 (by omega) (by omega) (by omega)
          (fun j hj ↦ by rcases Nat.le_zero.mp hj with rfl; exact hk0)
      · exact exists_attached_of_split hk 1 0 1 (by omega) (by omega) (by omega)
          (fun j hj ↦ by rcases Nat.le_zero.mp hj with rfl; exact hk1)
      · exact exists_attached_of_split hk 2 0 0 (by omega) (by omega) (by omega)
          (fun j hj ↦ by rcases Nat.le_zero.mp hj with rfl; exact hk2)
    · by_cases h3 : m = 3
      · rcases hm3 h3 with hk1 | hk2
        · exact exists_attached_of_split hk 1 0 2 (by omega) (by omega) (by omega)
            (fun j hj ↦ by rcases Nat.le_zero.mp hj with rfl; exact hk1)
        · exact exists_attached_of_split hk 2 0 1 (by omega) (by omega) (by omega)
            (fun j hj ↦ by rcases Nat.le_zero.mp hj with rfl; exact hk2)
      · exact exists_attached_of_split hk 2 (m - 4) 2 (by omega) (by omega) (by omega)
          (fun j hj ↦ hm4 (by omega) ⟨2 + j, by omega⟩ (by dsimp; omega) (by dsimp; omega))

end AttachedPathClique

end Papers.arxiv_2212_08016
