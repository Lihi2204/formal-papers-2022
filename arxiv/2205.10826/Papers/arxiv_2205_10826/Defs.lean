module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikołaj Lewandowski, Joanna Polcyn,
   Christian Reiher, "Two disjoint cycles in digraphs", arXiv:2205.10826,
   https://arxiv.org/abs/2205.10826, DOI: https://doi.org/10.1002/jgt.22972. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.BermondThomassen
public import PaperLib.Combinatorics.Digraph.RobustCriteria
public import PaperLib.Combinatorics.Digraph.Tournament

/-!
# Degree Sequences Forcing Disjoint Directed Cycles: Definitions and Preliminaries

This module formalizes the foundational definitions, Bermond–Thomassen conjecture bridge, and
preliminary lemmas of Mikołaj Lewandowski, Joanna Polcyn, and Christian Reiher, *Two disjoint
cycles in digraphs* (`arXiv:2205.10826`), under standard Lean axioms on canonical `Digraph`
carriers:

1. **Domination, 2-cycles, and disjoint-cycle lifting**:
   vertex-to-set domination `DominatesSet`, directed 2-cycles `IsTwoCycle` with bridges to
   `Digraph.IsDirectedCycle`, `Digraph.toSimpleGraphStrict`, and `Digraph.Cycle`, and disjoint
   cycle-packing composition from induced complement subdigraphs.
2. **Outdegree-sequence cycle forcing and Bermond–Thomassen bridge**:
   `outDegreeSeqFin` and the arrow relation `ForcesDisjointCycles d k` (`(d₁, …, dₙ) → k`),
   equivalence with arbitrary `[Fintype V]` carriers and with prescribed vertex outdegrees,
   spanning-subdigraph arc-deletion monotonicity, and equivalence between the canonical
   `Digraph.BermondThomassenConjecture` and sequence forcing on general (possibly looped) digraphs.
3. **Large outdegree sequences (`IsRSLarge`, `IsLarge`)**:
   the `(r, s)`-largeness and largeness predicates for 1-indexed outdegree sequences `(d₁, …, dₙ)`,
   API projections, and `(1, 1)`-largeness when `d₁ ≥ 3`.
4. **Transitive tournaments, single-cycle characterization, and term deletion**:
   `transitiveTournament n` (`Tₙ`), the necessary and sufficient condition for `(d₁, …, dₙ) → 1`,
   and preservation of `(r, s)`-largeness under deleting an arbitrary term when `dₙ < n`.

## Main declarations

- `Papers.arxiv_2205_10826.DominatesSet`, `Papers.arxiv_2205_10826.IsTwoCycle`
- `Papers.arxiv_2205_10826.outDegreeSeqFin`, `Papers.arxiv_2205_10826.ForcesDisjointCycles`,
  `Papers.arxiv_2205_10826.forcesDisjointCycles_iff_fintype`,
  `Papers.arxiv_2205_10826.forcesDisjointCycles_iff_forall_outDegree`
- `Papers.arxiv_2205_10826.forcesDisjointCycles_of_bermondThomassenConjecture`,
  `Papers.arxiv_2205_10826.bermondThomassenConjecture_iff_forall_forcesDisjointCycles`
- `Papers.arxiv_2205_10826.IsRSLarge`, `Papers.arxiv_2205_10826.IsLarge`,
  `Papers.arxiv_2205_10826.isRSLarge_one_one_of_three_le`
- `Papers.arxiv_2205_10826.transitiveTournament`,
  `Papers.arxiv_2205_10826.forcesDisjointCycles_one_iff`,
  `Papers.arxiv_2205_10826.forcesDisjointCycles_one_iff_fin`
- `Papers.arxiv_2205_10826.deleteTerm`, `Papers.arxiv_2205_10826.IsRSLarge.deleteTerm`

## Source correspondence

- `main.tex` (`arXiv:2205.10826`):
  - Conjecture 1.1 (`\label{con}`, lines 224–227, 265): canonical
    `Digraph.BermondThomassenConjecture` in `PaperLib.Combinatorics.Digraph.BermondThomassen`,
    bridged to general digraph sequences via `forcesDisjointCycles_of_bermondThomassenConjecture`
    and `bermondThomassenConjecture_iff_forall_forcesDisjointCycles`.
  - Definition 1.2 (lines 246–263): `ForcesDisjointCycles`.
  - Definition 1.3 (`\label{it:a}`, lines 274–282) and remark (lines 298–300):
    `IsRSLarge`, `IsLarge`, `isRSLarge_one_one_of_three_le`.
  - Section 1 Notation (lines 303–330): `DominatesSet`, `IsTwoCycle`, `transitiveTournament`.
  - Lemma 2.1 (`\label{lem:easy}`, lines 336–347): `forcesDisjointCycles_one_iff`,
    `forcesDisjointCycles_one_iff_fin`.
  - Fact 2.2 (`\label{f:good}`, lines 351–365): `deleteTerm`, `IsRSLarge.deleteTerm`.

## Formalization Notes

None in Section 2; see `README.md#formalization-notes` for a note on the motivating example in
Section 1 (lines 242–244).
-/

public section

open Finset Function

namespace Papers.arxiv_2205_10826

/-! ### Section 1: Domination, 2-Cycles, and Cycle-Packing Helpers -/

section DominationAndTwoCycles

variable {V : Type*}

/-- A vertex `x` dominates a vertex subset `W` in a digraph `D` if `D.Adj x w` holds for every
`w ∈ W`. -/
def DominatesSet (D : Digraph V) (x : V) (W : Set V) : Prop :=
  ∀ w ∈ W, D.Adj x w

lemma dominatesSet_def (D : Digraph V) (x : V) (W : Set V) :
    DominatesSet D x W = ∀ w ∈ W, D.Adj x w := by rfl

@[simp, grind =] theorem dominatesSet_iff {D : Digraph V} {x : V} {W : Set V} :
    DominatesSet D x W ↔ ∀ w ∈ W, D.Adj x w := by rfl

theorem dominatesSet_singleton_iff {D : Digraph V} {x y : V} :
    DominatesSet D x {y} ↔ D.Adj x y := by simp [dominatesSet_iff]

theorem dominatesSet_pair_iff {D : Digraph V} {x a b : V} :
    DominatesSet D x {a, b} ↔ D.Adj x a ∧ D.Adj x b := by
  simp [dominatesSet_iff, or_imp, forall_and]

/-- `DominatesSet D x W` holds if and only if `W` is contained in `D.outNeighborSet x`. -/
theorem dominatesSet_iff_subset_outNeighborSet {D : Digraph V} {x : V} {W : Set V} :
    DominatesSet D x W ↔ W ⊆ D.outNeighborSet x := by rfl

/-- Two distinct vertices `x` and `y` form a directed 2-cycle `x ↔ y` in `D` if both arcs
`D.Adj x y` and `D.Adj y x` are present. -/
def IsTwoCycle (D : Digraph V) (x y : V) : Prop :=
  x ≠ y ∧ D.Adj x y ∧ D.Adj y x

lemma isTwoCycle_def (D : Digraph V) (x y : V) :
    IsTwoCycle D x y = (x ≠ y ∧ D.Adj x y ∧ D.Adj y x) := by rfl

@[simp, grind =] theorem isTwoCycle_iff {D : Digraph V} {x y : V} :
    IsTwoCycle D x y ↔ x ≠ y ∧ D.Adj x y ∧ D.Adj y x := by rfl

/-- Vertices of a 2-cycle are distinct. -/
theorem IsTwoCycle.ne {D : Digraph V} {x y : V} (h : IsTwoCycle D x y) : x ≠ y := by exact h.1

/-- First arc of a 2-cycle. -/
theorem IsTwoCycle.adj_left {D : Digraph V} {x y : V} (h : IsTwoCycle D x y) : D.Adj x y := by
  exact h.2.1

/-- Reverse arc of a 2-cycle. -/
theorem IsTwoCycle.adj_right {D : Digraph V} {x y : V} (h : IsTwoCycle D x y) : D.Adj y x := by
  exact h.2.2

/-- Symmetry of the 2-cycle relation. -/
theorem IsTwoCycle.symm {D : Digraph V} {x y : V} (h : IsTwoCycle D x y) : IsTwoCycle D y x :=
  ⟨h.ne.symm, h.adj_right, h.adj_left⟩

/-- Commutativity of `IsTwoCycle`. -/
theorem isTwoCycle_comm {D : Digraph V} {x y : V} : IsTwoCycle D x y ↔ IsTwoCycle D y x :=
  ⟨IsTwoCycle.symm, IsTwoCycle.symm⟩

/-- `IsTwoCycle D x y` is equivalent to `[x, y]` being a directed cycle list in `D`. -/
theorem isTwoCycle_iff_isDirectedCycle_pair {D : Digraph V} {x y : V} :
    IsTwoCycle D x y ↔ D.IsDirectedCycle [x, y] := by
  simp [isTwoCycle_iff, Digraph.isDirectedCycle_iff]

/-- `IsTwoCycle D x y` coincides with adjacency in the strict underlying simple graph of `D`. -/
theorem isTwoCycle_iff_toSimpleGraphStrict_adj {D : Digraph V} {x y : V} :
    IsTwoCycle D x y ↔ D.toSimpleGraphStrict.Adj x y := by rfl

/-- The canonical element of `D.Cycle` associated to a 2-cycle `IsTwoCycle D x y`. -/
def IsTwoCycle.toCycle {D : Digraph V} {x y : V} (h : IsTwoCycle D x y) : D.Cycle :=
  Digraph.Cycle.mk [x, y] (isTwoCycle_iff_isDirectedCycle_pair.mp h)

@[simp] theorem IsTwoCycle.verts_toCycle {D : Digraph V} {x y : V} (h : IsTwoCycle D x y) :
    h.toCycle.verts = {x, y} := by ext v; simp [IsTwoCycle.toCycle]

@[simp] theorem IsTwoCycle.length_toCycle {D : Digraph V} {x y : V} (h : IsTwoCycle D x y) :
    h.toCycle.length = 2 := by simp [IsTwoCycle.toCycle]

/-- The canonical 1-cycle (self-loop) in `D.Cycle` at a vertex `x` satisfying `D.Adj x x`. -/
def loopCycle {D : Digraph V} {x : V} (hx : D.Adj x x) : D.Cycle :=
  Digraph.Cycle.mk [x] ⟨List.cons_ne_nil _ _, List.nodup_singleton x, List.isChain_singleton x, hx⟩

@[simp] theorem verts_loopCycle {D : Digraph V} {x : V} (hx : D.Adj x x) :
    (loopCycle hx).verts = {x} := by ext v; change v ∈ [x] ↔ v = x; simp

/-- Two vertex-disjoint directed cycles in `D` form a cycle packing of size `2`. -/
theorem hasCyclePacking_two_of_disjoint {D : Digraph V} {c₁ c₂ : D.Cycle}
    (hdisj : Disjoint c₁.verts c₂.verts) : D.HasCyclePacking 2 := by
  classical
  have hne : c₁ ≠ c₂ := fun hEq ↦ by
    rw [hEq, disjoint_self] at hdisj; exact c₂.verts_nonempty.ne_empty hdisj
  refine ⟨{c₁, c₂}, Finset.card_pair hne, fun a ha b hb hab ↦ ?_⟩
  simp only [Finset.coe_pair, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hab rfl).elim
  · exact hdisj
  · exact hdisj.symm
  · exact (hab rfl).elim

/-- A directed cycle `c` in `D` together with any cycle in `D.induce S` for `S` disjoint from
`c.verts` yields two vertex-disjoint cycles in `D`. -/
theorem hasCyclePacking_two_of_cycle_and_induce {D : Digraph V} {S : Set V} (c : D.Cycle)
    (hS : Disjoint c.verts S) (c' : (D.induce S).Cycle) : D.HasCyclePacking 2 :=
  hasCyclePacking_two_of_disjoint (hS.mono_right c'.verts_mapSubtypeVal_subset)

/-- A directed cycle `c` in `D` together with any cycle in `D - V(c)` (`D.induce c.vertsᶜ`) yields
two vertex-disjoint cycles in `D`. -/
theorem hasCyclePacking_two_of_cycle_and_compl {D : Digraph V} (c : D.Cycle)
    (c' : (D.induce c.vertsᶜ).Cycle) : D.HasCyclePacking 2 :=
  hasCyclePacking_two_of_cycle_and_induce c disjoint_compl_right c'

end DominationAndTwoCycles

/-! ### Section 2: Sorted Outdegree Sequences and the Forcing Relation -/

section OutDegreeForcing

/-- The nondecreasing outdegree sequence of `D : Digraph (Fin n)` indexed directly by `Fin n`. -/
noncomputable def outDegreeSeqFin {n : ℕ} (D : Digraph (Fin n)) : Fin n → ℕ :=
  fun i ↦ D.sortedOutDegreeSeq (i.cast (Fintype.card_fin n).symm)

lemma outDegreeSeqFin_def {n : ℕ} (D : Digraph (Fin n)) :
    outDegreeSeqFin D = fun i ↦ D.sortedOutDegreeSeq (i.cast (Fintype.card_fin n).symm) := by rfl

@[simp] theorem outDegreeSeqFin_apply {n : ℕ} (D : Digraph (Fin n)) (i : Fin n) :
    outDegreeSeqFin D i = D.sortedOutDegreeSeq (i.cast (Fintype.card_fin n).symm) := by rfl

/-- `outDegreeSeqFin D` is nondecreasing. -/
theorem monotone_outDegreeSeqFin {n : ℕ} (D : Digraph (Fin n)) : Monotone (outDegreeSeqFin D) :=
  fun _ _ hij ↦ D.monotone_sortedOutDegreeSeq hij

/-- Sublevel-count characterization of `k ≤ outDegreeSeqFin D i`. -/
theorem le_outDegreeSeqFin_iff {n : ℕ} {D : Digraph (Fin n)} {i : Fin n} {k : ℕ} :
    k ≤ outDegreeSeqFin D i ↔ #{v : Fin n | D.outDegree v < k} ≤ i.val := by
  rw [outDegreeSeqFin_apply, Digraph.le_sortedOutDegreeSeq_iff, Fin.val_cast]

/-- Strict upper-bound characterization of `outDegreeSeqFin D i < k`. -/
theorem outDegreeSeqFin_lt_iff {n : ℕ} {D : Digraph (Fin n)} {i : Fin n} {k : ℕ} :
    outDegreeSeqFin D i < k ↔ i.val < #{v : Fin n | D.outDegree v < k} := by
  rw [outDegreeSeqFin_apply, Digraph.sortedOutDegreeSeq_lt_iff, Fin.val_cast]

/-- Every entry of `outDegreeSeqFin D` is at most `n` (since parallel arcs are absent). -/
theorem outDegreeSeqFin_le_n {n : ℕ} (D : Digraph (Fin n)) (i : Fin n) :
    outDegreeSeqFin D i ≤ n := by
  refine Nat.le_of_lt_succ (outDegreeSeqFin_lt_iff.mpr ?_)
  have huniv : ({v : Fin n | D.outDegree v < n + 1} : Finset (Fin n)) = Finset.univ := by
    ext v; simp only [mem_filter, mem_univ, true_and, iff_true]
    exact Nat.lt_succ_of_le (by simpa using D.outDegree_le_card v)
  rw [huniv, Finset.card_fin]; exact i.isLt

/-- In a loopless digraph on `Fin n`, every entry of `outDegreeSeqFin D` is strictly less than
`n`. -/
theorem outDegreeSeqFin_lt_n_of_isLoopless {n : ℕ} {D : Digraph (Fin n)} (hD : D.IsLoopless)
    (i : Fin n) : outDegreeSeqFin D i < n := by
  classical
  rw [outDegreeSeqFin_lt_iff]
  have huniv : ({v : Fin n | D.outDegree v < n} : Finset (Fin n)) = Finset.univ := by
    ext v; simp only [mem_filter, mem_univ, true_and, iff_true]
    have hsub : (D.outNeighborSet v).toFinset ⊆ Finset.univ.erase v := fun w hw ↦
      Finset.mem_erase.mpr ⟨(hD.ne_of_adj (Set.mem_toFinset.mp hw)).symm, Finset.mem_univ w⟩
    have hcard := Finset.card_le_card hsub
    have hdeg : D.outDegree v = (D.outNeighborSet v).toFinset.card := by
      rw [Digraph.outDegree_def, Set.ncard_eq_toFinset_card']
    have herase : (Finset.univ.erase v).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
    have hi := i.isLt; omega
  rw [huniv, Finset.card_fin]; exact i.isLt

/-- For a nondecreasing sequence `d : Fin n → ℕ`, `D.sortedOutDegreeSeq` matches `d` on `V` if and
only if `V` admits an enumeration `e : Fin n ≃ V` with `D.outDegree (e i) = d i` for all `i`. -/
theorem sortedOutDegreeSeq_eq_iff_exists_equiv {V : Type*} [Fintype V] {D : Digraph V} {n : ℕ}
    {d : Fin n → ℕ} (hd : Monotone d) :
    (∃ hV : Fintype.card V = n,
      (fun i : Fin n ↦ D.sortedOutDegreeSeq (i.cast hV.symm)) = d) ↔
      ∃ e : Fin n ≃ V, ∀ i : Fin n, D.outDegree (e i) = d i := by
  constructor
  · rintro ⟨hV, hseq⟩
    let castEq : Fin n ≃o Fin (Fintype.card V) := Fin.castOrderIso hV.symm
    let e₀ := Fintype.equivFin V
    let σ := Tuple.sort (D.outDegree ∘ e₀.symm)
    refine ⟨castEq.toEquiv.trans (σ.trans e₀.symm), fun i ↦ ?_⟩
    simpa [Digraph.sortedOutDegreeSeq_def, e₀, σ, castEq] using congrFun hseq i
  · rintro ⟨e, he⟩
    have hV : Fintype.card V = n := by simpa using Fintype.card_congr e.symm
    refine ⟨hV, ?_⟩
    let castEq : Fin (Fintype.card V) ≃o Fin n := Fin.castOrderIso hV
    have hcomp := Digraph.sortedOutDegreeSeq_eq_comp_sort D (e.symm.trans castEq.symm.toEquiv)
    have hfn : D.outDegree ∘ (e.symm.trans castEq.symm.toEquiv).symm = d ∘ castEq := by
      ext j; simp [he]
    have hsort : Tuple.sort (d ∘ castEq) = Equiv.refl _ :=
      Tuple.sort_eq_refl_iff_monotone.mpr (hd.comp castEq.monotone)
    rw [hcomp, hfn, hsort]; ext i; simp [castEq]

/-- On `Fin n`, for `Monotone d`, `outDegreeSeqFin D = d` holds if and only if some permutation
`σ : Equiv.Perm (Fin n)` satisfies `D.outDegree (σ i) = d i` for all `i`. -/
theorem outDegreeSeqFin_eq_iff_exists_perm {n : ℕ} {D : Digraph (Fin n)} {d : Fin n → ℕ}
    (hd : Monotone d) :
    outDegreeSeqFin D = d ↔ ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, D.outDegree (σ i) = d i := by
  refine ⟨fun h ↦ (sortedOutDegreeSeq_eq_iff_exists_equiv hd).mp ⟨Fintype.card_fin n, h⟩,
    fun ⟨σ, hσ⟩ ↦ ?_⟩
  exact ((sortedOutDegreeSeq_eq_iff_exists_equiv (D := D) hd).mpr ⟨σ, hσ⟩).2

/-- If every vertex `i : Fin n` has `D.outDegree i = d i` for a monotone sequence `d`, then
`outDegreeSeqFin D = d`. -/
theorem outDegreeSeqFin_eq_of_outDegree_eq {n : ℕ} {D : Digraph (Fin n)} {d : Fin n → ℕ}
    (hd : Monotone d) (hdeg : ∀ i : Fin n, D.outDegree i = d i) : outDegreeSeqFin D = d :=
  (outDegreeSeqFin_eq_iff_exists_perm hd).mpr ⟨Equiv.refl _, hdeg⟩

/-- The sequence cycle-forcing relation `(d₁, …, dₙ) → k`: every digraph on `n` vertices whose
sorted outdegree sequence equals `d` contains `k` pairwise vertex-disjoint directed cycles. -/
def ForcesDisjointCycles {n : ℕ} (d : Fin n → ℕ) (k : ℕ) : Prop :=
  ∀ D : Digraph (Fin n), outDegreeSeqFin D = d → D.HasCyclePacking k

lemma forcesDisjointCycles_def {n : ℕ} (d : Fin n → ℕ) (k : ℕ) :
    ForcesDisjointCycles d k =
      ∀ D : Digraph (Fin n), outDegreeSeqFin D = d → D.HasCyclePacking k := by rfl

@[grind =] theorem forcesDisjointCycles_iff {n : ℕ} {d : Fin n → ℕ} {k : ℕ} :
    ForcesDisjointCycles d k ↔
      ∀ D : Digraph (Fin n), outDegreeSeqFin D = d → D.HasCyclePacking k := by rfl

/-- `ForcesDisjointCycles d k` is equivalent to the corresponding cycle-packing property across all
finite vertex types `V : Type u` of cardinality `n`. -/
theorem forcesDisjointCycles_iff_fintype.{u} {n : ℕ} {d : Fin n → ℕ} {k : ℕ} :
    ForcesDisjointCycles d k ↔
      ∀ {V : Type u} [Fintype V] (hV : Fintype.card V = n) (D : Digraph V),
        (fun i : Fin n ↦ D.sortedOutDegreeSeq (i.cast hV.symm)) = d → D.HasCyclePacking k := by
  constructor
  · intro h V _ hV D hseq
    let e : V ≃ Fin n := (Fintype.equivFin V).trans (Fin.castOrderIso hV).toEquiv
    let φ : D.Iso (D.mapEquiv e) := D.isoMapEquiv e
    refine φ.hasCyclePacking_iff.mpr (h (D.mapEquiv e) ?_)
    ext i; rw [outDegreeSeqFin_apply, ← hseq]
    simpa using (φ.sortedOutDegreeSeq_eq (i.cast hV.symm)).symm
  · intro h D hseq
    let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    let φ : D.Iso (D.mapEquiv e) := D.isoMapEquiv e
    refine φ.hasCyclePacking_iff.mpr (h (by simp) (D.mapEquiv e) ?_)
    ext i; rw [← hseq, outDegreeSeqFin_apply]
    simpa using (φ.sortedOutDegreeSeq_eq (i.cast (Fintype.card_fin n).symm)).symm

/-- For a nondecreasing sequence `d : Fin n → ℕ`, `ForcesDisjointCycles d k` holds if and only if
every digraph `D : Digraph (Fin n)` with `D.outDegree i = d i` for all `i` admits `k` disjoint
directed cycles. -/
theorem forcesDisjointCycles_iff_forall_outDegree {n : ℕ} {d : Fin n → ℕ} (hd : Monotone d)
    {k : ℕ} :
    ForcesDisjointCycles d k ↔
      ∀ D : Digraph (Fin n), (∀ i : Fin n, D.outDegree i = d i) → D.HasCyclePacking k := by
  refine ⟨fun h D hdeg ↦ h D (outDegreeSeqFin_eq_of_outDegree_eq hd hdeg), fun h D hseq ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := (outDegreeSeqFin_eq_iff_exists_perm hd).mp hseq
  let φ : D.Iso (D.mapEquiv σ.symm) := D.isoMapEquiv σ.symm
  refine φ.hasCyclePacking_iff.mpr (h (D.mapEquiv σ.symm) fun i ↦ ?_)
  have hdeg := φ.outDegree_eq (σ i)
  have happ : φ (σ i) = i := σ.symm_apply_apply i
  rw [happ] at hdeg; exact hdeg.trans (hσ i)

/-- **Spanning-subdigraph arc deletion**: if `d i ≤ E.outDegree i` for every vertex `i`, then `E`
contains a spanning subdigraph `D ≤ E` with exact outdegrees `D.outDegree i = d i`. -/
theorem exists_le_outDegree_eq {V : Type*} [Fintype V] (E : Digraph V) (d : V → ℕ)
    (hle : ∀ v : V, d v ≤ E.outDegree v) :
    ∃ D : Digraph V, D ≤ E ∧ ∀ v : V, D.outDegree v = d v := by
  classical
  have hsub : ∀ v : V, ∃ S : Finset V, S ⊆ (E.outNeighborSet v).toFinset ∧ S.card = d v :=
    fun v ↦ Finset.exists_subset_card_eq (by
      simpa [Digraph.outDegree_def, Set.ncard_eq_toFinset_card'] using hle v)
  choose S hSsub hScard using hsub
  refine ⟨⟨fun v w ↦ w ∈ S v⟩, fun v w hvw ↦ Set.mem_toFinset.mp (hSsub v hvw), fun v ↦ ?_⟩
  have hset : ({w : V | w ∈ S v} : Set V) = (S v : Set V) := rfl
  rw [Digraph.outDegree_def, Digraph.outNeighborSet_def, hset, Set.ncard_coe_finset, hScard]

/-- Contrapositive monotonicity of `ForcesDisjointCycles`: if a digraph `E : Digraph (Fin n)` has
`¬ E.HasCyclePacking k` and `d ≤ outDegreeSeqFin E` for a monotone sequence `d`, then
`¬ ForcesDisjointCycles d k`. -/
theorem not_forcesDisjointCycles_of_le {n : ℕ} {d : Fin n → ℕ} (hd : Monotone d) {k : ℕ}
    {E : Digraph (Fin n)} (hnot : ¬ E.HasCyclePacking k)
    (hle : ∀ i : Fin n, d i ≤ outDegreeSeqFin E i) : ¬ ForcesDisjointCycles d k := by
  obtain ⟨σ, hσ⟩ := (outDegreeSeqFin_eq_iff_exists_perm (monotone_outDegreeSeqFin E)).mp rfl
  let E' : Digraph (Fin n) := E.mapEquiv σ.symm
  let φ : E.Iso E' := E.isoMapEquiv σ.symm
  have hnot' : ¬ E'.HasCyclePacking k := fun h ↦ hnot (φ.hasCyclePacking_iff.mpr h)
  have hdeg' : ∀ i : Fin n, d i ≤ E'.outDegree i := fun i ↦ by
    have h1 := φ.outDegree_eq (σ i)
    have happ : φ (σ i) = i := σ.symm_apply_apply i
    rw [happ] at h1; rw [h1, hσ i]; exact hle i
  obtain ⟨D, hDE', hDdeg⟩ := exists_le_outDegree_eq E' d hdeg'
  rw [forcesDisjointCycles_iff_forall_outDegree hd]
  exact fun hforce ↦ hnot' ((hforce D hDdeg).mono hDE')

end OutDegreeForcing

/-! ### Section 3: Equivalence with the Canonical Bermond–Thomassen Conjecture -/

section BermondThomassenBridge

private lemma hasCyclePacking_of_loopless_bt {V : Type*} [Fintype V] {k : ℕ} (hk1 : 1 ≤ k)
    (hbt : ∀ j : ℕ, 1 ≤ j → j ≤ k → Digraph.BermondThomassenConjectureAt.{0} j)
    (D : Digraph V) (hdeg : 2 * k - 1 ≤ D.minOutDegree) : D.HasCyclePacking k := by
  classical
  let L : Finset V := D.loopedVertices.toFinset
  have hloops : ∀ v ∈ L, D.Adj v v := fun v hv ↦ by simpa [L] using hv
  by_cases hLk : k ≤ L.card
  · obtain ⟨L', hL'sub, hL'card⟩ := Finset.exists_subset_card_eq hLk
    let f : {v // v ∈ L'} ↪ D.Cycle :=
      ⟨fun v ↦ loopCycle (hloops v.1 (hL'sub v.2)), fun a b hEq ↦ by
        have hv := congrArg Digraph.Cycle.verts hEq
        simp only [verts_loopCycle, Set.singleton_eq_singleton_iff] at hv
        exact Subtype.ext hv⟩
    refine ⟨Finset.univ.map f, by simp [hL'card], fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩
    simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_univ, true_and] at hc₁ hc₂
    obtain ⟨a, rfl⟩ := hc₁; obtain ⟨b, rfl⟩ := hc₂
    have hab : a.1 ≠ b.1 := fun hEq ↦ hne (congrArg f (Subtype.ext hEq))
    change Disjoint (loopCycle (hloops a.1 (hL'sub a.2))).verts
      (loopCycle (hloops b.1 (hL'sub b.2))).verts
    simp [hab]
  · push Not at hLk
    let S : Set V := (L : Set V)ᶜ
    let D' : Digraph S := D.induce S
    have hD'loop : D'.IsLoopless := fun u hu ↦
      u.2 (by have hu' : D.Adj u.1 u.1 := Digraph.induce_adj.mp hu; simpa [L] using hu')
    have hVgt : L.card < Fintype.card V := by
      have hneV : Nonempty V := by
        by_contra hemp; rw [not_nonempty_iff] at hemp
        rw [Digraph.minOutDegree_def, Set.range_eq_empty_iff.mpr hemp, Nat.sInf_empty] at hdeg
        omega
      let v₀ : V := Classical.arbitrary V
      have hv₀ : 2 * k - 1 ≤ D.outDegree v₀ := hdeg.trans (D.minOutDegree_le v₀)
      have hcard := D.outDegree_le_card v₀; omega
    have hSne : Nonempty S := by
      obtain ⟨x, hx⟩ : (Lᶜ : Finset V).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_compl]; omega)
      exact ⟨⟨x, by simpa [S] using hx⟩⟩
    have hD'deg : 2 * (k - L.card) - 1 ≤ D'.minOutDegree := by
      rw [Digraph.le_minOutDegree_iff]; intro u
      have hbound : D.outDegree u.1 ≤ D'.outDegree u + L.card :=
        D.outDegree_le_outDegree_induce_compl_add L u
      have hu : 2 * k - 1 ≤ D.outDegree u.1 := hdeg.trans (D.minOutDegree_le u.1)
      omega
    have hpack' : D'.HasCyclePacking (k - L.card) := by
      let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
      let φ : D'.Iso (D'.mapEquiv e) := D'.isoMapEquiv e
      exact φ.hasCyclePacking_iff.mpr (hbt (k - L.card) (by omega) (Nat.sub_le k L.card)
        (D'.mapEquiv e) (φ.isLoopless_iff.mp hD'loop) (φ.minOutDegree_eq ▸ hD'deg))
    obtain ⟨Cs', hCs'card, hCs'disj⟩ := hpack'
    let g₁ : {v // v ∈ L} ↪ D.Cycle :=
      ⟨fun v ↦ loopCycle (hloops v.1 v.2), fun a b hEq ↦ by
        have hv := congrArg Digraph.Cycle.verts hEq
        simp only [verts_loopCycle, Set.singleton_eq_singleton_iff] at hv
        exact Subtype.ext hv⟩
    let g₂ : D'.Cycle ↪ D.Cycle :=
      ⟨Digraph.Cycle.mapSubtypeVal, Digraph.Cycle.mapSubtypeVal_injective⟩
    let A₁ : Finset D.Cycle := Finset.univ.map g₁
    let A₂ : Finset D.Cycle := Cs'.map g₂
    have hcross : ∀ (a : {v // v ∈ L}) (c' : D'.Cycle), Disjoint (g₁ a).verts (g₂ c').verts := by
      intro a c'; rw [Set.disjoint_left]; intro x hx₁ hx₂
      have hxa : x = a.1 := by
        change x ∈ (loopCycle (hloops a.1 a.2)).verts at hx₁; simpa using hx₁
      subst hxa; exact (c'.verts_mapSubtypeVal_subset hx₂) (Finset.mem_coe.mpr a.2)
    have hdisjA : Disjoint A₁ A₂ := by
      rw [Finset.disjoint_left]; intro c hc₁ hc₂
      simp only [A₁, A₂, Finset.mem_map, Finset.mem_univ, true_and] at hc₁ hc₂
      obtain ⟨a, rfl⟩ := hc₁; obtain ⟨c', _, hEq⟩ := hc₂
      have hd := hcross a c'; rw [hEq, disjoint_self] at hd
      exact (g₁ a).verts_nonempty.ne_empty hd
    refine ⟨A₁ ∪ A₂, ?_, fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩
    · rw [Finset.card_union_of_disjoint hdisjA]
      simp only [A₁, A₂, Finset.card_map, Finset.card_univ, Fintype.card_coe, hCs'card]; omega
    · change Disjoint c₁.verts c₂.verts
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hc₁ hc₂
      rcases hc₁ with hc₁ | hc₁ <;> rcases hc₂ with hc₂ | hc₂
      · simp only [A₁, Finset.mem_map, Finset.mem_univ, true_and] at hc₁ hc₂
        obtain ⟨a, rfl⟩ := hc₁; obtain ⟨b, rfl⟩ := hc₂
        have hab : a.1 ≠ b.1 := fun hEq ↦ hne (congrArg g₁ (Subtype.ext hEq))
        change Disjoint (loopCycle (hloops a.1 a.2)).verts (loopCycle (hloops b.1 b.2)).verts
        simp [hab]
      · simp only [A₁, A₂, Finset.mem_map, Finset.mem_univ, true_and] at hc₁ hc₂
        obtain ⟨a, rfl⟩ := hc₁; obtain ⟨c', _, rfl⟩ := hc₂; exact hcross a c'
      · simp only [A₁, A₂, Finset.mem_map, Finset.mem_univ, true_and] at hc₁ hc₂
        obtain ⟨c', _, rfl⟩ := hc₁; obtain ⟨a, rfl⟩ := hc₂; exact (hcross a c').symm
      · simp only [A₂, Finset.mem_map] at hc₁ hc₂
        obtain ⟨c₁', hc₁', rfl⟩ := hc₁; obtain ⟨c₂', hc₂', rfl⟩ := hc₂
        have hd : Disjoint c₁'.verts c₂'.verts :=
          hCs'disj hc₁' hc₂' fun hEq ↦ hne (congrArg g₂ hEq)
        rw [Set.disjoint_left]; intro x hx₁ hx₂
        simp only [g₂, Function.Embedding.coeFn_mk, Digraph.Cycle.verts_mapSubtypeVal,
          Set.mem_image] at hx₁ hx₂
        obtain ⟨u₁, hu₁, rfl⟩ := hx₁; obtain ⟨u₂, hu₂, hEq⟩ := hx₂
        exact Set.disjoint_left.mp hd hu₁ (Subtype.val_injective hEq ▸ hu₂)

/-- Assuming `Digraph.BermondThomassenConjecture`, every nonempty sequence `d` with
`d₁ ≥ 2 * k - 1` forces `k` pairwise vertex-disjoint directed cycles in all digraphs (including
digraphs with self-loops). -/
theorem forcesDisjointCycles_of_bermondThomassenConjecture.{u}
    (hBT : Digraph.BermondThomassenConjecture.{u}) {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {d : Fin n → ℕ} (hd0 : 2 * k - 1 ≤ d ⟨0, hn⟩) :
    ForcesDisjointCycles d k := by
  have hBT0 : Digraph.BermondThomassenConjecture.{0} :=
    Digraph.bermondThomassenConjecture_iff_zero.mp hBT
  intro D hseq
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h0eq : D.minOutDegree = outDegreeSeqFin D ⟨0, hn⟩ := by
    rw [← D.sortedOutDegreeSeq_zero_eq_minOutDegree, outDegreeSeqFin_apply]; congr 1
  have h0 : outDegreeSeqFin D ⟨0, hn⟩ = d ⟨0, hn⟩ := congrFun hseq ⟨0, hn⟩
  exact hasCyclePacking_of_loopless_bt hk (fun j hj _ ↦ hBT0 j hj) D (by omega)

/-- `Digraph.BermondThomassenConjecture` is equivalent to the sequence-forcing implication
`d₁ ≥ 2 * k - 1 → (d₁, …, dₙ) → k` across all nonempty nondecreasing sequences `d`. -/
theorem bermondThomassenConjecture_iff_forall_forcesDisjointCycles.{u} :
    Digraph.BermondThomassenConjecture.{u} ↔
      ∀ (k n : ℕ) (hn : 1 ≤ n) (d : Fin n → ℕ),
        1 ≤ k → Monotone d → 2 * k - 1 ≤ d ⟨0, hn⟩ → ForcesDisjointCycles d k := by
  refine ⟨fun hBT k n hn d hk _hd hd0 ↦
    forcesDisjointCycles_of_bermondThomassenConjecture hBT hk hn hd0, fun h ↦ ?_⟩
  rw [Digraph.bermondThomassenConjecture_iff_fin]
  intro k hk n D _hloop hdeg
  by_cases hn0 : n = 0
  · subst hn0
    rw [Digraph.minOutDegree_def, Set.range_eq_empty_iff.mpr (by infer_instance),
      Nat.sInf_empty] at hdeg
    omega
  have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h0eq : D.minOutDegree = outDegreeSeqFin D ⟨0, hn⟩ := by
    rw [← D.sortedOutDegreeSeq_zero_eq_minOutDegree, outDegreeSeqFin_apply]; congr 1
  exact h k n hn (outDegreeSeqFin D) hk (monotone_outDegreeSeqFin D) (by omega) D rfl

/-- Extending `Digraph.BermondThomassenConjectureAt 2` (given `bermondThomassenConjectureAt_one`)
from loopless digraphs to arbitrary finite digraphs (permitting self-loops). -/
theorem hasCyclePacking_two_of_bermondThomassenConjectureAt_two
    (hBT2 : Digraph.BermondThomassenConjectureAt.{0} 2) {V : Type*} [Fintype V] (D : Digraph V)
    (hdeg : 3 ≤ D.minOutDegree) : D.HasCyclePacking 2 :=
  hasCyclePacking_of_loopless_bt (by omega)
    (fun j hj1 hj2 ↦ by
      interval_cases j
      · exact Digraph.bermondThomassenConjectureAt_one
      · exact hBT2)
    D hdeg

end BermondThomassenBridge

/-! ### Section 4: Large Outdegree Sequences (`IsRSLarge` and `IsLarge`) -/

section LargeSequences

/-- For integers `1 ≤ r ≤ s ≤ n`, a 1-indexed sequence `(d₁, …, dₙ)` represented by
`d : Fin n → ℕ` (`dⱼ = d ⟨j - 1, _⟩`) is `(r, s)`-large if:
(a) `dᵣ ≥ r` and `dₛ ≥ s + 1`, and
(b) whenever `n ≥ 2 * s - r + 2` and `d_{2s - r + 2} = s + 1`, there exists an integer
    `j ∈ [2 * s - r + 3, n]` with `dⱼ ≥ j`. -/
def IsRSLarge {n : ℕ} (d : Fin n → ℕ) (r s : ℕ) : Prop :=
  ∃ (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s ≤ n),
    r ≤ d ⟨r - 1, by omega⟩ ∧ s + 1 ≤ d ⟨s - 1, by omega⟩ ∧
    (∀ hlen : 2 * s - r + 2 ≤ n, d ⟨2 * s - r + 1, by omega⟩ = s + 1 →
      ∃ (j : ℕ) (hj : j ≤ n), 2 * s - r + 3 ≤ j ∧ j ≤ d ⟨j - 1, by omega⟩)

lemma isRSLarge_def {n : ℕ} (d : Fin n → ℕ) (r s : ℕ) :
    IsRSLarge d r s =
      ∃ (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s ≤ n),
        r ≤ d ⟨r - 1, by omega⟩ ∧ s + 1 ≤ d ⟨s - 1, by omega⟩ ∧
        (∀ hlen : 2 * s - r + 2 ≤ n, d ⟨2 * s - r + 1, by omega⟩ = s + 1 →
          ∃ (j : ℕ) (hj : j ≤ n), 2 * s - r + 3 ≤ j ∧ j ≤ d ⟨j - 1, by omega⟩) := by rfl

@[grind =] theorem isRSLarge_iff {n : ℕ} {d : Fin n → ℕ} {r s : ℕ} :
    IsRSLarge d r s ↔
      ∃ (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s ≤ n),
        r ≤ d ⟨r - 1, by omega⟩ ∧ s + 1 ≤ d ⟨s - 1, by omega⟩ ∧
        (∀ hlen : 2 * s - r + 2 ≤ n, d ⟨2 * s - r + 1, by omega⟩ = s + 1 →
          ∃ (j : ℕ) (hj : j ≤ n), 2 * s - r + 3 ≤ j ∧ j ≤ d ⟨j - 1, by omega⟩) := by rfl

/-- Constructor for `IsRSLarge` from explicit index bounds and conditions (a) and (b). -/
theorem IsRSLarge.mk' {n : ℕ} {d : Fin n → ℕ} {r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s ≤ n)
    (hdr : r ≤ d ⟨r - 1, by omega⟩) (hds : s + 1 ≤ d ⟨s - 1, by omega⟩)
    (hb : ∀ hlen : 2 * s - r + 2 ≤ n, d ⟨2 * s - r + 1, by omega⟩ = s + 1 →
      ∃ (j : ℕ) (hj : j ≤ n), 2 * s - r + 3 ≤ j ∧ j ≤ d ⟨j - 1, by omega⟩) :
    IsRSLarge d r s := by exact ⟨hr, hrs, hsn, hdr, hds, hb⟩

/-- Extract `1 ≤ r` from `IsRSLarge d r s`. -/
theorem IsRSLarge.one_le_r {n : ℕ} {d : Fin n → ℕ} {r s : ℕ} (h : IsRSLarge d r s) : 1 ≤ r := by
  exact h.1

/-- Extract `r ≤ s` from `IsRSLarge d r s`. -/
theorem IsRSLarge.r_le_s {n : ℕ} {d : Fin n → ℕ} {r s : ℕ} (h : IsRSLarge d r s) : r ≤ s := by
  exact h.2.1

/-- Extract `s ≤ n` from `IsRSLarge d r s`. -/
theorem IsRSLarge.s_le_n {n : ℕ} {d : Fin n → ℕ} {r s : ℕ} (h : IsRSLarge d r s) : s ≤ n := by
  exact h.2.2.1

/-- Extract `1 ≤ n` from `IsRSLarge d r s`. -/
theorem IsRSLarge.one_le_n {n : ℕ} {d : Fin n → ℕ} {r s : ℕ} (h : IsRSLarge d r s) : 1 ≤ n :=
  h.one_le_r.trans (h.r_le_s.trans h.s_le_n)

/-- Extract `r ≤ dᵣ` from `IsRSLarge d r s`. -/
theorem IsRSLarge.r_le_apply {n : ℕ} {d : Fin n → ℕ} {r s : ℕ} (h : IsRSLarge d r s) :
    r ≤ d ⟨r - 1, by have := h.one_le_r; have := h.r_le_s; have := h.s_le_n; omega⟩ := by
  exact h.2.2.2.1

/-- Extract `s + 1 ≤ dₛ` from `IsRSLarge d r s`. -/
theorem IsRSLarge.s_add_one_le_apply {n : ℕ} {d : Fin n → ℕ} {r s : ℕ} (h : IsRSLarge d r s) :
    s + 1 ≤ d ⟨s - 1, by have := h.one_le_r; have := h.r_le_s; have := h.s_le_n; omega⟩ := by
  exact h.2.2.2.2.1

/-- Extract condition (b) from `IsRSLarge d r s`. -/
theorem IsRSLarge.exists_ge_of_eq {n : ℕ} {d : Fin n → ℕ} {r s : ℕ} (h : IsRSLarge d r s)
    (hlen : 2 * s - r + 2 ≤ n)
    (heq : d ⟨2 * s - r + 1, by have := h.one_le_r; have := h.r_le_s; omega⟩ = s + 1) :
    ∃ (j : ℕ) (hj : j ≤ n), 2 * s - r + 3 ≤ j ∧
      j ≤ d ⟨j - 1, by have := h.one_le_r; have := h.r_le_s; omega⟩ := by
  exact h.2.2.2.2.2 hlen heq

/-- Specialization of `IsRSLarge d 1 s` to conditions (i) and (ii) of Section 3. -/
theorem isRSLarge_one_iff {n : ℕ} {d : Fin n → ℕ} {s : ℕ} :
    IsRSLarge d 1 s ↔
      ∃ (hs1 : 1 ≤ s) (hsn : s ≤ n),
        1 ≤ d ⟨0, by omega⟩ ∧ s + 1 ≤ d ⟨s - 1, by omega⟩ ∧
        (∀ hlen : 2 * s + 1 ≤ n, d ⟨2 * s, by omega⟩ = s + 1 →
          ∃ (j : ℕ) (hj : j ≤ n), 2 * s + 2 ≤ j ∧ j ≤ d ⟨j - 1, by omega⟩) := by
  rw [isRSLarge_iff]
  constructor
  · rintro ⟨_, hrs, hsn, hdr, hds, hb⟩
    refine ⟨hrs, hsn, hdr, hds, fun hlen heq ↦ ?_⟩
    have hidx : (⟨2 * s - 1 + 1, by omega⟩ : Fin n) = ⟨2 * s, by omega⟩ := by ext; dsimp; omega
    obtain ⟨j, hj, hjlo, hjd⟩ := hb (by omega) (hidx ▸ heq)
    exact ⟨j, hj, by omega, hjd⟩
  · rintro ⟨hs1, hsn, hd1, hds, hb⟩
    refine ⟨le_rfl, hs1, hsn, hd1, hds, fun hlen heq ↦ ?_⟩
    have hidx : (⟨2 * s, by omega⟩ : Fin n) = ⟨2 * s - 1 + 1, by omega⟩ := by ext; dsimp; omega
    obtain ⟨j, hj, hjlo, hjd⟩ := hb (by omega) (hidx ▸ heq)
    exact ⟨j, hj, by omega, hjd⟩

/-- A sequence `d : Fin n → ℕ` is large if it is `(r, s)`-large for some `1 ≤ r ≤ s ≤ n`. -/
def IsLarge {n : ℕ} (d : Fin n → ℕ) : Prop :=
  ∃ r s : ℕ, IsRSLarge d r s

lemma isLarge_def {n : ℕ} (d : Fin n → ℕ) : IsLarge d = ∃ r s : ℕ, IsRSLarge d r s := by rfl

@[simp, grind =] theorem isLarge_iff {n : ℕ} {d : Fin n → ℕ} :
    IsLarge d ↔ ∃ r s : ℕ, IsRSLarge d r s := by rfl

/-- Every nonempty nondecreasing sequence `d : Fin n → ℕ` with `d₁ ≥ 3` is `(1, 1)`-large. -/
theorem isRSLarge_one_one_of_three_le {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ} (hd : Monotone d)
    (hd0 : 3 ≤ d ⟨0, hn⟩) : IsRSLarge d 1 1 := by
  rw [isRSLarge_one_iff]
  have h0 : d ⟨1 - 1, by omega⟩ = d ⟨0, hn⟩ := rfl
  refine ⟨le_rfl, hn, by omega, by omega, fun hlen heq ↦ ?_⟩
  have hge : 3 ≤ d ⟨2, by omega⟩ := hd0.trans (hd (by simp [Fin.le_iff_val_le_val]))
  have heq' : d ⟨2, by omega⟩ = 2 := heq; omega

/-- Every nonempty sequence `d : Fin n → ℕ` with `dₙ ≥ n + 1` is `(n, n)`-large. -/
theorem isRSLarge_self_of_lt {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hdn : n < d ⟨n - 1, by omega⟩) : IsRSLarge d n n :=
  IsRSLarge.mk' hn le_rfl le_rfl (by omega) (by omega) (fun _ _ ↦ by omega)

end LargeSequences

/-! ### Section 5: Transitive Tournaments, Lemma 2.1, and Fact 2.2 -/

section Preliminaries

/-- The canonical transitive tournament `Tₙ` on `Fin n`, with an arc `i → j` whenever `j < i`. -/
def transitiveTournament (n : ℕ) : Digraph (Fin n) where
  Adj i j := j < i

lemma transitiveTournament_def (n : ℕ) :
    transitiveTournament n = ⟨fun i j : Fin n ↦ j < i⟩ := by rfl

@[simp, grind =] theorem transitiveTournament_adj {n : ℕ} {i j : Fin n} :
    (transitiveTournament n).Adj i j ↔ j < i := by rfl

/-- `transitiveTournament n` is a tournament. -/
theorem isTournament_transitiveTournament (n : ℕ) : (transitiveTournament n).IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun i hi ↦ lt_irrefl i hi, fun i j hne ↦ ?_⟩
  simp only [transitiveTournament_adj]
  exact ⟨fun hji hij ↦ lt_asymm hji hij, fun hnot ↦ lt_of_le_of_ne (not_lt.mp hnot) hne.symm⟩

/-- `transitiveTournament n` is acyclic. -/
theorem isAcyclic_transitiveTournament (n : ℕ) : (transitiveTournament n).IsAcyclic := by
  have hlt : ∀ {a b : Fin n}, Relation.TransGen (transitiveTournament n).Adj a b → b < a := by
    intro a b h; induction h with
    | single h => exact h
    | tail _ h ih => exact lt_trans h ih
  exact Digraph.isAcyclic_iff.mpr fun v hv ↦ lt_irrefl v (hlt hv)

/-- Any acyclic digraph contains no directed cycle (`¬ D.HasCyclePacking 1`). -/
theorem not_hasCyclePacking_one_of_isAcyclic {V : Type*} {D : Digraph V} (hD : D.IsAcyclic) :
    ¬ D.HasCyclePacking 1 := by
  rintro ⟨Cs, hcard, _⟩
  obtain ⟨c, _⟩ := Finset.card_pos.mp (by omega : 0 < Cs.card)
  induction c using Digraph.Cycle.ind with
  | h C hC =>
    have hwalk : ∀ {L : List V} (hL : L ≠ []), L.IsChain D.Adj →
        L.head hL = L.getLast hL ∨ Relation.TransGen D.Adj (L.head hL) (L.getLast hL) := by
      intro L; induction L with
      | nil => intro hL; exact (hL rfl).elim
      | cons a t ih =>
        intro _ hchain; cases t with
        | nil => exact .inl rfl
        | cons b t' =>
          obtain ⟨hab, ht⟩ := List.isChain_cons_cons.mp hchain
          rcases ih (List.cons_ne_nil b t') ht with hEq | htg
          · simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b t')]
            exact .inr (hEq ▸ .single hab)
          · simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b t')]
            exact .inr (.head hab htg)
    have htrans : Relation.TransGen D.Adj (C.head hC.ne_nil) (C.head hC.ne_nil) := by
      rcases hwalk hC.ne_nil hC.isChain with hEq | htg
      · exact .single (hEq ▸ hC.adj_getLast_head)
      · exact htg.tail hC.adj_getLast_head
    exact hD.not_transGen_self _ htrans

/-- `transitiveTournament n` contains no directed cycle. -/
theorem not_hasCyclePacking_one_transitiveTournament (n : ℕ) :
    ¬ (transitiveTournament n).HasCyclePacking 1 :=
  not_hasCyclePacking_one_of_isAcyclic (isAcyclic_transitiveTournament n)

/-- Vertex `i : Fin n` in `transitiveTournament n` has outdegree `i.val`. -/
@[simp] theorem outDegree_transitiveTournament {n : ℕ} (i : Fin n) :
    (transitiveTournament n).outDegree i = i.val := by
  have hset : (transitiveTournament n).outNeighborSet i = ↑(Finset.Iio i) := by
    ext j; simp [Digraph.mem_outNeighborSet_iff]
  rw [Digraph.outDegree_def, hset, Set.ncard_coe_finset, Fin.card_Iio]

/-- The sorted outdegree sequence of `transitiveTournament n` is `(0, 1, …, n - 1)`. -/
@[simp] theorem outDegreeSeqFin_transitiveTournament (n : ℕ) :
    outDegreeSeqFin (transitiveTournament n) = fun i : Fin n ↦ i.val :=
  outDegreeSeqFin_eq_of_outDegree_eq (fun _ _ h ↦ h) outDegree_transitiveTournament

/-- Digraph-level cycle existence criterion from a single outdegree-sequence inequality: if a
finite digraph `D` has at most `j - 1` vertices of outdegree `< j` for some `1 ≤ j ≤ |V|`, then
`D` contains a directed cycle. -/
theorem nonempty_cycle_of_card_outDegree_lt_le {V : Type*} [Fintype V] {D : Digraph V} {j : ℕ}
    (hj1 : 1 ≤ j) (hjV : j ≤ Fintype.card V)
    (hcard : #{v : V | D.outDegree v < j} ≤ j - 1) : Nonempty D.Cycle := by
  classical
  let low : Finset V := Finset.univ.filter (fun v ↦ D.outDegree v < j)
  have hlow : low.card ≤ j - 1 := hcard
  obtain ⟨W, hlowW, hWcard⟩ := Finset.exists_superset_card_eq hlow (by omega)
  let S : Set V := (W : Set V)ᶜ
  have hSne : Nonempty S := by
    obtain ⟨x, hx⟩ : (Wᶜ : Finset V).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_compl, hWcard]; omega)
    exact ⟨⟨x, by simpa [S] using hx⟩⟩
  have hpos : ∀ u : S, 0 < (D.induce S).outDegree u := fun u ↦ by
    have hu_not_low : u.1 ∉ low := fun hmem ↦ u.2 (Finset.mem_coe.mpr (hlowW hmem))
    have hu_deg : j ≤ D.outDegree u.1 := not_lt.mp (by simpa [low] using hu_not_low)
    have hbound := D.outDegree_le_outDegree_induce_compl_add W u
    change 0 < (D.induce (W : Set V)ᶜ).outDegree u; omega
  obtain ⟨c⟩ := Digraph.exists_cycle_of_forall_outDegree_pos_fintype hpos
  exact ⟨c.mapSubtypeVal⟩

/-- `Fin n`-indexed form of Lemma 2.1: `(d₁, …, dₙ) → 1` holds for a nondecreasing sequence `d`
if and only if `i.val + 1 ≤ d i` for some `i : Fin n`. -/
theorem forcesDisjointCycles_one_iff_fin {n : ℕ} {d : Fin n → ℕ} (hd : Monotone d) :
    ForcesDisjointCycles d 1 ↔ ∃ i : Fin n, i.val + 1 ≤ d i := by
  constructor
  · intro h; by_contra hno; push Not at hno
    have hle : ∀ i : Fin n, d i ≤ outDegreeSeqFin (transitiveTournament n) i := fun i ↦ by
      rw [outDegreeSeqFin_transitiveTournament]; dsimp only; have := hno i; omega
    exact not_forcesDisjointCycles_of_le hd (not_hasCyclePacking_one_transitiveTournament n) hle h
  · rintro ⟨i, hi⟩ D hseq
    have hcard : #{v : Fin n | D.outDegree v < i.val + 1} ≤ i.val :=
      le_outDegreeSeqFin_iff.mp (hseq.symm ▸ hi)
    obtain ⟨c⟩ := nonempty_cycle_of_card_outDegree_lt_le (j := i.val + 1) (by omega)
      (by rw [Fintype.card_fin]; exact Nat.succ_le_of_lt i.isLt) hcard
    exact ⟨{c}, Finset.card_singleton c, by simp⟩

/-- **Single-cycle forcing characterization**: a nondecreasing sequence `(d₁, …, dₙ)` forces a
directed cycle (`ForcesDisjointCycles d 1`) if and only if `dⱼ ≥ j` for some `1 ≤ j ≤ n`. -/
theorem forcesDisjointCycles_one_iff {n : ℕ} {d : Fin n → ℕ} (hd : Monotone d) :
    ForcesDisjointCycles d 1 ↔
      ∃ (j : ℕ) (hj : 1 ≤ j ∧ j ≤ n), j ≤ d ⟨j - 1, by omega⟩ := by
  rw [forcesDisjointCycles_one_iff_fin hd]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.val + 1, ⟨by omega, Nat.succ_le_of_lt i.isLt⟩, by simpa using hi⟩,
    fun ⟨j, ⟨hj1, _⟩, hjd⟩ ↦ ⟨⟨j - 1, by omega⟩, by simpa [Nat.sub_add_cancel hj1] using hjd⟩⟩

/-- Delete the `k`-th term (`k : Fin n`) from a sequence `d : Fin n → ℕ`, yielding a sequence
of length `n - 1`. -/
def deleteTerm {n : ℕ} (d : Fin n → ℕ) (k : Fin n) : Fin (n - 1) → ℕ :=
  fun i ↦ if i.val < k.val then d ⟨i.val, by omega⟩ else d ⟨i.val + 1, by omega⟩

lemma deleteTerm_def {n : ℕ} (d : Fin n → ℕ) (k : Fin n) :
    deleteTerm d k =
      fun i ↦ if i.val < k.val then d ⟨i.val, by omega⟩ else d ⟨i.val + 1, by omega⟩ := by rfl

@[simp] theorem deleteTerm_apply {n : ℕ} (d : Fin n → ℕ) (k : Fin n) (i : Fin (n - 1)) :
    deleteTerm d k i =
      if i.val < k.val then d ⟨i.val, by omega⟩ else d ⟨i.val + 1, by omega⟩ := by rfl

/-- Deleting one term from a monotone sequence preserves monotonicity. -/
theorem monotone_deleteTerm {n : ℕ} {d : Fin n → ℕ} (hd : Monotone d) (k : Fin n) :
    Monotone (deleteTerm d k) := by
  intro i j hij; rw [Fin.le_iff_val_le_val] at hij; simp only [deleteTerm_apply]
  split_ifs <;> first | omega | exact hd (by simp only [Fin.le_iff_val_le_val]; omega)

/-- Every entry of `deleteTerm d k` is at least the corresponding prefix entry of a monotone
sequence `d`. -/
theorem le_deleteTerm_apply {n : ℕ} {d : Fin n → ℕ} (hd : Monotone d) (k : Fin n)
    (i : Fin (n - 1)) : d ⟨i.val, by omega⟩ ≤ deleteTerm d k i := by
  simp only [deleteTerm_apply]; split_ifs
  · exact le_rfl
  · exact hd (by simp only [Fin.le_iff_val_le_val]; omega)

/-- **Preservation of `(r, s)`-largeness under deleting one term**: if `s < n` and a
nondecreasing `(r, s)`-large sequence `d : Fin n → ℕ` satisfies `dₙ < n`, then every sequence
obtained from `d` by deleting one arbitrary term is also `(r, s)`-large. -/
theorem IsRSLarge.deleteTerm {n r s : ℕ} (hsn : s < n) {d : Fin n → ℕ} (hd : Monotone d)
    (hdn : d ⟨n - 1, by omega⟩ < n) (hlarge : IsRSLarge d r s) (k : Fin n) :
    IsRSLarge (Papers.arxiv_2205_10826.deleteTerm d k) r s := by
  have hr1 := hlarge.one_le_r
  have hrs := hlarge.r_le_s
  refine IsRSLarge.mk' hr1 hrs (by omega)
    (hlarge.r_le_apply.trans (le_deleteTerm_apply hd k ⟨r - 1, by omega⟩))
    (hlarge.s_add_one_le_apply.trans (le_deleteTerm_apply hd k ⟨s - 1, by omega⟩))
    fun hlen heq ↦ ?_
  have hds := hlarge.s_add_one_le_apply
  have hd_mono : d ⟨s - 1, by omega⟩ ≤ d ⟨2 * s - r + 1, by omega⟩ :=
    hd (by simp only [Fin.le_iff_val_le_val]; omega)
  have hd_le_e : d ⟨2 * s - r + 1, by omega⟩ ≤
      Papers.arxiv_2205_10826.deleteTerm d k ⟨2 * s - r + 1, by omega⟩ :=
    le_deleteTerm_apply hd k ⟨2 * s - r + 1, by omega⟩
  obtain ⟨j, hj, hjlo, hjd⟩ := hlarge.exists_ge_of_eq (by omega) (by omega)
  have hj_lt_n : j ≤ n - 1 := by
    by_contra hgt; have hjn : j = n := by omega
    subst hjn; omega
  exact ⟨j, hj_lt_n, hjlo, hjd.trans (le_deleteTerm_apply hd k ⟨j - 1, by omega⟩)⟩

/-- If `D' : Digraph {v : Fin n // v ≠ x}` has the exact same outdegrees as `D` at all vertices
`v ≠ x`, then its sorted outdegree sequence equals `deleteTerm (outDegreeSeqFin D) k` for some
index `k : Fin n`. -/
theorem exists_deleteTerm_eq_sortedOutDegreeSeq {n : ℕ} {D : Digraph (Fin n)} (x : Fin n)
    {D' : Digraph {v : Fin n // v ≠ x}}
    (hdeg : ∀ u : {v : Fin n // v ≠ x}, D'.outDegree u = D.outDegree u.1) :
    ∃ (k : Fin n) (hcard : Fintype.card {v : Fin n // v ≠ x} = n - 1),
      (fun i : Fin (n - 1) ↦ D'.sortedOutDegreeSeq (i.cast hcard.symm)) =
        deleteTerm (outDegreeSeqFin D) k := by
  obtain ⟨σ, hσ⟩ := (outDegreeSeqFin_eq_iff_exists_perm (monotone_outDegreeSeqFin D)).mp rfl
  let k : Fin n := σ.symm x
  have hσk : σ k = x := σ.apply_symm_apply x
  let step : Fin (n - 1) → Fin n := fun i ↦
    if i.val < k.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
  have hstep_ne : ∀ i : Fin (n - 1), step i ≠ k := fun i hEq ↦ by
    have hv := congrArg Fin.val hEq
    dsimp only [step] at hv; split_ifs at hv <;> simp only at hv <;> omega
  let e₁ : Fin (n - 1) ≃ {y : Fin n // y ≠ k} :=
    { toFun := fun i ↦ ⟨step i, hstep_ne i⟩
      invFun := fun y ↦
        if h : y.1.val < k.val then ⟨y.1.val, by have := k.isLt; omega⟩
        else ⟨y.1.val - 1, by have := y.1.isLt; have := Fin.val_ne_of_ne y.2; omega⟩
      left_inv := fun i ↦ by
        ext; dsimp only [step]
        by_cases hi : i.val < k.val
        · simp [hi]
        · have hnot : ¬ (⟨i.val + 1, by omega⟩ : Fin n).val < k.val := by simp; omega
          simp [hi, hnot]
      right_inv := fun y ↦ by
        have hne : y.1.val ≠ k.val := Fin.val_ne_of_ne y.2
        ext; dsimp only [step]
        by_cases hy : y.1.val < k.val
        · simp [hy]
        · have hnot : ¬ (⟨y.1.val - 1, by have := y.1.isLt; omega⟩ : Fin (n - 1)).val < k.val := by
            simp; omega
          simp [hy, hnot]; omega }
  let e₂ : {y : Fin n // y ≠ k} ≃ {v : Fin n // v ≠ x} :=
    { toFun := fun y ↦ ⟨σ y.1, fun hEq ↦ y.2 (σ.injective (hEq.trans hσk.symm))⟩
      invFun := fun u ↦ ⟨σ.symm u.1, fun hEq ↦ u.2 (by
        have h := congrArg σ hEq; rw [σ.apply_symm_apply, hσk] at h; exact h)⟩
      left_inv := fun y ↦ Subtype.ext (σ.symm_apply_apply y.1)
      right_inv := fun u ↦ Subtype.ext (σ.apply_symm_apply u.1) }
  let e : Fin (n - 1) ≃ {v : Fin n // v ≠ x} := e₁.trans e₂
  have he_deg : ∀ i : Fin (n - 1), D'.outDegree (e i) = deleteTerm (outDegreeSeqFin D) k i := by
    intro i; rw [hdeg (e i)]
    change D.outDegree (σ (step i)) = deleteTerm (outDegreeSeqFin D) k i
    rw [hσ (step i), deleteTerm_apply]; dsimp only [step]; split_ifs <;> rfl
  obtain ⟨hcard, hseq⟩ :=
    (sortedOutDegreeSeq_eq_iff_exists_equiv
      (monotone_deleteTerm (monotone_outDegreeSeqFin D) k)).mpr ⟨e, he_deg⟩
  exact ⟨k, hcard, hseq⟩

end Preliminaries

end Papers.arxiv_2205_10826
