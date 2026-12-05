module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald G. Saari, "Connecting Arrow's
   Theorem, Voting Theory, and the Traveling Salesperson Problem", arXiv:2204.13230,
   https://arxiv.org/abs/2204.13230. Original paper copyright (c) 2022 Donald G. Saari, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.GroupTheory.Perm.Cycle.Type

import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symmetric Traveling Salesperson Problem and Orthogonal Tour Decomposition

This module formalizes the orthogonal decomposition of the symmetric edge space
$\mathbb{R}_S^{\binom{n}{2}}$ and its consequences for the symmetric Traveling Salesperson Problem
(TSP) under standard Lean axioms.

Given a weighted undirected complete graph on $n$ vertices represented as a vector
$g \in \mathbb{R}_S^{\binom{n}{2}}$, we define the incident vertex totals $S_S(A_j)$ and the
average Hamiltonian circuit length $T(\mathcal{G}^n_S) = \frac{1}{n-1}\sum_{j=1}^n S_S(A_j)$, prove
that $T(\mathcal{G}^n_S)$ equals the arithmetic mean of circuit lengths over all $(n-1)!$ cyclic
permutations of $\mathrm{Fin}\, n$ for $n \ge 3$, and construct the orthogonal decomposition
$\mathbb{R}_S^{\binom{n}{2}} = \mathbb{V}_S^n \oplus \mathbb{C}_S^n$ into the $n$-dimensional
vertex-potential subspace $\mathbb{V}_S^n$ and the $\bigl(\binom{n}{2} - n\bigr)$-dimensional
cyclic subspace $\mathbb{C}_S^n = (\mathbb{V}_S^n)^\perp$ of zero-vertex-sum weights.

From this decomposition we prove the explicit closed-form orthogonal projection formulas, the main
symmetric TSP tour decomposition
`symWalkLength g p = symWalkLength (symCyclicProj n g) p + avgHamiltonianLength g` for every
Hamiltonian cycle `p`, the negative-arc property of the cyclic component, the $n$-smallest-arcs
lower bound, and the complete six-vertex benchmark $\mathcal{G}^6_S$ including global optimality of
its shortest Hamiltonian tour of length $13$.

## Main declarations

* `Papers.arxiv_2204_13230.SymEdge`: Undirected non-diagonal edges
  `{e : Sym2 (Fin n) // ¬e.IsDiag}` of the complete graph on `Fin n`, with cardinality `n.choose 2`.
* `Papers.arxiv_2204_13230.SymPairSpace`: Euclidean space `EuclideanSpace ℝ (SymEdge n)` modeling
  $\mathbb{R}_S^{\binom{n}{2}}$, together with `symEntry`, `ofSymFun`, `symVertexSum`, and
  `avgHamiltonianLength`.
* `Papers.arxiv_2204_13230.symWalkLength`: Total weight of a walk in `(⊤ : SimpleGraph (Fin n))`
  under symmetric edge weights, and `mean_cycle_tour_eq_avgHamiltonianLength` proving that the mean
  over all `(n - 1)!` full `n`-cycles equals `avgHamiltonianLength g`.
* `Papers.arxiv_2204_13230.symPotentialSubspace`, `Papers.arxiv_2204_13230.symCyclicSubspace`,
  `Papers.arxiv_2204_13230.symPotentialProj`, `Papers.arxiv_2204_13230.symCyclicProj`:
  Orthogonal decomposition $\mathbb{R}_S^{\binom{n}{2}} = \mathbb{V}_S^n \oplus \mathbb{C}_S^n$,
  dimension formulas, zero-vertex-sum characterization, and closed-form coordinate projections.
* `Papers.arxiv_2204_13230.symWalkLength_hamiltonianCycle_eq`: Main symmetric TSP decomposition
  along Hamiltonian cycles, equivalence of tour minimization, negative-arc theorem, and the
  $n$-smallest-arcs lower bound `avgHamiltonianLength_add_min_n_edges_le_symWalkLength`.
* `Papers.arxiv_2204_13230.fig4SymGraph`, `Papers.arxiv_2204_13230.fig5ShortestTour`,
  `Papers.arxiv_2204_13230.thirteen_le_symWalkLength_fig4SymGraph`: Six-vertex benchmark
  $\mathcal{G}^6_S$, its cyclic projection, lower bound $12$, tour of length $13$, and global
  optimality over all Hamiltonian cycles.

## Source correspondence

* Section 3.2 (`main.tex`, lines 557–748):
  - Vertex totals $S_S(A_j)$ and average tour length $T(\mathcal{G}^n_S)$ (,
    lines 611–617): `symVertexSum`, `avgHamiltonianLength`,
    `mean_cycle_tour_eq_avgHamiltonianLength`.
  - Orthogonal decomposition $\mathbb{R}_S^{\binom{n}{2}} = \mathbb{V}_S^n \oplus \mathbb{C}_S^n$,
    tour identity, negative incident arcs, and $n$-smallest-arcs lower bound (lines 557–560,
    718–733): `symPotentialSubspace`, `symCyclicSubspace`, `symPotentialProj`, `symCyclicProj`,
    `symEntry_symPotentialProj`, `symWalkLength_hamiltonianCycle_eq`,
    `exists_symEntry_symCyclicProj_neg`, `avgHamiltonianLength_add_min_n_edges_le_symWalkLength`.
  - Six-vertex example $\mathcal{G}^6_S$ in Figures 4 and 5 and optimal tour (,
    lines 564–748): `fig4SymGraph`, `symVertexSum_fig4SymGraph`,
    `avgHamiltonianLength_fig4SymGraph`, `symEntry_symCyclicProj_fig4SymGraph`,
    `fig5ShortestTour`, `symWalkLength_fig4SymGraph_fig5ShortestTour`,
    `thirteen_le_symWalkLength_fig4SymGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_13230

open scoped BigOperators RealInnerProductSpace

/-! ### 1. Symmetric Edge Space and Vertex Totals -/

/-- Undirected non-loop edges on `Fin n`, indexing the $\binom{n}{2}$ coordinates of
$\mathbb{R}_S^{\binom{n}{2}}$. -/
abbrev SymEdge (n : ℕ) : Type := {e : Sym2 (Fin n) // ¬ e.IsDiag}

/-- Construct an undirected edge in `SymEdge n` from two distinct vertices. -/
def symEdgeMk {n : ℕ} (i j : Fin n) (h : i ≠ j) : SymEdge n :=
  ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr h⟩

@[simp, grind =] theorem coe_symEdgeMk {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    (symEdgeMk i j h : Sym2 (Fin n)) = s(i, j) := by rfl

theorem symEdgeMk_comm {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    symEdgeMk j i h.symm = symEdgeMk i j h := Subtype.ext Sym2.eq_swap

/-- The number of undirected edges in `SymEdge n` is $\binom{n}{2}$. -/
theorem card_symEdge (n : ℕ) : Fintype.card (SymEdge n) = n.choose 2 := by
  have heq : Fintype.card (SymEdge n) = (⊤ : SimpleGraph (Fin n)).edgeFinset.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun e => ⟨e.1, SimpleGraph.mem_edgeFinset.mpr (by simp [e.2])⟩
        invFun := fun e => ⟨e.1, (⊤ : SimpleGraph (Fin n)).not_isDiag_of_mem_edgeFinset e.2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [heq, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

/-- Euclidean space $\mathbb{R}_S^{\binom{n}{2}}$ of symmetric edge weights on `Fin n`. -/
abbrev SymPairSpace (n : ℕ) : Type := EuclideanSpace ℝ (SymEdge n)

/-- The real dimension of `SymPairSpace n` is $\binom{n}{2}$. -/
theorem finrank_symPairSpace (n : ℕ) : Module.finrank ℝ (SymPairSpace n) = n.choose 2 := by
  rw [finrank_euclideanSpace, card_symEdge]

/-- Symmetric matrix-style entry lookup on `SymPairSpace n`, returning `0` on the diagonal `i = j`
and the undirected edge coordinate on `s(i, j)` for `i ≠ j`. -/
def symEntry {n : ℕ} (g : SymPairSpace n) (i j : Fin n) : ℝ :=
  if h : i = j then 0 else g (symEdgeMk i j h)

theorem symEntry_def {n : ℕ} (g : SymPairSpace n) (i j : Fin n) :
    symEntry g i j = if h : i = j then 0 else g (symEdgeMk i j h) := by rfl

@[simp, grind =] theorem symEntry_self {n : ℕ} (g : SymPairSpace n) (i : Fin n) :
    symEntry g i i = 0 := by simp [symEntry]

theorem symEntry_of_ne {n : ℕ} (g : SymPairSpace n) {i j : Fin n} (h : i ≠ j) :
    symEntry g i j = g (symEdgeMk i j h) := by simp [symEntry, h]

theorem symEntry_swap {n : ℕ} (g : SymPairSpace n) (i j : Fin n) :
    symEntry g j i = symEntry g i j := by
  by_cases h : i = j
  · subst h; rfl
  · rw [symEntry_of_ne g (Ne.symm h), symEntry_of_ne g h, symEdgeMk_comm]

@[simp, grind =] theorem symEntry_zero {n : ℕ} (i j : Fin n) :
    symEntry (0 : SymPairSpace n) i j = 0 := by by_cases h : i = j <;> simp [symEntry, h]

@[simp, grind =] theorem symEntry_add {n : ℕ} (g₁ g₂ : SymPairSpace n) (i j : Fin n) :
    symEntry (g₁ + g₂) i j = symEntry g₁ i j + symEntry g₂ i j := by
  by_cases h : i = j <;> simp [symEntry, h]

@[simp, grind =] theorem symEntry_sub {n : ℕ} (g₁ g₂ : SymPairSpace n) (i j : Fin n) :
    symEntry (g₁ - g₂) i j = symEntry g₁ i j - symEntry g₂ i j := by
  by_cases h : i = j <;> simp [symEntry, h]

@[simp, grind =] theorem symEntry_neg {n : ℕ} (g : SymPairSpace n) (i j : Fin n) :
    symEntry (-g) i j = -symEntry g i j := by by_cases h : i = j <;> simp [symEntry, h]

@[simp, grind =] theorem symEntry_smul {n : ℕ} (c : ℝ) (g : SymPairSpace n) (i j : Fin n) :
    symEntry (c • g) i j = c * symEntry g i j := by by_cases h : i = j <;> simp [symEntry, h]

/-- Extensionality of symmetric edge-weight vectors via off-diagonal `symEntry` values. -/
theorem ext_symEntry {n : ℕ} {g₁ g₂ : SymPairSpace n}
    (h : ∀ i j : Fin n, i ≠ j → symEntry g₁ i j = symEntry g₂ i j) : g₁ = g₂ := by
  ext ⟨e, he⟩; induction e using Sym2.ind with
  | _ i j =>
    have hij : i ≠ j := Sym2.mk_isDiag_iff.not.mp he
    simpa [symEntry_of_ne _ hij, symEdgeMk] using h i j hij

/-- Construct an element of `SymPairSpace n` from a symmetric function `Fin n → Fin n → ℝ`. -/
def ofSymFun {n : ℕ} (f : Fin n → Fin n → ℝ) (hf : ∀ i j, f i j = f j i) : SymPairSpace n :=
  WithLp.toLp 2 fun e => Sym2.lift ⟨f, hf⟩ e.1

theorem ofSymFun_def {n : ℕ} (f : Fin n → Fin n → ℝ) (hf : ∀ i j, f i j = f j i) :
    ofSymFun f hf = WithLp.toLp 2 (fun e => Sym2.lift ⟨f, hf⟩ e.1) := by rfl

@[simp, grind =] theorem ofSymFun_apply_mk {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hf : ∀ i j, f i j = f j i) (i j : Fin n) (h : i ≠ j) :
    ofSymFun f hf (symEdgeMk i j h) = f i j := by rfl

@[simp, grind =] theorem symEntry_ofSymFun {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hf : ∀ i j, f i j = f j i) {i j : Fin n} (h : i ≠ j) :
    symEntry (ofSymFun f hf) i j = f i j := by rw [symEntry_of_ne _ h, ofSymFun_apply_mk]

/-- Sum $S_S(A_j)$ of edge weights incident to vertex `j` in a symmetric graph `g`. -/
def symVertexSum {n : ℕ} (g : SymPairSpace n) (j : Fin n) : ℝ := ∑ k : Fin n, symEntry g j k

theorem symVertexSum_def {n : ℕ} (g : SymPairSpace n) (j : Fin n) :
    symVertexSum g j = ∑ k : Fin n, symEntry g j k := by rfl

@[simp, grind =] theorem symVertexSum_zero {n : ℕ} (j : Fin n) :
    symVertexSum (0 : SymPairSpace n) j = 0 := by simp [symVertexSum]

@[simp, grind =] theorem symVertexSum_add {n : ℕ} (g₁ g₂ : SymPairSpace n) (j : Fin n) :
    symVertexSum (g₁ + g₂) j = symVertexSum g₁ j + symVertexSum g₂ j := by
  simp [symVertexSum, Finset.sum_add_distrib]

@[simp, grind =] theorem symVertexSum_sub {n : ℕ} (g₁ g₂ : SymPairSpace n) (j : Fin n) :
    symVertexSum (g₁ - g₂) j = symVertexSum g₁ j - symVertexSum g₂ j := by
  simp [symVertexSum, Finset.sum_sub_distrib]

@[simp, grind =] theorem symVertexSum_smul {n : ℕ} (c : ℝ) (g : SymPairSpace n) (j : Fin n) :
    symVertexSum (c • g) j = c * symVertexSum g j := by simp [symVertexSum, Finset.mul_sum]

/-- Handshaking identity for symmetric edge weights: summing incident totals over all vertices
counts every undirected edge twice. -/
theorem sum_symVertexSum_eq_two_mul_sum_edges {n : ℕ} (g : SymPairSpace n) :
    ∑ j : Fin n, symVertexSum g j = 2 * ∑ e : SymEdge n, g e := by
  classical
  have h1 : ∑ j : Fin n, symVertexSum g j =
      ∑ p ∈ Finset.offDiag (Finset.univ : Finset (Fin n)), symEntry g p.1 p.2 := by
    simp only [symVertexSum]; rw [← Finset.sum_product']; symm
    refine Finset.sum_subset (Finset.subset_univ _) fun ⟨i, j⟩ _ hij => ?_
    rw [Finset.mem_offDiag] at hij; push Not at hij
    rw [hij (Finset.mem_univ _) (Finset.mem_univ _), symEntry_self]
  let φ : {p : Fin n × Fin n // p ∈ Finset.offDiag (Finset.univ : Finset (Fin n))} → SymEdge n :=
    fun p => symEdgeMk p.1.1 p.1.2 (Finset.mem_offDiag.mp p.2).2.2
  have hsum : ∑ p ∈ Finset.offDiag (Finset.univ : Finset (Fin n)), symEntry g p.1 p.2 =
      ∑ p : {p : Fin n × Fin n // p ∈ Finset.offDiag (Finset.univ : Finset (Fin n))}, g (φ p) := by
    rw [← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun p _ => symEntry_of_ne g (Finset.mem_offDiag.mp p.2).2.2
  have hmaps : ∀ p ∈ (Finset.univ : Finset
      {p : Fin n × Fin n // p ∈ Finset.offDiag (Finset.univ : Finset (Fin n))}),
      φ p ∈ (Finset.univ : Finset (SymEdge n)) := fun _ _ => Finset.mem_univ _
  rw [h1, hsum, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨e, he⟩ _ => ?_
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
    let q1 : {p : Fin n × Fin n // p ∈ Finset.offDiag (Finset.univ : Finset (Fin n))} :=
      ⟨(u, v), by simp [huv]⟩
    let q2 : {p : Fin n × Fin n // p ∈ Finset.offDiag (Finset.univ : Finset (Fin n))} :=
      ⟨(v, u), by simp [huv.symm]⟩
    have hq_ne : q1 ≠ q2 := fun hq => huv (congrArg (fun x => x.1.1) hq)
    have hfib : (Finset.univ.filter fun p => φ p = ⟨s(u, v), he⟩) = {q1, q2} := by
      ext ⟨⟨a, b⟩, _⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Subtype.mk.injEq, Prod.mk.injEq, φ, symEdgeMk, Sym2.eq_iff, q1, q2]
    rw [hfib, Finset.sum_pair hq_ne]
    change g (symEdgeMk u v huv) + g (symEdgeMk v u huv.symm) = 2 * g ⟨s(u, v), he⟩
    rw [symEdgeMk_comm u v huv, two_mul]; rfl

/-- Average Hamiltonian circuit length $T(\mathcal{G}^n_S) = \frac{1}{n - 1} \sum_{j=1}^n S_S(A_j)$
for a symmetric weighted complete graph on `n` vertices. -/
noncomputable def avgHamiltonianLength {n : ℕ} (g : SymPairSpace n) : ℝ :=
  (∑ j : Fin n, symVertexSum g j) / ((n : ℝ) - 1)

theorem avgHamiltonianLength_def {n : ℕ} (g : SymPairSpace n) :
    avgHamiltonianLength g = (∑ j : Fin n, symVertexSum g j) / ((n : ℝ) - 1) := by rfl

theorem avgHamiltonianLength_eq_two_mul_sum_edges_div {n : ℕ} (g : SymPairSpace n) :
    avgHamiltonianLength g = (2 * ∑ e : SymEdge n, g e) / ((n : ℝ) - 1) := by
  rw [avgHamiltonianLength, sum_symVertexSum_eq_two_mul_sum_edges]

@[simp, grind =] theorem avgHamiltonianLength_zero {n : ℕ} :
    avgHamiltonianLength (0 : SymPairSpace n) = 0 := by simp [avgHamiltonianLength]

theorem avgHamiltonianLength_add {n : ℕ} (g₁ g₂ : SymPairSpace n) :
    avgHamiltonianLength (g₁ + g₂) = avgHamiltonianLength g₁ + avgHamiltonianLength g₂ := by
  simp [avgHamiltonianLength, Finset.sum_add_distrib, add_div]

theorem avgHamiltonianLength_smul {n : ℕ} (c : ℝ) (g : SymPairSpace n) :
    avgHamiltonianLength (c • g) = c * avgHamiltonianLength g := by
  simp [avgHamiltonianLength, ← Finset.mul_sum, mul_div_assoc]

/-! ### 2. Walk Lengths and Average Hamiltonian Circuit Length -/

/-- Total length of a walk in the complete graph `(⊤ : SimpleGraph (Fin n))` with respect to
symmetric edge weights `g`. -/
def symWalkLength {n : ℕ} (g : SymPairSpace n) :
    ∀ {u v : Fin n}, (⊤ : SimpleGraph (Fin n)).Walk u v → ℝ
  | _, _, .nil => 0
  | _, _, .cons (u := u) (v := w) _ p => symEntry g u w + symWalkLength g p

theorem symWalkLength_def {n : ℕ} (g : SymPairSpace n) {u v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u v) :
    symWalkLength g p = (p.darts.map fun d => symEntry g d.fst d.snd).sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [symWalkLength, ih]

@[simp, grind =] theorem symWalkLength_nil {n : ℕ} (g : SymPairSpace n) (u : Fin n) :
    symWalkLength g (.nil : (⊤ : SimpleGraph (Fin n)).Walk u u) = 0 := by rfl

@[simp, grind =] theorem symWalkLength_cons {n : ℕ} (g : SymPairSpace n) {u v w : Fin n}
    (h : (⊤ : SimpleGraph (Fin n)).Adj u v) (p : (⊤ : SimpleGraph (Fin n)).Walk v w) :
    symWalkLength g (.cons h p) = symEntry g u v + symWalkLength g p := by rfl

@[simp, grind =] theorem symWalkLength_append {n : ℕ} (g : SymPairSpace n) {u v w : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u v) (q : (⊤ : SimpleGraph (Fin n)).Walk v w) :
    symWalkLength g (p.append q) = symWalkLength g p + symWalkLength g q := by
  induction p with | nil => simp | cons _ _ ih => simp [ih, add_assoc]

@[simp, grind =] theorem symWalkLength_copy {n : ℕ} (g : SymPairSpace n) {u v u' v' : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u v) (hu : u = u') (hv : v = v') :
    symWalkLength g (p.copy hu hv) = symWalkLength g p := by subst hu hv; rfl

@[simp, grind =] theorem symWalkLength_reverse {n : ℕ} (g : SymPairSpace n) {u v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u v) :
    symWalkLength g p.reverse = symWalkLength g p := by
  induction p with
  | nil => simp
  | cons _ _ ih =>
    rw [SimpleGraph.Walk.reverse_cons, symWalkLength_append, ih]; simp [symEntry_swap, add_comm]

@[simp, grind =] theorem symWalkLength_zero {n : ℕ} {u v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u v) : symWalkLength (0 : SymPairSpace n) p = 0 := by
  induction p with | nil => rfl | cons _ _ ih => simp [ih]

@[simp, grind =] theorem symWalkLength_add {n : ℕ} (g₁ g₂ : SymPairSpace n) {u v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u v) :
    symWalkLength (g₁ + g₂) p = symWalkLength g₁ p + symWalkLength g₂ p := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp only [symWalkLength_cons, symEntry_add, ih]; ring

@[simp, grind =] theorem symWalkLength_sub {n : ℕ} (g₁ g₂ : SymPairSpace n) {u v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u v) :
    symWalkLength (g₁ - g₂) p = symWalkLength g₁ p - symWalkLength g₂ p := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp only [symWalkLength_cons, symEntry_sub, ih]; ring

@[simp, grind =] theorem symWalkLength_smul {n : ℕ} (c : ℝ) (g : SymPairSpace n) {u v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u v) :
    symWalkLength (c • g) p = c * symWalkLength g p := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp only [symWalkLength_cons, symEntry_smul, ih]; ring

/-- The undirected `SymEdge n` traversed by a dart of `(⊤ : SimpleGraph (Fin n))`. -/
def dartSymEdge {n : ℕ} (d : (⊤ : SimpleGraph (Fin n)).Dart) : SymEdge n :=
  symEdgeMk d.fst d.snd d.adj.ne

@[simp, grind =] theorem coe_dartSymEdge {n : ℕ} (d : (⊤ : SimpleGraph (Fin n)).Dart) :
    (dartSymEdge d : Sym2 (Fin n)) = d.edge := by rfl

/-- Along any trail (a walk with no repeated undirected edges), `symWalkLength g p` equals the sum
of `g` over the `Finset` of undirected edges traversed by `p`. -/
theorem symWalkLength_eq_sum_edges_of_edges_nodup {n : ℕ} (g : SymPairSpace n) {u v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u v) (hnodup : p.edges.Nodup) :
    symWalkLength g p = ∑ e ∈ (p.darts.map dartSymEdge).toFinset, g e := by
  classical
  have hd_nodup : (p.darts.map dartSymEdge).Nodup := by
    have hmap : (p.darts.map dartSymEdge).map Subtype.val = p.edges := by
      rw [List.map_map, SimpleGraph.Walk.edges_eq_map_darts]; rfl
    exact List.Nodup.of_map Subtype.val (hmap ▸ hnodup)
  rw [List.sum_toFinset _ hd_nodup, symWalkLength_def]
  congr 1; rw [List.map_map]
  exact List.map_congr_left fun d _ => symEntry_of_ne g d.adj.ne

/-- Predicate characterizing full `n`-cycles in `Equiv.Perm (Fin n)` moving every vertex. -/
def IsFullCyclePerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  π.IsCycle ∧ π.support.card = n

/-- Full `n`-cycles in `Equiv.Perm (Fin n)`: permutations that form a single cycle of length `n`
moving every vertex. -/
abbrev FullCyclePerm (n : ℕ) : Type :=
  {π : Equiv.Perm (Fin n) // IsFullCyclePerm π}

theorem fullCyclePerm_iff_cycleType {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsFullCyclePerm π ↔ π.cycleType = {n} := by
  refine ⟨fun ⟨hc, hs⟩ => by rw [hc.cycleType, hs], fun hct => ⟨?_, ?_⟩⟩
  · rw [← Equiv.Perm.card_cycleType_eq_one, hct, Multiset.card_singleton]
  · rw [← Equiv.Perm.sum_cycleType, hct, Multiset.sum_singleton]

instance instDecidablePredIsFullCyclePerm (n : ℕ) : DecidablePred (@IsFullCyclePerm n) :=
  fun π => decidable_of_iff (π.cycleType = {n}) (fullCyclePerm_iff_cycleType π).symm

/-- Closed tour length $\sum_{i=0}^{n-1} g(i, \pi(i))$ associated to a full `n`-cycle `π`. -/
def cyclePermTourLength {n : ℕ} (g : SymPairSpace n) (π : FullCyclePerm n) : ℝ :=
  ∑ i : Fin n, symEntry g i (π.1 i)

theorem cyclePermTourLength_def {n : ℕ} (g : SymPairSpace n) (π : FullCyclePerm n) :
    cyclePermTourLength g π = ∑ i : Fin n, symEntry g i (π.1 i) := by rfl

/-- For `2 ≤ n`, there are `(n - 1)!` full `n`-cycles in `Equiv.Perm (Fin n)`. -/
theorem card_fullCyclePerm {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (FullCyclePerm n) = (n - 1).factorial := by
  classical
  have hcard : Fintype.card (FullCyclePerm n) =
      ({π : Equiv.Perm (Fin n) | π.cycleType = {n}} : Finset (Equiv.Perm (Fin n))).card := by
    rw [Fintype.card_of_subtype
      ({π : Equiv.Perm (Fin n) | π.cycleType = {n}} : Finset (Equiv.Perm (Fin n)))]
    intro π; simp [fullCyclePerm_iff_cycleType]
  rw [hcard, Equiv.Perm.card_of_cycleType_singleton hn (by simp)]; simp

private theorem card_fullCyclePerm_apply_eq {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) (hij : i ≠ j) :
    (Finset.univ.filter fun π : FullCyclePerm n => π.1 i = j).card = (n - 2).factorial := by
  classical
  let S : Finset (FullCyclePerm n) := Finset.univ.filter fun π => π.1 i = j
  let T : Fin n → Finset (FullCyclePerm n) := fun k => Finset.univ.filter fun π => π.1 i = k
  have hpart : (Finset.univ : Finset (FullCyclePerm n)).card =
      ∑ k ∈ (Finset.univ.erase i), (T k).card := by
    have hmaps : ∀ π ∈ (Finset.univ : Finset (FullCyclePerm n)),
        π.1 i ∈ (Finset.univ : Finset (Fin n)).erase i := fun π _ => by
      rw [Finset.mem_erase]
      have hsupp := Finset.eq_univ_of_card π.1.support (π.2.2.trans (Fintype.card_fin n).symm)
      exact ⟨Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ i), Finset.mem_univ _⟩
    simpa only [T, Finset.card_eq_sum_ones] using
      (Finset.sum_fiberwise_of_maps_to hmaps (fun _ : FullCyclePerm n => (1 : ℕ))).symm
  have hT_eq : ∀ k ∈ (Finset.univ : Finset (Fin n)).erase i, (T k).card = S.card := by
    intro k hk
    have hik : i ≠ k := (Finset.mem_erase.mp hk).1.symm
    let τ : Equiv.Perm (Fin n) := Equiv.swap j k
    have hτ_inv : τ⁻¹ = τ := Equiv.swap_inv j k
    have hτi : τ i = i := Equiv.swap_apply_of_ne_of_ne hij hik
    have hτj : τ j = k := Equiv.swap_apply_left j k
    have hτk : τ k = j := Equiv.swap_apply_right j k
    symm
    refine Finset.card_bij (fun π _ => ⟨τ * π.1 * τ⁻¹, π.2.1.conj,
      (Equiv.Perm.card_support_conj).trans π.2.2⟩) ?_ ?_ ?_
    · intro π hπ
      have hπj : π.1 i = j := (Finset.mem_filter.mp hπ).2
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      change (τ * π.1 * τ⁻¹) i = k; simp only [Equiv.Perm.mul_apply, hτ_inv, hτi, hπj, hτj]
    · intro π₁ _ π₂ _ heq; apply Subtype.ext
      simpa [mul_assoc] using congrArg (fun σ => τ⁻¹ * σ * τ) (Subtype.ext_iff.mp heq)
    · intro π' hπ'
      have hπ'k : π'.1 i = k := (Finset.mem_filter.mp hπ').2
      refine ⟨⟨τ⁻¹ * π'.1 * τ, ?_⟩, ?_, Subtype.ext (by simp [mul_assoc])⟩
      · have hconj : τ⁻¹ * π'.1 * τ = τ⁻¹ * π'.1 * (τ⁻¹)⁻¹ := by simp
        rw [hconj]; exact ⟨π'.2.1.conj, (Equiv.Perm.card_support_conj).trans π'.2.2⟩
      · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        change (τ⁻¹ * π'.1 * τ) i = j; simp only [Equiv.Perm.mul_apply, hτ_inv, hτi, hπ'k, hτk]
  rw [Finset.sum_congr rfl hT_eq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_fin, smul_eq_mul, Finset.card_univ, card_fullCyclePerm (by omega : 2 ≤ n)] at hpart
  have hfact : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
    have hsub : n - 1 = (n - 2) + 1 := by omega
    rw [hsub, Nat.factorial_succ]
  rw [hfact] at hpart
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < n - 1) hpart.symm

private def powWalk {n : ℕ} (π : Equiv.Perm (Fin n)) (v0 : Fin n)
    (hadj : ∀ k : ℕ, (⊤ : SimpleGraph (Fin n)).Adj ((π ^ k) v0) ((π ^ (k + 1)) v0)) :
    ∀ k : ℕ, (⊤ : SimpleGraph (Fin n)).Walk v0 ((π ^ k) v0)
  | 0 => .nil
  | k + 1 => (powWalk π v0 hadj k).concat (hadj k)

private theorem length_powWalk {n : ℕ} (π : Equiv.Perm (Fin n)) (v0 : Fin n)
    (hadj : ∀ k : ℕ, (⊤ : SimpleGraph (Fin n)).Adj ((π ^ k) v0) ((π ^ (k + 1)) v0)) (k : ℕ) :
    (powWalk π v0 hadj k).length = k := by
  induction k with
  | zero => rfl
  | succ _ ih => simp [powWalk, ih]

private theorem getVert_powWalk {n : ℕ} (π : Equiv.Perm (Fin n)) (v0 : Fin n)
    (hadj : ∀ k : ℕ, (⊤ : SimpleGraph (Fin n)).Adj ((π ^ k) v0) ((π ^ (k + 1)) v0)) :
    ∀ k i : ℕ, i ≤ k → (powWalk π v0 hadj k).getVert i = (π ^ i) v0
  | 0, i, hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; rfl
  | k + 1, i, hi => by
    rw [powWalk, SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.getVert_append, length_powWalk]
    by_cases hlt : i < k
    · rw [ite_eq_left_iff.mpr fun h => (h hlt).elim]
      exact getVert_powWalk π v0 hadj k i (Nat.le_of_lt hlt)
    · rw [ite_eq_right_iff.mpr fun h => (hlt h).elim]
      rcases Nat.eq_or_lt_of_le (Nat.not_lt.mp hlt) with rfl | hgt
      · simp
      · obtain rfl : i = k + 1 := by omega
        simp

private theorem symWalkLength_powWalk {n : ℕ} (g : SymPairSpace n) (π : Equiv.Perm (Fin n))
    (v0 : Fin n)
    (hadj : ∀ k : ℕ, (⊤ : SimpleGraph (Fin n)).Adj ((π ^ k) v0) ((π ^ (k + 1)) v0)) (k : ℕ) :
    symWalkLength g (powWalk π v0 hadj k) =
      ∑ i ∈ Finset.range k, symEntry g ((π ^ i) v0) (π ((π ^ i) v0)) := by
  induction k with
  | zero => simp [powWalk, symWalkLength]
  | succ _ ih =>
    simp only [powWalk, SimpleGraph.Walk.concat_eq_append, symWalkLength_append,
      symWalkLength_cons, symWalkLength_nil, add_zero, Finset.sum_range_succ, ih]
    rw [pow_succ', Equiv.Perm.mul_apply]

/-- Each full `n`-cycle `π` induces a Hamiltonian cycle walk based at `0` whose `symWalkLength`
equals `cyclePermTourLength g π`. -/
theorem exists_hamiltonianCycle_of_fullCyclePerm {n : ℕ} (hn : 3 ≤ n) (g : SymPairSpace n)
    (π : FullCyclePerm n) :
    ∃ p : (⊤ : SimpleGraph (Fin n)).Walk ⟨0, by omega⟩ ⟨0, by omega⟩,
      p.IsHamiltonianCycle ∧ symWalkLength g p = cyclePermTourLength g π := by
  classical
  let v0 : Fin n := ⟨0, by omega⟩
  have hsupp : π.1.support = Finset.univ :=
    Finset.eq_univ_of_card π.1.support (π.2.2.trans (Fintype.card_fin n).symm)
  have hcOn : π.1.IsCycleOn ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := by
    have hc := π.2.1.isCycleOn
    have hset : {x : Fin n | π.1 x ≠ x} = ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := by
      ext x; simp only [Set.mem_ofPred_eq, Finset.coe_univ, Set.mem_univ, iff_true]
      exact Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ x)
    rwa [← hset]
  have step_adj : ∀ k : ℕ, (⊤ : SimpleGraph (Fin n)).Adj ((π.1 ^ k) v0) ((π.1 ^ (k + 1)) v0) := by
    intro k; rw [SimpleGraph.top_adj]; intro heq
    rw [pow_succ', Equiv.Perm.mul_apply] at heq
    exact Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ ((π.1 ^ k) v0)) heq.symm
  have hpow_n : (π.1 ^ n) v0 = v0 := by simpa using hcOn.pow_card_apply (Finset.mem_univ v0)
  let p : (⊤ : SimpleGraph (Fin n)).Walk v0 v0 := (powWalk π.1 v0 step_adj n).copy rfl hpow_n
  refine ⟨p, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
    have hp_len : p.length = n := by simp [p, length_powWalk]
    refine ⟨?_, by simp [hp_len]⟩
    rw [SimpleGraph.Walk.isCycle_iff_isPath_dropLast_and_le_length]
    refine ⟨?_, by omega⟩
    rw [SimpleGraph.Walk.isPath_def, List.nodup_iff_injective_get]
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have hsup_len : p.dropLast.support.length = n := by
      rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_dropLast, hp_len]; omega
    have ha_le : a ≤ p.dropLast.length := by rw [SimpleGraph.Walk.length_dropLast]; omega
    have hb_le : b ≤ p.dropLast.length := by rw [SimpleGraph.Walk.length_dropLast]; omega
    have hga : p.dropLast.getVert a = p.dropLast.support.get ⟨a, ha⟩ := by
      simpa using p.dropLast.getVert_eq_support_getElem ha_le
    have hgb : p.dropLast.getVert b = p.dropLast.support.get ⟨b, hb⟩ := by
      simpa using p.dropLast.getVert_eq_support_getElem hb_le
    have hgab : p.dropLast.getVert a = p.dropLast.getVert b := by rw [hga, hgb, hab]
    rw [SimpleGraph.Walk.getVert_dropLast (by omega),
      SimpleGraph.Walk.getVert_dropLast (by omega)] at hgab
    simp only [p, SimpleGraph.Walk.getVert_copy] at hgab
    rw [getVert_powWalk π.1 v0 step_adj n a (by omega),
      getVert_powWalk π.1 v0 step_adj n b (by omega)] at hgab
    have hinj := hcOn.injOn_pow_apply (Finset.mem_univ v0)
    exact Fin.ext (hinj (by simp; omega) (by simp; omega) hgab)
  · simp only [p, symWalkLength_copy, symWalkLength_powWalk, cyclePermTourLength]
    let e : Fin n ≃ Fin n :=
      { toFun := fun k => (π.1 ^ (k : ℕ)) v0
        invFun := fun x =>
          ⟨Classical.choose (hcOn.exists_pow_eq (Finset.mem_univ v0) (Finset.mem_univ x)),
            by simpa using (Classical.choose_spec
              (hcOn.exists_pow_eq (Finset.mem_univ v0) (Finset.mem_univ x))).1⟩
        left_inv := fun k => by
          have hk := Classical.choose_spec
            (hcOn.exists_pow_eq (Finset.mem_univ v0) (Finset.mem_univ ((π.1 ^ (k : ℕ)) v0)))
          exact Fin.ext (hcOn.injOn_pow_apply (Finset.mem_univ v0) hk.1 (by simp [k.2]) hk.2)
        right_inv := fun x =>
          (Classical.choose_spec (hcOn.exists_pow_eq (Finset.mem_univ v0) (Finset.mem_univ x))).2 }
    rw [← Fin.sum_univ_eq_sum_range (fun i => symEntry g ((π.1 ^ i) v0) (π.1 ((π.1 ^ i) v0))) n]
    exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- The arithmetic mean of the closed tour lengths over all `(n - 1)!` full `n`-cycles in
`Equiv.Perm (Fin n)` equals `avgHamiltonianLength g` ($T(\mathcal{G}^n_S)$). -/
theorem mean_cycle_tour_eq_avgHamiltonianLength {n : ℕ} (hn : 3 ≤ n) (g : SymPairSpace n) :
    (∑ π : FullCyclePerm n, cyclePermTourLength g π) / (Fintype.card (FullCyclePerm n) : ℝ) =
      avgHamiltonianLength g := by
  classical
  have hcard : Fintype.card (FullCyclePerm n) = (n - 1).factorial :=
    card_fullCyclePerm (by omega : 2 ≤ n)
  have hsum : ∑ π : FullCyclePerm n, cyclePermTourLength g π =
      ((n - 2).factorial : ℝ) * ∑ i : Fin n, symVertexSum g i := by
    simp only [cyclePermTourLength, symVertexSum]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmaps : ∀ π ∈ (Finset.univ : Finset (FullCyclePerm n)),
        π.1 i ∈ (Finset.univ : Finset (Fin n)) := fun _ _ => Finset.mem_univ _
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcongr : ∑ π ∈ Finset.univ.filter (fun π : FullCyclePerm n => π.1 i = j),
        symEntry g i (π.1 i) =
        ∑ _π ∈ Finset.univ.filter (fun π : FullCyclePerm n => π.1 i = j), symEntry g i j :=
      Finset.sum_congr rfl fun π hπ => by rw [(Finset.mem_filter.mp hπ).2]
    rw [hcongr]
    by_cases hij : i = j
    · subst hij; simp
    · rw [Finset.sum_const, card_fullCyclePerm_apply_eq hn i j hij, nsmul_eq_mul]
  rw [hsum, hcard, avgHamiltonianLength]
  have hfact : ((n - 1).factorial : ℝ) = ((n - 1 : ℕ) : ℝ) * ((n - 2).factorial : ℝ) := by
    have hsub : n - 1 = (n - 2) + 1 := by omega
    rw [hsub, Nat.factorial_succ, Nat.cast_mul, ← hsub]
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hf_ne : ((n - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [hfact, hn1]; field_simp

/-! ### 3. Vertex-Potential Subspace, Cyclic Subspace, and Orthogonal Projections -/

/-- Vertex-potential edge vector assigning `q i + q j` to each undirected edge `{i, j}`. -/
def symPotentialVec {n : ℕ} (q : Fin n → ℝ) : SymPairSpace n :=
  ofSymFun (fun i j => q i + q j) (fun i j => add_comm (q i) (q j))

theorem symPotentialVec_def {n : ℕ} (q : Fin n → ℝ) :
    symPotentialVec q = ofSymFun (fun i j => q i + q j) (fun i j => add_comm (q i) (q j)) := by
  rfl

@[simp, grind =]
theorem symEntry_symPotentialVec_of_ne {n : ℕ} (q : Fin n → ℝ) {i j : Fin n} (h : i ≠ j) :
    symEntry (symPotentialVec q) i j = q i + q j := by simp [symPotentialVec, h]

theorem symEntry_symPotentialVec {n : ℕ} (q : Fin n → ℝ) (i j : Fin n) :
    symEntry (symPotentialVec q) i j = if i = j then 0 else q i + q j := by
  by_cases h : i = j
  · subst h; simp
  · simp [h]

@[simp, grind =]
theorem symPotentialVec_apply_mk {n : ℕ} (q : Fin n → ℝ) (i j : Fin n) (h : i ≠ j) :
    symPotentialVec q (symEdgeMk i j h) = q i + q j := by rfl

/-- Linear map sending a vertex potential `q : Fin n → ℝ` to `symPotentialVec q`. -/
def symPotentialLinearMap (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] SymPairSpace n where
  toFun := symPotentialVec
  map_add' q₁ q₂ := ext_symEntry fun i j hij => by
    simp only [symEntry_add, symEntry_symPotentialVec_of_ne _ hij, Pi.add_apply]; ring
  map_smul' c q := ext_symEntry fun i j hij => by
    simp only [RingHom.id_apply, symEntry_smul, symEntry_symPotentialVec_of_ne _ hij, Pi.smul_apply,
      smul_eq_mul]; ring

@[simp, grind =]
theorem symPotentialLinearMap_apply {n : ℕ} (q : Fin n → ℝ) :
    symPotentialLinearMap n q = symPotentialVec q := by rfl

/-- Vertex sum of a potential vector: for `1 ≤ n`,
`symVertexSum (symPotentialVec q) j = ((n : ℝ) - 2) * q j + ∑ k, q k`. -/
theorem symVertexSum_symPotentialVec {n : ℕ} (hn : 1 ≤ n) (q : Fin n → ℝ) (j : Fin n) :
    symVertexSum (symPotentialVec q) j = ((n : ℝ) - 2) * q j + ∑ k : Fin n, q k := by
  classical
  rw [symVertexSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), symEntry_self, zero_add]
  have hcongr : ∑ k ∈ (Finset.univ.erase j), symEntry (symPotentialVec q) j k =
      ∑ k ∈ (Finset.univ.erase j), (q j + q k) :=
    Finset.sum_congr rfl fun k hk =>
      symEntry_symPotentialVec_of_ne q (Finset.mem_erase.mp hk).1.symm
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin, nsmul_eq_mul]
  have hsum_erase : ∑ k ∈ (Finset.univ.erase j), q k = (∑ k : Fin n, q k) - q j := by
    rw [eq_sub_iff_add_eq, add_comm, Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  rw [hsum_erase, hn1]; ring

/-- Average Hamiltonian length of a potential vector `symPotentialVec q` for `2 ≤ n` equals
`2 * ∑ k, q k`. -/
theorem avgHamiltonianLength_symPotentialVec {n : ℕ} (hn : 2 ≤ n) (q : Fin n → ℝ) :
    avgHamiltonianLength (symPotentialVec q) = 2 * ∑ k : Fin n, q k := by
  rw [avgHamiltonianLength]
  have hsum : ∑ j : Fin n, symVertexSum (symPotentialVec q) j =
      (2 * ((n : ℝ) - 1)) * ∑ k : Fin n, q k := by
    have hcongr : ∑ j : Fin n, symVertexSum (symPotentialVec q) j =
        ∑ j : Fin n, (((n : ℝ) - 2) * q j + ∑ k : Fin n, q k) :=
      Finset.sum_congr rfl fun j _ => symVertexSum_symPotentialVec (by omega) q j
    rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]; ring
  have hn_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [hsum]; field_simp

/-- Inner product of a potential vector `symPotentialVec q` with any `g : SymPairSpace n` equals
`∑ j : Fin n, q j * symVertexSum g j`. -/
theorem inner_symPotentialVec_left {n : ℕ} (q : Fin n → ℝ) (g : SymPairSpace n) :
    ⟪symPotentialVec q, g⟫ = ∑ j : Fin n, q j * symVertexSum g j := by
  have h1 : 2 * ⟪symPotentialVec q, g⟫ = 2 * ∑ j : Fin n, q j * symVertexSum g j := by
    have hinner : ⟪symPotentialVec q, g⟫ = ∑ e : SymEdge n, symPotentialVec q e * g e := by
      simp [PiLp.inner_apply, mul_comm]
    let fg : SymPairSpace n :=
      ofSymFun (fun i k => (q i + q k) * symEntry g i k) (fun i k => by
        rw [add_comm (q i) (q k), symEntry_swap])
    have hfg_edges : ∀ e : SymEdge n, fg e = symPotentialVec q e * g e := fun ⟨e, he⟩ => by
      induction e using Sym2.ind with
      | _ i k =>
        have hik : i ≠ k := Sym2.mk_isDiag_iff.not.mp he
        change ofSymFun _ _ (symEdgeMk i k hik) =
          symPotentialVec q (symEdgeMk i k hik) * g (symEdgeMk i k hik)
        rw [ofSymFun_apply_mk, symPotentialVec_apply_mk, symEntry_of_ne g hik]
    have hsum_fg := sum_symVertexSum_eq_two_mul_sum_edges fg
    simp only [hfg_edges, ← hinner] at hsum_fg
    have hlhs : 2 * ⟪symPotentialVec q, g⟫ =
        ∑ i : Fin n, ∑ k : Fin n, (q i + q k) * symEntry g i k := by
      rw [← hsum_fg]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [symVertexSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hik : i = k
      · subst hik; simp
      · exact symEntry_of_ne fg hik
    rw [hlhs]
    simp_rw [add_mul, Finset.sum_add_distrib]
    have hfirst : ∑ i : Fin n, ∑ k : Fin n, q i * symEntry g i k =
        ∑ i : Fin n, q i * symVertexSum g i :=
      Finset.sum_congr rfl fun i _ => by rw [symVertexSum, Finset.mul_sum]
    have hsecond : ∑ i : Fin n, ∑ k : Fin n, q k * symEntry g i k =
        ∑ k : Fin n, q k * symVertexSum g k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [symVertexSum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [symEntry_swap]
    rw [hfirst, hsecond, two_mul]
  linarith

theorem inner_symPotentialVec_right {n : ℕ} (g : SymPairSpace n) (q : Fin n → ℝ) :
    ⟪g, symPotentialVec q⟫ = ∑ j : Fin n, q j * symVertexSum g j := by
  rw [real_inner_comm, inner_symPotentialVec_left]

/-- Vertex-potential subspace $\mathbb{V}_S^n \le \mathbb{R}_S^{\binom{n}{2}}$ spanned by edge
weights of the form `q i + q j`. -/
def symPotentialSubspace (n : ℕ) : Submodule ℝ (SymPairSpace n) :=
  LinearMap.range (symPotentialLinearMap n)

theorem symPotentialSubspace_def (n : ℕ) :
    symPotentialSubspace n = LinearMap.range (symPotentialLinearMap n) := by rfl

theorem mem_symPotentialSubspace_iff {n : ℕ} {g : SymPairSpace n} :
    g ∈ symPotentialSubspace n ↔ ∃ q : Fin n → ℝ, symPotentialVec q = g := Iff.rfl

theorem symPotentialVec_mem_symPotentialSubspace {n : ℕ} (q : Fin n → ℝ) :
    symPotentialVec q ∈ symPotentialSubspace n := ⟨q, rfl⟩

/-- For `3 ≤ n`, `symPotentialLinearMap n` is injective. -/
theorem symPotentialLinearMap_injective {n : ℕ} (hn : 3 ≤ n) :
    Function.Injective (symPotentialLinearMap n) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  rw [LinearMap.mem_ker, symPotentialLinearMap_apply] at hq
  have havg : avgHamiltonianLength (symPotentialVec q) = 0 := by rw [hq, avgHamiltonianLength_zero]
  rw [avgHamiltonianLength_symPotentialVec (by omega) q] at havg
  have hsum_q : ∑ k : Fin n, q k = 0 := by linarith
  ext j
  have hvj : symVertexSum (symPotentialVec q) j = 0 := by rw [hq, symVertexSum_zero]
  rw [symVertexSum_symPotentialVec (by omega) q j, hsum_q, add_zero] at hvj
  have hn2 : (n : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact (mul_eq_zero.mp hvj).resolve_left hn2

/-- For `n ≤ 2`, every symmetric edge-weight vector lies in `symPotentialSubspace n`. -/
theorem symPotentialSubspace_eq_top_of_le_two {n : ℕ} (hn : n ≤ 2) :
    symPotentialSubspace n = ⊤ := by
  rw [eq_top_iff]; intro g _; rw [mem_symPotentialSubspace_iff]
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
  · exact ⟨0, ext_symEntry fun i => Fin.elim0 i⟩
  · exact ⟨0, ext_symEntry fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  · refine ⟨fun i => if i = 0 then symEntry g 0 1 else 0, ext_symEntry fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simp [symPotentialVec]
    · simp [symPotentialVec, symEntry_swap g 1 0]
    · exact (hij rfl).elim

/-- For `3 ≤ n`, the dimension of `symPotentialSubspace n` is `n`. -/
@[simp]
theorem finrank_symPotentialSubspace {n : ℕ} (hn : 3 ≤ n) :
    Module.finrank ℝ (symPotentialSubspace n) = n := by
  rw [symPotentialSubspace, LinearMap.finrank_range_of_inj (symPotentialLinearMap_injective hn),
    Module.finrank_fin_fun]

/-- Cyclic subspace $\mathbb{C}_S^n = (\mathbb{V}_S^n)^\perp$ of symmetric edge weights orthogonal
to all vertex-potential weights. -/
noncomputable def symCyclicSubspace (n : ℕ) : Submodule ℝ (SymPairSpace n) :=
  (symPotentialSubspace n)ᗮ

theorem symCyclicSubspace_def (n : ℕ) : symCyclicSubspace n = (symPotentialSubspace n)ᗮ := by rfl

/-- Characterization of $\mathbb{C}_S^n$: a symmetric weight vector belongs to `symCyclicSubspace n`
if and only if every incident vertex sum `symVertexSum g j` vanishes. -/
@[simp, grind =]
theorem mem_symCyclicSubspace_iff {n : ℕ} {g : SymPairSpace n} :
    g ∈ symCyclicSubspace n ↔ ∀ j : Fin n, symVertexSum g j = 0 := by
  rw [symCyclicSubspace, Submodule.mem_orthogonal]
  constructor
  · intro horth j
    classical
    let q : Fin n → ℝ := fun k => if k = j then 1 else 0
    have h := horth (symPotentialVec q) (symPotentialVec_mem_symPotentialSubspace q)
    rw [inner_symPotentialVec_left] at h; simpa [q] using h
  · rintro hzero _ ⟨q, rfl⟩
    rw [symPotentialLinearMap_apply, inner_symPotentialVec_left]; simp [hzero]

/-- For `3 ≤ n`, the dimension of `symCyclicSubspace n` is $\binom{n}{2} - n$. -/
@[simp]
theorem finrank_symCyclicSubspace {n : ℕ} (hn : 3 ≤ n) :
    Module.finrank ℝ (symCyclicSubspace n) = n.choose 2 - n := by
  have hadd := Submodule.finrank_add_finrank_orthogonal (symPotentialSubspace n)
  rw [← symCyclicSubspace, finrank_symPotentialSubspace hn, finrank_symPairSpace] at hadd; omega

/-- Orthogonal projection onto the vertex-potential subspace $\mathbb{V}_S^n$. -/
noncomputable def symPotentialProj (n : ℕ) : SymPairSpace n →L[ℝ] SymPairSpace n :=
  (symPotentialSubspace n).starProjection

theorem symPotentialProj_def (n : ℕ) :
    symPotentialProj n = (symPotentialSubspace n).starProjection := by rfl

/-- Orthogonal projection onto the cyclic subspace $\mathbb{C}_S^n$ yielding
$\mathcal{G}^n_{S,\mathrm{cyclic}}$. -/
noncomputable def symCyclicProj (n : ℕ) : SymPairSpace n →L[ℝ] SymPairSpace n :=
  (symCyclicSubspace n).starProjection

theorem symCyclicProj_def (n : ℕ) :
    symCyclicProj n = (symCyclicSubspace n).starProjection := by rfl

theorem symPotentialProj_add_symCyclicProj (n : ℕ) (g : SymPairSpace n) :
    symPotentialProj n g + symCyclicProj n g = g :=
  (symPotentialSubspace n).starProjection_add_starProjection_orthogonal g

theorem symCyclicProj_eq_sub_symPotentialProj (n : ℕ) (g : SymPairSpace n) :
    symCyclicProj n g = g - symPotentialProj n g :=
  Submodule.starProjection_orthogonal_val (K := symPotentialSubspace n) g

@[simp]
theorem symPotentialProj_mem (n : ℕ) (g : SymPairSpace n) :
    symPotentialProj n g ∈ symPotentialSubspace n := Submodule.coe_mem _

theorem symCyclicProj_mem (n : ℕ) (g : SymPairSpace n) :
    symCyclicProj n g ∈ symCyclicSubspace n := Submodule.coe_mem _

/-- Every vertex sum of the cyclic projection `symCyclicProj n g` vanishes (for all `n : ℕ`). -/
@[simp, grind =]
theorem symVertexSum_symCyclicProj {n : ℕ} (g : SymPairSpace n) (j : Fin n) :
    symVertexSum (symCyclicProj n g) j = 0 :=
  mem_symCyclicSubspace_iff.mp (symCyclicProj_mem n g) j

@[simp, grind =]
theorem avgHamiltonianLength_symCyclicProj {n : ℕ} (g : SymPairSpace n) :
    avgHamiltonianLength (symCyclicProj n g) = 0 := by simp [avgHamiltonianLength]

/-- Canonical vertex-potential coordinates associated to `g : SymPairSpace n` for `3 ≤ n`:
$q_j(g) = \frac{S_S(A_j) - \frac{1}{2} T(\mathcal{G}^n_S)}{n - 2}$. -/
noncomputable def symPotentialCoord {n : ℕ} (g : SymPairSpace n) (j : Fin n) : ℝ :=
  (symVertexSum g j - avgHamiltonianLength g / 2) / ((n : ℝ) - 2)

theorem symPotentialCoord_def {n : ℕ} (g : SymPairSpace n) (j : Fin n) :
    symPotentialCoord g j = (symVertexSum g j - avgHamiltonianLength g / 2) / ((n : ℝ) - 2) := by
  rfl

theorem sum_symPotentialCoord {n : ℕ} (hn : 3 ≤ n) (g : SymPairSpace n) :
    ∑ j : Fin n, symPotentialCoord g j = avgHamiltonianLength g / 2 := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  simp only [symPotentialCoord, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, avgHamiltonianLength]
  field_simp; ring

/-- For `3 ≤ n`, the orthogonal projection onto `symPotentialSubspace n` equals
`symPotentialVec (symPotentialCoord g)`. -/
theorem symPotentialProj_eq_symPotentialVec {n : ℕ} (hn : 3 ≤ n) (g : SymPairSpace n) :
    symPotentialProj n g = symPotentialVec (symPotentialCoord g) := by
  have hn2 : (n : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (symPotentialVec_mem_symPotentialSubspace (symPotentialCoord g)) ?_
  rw [← symCyclicSubspace, mem_symCyclicSubspace_iff]; intro j
  rw [symVertexSum_sub, symVertexSum_symPotentialVec (by omega) (symPotentialCoord g) j,
    sum_symPotentialCoord hn g, symPotentialCoord]
  field_simp; ring

/-- Explicit coordinate formula for `symPotentialProj n g` when `3 ≤ n` and `i ≠ j`. -/
theorem symEntry_symPotentialProj {n : ℕ} (hn : 3 ≤ n) (g : SymPairSpace n)
    {i j : Fin n} (hij : i ≠ j) :
    symEntry (symPotentialProj n g) i j =
      (symVertexSum g i - avgHamiltonianLength g / 2) / ((n : ℝ) - 2) +
        (symVertexSum g j - avgHamiltonianLength g / 2) / ((n : ℝ) - 2) := by
  rw [symPotentialProj_eq_symPotentialVec hn g, symEntry_symPotentialVec_of_ne _ hij,
    symPotentialCoord, symPotentialCoord]

/-- Explicit coordinate formula for `symCyclicProj n g` in terms of `symPotentialProj n g`. -/
theorem symEntry_symCyclicProj {n : ℕ} (g : SymPairSpace n) (i j : Fin n) :
    symEntry (symCyclicProj n g) i j = symEntry g i j - symEntry (symPotentialProj n g) i j := by
  rw [symCyclicProj_eq_sub_symPotentialProj, symEntry_sub]

/-- Explicit closed-form coordinate formula for `symCyclicProj n g` when `3 ≤ n` and `i ≠ j`. -/
theorem symEntry_symCyclicProj_of_ne {n : ℕ} (hn : 3 ≤ n) (g : SymPairSpace n)
    {i j : Fin n} (hij : i ≠ j) :
    symEntry (symCyclicProj n g) i j =
      symEntry g i j -
        ((symVertexSum g i - avgHamiltonianLength g / 2) / ((n : ℝ) - 2) +
          (symVertexSum g j - avgHamiltonianLength g / 2) / ((n : ℝ) - 2)) := by
  rw [symEntry_symCyclicProj, symEntry_symPotentialProj hn g hij]

/-! ### 4. Symmetric TSP Tour Decomposition, Negative-Arc Property, and Lower Bound -/

/-- Along any Hamiltonian cycle `p`, the total weight of a vertex-potential vector
`symPotentialVec q` depends only on the sum of potentials: `2 * ∑ i, q i`. -/
theorem symWalkLength_symPotentialVec_hamiltonianCycle {n : ℕ} {v : Fin n} (q : Fin n → ℝ)
    {p : (⊤ : SimpleGraph (Fin n)).Walk v v} (hp : p.IsHamiltonianCycle) :
    symWalkLength (symPotentialVec q) p = 2 * ∑ i : Fin n, q i := by
  rw [symWalkLength_def]
  have hterm : p.darts.map (fun d => symEntry (symPotentialVec q) d.fst d.snd) =
      p.darts.map (fun d => q d.fst + q d.snd) :=
    List.map_congr_left fun d _ => symEntry_symPotentialVec_of_ne q d.adj.ne
  have hsum_add : ∀ l : List (⊤ : SimpleGraph (Fin n)).Dart,
      (l.map fun d => q d.fst + q d.snd).sum =
        (l.map fun d => q d.fst).sum + (l.map fun d => q d.snd).sum := fun l => by
    induction l with
    | nil => simp
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hperm_sum : ∀ {l : List (Fin n)}, (∀ x : Fin n, l.count x = 1) →
      (l.map q).sum = ∑ i : Fin n, q i := fun {l} hcnt => by
    have hnodup : l.Nodup := List.nodup_iff_count_le_one.mpr fun x => (hcnt x).le
    have hperm : l.Perm (Finset.univ : Finset (Fin n)).toList := by
      rw [List.perm_ext_iff_of_nodup hnodup (Finset.nodup_toList _)]
      intro x; simp [List.one_le_count_iff.mp (hcnt x).symm.le]
    rw [(hperm.map q).sum_eq, Finset.sum_map_toList]
  rw [hterm, hsum_add]
  have hfst : (p.darts.map fun d => q d.fst).sum = ∑ i : Fin n, q i := by
    have hm : p.darts.map (fun d => q d.fst) = (p.darts.map (·.fst)).map q := by
      rw [List.map_map]; rfl
    rw [hm, SimpleGraph.Walk.map_fst_darts, ← p.support_dropLast hp.not_nil]
    exact hperm_sum hp.isHamiltonian_dropLast
  have hsnd : (p.darts.map fun d => q d.snd).sum = ∑ i : Fin n, q i := by
    have hm : p.darts.map (fun d => q d.snd) = (p.darts.map (·.snd)).map q := by
      rw [List.map_map]; rfl
    rw [hm, SimpleGraph.Walk.map_snd_darts, ← p.support_tail_of_not_nil hp.not_nil]
    exact hperm_sum hp.isHamiltonian_tail
  rw [hfst, hsnd, two_mul]

/-- Along any Hamiltonian cycle `p` (`3 ≤ n`), the potential projection contributes
`avgHamiltonianLength g`. -/
theorem symWalkLength_symPotentialProj_hamiltonianCycle {n : ℕ} (hn : 3 ≤ n) (g : SymPairSpace n)
    {v : Fin n} {p : (⊤ : SimpleGraph (Fin n)).Walk v v} (hp : p.IsHamiltonianCycle) :
    symWalkLength (symPotentialProj n g) p = avgHamiltonianLength g := by
  rw [symPotentialProj_eq_symPotentialVec hn g,
    symWalkLength_symPotentialVec_hamiltonianCycle _ hp, sum_symPotentialCoord hn g]; ring

/-- Main symmetric TSP tour decomposition: for `3 ≤ n`, the length of any Hamiltonian cycle in `g`
equals its length in `symCyclicProj n g` plus `avgHamiltonianLength g` ($T(\mathcal{G}^n_S)$). -/
theorem symWalkLength_hamiltonianCycle_eq {n : ℕ} (hn : 3 ≤ n) (g : SymPairSpace n) {v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk v v) (hp : p.IsHamiltonianCycle) :
    symWalkLength g p = symWalkLength (symCyclicProj n g) p + avgHamiltonianLength g := by
  conv_lhs => rw [← symPotentialProj_add_symCyclicProj n g]
  rw [symWalkLength_add, symWalkLength_symPotentialProj_hamiltonianCycle hn g hp, add_comm]

/-- Two Hamiltonian cycles have the same order of tour lengths in `g` iff they have the same order
in the cyclic projection `symCyclicProj n g`. -/
theorem symWalkLength_le_iff_symCyclicProj_le {n : ℕ} (hn : 3 ≤ n) (g : SymPairSpace n)
    {u v : Fin n} {p : (⊤ : SimpleGraph (Fin n)).Walk u u}
    {q : (⊤ : SimpleGraph (Fin n)).Walk v v}
    (hp : p.IsHamiltonianCycle) (hq : q.IsHamiltonianCycle) :
    symWalkLength g p ≤ symWalkLength g q ↔
      symWalkLength (symCyclicProj n g) p ≤ symWalkLength (symCyclicProj n g) q := by
  rw [symWalkLength_hamiltonianCycle_eq hn g p hp, symWalkLength_hamiltonianCycle_eq hn g q hq]
  exact add_le_add_iff_right (avgHamiltonianLength g)

/-- Corollary: a Hamiltonian cycle minimizes `symWalkLength g` over all Hamiltonian cycles iff it
minimizes `symWalkLength (symCyclicProj n g)`. -/
theorem isShortestHamiltonianCycle_iff_symCyclicProj {n : ℕ} (hn : 3 ≤ n) (g : SymPairSpace n)
    {v : Fin n} (p : (⊤ : SimpleGraph (Fin n)).Walk v v) (hp : p.IsHamiltonianCycle) :
    (∀ (u : Fin n) (q : (⊤ : SimpleGraph (Fin n)).Walk u u),
        q.IsHamiltonianCycle → symWalkLength g p ≤ symWalkLength g q) ↔
      (∀ (u : Fin n) (q : (⊤ : SimpleGraph (Fin n)).Walk u u),
        q.IsHamiltonianCycle →
          symWalkLength (symCyclicProj n g) p ≤ symWalkLength (symCyclicProj n g) q) :=
  ⟨fun H u q hq => (symWalkLength_le_iff_symCyclicProj_le hn g hp hq).mp (H u q hq),
   fun H u q hq => (symWalkLength_le_iff_symCyclicProj_le hn g hp hq).mpr (H u q hq)⟩

/-- Weak negative-arc property: for `2 ≤ n` and any vertex `j : Fin n`, there is at least one
distinct vertex `k ≠ j` with `symEntry (symCyclicProj n g) j k ≤ 0`. -/
theorem exists_symEntry_symCyclicProj_nonpos {n : ℕ} (hn : 2 ≤ n) (g : SymPairSpace n)
    (j : Fin n) : ∃ k : Fin n, k ≠ j ∧ symEntry (symCyclicProj n g) j k ≤ 0 := by
  classical
  by_contra! hpos
  have hne : (Finset.univ.erase j : Finset (Fin n)).Nonempty := by
    rw [Finset.erase_nonempty (Finset.mem_univ j), Finset.univ_nontrivial_iff]
    exact Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  have hsum_pos := Finset.sum_pos (fun k hk => hpos k (Finset.mem_erase.mp hk).1) hne
  have hv := symVertexSum_symCyclicProj g j
  rw [symVertexSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), symEntry_self, zero_add] at hv
  linarith

/-- Strict negative-arc property: for any vertex `j : Fin n`, if at least one incident arc in
`symCyclicProj n g` is nonzero, then `j` has an incident arc of strictly negative cyclic weight. -/
theorem exists_symEntry_symCyclicProj_neg {n : ℕ} (g : SymPairSpace n) (j : Fin n)
    (h_nz : ∃ k : Fin n, k ≠ j ∧ symEntry (symCyclicProj n g) j k ≠ 0) :
    ∃ k : Fin n, k ≠ j ∧ symEntry (symCyclicProj n g) j k < 0 := by
  classical
  by_contra! hnonneg
  rcases h_nz with ⟨k₀, hk₀_ne, hk₀_nz⟩
  have hsum_pos := Finset.sum_pos' (fun k hk => hnonneg k (Finset.mem_erase.mp hk).1)
    ⟨k₀, Finset.mem_erase.mpr ⟨hk₀_ne, Finset.mem_univ k₀⟩,
      lt_of_le_of_ne (hnonneg k₀ hk₀_ne) hk₀_nz.symm⟩
  have hv := symVertexSum_symCyclicProj g j
  rw [symVertexSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), symEntry_self, zero_add] at hv
  linarith

private theorem n_le_choose_two_of_three_le {n : ℕ} (hn : 3 ≤ n) : n ≤ n.choose 2 := by
  have h2 := (Nat.mul_comm 2 n).trans_le (Nat.mul_le_mul_left n (by omega : 2 ≤ n - 1))
  rw [Nat.choose_two_right]; omega

/-- Existence of an `n`-element subset of `SymEdge n` minimizing `∑ e ∈ E, symCyclicProj n g e`
when `3 ≤ n`. -/
theorem exists_min_n_subset_symCyclicProj {n : ℕ} (hn : 3 ≤ n) (g : SymPairSpace n) :
    ∃ E : Finset (SymEdge n), E.card = n ∧
      ∀ F : Finset (SymEdge n), F.card = n →
        ∑ e ∈ E, symCyclicProj n g e ≤ ∑ e ∈ F, symCyclicProj n g e := by
  classical
  let PowN := Finset.powersetCard n (Finset.univ : Finset (SymEdge n))
  have hne : PowN.Nonempty := by
    rw [Finset.powersetCard_nonempty, Finset.card_univ, card_symEdge]
    exact n_le_choose_two_of_three_le hn
  obtain ⟨E, hE_mem, hE_min⟩ :=
    Finset.exists_min_image PowN (fun F => ∑ e ∈ F, symCyclicProj n g e) hne
  exact ⟨E, (Finset.mem_powersetCard.mp hE_mem).2,
    fun F hF => hE_min F (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ F, hF⟩)⟩

/-- The undirected edge `Finset` traversed by a walk `p`. -/
def walkSymEdgeFinset {n : ℕ} {u v : Fin n} (p : (⊤ : SimpleGraph (Fin n)).Walk u v) :
    Finset (SymEdge n) := (p.darts.map dartSymEdge).toFinset

theorem card_walkSymEdgeFinset_of_isHamiltonianCycle {n : ℕ} {v : Fin n}
    {p : (⊤ : SimpleGraph (Fin n)).Walk v v} (hp : p.IsHamiltonianCycle) :
    (walkSymEdgeFinset p).card = n := by
  have hd_nodup : (p.darts.map dartSymEdge).Nodup := by
    have hmap : (p.darts.map dartSymEdge).map Subtype.val = p.edges := by
      rw [List.map_map, SimpleGraph.Walk.edges_eq_map_darts]; rfl
    exact List.Nodup.of_map Subtype.val (hmap ▸ hp.isCycle.edges_nodup)
  rw [walkSymEdgeFinset, List.toFinset_card_of_nodup hd_nodup, List.length_map,
    SimpleGraph.Walk.length_darts, hp.length_eq, Fintype.card_fin]

theorem symWalkLength_eq_sum_walkSymEdgeFinset_of_isHamiltonianCycle {n : ℕ} (g : SymPairSpace n)
    {v : Fin n} {p : (⊤ : SimpleGraph (Fin n)).Walk v v} (hp : p.IsHamiltonianCycle) :
    symWalkLength g p = ∑ e ∈ walkSymEdgeFinset p, g e :=
  symWalkLength_eq_sum_edges_of_edges_nodup g p hp.isCycle.edges_nodup

/-- $n$-smallest-arcs lower bound: for `3 ≤ n`, if a subset `E` of `n` edges (`E.card = n`) or more
generally any edge set `E` has cyclic edge-weight sum at most that of every `n`-edge subset of
`SymEdge n`, then `avgHamiltonianLength g + ∑ e ∈ E, symCyclicProj n g e` is a lower bound on the
length of every Hamiltonian cycle in `g`. -/
theorem avgHamiltonianLength_add_min_n_edges_le_symWalkLength {n : ℕ} (hn : 3 ≤ n)
    (g : SymPairSpace n) {E : Finset (SymEdge n)}
    (hE_min : ∀ F : Finset (SymEdge n), F.card = n →
      ∑ e ∈ E, symCyclicProj n g e ≤ ∑ e ∈ F, symCyclicProj n g e)
    {v : Fin n} (p : (⊤ : SimpleGraph (Fin n)).Walk v v) (hp : p.IsHamiltonianCycle) :
    avgHamiltonianLength g + ∑ e ∈ E, symCyclicProj n g e ≤ symWalkLength g p := by
  rw [symWalkLength_hamiltonianCycle_eq hn g p hp, add_comm (symWalkLength _ _),
    symWalkLength_eq_sum_walkSymEdgeFinset_of_isHamiltonianCycle (symCyclicProj n g) hp]
  have hle := hE_min (walkSymEdgeFinset p) (card_walkSymEdgeFinset_of_isHamiltonianCycle hp)
  linarith

/-! ### 5. Six-Vertex Benchmark $\mathcal{G}^6_S$ and Global Optimality -/

/-- Nonnegative integer edge weights of the six-vertex symmetric benchmark $\mathcal{G}^6_S$. -/
def fig4WeightNat : Fin 6 → Fin 6 → ℕ := fun i j =>
  match i.1, j.1 with
  | 0, 1 | 1, 0 | 0, 5 | 5, 0 | 3, 4 | 4, 3 => 1
  | 2, 3 | 3, 2 => 2
  | 0, 3 | 3, 0 | 1, 4 | 4, 1 | 2, 4 | 4, 2 => 3
  | 0, 4 | 4, 0 | 1, 5 | 5, 1 => 4
  | 0, 2 | 2, 0 | 2, 5 | 5, 2 => 5
  | 1, 2 | 2, 1 | 1, 3 | 3, 1 | 3, 5 | 5, 3 | 4, 5 | 5, 4 => 7
  | _, _ => 0

private theorem fig4WeightNat_symm : ∀ i j : Fin 6, fig4WeightNat i j = fig4WeightNat j i := by
  decide

private theorem fig4WeightNat_self : ∀ i : Fin 6, fig4WeightNat i i = 0 := by decide

/-- Six-vertex symmetric benchmark graph $\mathcal{G}^6_S$ on `Fin 6`. -/
def fig4SymGraph : SymPairSpace 6 :=
  ofSymFun (fun i j => (fig4WeightNat i j : ℝ)) (fun i j => by rw [fig4WeightNat_symm])

theorem symEntry_fig4SymGraph (i j : Fin 6) :
    symEntry fig4SymGraph i j = (fig4WeightNat i j : ℝ) := by
  by_cases hij : i = j
  · subst hij; rw [symEntry_self, fig4WeightNat_self, Nat.cast_zero]
  · exact symEntry_ofSymFun _ _ hij

private theorem fig4VertexSumNat :
    (∑ k : Fin 6, fig4WeightNat 0 k = 14) ∧ (∑ k : Fin 6, fig4WeightNat 1 k = 22) ∧
    (∑ k : Fin 6, fig4WeightNat 2 k = 22) ∧ (∑ k : Fin 6, fig4WeightNat 3 k = 20) ∧
    (∑ k : Fin 6, fig4WeightNat 4 k = 18) ∧ (∑ k : Fin 6, fig4WeightNat 5 k = 24) := by decide

/-- Exact incident vertex sums $14, 22, 22, 20, 18, 24$ of `fig4SymGraph`. -/
theorem symVertexSum_fig4SymGraph :
    symVertexSum fig4SymGraph 0 = 14 ∧ symVertexSum fig4SymGraph 1 = 22 ∧
    symVertexSum fig4SymGraph 2 = 22 ∧ symVertexSum fig4SymGraph 3 = 20 ∧
    symVertexSum fig4SymGraph 4 = 18 ∧ symVertexSum fig4SymGraph 5 = 24 := by
  have hv : ∀ j : Fin 6,
      symVertexSum fig4SymGraph j = ((∑ k : Fin 6, fig4WeightNat j k : ℕ) : ℝ) :=
    fun j => by simp [symVertexSum, symEntry_fig4SymGraph]
  rcases fig4VertexSumNat with ⟨h0, h1, h2, h3, h4, h5⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hv] <;> norm_cast

/-- Average Hamiltonian circuit length $T(\mathcal{G}^6_S) = 24$ for `fig4SymGraph`. -/
@[simp, grind =]
theorem avgHamiltonianLength_fig4SymGraph : avgHamiltonianLength fig4SymGraph = 24 := by
  rcases symVertexSum_fig4SymGraph with ⟨h0, h1, h2, h3, h4, h5⟩
  rw [avgHamiltonianLength, Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]; norm_num

/-- Twice the cyclic edge weights of $\mathcal{G}^6_{S,\mathrm{cyclic}}$ (`2 * c_{i,j} ∈ ℤ`). -/
def fig5TwiceCyclicInt : Fin 6 → Fin 6 → ℤ := fun i j =>
  match i.1, j.1 with
  | 0, 5 | 5, 0 | 2, 3 | 3, 2 | 3, 4 | 4, 3 => -5
  | 0, 1 | 1, 0 => -4
  | 1, 5 | 5, 1 => -3
  | 1, 4 | 4, 1 | 2, 4 | 4, 2 => -2
  | 2, 5 | 5, 2 => -1
  | 0, 3 | 3, 0 => 1
  | 0, 2 | 2, 0 | 0, 4 | 4, 0 | 1, 2 | 2, 1 | 3, 5 | 5, 3 => 4
  | 1, 3 | 3, 1 | 4, 5 | 5, 4 => 5
  | _, _ => 0

private theorem fig5TwiceCyclicInt_eq : ∀ i j : Fin 6, i ≠ j →
    4 * (fig4WeightNat i j : ℤ) - (((∑ k : Fin 6, fig4WeightNat i k : ℕ) : ℤ) +
      ((∑ k : Fin 6, fig4WeightNat j k : ℕ) : ℤ) - 24) = 2 * fig5TwiceCyclicInt i j := by decide

/-- Exact cyclic edge weights of $\mathcal{G}^6_{S,\mathrm{cyclic}}$
(`symCyclicProj 6 fig4SymGraph`) across all pairs of vertices. -/
theorem symEntry_symCyclicProj_fig4SymGraph (i j : Fin 6) :
    symEntry (symCyclicProj 6 fig4SymGraph) i j = (fig5TwiceCyclicInt i j : ℝ) / 2 := by
  by_cases hij : i = j
  · subst hij; have hz : fig5TwiceCyclicInt i i = 0 := by revert i; decide
    rw [symEntry_self, hz]; norm_num
  · rw [symEntry_symCyclicProj_of_ne (by decide : 3 ≤ 6) fig4SymGraph hij,
      symEntry_fig4SymGraph, avgHamiltonianLength_fig4SymGraph]
    have hvi : symVertexSum fig4SymGraph i = ((∑ k : Fin 6, fig4WeightNat i k : ℕ) : ℝ) := by
      simp [symVertexSum, symEntry_fig4SymGraph]
    have hvj : symVertexSum fig4SymGraph j = ((∑ k : Fin 6, fig4WeightNat j k : ℕ) : ℝ) := by
      simp [symVertexSum, symEntry_fig4SymGraph]
    rw [hvi, hvj]
    have hint : (4 : ℝ) * (fig4WeightNat i j : ℝ) -
        (((∑ k : Fin 6, fig4WeightNat i k : ℕ) : ℝ) +
          ((∑ k : Fin 6, fig4WeightNat j k : ℕ) : ℝ) - 24) =
        2 * (fig5TwiceCyclicInt i j : ℝ) := by exact_mod_cast fig5TwiceCyclicInt_eq i j hij
    have h6 : ((6 : ℕ) : ℝ) - 2 = 4 := by norm_num
    rw [h6]; linarith

/-- Explicit values of all 15 undirected edge weights of `symCyclicProj 6 fig4SymGraph`. -/
theorem symEntry_symCyclicProj_fig4SymGraph_values :
    symEntry (symCyclicProj 6 fig4SymGraph) 0 1 = -2 ∧
    symEntry (symCyclicProj 6 fig4SymGraph) 0 2 = 2 ∧
    symEntry (symCyclicProj 6 fig4SymGraph) 0 3 = 1 / 2 ∧
    symEntry (symCyclicProj 6 fig4SymGraph) 0 4 = 2 ∧
    symEntry (symCyclicProj 6 fig4SymGraph) 0 5 = -5 / 2 ∧
    symEntry (symCyclicProj 6 fig4SymGraph) 1 2 = 2 ∧
    symEntry (symCyclicProj 6 fig4SymGraph) 1 3 = 5 / 2 ∧
    symEntry (symCyclicProj 6 fig4SymGraph) 1 4 = -1 ∧
    symEntry (symCyclicProj 6 fig4SymGraph) 1 5 = -3 / 2 ∧
    symEntry (symCyclicProj 6 fig4SymGraph) 2 3 = -5 / 2 ∧
    symEntry (symCyclicProj 6 fig4SymGraph) 2 4 = -1 ∧
    symEntry (symCyclicProj 6 fig4SymGraph) 2 5 = -1 / 2 ∧
    symEntry (symCyclicProj 6 fig4SymGraph) 3 4 = -5 / 2 ∧
    symEntry (symCyclicProj 6 fig4SymGraph) 3 5 = 2 ∧
    symEntry (symCyclicProj 6 fig4SymGraph) 4 5 = 5 / 2 := by
  simp only [symEntry_symCyclicProj_fig4SymGraph]; norm_num [fig5TwiceCyclicInt]

/-- Every vertex of $\mathcal{G}^6_{S,\mathrm{cyclic}}$ has an incident arc of negative weight. -/
theorem fig5_forall_vertex_exists_neg_arc (j : Fin 6) :
    ∃ k : Fin 6, k ≠ j ∧ symEntry (symCyclicProj 6 fig4SymGraph) j k < 0 := by
  have hex : ∃ k : Fin 6, k ≠ j ∧ fig5TwiceCyclicInt j k < 0 := by revert j; decide
  rcases hex with ⟨k, hkj, hlt⟩
  refine ⟨k, hkj, ?_⟩
  rw [symEntry_symCyclicProj_fig4SymGraph]
  have hlt_real : (fig5TwiceCyclicInt j k : ℝ) < 0 := by exact_mod_cast hlt
  linarith

/-- The 5 edges of $\mathcal{G}^6_{S,\mathrm{cyclic}}$ with cyclic weight `< -1`. -/
def fig5TopFiveNegEdges : Finset (SymEdge 6) :=
  {symEdgeMk 0 5 (by decide), symEdgeMk 2 3 (by decide), symEdgeMk 3 4 (by decide),
   symEdgeMk 0 1 (by decide), symEdgeMk 1 5 (by decide)}

/-- A 6-smallest-arcs subset of `SymEdge 6` for `fig4SymGraph`. -/
def fig5SixSmallestEdges : Finset (SymEdge 6) :=
  insert (symEdgeMk 1 4 (by decide)) fig5TopFiveNegEdges

@[simp] theorem card_fig5TopFiveNegEdges : fig5TopFiveNegEdges.card = 5 := by decide
@[simp] theorem card_fig5SixSmallestEdges : fig5SixSmallestEdges.card = 6 := by decide

private theorem neg_one_le_of_not_mem_fig5TopFiveNegEdges {e : SymEdge 6}
    (he : e ∉ fig5TopFiveNegEdges) : (-1 : ℝ) ≤ symCyclicProj 6 fig4SymGraph e := by
  rcases e with ⟨e, hdiag⟩
  induction e using Sym2.ind with
  | _ i j =>
    have hij : i ≠ j := Sym2.mk_isDiag_iff.not.mp hdiag
    have hge : symEdgeMk i j hij ∉ fig5TopFiveNegEdges → -2 ≤ fig5TwiceCyclicInt i j := by
      revert hij i j; decide
    have h2 : (-2 : ℝ) ≤ (fig5TwiceCyclicInt i j : ℝ) := by exact_mod_cast hge he
    have hval : symCyclicProj 6 fig4SymGraph ⟨s(i, j), hdiag⟩ =
        (fig5TwiceCyclicInt i j : ℝ) / 2 := by
      change symCyclicProj 6 fig4SymGraph (symEdgeMk i j hij) = _
      rw [← symEntry_of_ne _ hij, symEntry_symCyclicProj_fig4SymGraph]
    linarith

private theorem le_neg_three_halves_of_mem_fig5TopFiveNegEdges {e : SymEdge 6}
    (he : e ∈ fig5TopFiveNegEdges) : symCyclicProj 6 fig4SymGraph e ≤ -3 / 2 := by
  rcases e with ⟨e, hdiag⟩
  induction e using Sym2.ind with
  | _ i j =>
    have hij : i ≠ j := Sym2.mk_isDiag_iff.not.mp hdiag
    have hle : symEdgeMk i j hij ∈ fig5TopFiveNegEdges → fig5TwiceCyclicInt i j ≤ -3 := by
      revert hij i j; decide
    have h3 : (fig5TwiceCyclicInt i j : ℝ) ≤ -3 := by exact_mod_cast hle he
    have hval : symCyclicProj 6 fig4SymGraph ⟨s(i, j), hdiag⟩ =
        (fig5TwiceCyclicInt i j : ℝ) / 2 := by
      change symCyclicProj 6 fig4SymGraph (symEdgeMk i j hij) = _
      rw [← symEntry_of_ne _ hij, symEntry_symCyclicProj_fig4SymGraph]
    linarith

theorem sum_fig5TopFiveNegEdges :
    ∑ e ∈ fig5TopFiveNegEdges, symCyclicProj 6 fig4SymGraph e = -11 := by
  have hdisj :
      symEdgeMk (n := 6) 0 5 (by decide) ∉
        ({symEdgeMk 2 3 (by decide), symEdgeMk 3 4 (by decide),
          symEdgeMk 0 1 (by decide), symEdgeMk 1 5 (by decide)} : Finset (SymEdge 6)) ∧
      symEdgeMk (n := 6) 2 3 (by decide) ∉
        ({symEdgeMk 3 4 (by decide), symEdgeMk 0 1 (by decide),
          symEdgeMk 1 5 (by decide)} : Finset (SymEdge 6)) ∧
      symEdgeMk (n := 6) 3 4 (by decide) ∉
        ({symEdgeMk 0 1 (by decide), symEdgeMk 1 5 (by decide)} : Finset (SymEdge 6)) ∧
      symEdgeMk (n := 6) 0 1 (by decide) ∉
        ({symEdgeMk 1 5 (by decide)} : Finset (SymEdge 6)) := by decide
  simp only [fig5TopFiveNegEdges, Finset.sum_insert hdisj.1, Finset.sum_insert hdisj.2.1,
    Finset.sum_insert hdisj.2.2.1, Finset.sum_insert hdisj.2.2.2, Finset.sum_singleton,
    ← symEntry_of_ne, symEntry_symCyclicProj_fig4SymGraph]
  norm_num [fig5TwiceCyclicInt]

theorem sum_fig5SixSmallestEdges :
    ∑ e ∈ fig5SixSmallestEdges, symCyclicProj 6 fig4SymGraph e = -12 := by
  have hmem : symEdgeMk (n := 6) 1 4 (by decide) ∉ fig5TopFiveNegEdges := by decide
  rw [fig5SixSmallestEdges, Finset.sum_insert hmem, sum_fig5TopFiveNegEdges,
    ← symEntry_of_ne, symEntry_symCyclicProj_fig4SymGraph]
  norm_num [fig5TwiceCyclicInt]

private theorem six_edge_cyclic_sum_bound (F : Finset (SymEdge 6)) (hF : F.card = 6) :
    -12 + (5 - ((F ∩ fig5TopFiveNegEdges).card : ℝ)) / 2 ≤
      ∑ e ∈ F, symCyclicProj 6 fig4SymGraph e := by
  classical
  have hsplit : ∑ e ∈ F, symCyclicProj 6 fig4SymGraph e =
      (∑ e ∈ F ∩ fig5TopFiveNegEdges, symCyclicProj 6 fig4SymGraph e) +
        ∑ e ∈ F \ fig5TopFiveNegEdges, symCyclicProj 6 fig4SymGraph e := by
    conv_lhs => rw [← Finset.sdiff_union_inter F fig5TopFiveNegEdges]
    rw [Finset.sum_union (Finset.disjoint_sdiff_inter F fig5TopFiveNegEdges), add_comm]
  have hcard_union : (F ∩ fig5TopFiveNegEdges).card + (F \ fig5TopFiveNegEdges).card = 6 := by
    rw [Finset.card_inter_add_card_sdiff, hF]
  have hdiff_bound : (-((F \ fig5TopFiveNegEdges).card : ℝ)) ≤
      ∑ e ∈ F \ fig5TopFiveNegEdges, symCyclicProj 6 fig4SymGraph e := by
    calc -((F \ fig5TopFiveNegEdges).card : ℝ)
        = ∑ _e ∈ F \ fig5TopFiveNegEdges, (-1 : ℝ) := by simp
      _ ≤ ∑ e ∈ F \ fig5TopFiveNegEdges, symCyclicProj 6 fig4SymGraph e :=
          Finset.sum_le_sum fun e he =>
            neg_one_le_of_not_mem_fig5TopFiveNegEdges (Finset.mem_sdiff.mp he).2
  have hinter_sub : F ∩ fig5TopFiveNegEdges ⊆ fig5TopFiveNegEdges := Finset.inter_subset_right
  have hinter_bound : -11 + ((5 - (F ∩ fig5TopFiveNegEdges).card : ℕ) : ℝ) * (3 / 2 : ℝ) ≤
      ∑ e ∈ F ∩ fig5TopFiveNegEdges, symCyclicProj 6 fig4SymGraph e := by
    have hcomp : ∑ e ∈ fig5TopFiveNegEdges, symCyclicProj 6 fig4SymGraph e =
        (∑ e ∈ F ∩ fig5TopFiveNegEdges, symCyclicProj 6 fig4SymGraph e) +
          ∑ e ∈ fig5TopFiveNegEdges \ (F ∩ fig5TopFiveNegEdges),
            symCyclicProj 6 fig4SymGraph e := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hinter_sub]
    have hc : (fig5TopFiveNegEdges \ (F ∩ fig5TopFiveNegEdges)).card =
        5 - (F ∩ fig5TopFiveNegEdges).card := by
      rw [Finset.card_sdiff_of_subset hinter_sub, card_fig5TopFiveNegEdges]
    have hsdiff_le :
        ∑ e ∈ fig5TopFiveNegEdges \ (F ∩ fig5TopFiveNegEdges), symCyclicProj 6 fig4SymGraph e ≤
          ((5 - (F ∩ fig5TopFiveNegEdges).card : ℕ) : ℝ) * (-3 / 2 : ℝ) := by
      calc ∑ e ∈ fig5TopFiveNegEdges \ (F ∩ fig5TopFiveNegEdges), symCyclicProj 6 fig4SymGraph e
          ≤ ∑ _e ∈ fig5TopFiveNegEdges \ (F ∩ fig5TopFiveNegEdges), (-3 / 2 : ℝ) :=
            Finset.sum_le_sum fun e he =>
              le_neg_three_halves_of_mem_fig5TopFiveNegEdges (Finset.mem_sdiff.mp he).1
        _ = ((5 - (F ∩ fig5TopFiveNegEdges).card : ℕ) : ℝ) * (-3 / 2 : ℝ) := by
            rw [Finset.sum_const, hc, nsmul_eq_mul]
    rw [sum_fig5TopFiveNegEdges] at hcomp; linarith
  have hcard_le : (F ∩ fig5TopFiveNegEdges).card ≤ 5 :=
    (Finset.card_le_card hinter_sub).trans (by rw [card_fig5TopFiveNegEdges])
  have hcast_sub : ((5 - (F ∩ fig5TopFiveNegEdges).card : ℕ) : ℝ) =
      5 - ((F ∩ fig5TopFiveNegEdges).card : ℝ) := by rw [Nat.cast_sub hcard_le]; norm_num
  have hcast_union : ((F ∩ fig5TopFiveNegEdges).card : ℝ) +
      ((F \ fig5TopFiveNegEdges).card : ℝ) = 6 := by exact_mod_cast hcard_union
  rw [hcast_sub] at hinter_bound; linarith

/-- `fig5SixSmallestEdges` minimizes the cyclic edge-weight sum over all 6-edge subsets of
`SymEdge 6`, and the resulting 6-smallest-arcs lower bound on `fig4SymGraph` equals `12`. -/
theorem fig5SixSmallestEdges_isMin_and_lowerBound :
    (∀ F : Finset (SymEdge 6), F.card = 6 →
      ∑ e ∈ fig5SixSmallestEdges, symCyclicProj 6 fig4SymGraph e ≤
        ∑ e ∈ F, symCyclicProj 6 fig4SymGraph e) ∧
    avgHamiltonianLength fig4SymGraph +
      ∑ e ∈ fig5SixSmallestEdges, symCyclicProj 6 fig4SymGraph e = 12 ∧
    (∀ (v : Fin 6) (p : (⊤ : SimpleGraph (Fin 6)).Walk v v),
      p.IsHamiltonianCycle → 12 ≤ symWalkLength fig4SymGraph p) := by
  have hmin : ∀ F : Finset (SymEdge 6), F.card = 6 →
      ∑ e ∈ fig5SixSmallestEdges, symCyclicProj 6 fig4SymGraph e ≤
        ∑ e ∈ F, symCyclicProj 6 fig4SymGraph e := fun F hF => by
    rw [sum_fig5SixSmallestEdges]
    have hb := six_edge_cyclic_sum_bound F hF
    have hle5 : ((F ∩ fig5TopFiveNegEdges).card : ℝ) ≤ 5 := by
      exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans
        (by rw [card_fig5TopFiveNegEdges])
    linarith
  have hval : avgHamiltonianLength fig4SymGraph +
      ∑ e ∈ fig5SixSmallestEdges, symCyclicProj 6 fig4SymGraph e = 12 := by
    rw [avgHamiltonianLength_fig4SymGraph, sum_fig5SixSmallestEdges]; norm_num
  refine ⟨hmin, hval, fun v p hp => ?_⟩
  have hlb := avgHamiltonianLength_add_min_n_edges_le_symWalkLength (by decide : 3 ≤ 6)
    fig4SymGraph hmin p hp
  linarith

/-- Shortest Hamiltonian circuit $0 \to 5 \to 2 \to 3 \to 4 \to 1 \to 0$ in $\mathcal{G}^6_S$. -/
def fig5ShortestTour : (⊤ : SimpleGraph (Fin 6)).Walk 0 0 :=
  .cons (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 0 5)
    (.cons (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 5 2)
      (.cons (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 2 3)
        (.cons (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 3 4)
          (.cons (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 4 1)
            (.cons (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 1 0) .nil)))))

/-- `fig5ShortestTour` is a Hamiltonian cycle in `(⊤ : SimpleGraph (Fin 6))`. -/
theorem isHamiltonianCycle_fig5ShortestTour : fig5ShortestTour.IsHamiltonianCycle := by
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  refine ⟨?_, by decide⟩
  rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
  exact ⟨by decide, by simp [fig5ShortestTour], by decide⟩

/-- The cyclic length of `fig5ShortestTour` in $\mathcal{G}^6_{S,\mathrm{cyclic}}$ is `-11`. -/
@[simp, grind =]
theorem symWalkLength_symCyclicProj_fig5ShortestTour :
    symWalkLength (symCyclicProj 6 fig4SymGraph) fig5ShortestTour = -11 := by
  simp only [fig5ShortestTour, symWalkLength_cons, symWalkLength_nil,
    symEntry_symCyclicProj_fig4SymGraph]; norm_num [fig5TwiceCyclicInt]

/-- The tour length of `fig5ShortestTour` in $\mathcal{G}^6_S$ is `24 - 11 = 13`. -/
@[simp, grind =]
theorem symWalkLength_fig4SymGraph_fig5ShortestTour :
    symWalkLength fig4SymGraph fig5ShortestTour = 13 := by
  rw [symWalkLength_hamiltonianCycle_eq (by decide : 3 ≤ 6) fig4SymGraph fig5ShortestTour
    isHamiltonianCycle_fig5ShortestTour, symWalkLength_symCyclicProj_fig5ShortestTour,
    avgHamiltonianLength_fig4SymGraph]; norm_num

private theorem exists_nat_symWalkLength_fig4SymGraph {u v : Fin 6}
    (p : (⊤ : SimpleGraph (Fin 6)).Walk u v) :
    ∃ m : ℕ, symWalkLength fig4SymGraph p = (m : ℝ) := by
  induction p with
  | nil => exact ⟨0, by simp⟩
  | @cons a b _ _ _ ih =>
    obtain ⟨m, hm⟩ := ih; exact ⟨fig4WeightNat a b + m, by simp [symEntry_fig4SymGraph, hm]⟩

private theorem fig5TopFiveNegEdges_subset_of_sum_le_neg_twelve (F : Finset (SymEdge 6))
    (hF : F.card = 6) (hsum : ∑ e ∈ F, symCyclicProj 6 fig4SymGraph e ≤ -12) :
    fig5TopFiveNegEdges ⊆ F := by
  classical
  by_contra hnot
  have hle5 : (F ∩ fig5TopFiveNegEdges).card ≤ 5 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (by rw [card_fig5TopFiveNegEdges])
  have hne5 : (F ∩ fig5TopFiveNegEdges).card ≠ 5 := fun heq5 =>
    hnot ((Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      (by rw [card_fig5TopFiveNegEdges, heq5])) ▸ Finset.inter_subset_left)
  have hb := six_edge_cyclic_sum_bound F hF
  have hle4_real : ((F ∩ fig5TopFiveNegEdges).card : ℝ) ≤ 4 := by exact_mod_cast (by omega : _ ≤ 4)
  linarith

private theorem no_triangle_subset_walkSymEdgeFinset {v : Fin 6}
    (p : (⊤ : SimpleGraph (Fin 6)).Walk v v) (hp : p.IsHamiltonianCycle)
    (h01 : symEdgeMk 0 1 (by decide) ∈ walkSymEdgeFinset p)
    (h15 : symEdgeMk 1 5 (by decide) ∈ walkSymEdgeFinset p)
    (h05 : symEdgeMk 0 5 (by decide) ∈ walkSymEdgeFinset p) : False := by
  classical
  let S : Finset (Fin 6) := {0, 1, 5}
  let r := p.rotate 0 (hp.mem_support 0)
  have hr : r.IsHamiltonianCycle := hp.rotate (hp.mem_support 0)
  have hr_edges : walkSymEdgeFinset r = walkSymEdgeFinset p := by
    ext e; simp only [walkSymEdgeFinset, List.mem_toFinset, List.mem_map]
    refine ⟨fun ⟨d, hd, hde⟩ => ?_, fun ⟨d, hd, hde⟩ => ?_⟩
    · have he : d.edge ∈ p.edges := by
        rw [← (p.rotate_edges 0 (hp.mem_support 0)).perm.mem_iff,
          SimpleGraph.Walk.edges_eq_map_darts]
        exact List.mem_map_of_mem hd
      rcases List.mem_map.mp (SimpleGraph.Walk.edges_eq_map_darts p ▸ he) with ⟨d', hd', hd'e⟩
      exact ⟨d', hd', hde ▸ Subtype.ext hd'e⟩
    · have he : d.edge ∈ r.edges := by
        rw [(p.rotate_edges 0 (hp.mem_support 0)).perm.mem_iff,
          SimpleGraph.Walk.edges_eq_map_darts]
        exact List.mem_map_of_mem hd
      rcases List.mem_map.mp (SimpleGraph.Walk.edges_eq_map_darts r ▸ he) with ⟨d', hd', hd'e⟩
      exact ⟨d', hd', hde ▸ Subtype.ext hd'e⟩
  have hex_cross : ∃ e ∈ walkSymEdgeFinset r,
      ∃ a ∈ S, ∃ b ∉ S, (e : Sym2 (Fin 6)) = s(a, b) := by
    have hmem2 : (2 : Fin 6) ∈ r.support := hr.mem_support 2
    have haux : ∀ {x y : Fin 6} (w : (⊤ : SimpleGraph (Fin 6)).Walk x y),
        x ∈ S → y ∉ S → ∃ d ∈ w.darts, d.fst ∈ S ∧ d.snd ∉ S := fun w hx hy => by
      induction w with
      | nil => exact (hy hx).elim
      | @cons a b _ h _ ih =>
        by_cases hb : b ∈ S
        · obtain ⟨d, hd, h1, h2⟩ := ih hb hy; exact ⟨d, List.mem_cons_of_mem _ hd, h1, h2⟩
        · exact ⟨⟨(a, b), h⟩, List.mem_cons_self, hx, hb⟩
    obtain ⟨d, hd, h1, h2⟩ := haux (r.takeUntil 2 hmem2) (by decide) (by decide)
    have hd_r : d ∈ r.darts := by
      have hsub : r = (r.takeUntil 2 hmem2).append (r.dropUntil 2 hmem2) := (r.take_spec hmem2).symm
      rw [hsub, SimpleGraph.Walk.darts_append]; exact List.mem_append_left _ hd
    exact ⟨dartSymEdge d, List.mem_toFinset.mpr (List.mem_map_of_mem hd_r), d.fst, h1, d.snd, h2,
      rfl⟩
  rw [hr_edges] at hex_cross
  rcases hex_cross with ⟨ec, hec_mem, a, haS, b, hbS, hec_eq⟩
  let T : Finset (SymEdge 6) :=
    {symEdgeMk 0 1 (by decide), symEdgeMk 1 5 (by decide), symEdgeMk 0 5 (by decide)}
  have hT_sub : T ⊆ walkSymEdgeFinset p := fun e he => by
    rcases Finset.mem_insert.mp he with rfl | he; · exact h01
    rcases Finset.mem_insert.mp he with rfl | he; · exact h15
    rw [Finset.mem_singleton.mp he]; exact h05
  have hec_not_T : ec ∉ T := fun hmemT => by
    have hb_in : b ∈ (ec : Sym2 (Fin 6)) := by rw [hec_eq]; simp
    have hsubS : ∀ e ∈ T, ∀ x : Fin 6, x ∈ (e : Sym2 (Fin 6)) → x ∈ S := by decide
    exact hbS (hsubS ec hmemT b hb_in)
  let inc : Fin 6 → SymEdge 6 → ℕ := fun x e => if x ∈ e.1 then 1 else 0
  have hcol_T : ∀ e ∈ T, ∑ x ∈ S, inc x e = 2 := by decide
  have hcol_ec : 1 ≤ ∑ x ∈ S, inc x ec := by
    have ha_pos : inc a ec = 1 := by simp [inc, hec_eq]
    have hle := Finset.single_le_sum (f := fun x => inc x ec) (fun _ _ => Nat.zero_le _) haS
    omega
  have hsum_ge7 : 7 ≤ ∑ e ∈ walkSymEdgeFinset p, ∑ x ∈ S, inc x e := by
    have hins_sub : insert ec T ⊆ walkSymEdgeFinset p :=
      Finset.insert_subset_iff.mpr ⟨hec_mem, hT_sub⟩
    have hT_card : T.card = 3 := by decide
    have hins_eq : ∑ e ∈ insert ec T, ∑ x ∈ S, inc x e =
        (∑ x ∈ S, inc x ec) + ∑ e ∈ T, ∑ x ∈ S, inc x e := Finset.sum_insert hec_not_T
    calc 7 = 1 + 3 * 2 := rfl
      _ ≤ (∑ x ∈ S, inc x ec) + ∑ e ∈ T, ∑ x ∈ S, inc x e := by
          rw [Finset.sum_congr rfl hcol_T, Finset.sum_const, hT_card, smul_eq_mul]; omega
      _ = ∑ e ∈ insert ec T, ∑ x ∈ S, inc x e := hins_eq.symm
      _ ≤ ∑ e ∈ walkSymEdgeFinset p, ∑ x ∈ S, inc x e :=
          Finset.sum_le_sum_of_subset_of_nonneg hins_sub (fun _ _ _ => Nat.zero_le _)
  have hrow_le2 : ∀ x : Fin 6, ∑ e ∈ walkSymEdgeFinset p, inc x e ≤ 2 := fun x => by
    have hd_nodup : (p.darts.map dartSymEdge).Nodup := by
      have hmap : (p.darts.map dartSymEdge).map Subtype.val = p.edges := by
        rw [List.map_map, SimpleGraph.Walk.edges_eq_map_darts]; rfl
      exact List.Nodup.of_map Subtype.val (hmap ▸ hp.isCycle.edges_nodup)
    rw [walkSymEdgeFinset, List.sum_toFinset _ hd_nodup, List.map_map]
    have hbound : ∀ d : (⊤ : SimpleGraph (Fin 6)).Dart,
        inc x (dartSymEdge d) ≤ (if d.fst = x then 1 else 0) + (if d.snd = x then 1 else 0) :=
      fun d => by
        simp only [inc, coe_dartSymEdge, SimpleGraph.Dart.edge, Sym2.mem_iff]
        by_cases h1 : x = d.fst <;> by_cases h2 : x = d.snd <;> simp [h1, h2, eq_comm]
    have hlist_le : ∀ l : List (⊤ : SimpleGraph (Fin 6)).Dart,
        (l.map (fun d => inc x (dartSymEdge d))).sum ≤
          (l.map fun d => if d.fst = x then 1 else 0).sum +
            (l.map fun d => if d.snd = x then 1 else 0).sum := fun l => by
      induction l with
      | nil => simp
      | cons d _ ih => simp only [List.map_cons, List.sum_cons]; have := hbound d; omega
    have hcount_eq : ∀ l : List (Fin 6),
        (l.map fun y => if y = x then 1 else 0).sum = l.count x := fun l => by
      induction l with
      | nil => simp
      | cons _ _ ih =>
        simp only [List.map_cons, List.sum_cons, List.count_cons, beq_iff_eq, ih]
        split_ifs <;> omega
    have h1 : (p.darts.map fun d => if d.fst = x then 1 else 0).sum = 1 := by
      have hm : (p.darts.map fun d => if d.fst = x then 1 else 0) =
          (p.darts.map (·.fst)).map (fun y => if y = x then 1 else 0) := by rw [List.map_map]; rfl
      rw [hm, hcount_eq, SimpleGraph.Walk.map_fst_darts, ← p.support_dropLast hp.not_nil]
      exact hp.isHamiltonian_dropLast x
    have h2 : (p.darts.map fun d => if d.snd = x then 1 else 0).sum = 1 := by
      have hm : (p.darts.map fun d => if d.snd = x then 1 else 0) =
          (p.darts.map (·.snd)).map (fun y => if y = x then 1 else 0) := by rw [List.map_map]; rfl
      rw [hm, hcount_eq, SimpleGraph.Walk.map_snd_darts, ← p.support_tail_of_not_nil hp.not_nil]
      exact hp.isHamiltonian_tail x
    change (p.darts.map (fun d => inc x (dartSymEdge d))).sum ≤ 2
    have := hlist_le p.darts; omega
  have hsum_le6 : ∑ e ∈ walkSymEdgeFinset p, ∑ x ∈ S, inc x e ≤ 6 := by
    rw [Finset.sum_comm]
    have hS_card : S.card = 3 := by decide
    calc ∑ x ∈ S, ∑ e ∈ walkSymEdgeFinset p, inc x e
        ≤ ∑ _x ∈ S, 2 := Finset.sum_le_sum fun x _ => hrow_le2 x
      _ = 6 := by rw [Finset.sum_const, hS_card, smul_eq_mul]
  omega

/-- Global optimality of `fig5ShortestTour`: every Hamiltonian cycle in $\mathcal{G}^6_S$ has
total length at least `13`. -/
theorem thirteen_le_symWalkLength_fig4SymGraph {v : Fin 6}
    (p : (⊤ : SimpleGraph (Fin 6)).Walk v v) (hp : p.IsHamiltonianCycle) :
    13 ≤ symWalkLength fig4SymGraph p := by
  by_contra! hlt
  obtain ⟨m, hm⟩ := exists_nat_symWalkLength_fig4SymGraph p
  have hm_lt_nat : m < 13 := by exact_mod_cast (hm ▸ hlt : (m : ℝ) < 13)
  have hm_le12 : m ≤ 12 := by omega
  have hlen_le12 : symWalkLength fig4SymGraph p ≤ 12 := by rw [hm]; exact_mod_cast hm_le12
  have hcyc_le : ∑ e ∈ walkSymEdgeFinset p, symCyclicProj 6 fig4SymGraph e ≤ -12 := by
    rw [← symWalkLength_eq_sum_walkSymEdgeFinset_of_isHamiltonianCycle
      (symCyclicProj 6 fig4SymGraph) hp]
    have hdecomp := symWalkLength_hamiltonianCycle_eq (by decide : 3 ≤ 6) fig4SymGraph p hp
    rw [avgHamiltonianLength_fig4SymGraph] at hdecomp; linarith
  have hsub := fig5TopFiveNegEdges_subset_of_sum_le_neg_twelve (walkSymEdgeFinset p)
    (card_walkSymEdgeFinset_of_isHamiltonianCycle hp) hcyc_le
  exact no_triangle_subset_walkSymEdgeFinset p hp
    (hsub (by decide : symEdgeMk 0 1 (by decide) ∈ fig5TopFiveNegEdges))
    (hsub (by decide : symEdgeMk 1 5 (by decide) ∈ fig5TopFiveNegEdges))
    (hsub (by decide : symEdgeMk 0 5 (by decide) ∈ fig5TopFiveNegEdges))

/-- `fig5ShortestTour` achieves the minimum tour length over all Hamiltonian cycles in
`fig4SymGraph`. -/
theorem isShortestHamiltonianCycle_fig5ShortestTour {v : Fin 6}
    (p : (⊤ : SimpleGraph (Fin 6)).Walk v v) (hp : p.IsHamiltonianCycle) :
    symWalkLength fig4SymGraph fig5ShortestTour ≤ symWalkLength fig4SymGraph p := by
  rw [symWalkLength_fig4SymGraph_fig5ShortestTour]
  exact thirteen_le_symWalkLength_fig4SymGraph p hp

end Papers.arxiv_2204_13230
