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

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Papers.arxiv_2204_13230.CommonSpace

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Asymmetric Traveling Salesperson Problem and Closed-Path Independence

This module formalizes the asymmetric Traveling Salesperson Problem (TSP) on the skew-symmetric
pairwise space $\mathbb{R}_A^{\binom{n}{2}}$ and its orthogonal decomposition
$\mathbb{R}_A^{\binom{n}{2}} = \mathbb{ST}_A^n \oplus \mathbb{C}_A^n$ under standard Lean axioms.

Given an asymmetric edge-weight vector $d \in \mathbb{R}_A^{\binom{n}{2}}$ with skew-symmetric arc
costs $d_{i, j} = -d_{j, i}$ representing differences from pairwise averages, we define the directed
walk length `asymWalkLength d p` on `(⊤ : SimpleGraph (Fin n)).Walk u v` and establish reversal
duality (`asymWalkLength d p.reverse = -asymWalkLength d p`), basepoint-rotation invariance on
closed walks, and linearity in $d$.

We then prove that strong transitivity (`IsStronglyTransitive d`) is equivalent to closed-path
independence (every closed walk has length zero, and every walk from $u$ to $v$ has length equal to
the direct arc $d_{u, v}$), deduce the main asymmetric TSP decomposition theorem relating walk
lengths in $\mathcal{G}_A^n$, $\mathcal{G}^n_{A, \mathrm{cpi}}$, and
$\mathcal{G}^n_{A, \mathrm{cyclic}}$, and establish the equivalence of longest and shortest
Hamiltonian circuit optimization between $d$ and its cyclic projection `cyclicProj n d` as well as
under tour reversal.

Finally, we formalize the complete six-vertex benchmark $\mathcal{G}^6_A$, verify its vertex sums,
its closed-path-independent projection $\mathcal{G}^6_{A, \mathrm{cpi}}$, its two-three-cycle
decomposition $\mathcal{G}^6_{A, \mathrm{cyclic}} = 2 \mathbf{d}^6_{1, 2, 4} -
3 \mathbf{d}^6_{1, 3, 5}$, all illustrative walks, and the global optimality of the longest
Hamiltonian tour of length $10$ (and its reversed shortest Hamiltonian tour of length $-10$) via
directed subcycle elimination.

## Main declarations

* `Papers.arxiv_2204_13230.asymWalkLength`, `Papers.arxiv_2204_13230.asymWalkLength_reverse`:
  Directed walk length on `(⊤ : SimpleGraph (Fin n)).Walk u v`, linearity in the weight vector,
  and skew-symmetric reversal negation.
* `Papers.arxiv_2204_13230.asymWalkLength_eq_asymEntry_of_isStronglyTransitive`,
  `Papers.arxiv_2204_13230.asymWalkLength_closed_eq_zero_of_isStronglyTransitive`,
  `Papers.arxiv_2204_13230.isStronglyTransitive_iff_forall_closed_asymWalkLength_eq_zero`:
  Path-independence and vanishing closed-walk lengths on $\mathbb{ST}_A^n$, together with the
  exact converse characterization of closed-path independence.
* `Papers.arxiv_2204_13230.asymWalkLength_stProj_eq_asymEntry`,
  `Papers.arxiv_2204_13230.asymWalkLength_stProj_closed_eq_zero`,
  `Papers.arxiv_2204_13230.asymWalkLength_closed_eq_cyclicProj`,
  `Papers.arxiv_2204_13230.asymWalkLength_eq_cyclicProj_add_stProj`:
  Main asymmetric TSP decomposition for closed and open walks.
* `Papers.arxiv_2204_13230.IsMaxAsymHamiltonianCycle`,
  `Papers.arxiv_2204_13230.IsMinAsymHamiltonianCycle`,
  `Papers.arxiv_2204_13230.isMaxAsymHamiltonianCycle_iff_cyclicProj`,
  `Papers.arxiv_2204_13230.isMinAsymHamiltonianCycle_iff_cyclicProj`,
  `Papers.arxiv_2204_13230.isMaxAsymHamiltonianCycle_iff_reverse_isMin`:
  Longest and shortest Hamiltonian circuit predicates, reduction to `cyclicProj n d`, and
  equivalence of maximization and minimization via walk reversal.
* `Papers.arxiv_2204_13230.walkDirectedArcs`,
  `Papers.arxiv_2204_13230.not_threeCycle_subset_walkDirectedArcs`:
  Directed arc `Finset` of a walk and general premature-closure exclusion showing no Hamiltonian
  cycle for $n \ge 4$ can traverse all three directed arcs of a three-cycle.
* `Papers.arxiv_2204_13230.fig1AsymGraph`, `Papers.arxiv_2204_13230.fig3LongestTour`,
  `Papers.arxiv_2204_13230.cyclicProj_fig1AsymGraph_eq`,
  `Papers.arxiv_2204_13230.asymWalkLength_fig1AsymGraph_bounds`,
  `Papers.arxiv_2204_13230.isMaxAsymHamiltonianCycle_fig3LongestTour`,
  `Papers.arxiv_2204_13230.isMinAsymHamiltonianCycle_fig3LongestTour_reverse`:
  Six-vertex benchmark $\mathcal{G}^6_A$, its orthogonal decomposition, illustrative walks, and
  global optimality bounds $[-10, 10]$ over all Hamiltonian cycles.

## Source correspondence

* Section 1.2 (`main.tex`, lines 58–121, Figure 1):
  - Skew-symmetric arc costs and walk reversal duality (,
    , lines 58–63, 118–120): `asymWalkLength`, `asymWalkLength_reverse`,
    `isMaxAsymHamiltonianCycle_iff_reverse_isMin`.
  - Figure 1 graph $\mathcal{G}^6_A$ and illustrative Hamiltonian circuit of length $-2$ and
    reversed length $2$ (lines 66–120): `fig1AsymGraph`, `fig1IllustrativeTour`,
    `asymWalkLength_fig1IllustrativeTour`, `asymWalkLength_fig1IllustrativeTour_reverse`.
* Section 3.1 (`main.tex`, lines 255–555, Figures 2 and 3):
  - Vertex sums, $\mathcal{G}^6_{A, \mathrm{cpi}}$, and $\mathcal{G}^6_{A, \mathrm{cyclic}}$
    decomposition in Figure 2 (lines 270–416): `asymVertexSum_fig1AsymGraph`,
    `asymEntry_stProj_fig1AsymGraph`, `cyclicProj_fig1AsymGraph_eq`.
  - Closed-path independence and main asymmetric TSP theorem (,
    lines 422–444): `asymWalkLength_eq_asymEntry_of_isStronglyTransitive`,
    `asymWalkLength_closed_eq_zero_of_isStronglyTransitive`,
    `asymWalkLength_stProj_eq_asymEntry`, `asymWalkLength_stProj_closed_eq_zero`,
    `asymWalkLength_closed_eq_cyclicProj`, `asymWalkLength_eq_cyclicProj_add_stProj`,
    `fig2ClosedNonHamiltonianWalk`, `fig2OpenWalk`, `fig2CancellationThreeCycle`.
  - Longest and shortest Hamiltonian circuits via $\mathcal{G}^6_{A, \mathrm{cyclic}}$ in Figure 3
    (lines 447–555): `not_threeCycle_subset_walkDirectedArcs`, `fig3LongestTour`,
    `asymWalkLength_fig1AsymGraph_bounds`, `isMaxAsymHamiltonianCycle_fig3LongestTour`,
    `isMinAsymHamiltonianCycle_fig3LongestTour_reverse`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2204_13230

/-! ### 1. Asymmetric Walk Lengths, Linearity, and Reversal Duality -/

/-- Total directed length of a walk in `(⊤ : SimpleGraph (Fin n))` under skew-symmetric pairwise
weights `d : AsymPairSpace n`. -/
def asymWalkLength {n : ℕ} (d : AsymPairSpace n) {u v : Fin n} :
    (⊤ : SimpleGraph (Fin n)).Walk u v → ℝ
  | .nil => 0
  | .cons (v := w) _ p => asymEntry d u w + asymWalkLength d p

/-- Walk length equals the sum of `asymEntry d e.fst e.snd` over the directed darts of `p`. -/
theorem asymWalkLength_def {n : ℕ} (d : AsymPairSpace n) {u v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u v) :
    asymWalkLength d p = (p.darts.map fun e => asymEntry d e.fst e.snd).sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [asymWalkLength, ih]

@[simp, grind =] theorem asymWalkLength_nil {n : ℕ} (d : AsymPairSpace n) (u : Fin n) :
    asymWalkLength d (.nil : (⊤ : SimpleGraph (Fin n)).Walk u u) = 0 := by rfl

@[simp, grind =] theorem asymWalkLength_cons {n : ℕ} (d : AsymPairSpace n) {u w v : Fin n}
    (h : (⊤ : SimpleGraph (Fin n)).Adj u w) (p : (⊤ : SimpleGraph (Fin n)).Walk w v) :
    asymWalkLength d (.cons h p) = asymEntry d u w + asymWalkLength d p := by rfl

@[simp, grind =] theorem asymWalkLength_append {n : ℕ} (d : AsymPairSpace n) {u v w : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u v) (q : (⊤ : SimpleGraph (Fin n)).Walk v w) :
    asymWalkLength d (p.append q) = asymWalkLength d p + asymWalkLength d q := by
  induction p with | nil => simp | cons _ _ ih => simp [ih, add_assoc]

@[simp, grind =] theorem asymWalkLength_concat {n : ℕ} (d : AsymPairSpace n) {u v w : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u v) (h : (⊤ : SimpleGraph (Fin n)).Adj v w) :
    asymWalkLength d (p.concat h) = asymWalkLength d p + asymEntry d v w := by
  rw [SimpleGraph.Walk.concat_eq_append, asymWalkLength_append, asymWalkLength_cons,
    asymWalkLength_nil, add_zero]

@[simp, grind =] theorem asymWalkLength_copy {n : ℕ} (d : AsymPairSpace n) {u v u' v' : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u v) (hu : u = u') (hv : v = v') :
    asymWalkLength d (p.copy hu hv) = asymWalkLength d p := by subst hu hv; rfl

/-- Reversal duality: reversing a directed walk negates its asymmetric length. -/
@[simp, grind =] theorem asymWalkLength_reverse {n : ℕ} (d : AsymPairSpace n) {u v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u v) :
    asymWalkLength d p.reverse = -asymWalkLength d p := by
  induction p with
  | nil => simp
  | cons _ _ ih =>
    rw [SimpleGraph.Walk.reverse_cons, asymWalkLength_append, ih, asymWalkLength_cons,
      asymWalkLength_nil, add_zero, asymEntry_swap, asymWalkLength_cons]
    ring

/-- Rotating the base vertex of a closed walk preserves its asymmetric length. -/
@[simp, grind =] theorem asymWalkLength_rotate {n : ℕ} (d : AsymPairSpace n) {u v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u u) (hv : v ∈ p.support) :
    asymWalkLength d (p.rotate v hv) = asymWalkLength d p := by
  have hspec : (p.takeUntil v hv).append (p.dropUntil v hv) = p := p.take_spec hv
  calc asymWalkLength d (p.rotate v hv)
      = asymWalkLength d ((p.dropUntil v hv).append (p.takeUntil v hv)) := rfl
    _ = asymWalkLength d (p.dropUntil v hv) + asymWalkLength d (p.takeUntil v hv) :=
        asymWalkLength_append d _ _
    _ = asymWalkLength d (p.takeUntil v hv) + asymWalkLength d (p.dropUntil v hv) := add_comm _ _
    _ = asymWalkLength d ((p.takeUntil v hv).append (p.dropUntil v hv)) :=
        (asymWalkLength_append d _ _).symm
    _ = asymWalkLength d p := congrArg (asymWalkLength d) hspec

@[simp, grind =] theorem asymWalkLength_zero {n : ℕ} {u v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u v) : asymWalkLength (0 : AsymPairSpace n) p = 0 := by
  induction p with | nil => rfl | cons _ _ ih => simp [ih]

@[simp, grind =] theorem asymWalkLength_add {n : ℕ} (d₁ d₂ : AsymPairSpace n) {u v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u v) :
    asymWalkLength (d₁ + d₂) p = asymWalkLength d₁ p + asymWalkLength d₂ p := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp only [asymWalkLength_cons, asymEntry_add, ih]; ring

@[simp, grind =] theorem asymWalkLength_neg {n : ℕ} (d : AsymPairSpace n) {u v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u v) :
    asymWalkLength (-d) p = -asymWalkLength d p := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp only [asymWalkLength_cons, asymEntry_neg, ih]; ring

@[simp, grind =] theorem asymWalkLength_sub {n : ℕ} (d₁ d₂ : AsymPairSpace n) {u v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u v) :
    asymWalkLength (d₁ - d₂) p = asymWalkLength d₁ p - asymWalkLength d₂ p := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp only [asymWalkLength_cons, asymEntry_sub, ih]; ring

@[simp, grind =] theorem asymWalkLength_smul {n : ℕ} (c : ℝ) (d : AsymPairSpace n) {u v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u v) :
    asymWalkLength (c • d) p = c * asymWalkLength d p := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp only [asymWalkLength_cons, asymEntry_smul, ih]; ring

/-- Linear functional evaluating the asymmetric length of a fixed walk `p`. -/
def asymWalkLengthLinearMap {n : ℕ} {u v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u v) : AsymPairSpace n →ₗ[ℝ] ℝ where
  toFun d := asymWalkLength d p
  map_add' d₁ d₂ := asymWalkLength_add d₁ d₂ p
  map_smul' c d := by simp [asymWalkLength_smul]

@[simp, grind =] theorem asymWalkLengthLinearMap_apply {n : ℕ} {u v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u v) (d : AsymPairSpace n) :
    asymWalkLengthLinearMap p d = asymWalkLength d p := by rfl

@[simp, grind =] theorem asymWalkLength_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → AsymPairSpace n) {u v : Fin n} (p : (⊤ : SimpleGraph (Fin n)).Walk u v) :
    asymWalkLength (∑ x ∈ s, f x) p = ∑ x ∈ s, asymWalkLength (f x) p :=
  map_sum (asymWalkLengthLinearMap p) f s

/-! ### 2. Closed-Path Independence and Main Asymmetric TSP Decomposition -/

/-- Under strong transitivity, the length of any walk from `u` to `v` equals the direct entry
`asymEntry d u v`. -/
theorem asymWalkLength_eq_asymEntry_of_isStronglyTransitive {n : ℕ} {d : AsymPairSpace n}
    (hd : IsStronglyTransitive d) {u v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u v) :
    asymWalkLength d p = asymEntry d u v := by
  induction p with
  | nil => rw [asymWalkLength_nil, asymEntry_self]
  | @cons a b c _ q ih =>
    rw [asymWalkLength_cons, ih, (isStronglyTransitive_def d).mp hd a b c]

/-- Under strong transitivity, every closed walk has asymmetric length zero. -/
theorem asymWalkLength_closed_eq_zero_of_isStronglyTransitive {n : ℕ} {d : AsymPairSpace n}
    (hd : IsStronglyTransitive d) {v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk v v) :
    asymWalkLength d p = 0 := by
  rw [asymWalkLength_eq_asymEntry_of_isStronglyTransitive hd p, asymEntry_self]

/-- Exact characterization of closed-path independence: `d` is strongly transitive iff every
closed walk in `(⊤ : SimpleGraph (Fin n))` has length zero. -/
theorem isStronglyTransitive_iff_forall_closed_asymWalkLength_eq_zero {n : ℕ}
    (d : AsymPairSpace n) :
    IsStronglyTransitive d ↔
      ∀ (v : Fin n) (p : (⊤ : SimpleGraph (Fin n)).Walk v v), asymWalkLength d p = 0 := by
  refine ⟨fun hd v p => asymWalkLength_closed_eq_zero_of_isStronglyTransitive hd p, fun h => ?_⟩
  rw [isStronglyTransitive_def]
  intro i j k
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hjk : j = k
    · subst hjk; simp
    · by_cases hki : k = i
      · subst hki; rw [asymEntry_self, asymEntry_swap d j k]; ring
      · have hadj1 : (⊤ : SimpleGraph (Fin n)).Adj i j := by rw [SimpleGraph.top_adj]; exact hij
        have hadj2 : (⊤ : SimpleGraph (Fin n)).Adj j k := by rw [SimpleGraph.top_adj]; exact hjk
        have hadj3 : (⊤ : SimpleGraph (Fin n)).Adj k i := by rw [SimpleGraph.top_adj]; exact hki
        have hclosed := h i (.cons hadj1 (.cons hadj2 (.cons hadj3 .nil)))
        simp only [asymWalkLength_cons, asymWalkLength_nil, add_zero] at hclosed
        linarith [asymEntry_swap d i k]

/-- `d` is strongly transitive iff every walk from `u` to `v` has length `asymEntry d u v`. -/
theorem isStronglyTransitive_iff_forall_asymWalkLength_eq_asymEntry {n : ℕ}
    (d : AsymPairSpace n) :
    IsStronglyTransitive d ↔
      ∀ (u v : Fin n) (p : (⊤ : SimpleGraph (Fin n)).Walk u v),
        asymWalkLength d p = asymEntry d u v := by
  refine ⟨fun hd u v p => asymWalkLength_eq_asymEntry_of_isStronglyTransitive hd p, fun h => ?_⟩
  rw [isStronglyTransitive_iff_forall_closed_asymWalkLength_eq_zero]
  intro v p
  rw [h v v p, asymEntry_self]

/-- Subtracting any strongly transitive cancellation vector `u ∈ stronglyTransitiveSubspace n`
preserves all closed-walk lengths, while `stProj n d` uniquely minimizes the residual norm
`‖d - u‖`. -/
theorem asymWalkLength_closed_sub_eq_of_mem_stronglyTransitiveSubspace {n : ℕ}
    (d : AsymPairSpace n) {u : AsymPairSpace n} (hu : u ∈ stronglyTransitiveSubspace n)
    {v : Fin n} (p : (⊤ : SimpleGraph (Fin n)).Walk v v) :
    asymWalkLength (d - u) p = asymWalkLength d p := by
  rw [asymWalkLength_sub,
    asymWalkLength_closed_eq_zero_of_isStronglyTransitive
      ((mem_stronglyTransitiveSubspace_iff u).mp hu) p,
    sub_zero]

/-- In the strongly transitive projection `stProj n d` ($\mathcal{G}^n_{A, \mathrm{cpi}}$), any
walk from `u` to `v` has length equal to the direct arc `asymEntry (stProj n d) u v`. -/
theorem asymWalkLength_stProj_eq_asymEntry {n : ℕ} (d : AsymPairSpace n) {u v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u v) :
    asymWalkLength (stProj n d) p = asymEntry (stProj n d) u v :=
  asymWalkLength_eq_asymEntry_of_isStronglyTransitive (isStronglyTransitive_stProj d) p

/-- Every closed walk in `stProj n d` ($\mathcal{G}^n_{A, \mathrm{cpi}}$) has length zero. -/
@[simp, grind =]
theorem asymWalkLength_stProj_closed_eq_zero {n : ℕ} (d : AsymPairSpace n) {v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk v v) :
    asymWalkLength (stProj n d) p = 0 :=
  asymWalkLength_closed_eq_zero_of_isStronglyTransitive (isStronglyTransitive_stProj d) p

/-- Main asymmetric TSP theorem for closed walks: the length of any closed walk in `d` equals its
length in the cyclic projection `cyclicProj n d` ($\mathcal{G}^n_{A, \mathrm{cyclic}}$). -/
theorem asymWalkLength_closed_eq_cyclicProj {n : ℕ} (d : AsymPairSpace n) {v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk v v) :
    asymWalkLength d p = asymWalkLength (cyclicProj n d) p := by
  conv_lhs => rw [eq_stProj_add_cyclicProj d]
  rw [asymWalkLength_add, asymWalkLength_stProj_closed_eq_zero, zero_add]

/-- Main asymmetric TSP theorem for arbitrary walks: the length of any walk from `u` to `v` in `d`
equals its length in `cyclicProj n d` plus the direct `u → v` entry in `stProj n d`. -/
theorem asymWalkLength_eq_cyclicProj_add_stProj {n : ℕ} (d : AsymPairSpace n) {u v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u v) :
    asymWalkLength d p = asymWalkLength (cyclicProj n d) p + asymEntry (stProj n d) u v := by
  conv_lhs => rw [eq_stProj_add_cyclicProj d]
  rw [asymWalkLength_add, asymWalkLength_stProj_eq_asymEntry, add_comm]

/-- Explicit vertex-sum form of the walk decomposition: the length of a walk from `u` to `v`
equals its cyclic walk length plus `(asymVertexSum d u - asymVertexSum d v) / n`. -/
theorem asymWalkLength_eq_cyclicProj_add_asymVertexSum_div {n : ℕ} (d : AsymPairSpace n)
    {u v : Fin n} (p : (⊤ : SimpleGraph (Fin n)).Walk u v) :
    asymWalkLength d p =
      asymWalkLength (cyclicProj n d) p + (asymVertexSum d u - asymVertexSum d v) / (n : ℝ) := by
  rw [asymWalkLength_eq_cyclicProj_add_stProj, asymEntry_stProj]

/-! ### Hamiltonian Circuit Optimality Equivalence and Reversal Duality -/

/-- A closed walk `p` is a longest (maximum-weight) Hamiltonian circuit for `d` if `p` is a
Hamiltonian cycle and its length is at least the length of every Hamiltonian cycle in the complete
graph. -/
def IsMaxAsymHamiltonianCycle {n : ℕ} (d : AsymPairSpace n) {v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk v v) : Prop :=
  p.IsHamiltonianCycle ∧
    ∀ (w : Fin n) (q : (⊤ : SimpleGraph (Fin n)).Walk w w),
      q.IsHamiltonianCycle → asymWalkLength d q ≤ asymWalkLength d p

/-- A closed walk `p` is a shortest (minimum-weight) Hamiltonian circuit for `d` if `p` is a
Hamiltonian cycle and its length is at most the length of every Hamiltonian cycle in the complete
graph. -/
def IsMinAsymHamiltonianCycle {n : ℕ} (d : AsymPairSpace n) {v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk v v) : Prop :=
  p.IsHamiltonianCycle ∧
    ∀ (w : Fin n) (q : (⊤ : SimpleGraph (Fin n)).Walk w w),
      q.IsHamiltonianCycle → asymWalkLength d p ≤ asymWalkLength d q

theorem isMaxAsymHamiltonianCycle_def {n : ℕ} (d : AsymPairSpace n) {v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk v v) :
    IsMaxAsymHamiltonianCycle d p ↔
      p.IsHamiltonianCycle ∧
        ∀ (w : Fin n) (q : (⊤ : SimpleGraph (Fin n)).Walk w w),
          q.IsHamiltonianCycle → asymWalkLength d q ≤ asymWalkLength d p := Iff.rfl

theorem isMinAsymHamiltonianCycle_def {n : ℕ} (d : AsymPairSpace n) {v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk v v) :
    IsMinAsymHamiltonianCycle d p ↔
      p.IsHamiltonianCycle ∧
        ∀ (w : Fin n) (q : (⊤ : SimpleGraph (Fin n)).Walk w w),
          q.IsHamiltonianCycle → asymWalkLength d p ≤ asymWalkLength d q := Iff.rfl

/-- Finding a longest Hamiltonian circuit in `d` is equivalent to finding a longest Hamiltonian
circuit in the cyclic projection `cyclicProj n d`. -/
theorem isMaxAsymHamiltonianCycle_iff_cyclicProj {n : ℕ} (d : AsymPairSpace n) {v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk v v) :
    IsMaxAsymHamiltonianCycle d p ↔ IsMaxAsymHamiltonianCycle (cyclicProj n d) p := by
  simp only [IsMaxAsymHamiltonianCycle, asymWalkLength_closed_eq_cyclicProj d]

/-- Finding a shortest Hamiltonian circuit in `d` is equivalent to finding a shortest Hamiltonian
circuit in the cyclic projection `cyclicProj n d`. -/
theorem isMinAsymHamiltonianCycle_iff_cyclicProj {n : ℕ} (d : AsymPairSpace n) {v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk v v) :
    IsMinAsymHamiltonianCycle d p ↔ IsMinAsymHamiltonianCycle (cyclicProj n d) p := by
  simp only [IsMinAsymHamiltonianCycle, asymWalkLength_closed_eq_cyclicProj d]

/-- Reversal duality for Hamiltonian circuits: `p` is a longest Hamiltonian circuit for `d` iff
its reversal `p.reverse` is a shortest Hamiltonian circuit for `d` (with negated tour length). -/
theorem isMaxAsymHamiltonianCycle_iff_reverse_isMin {n : ℕ} (d : AsymPairSpace n) {v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk v v) :
    IsMaxAsymHamiltonianCycle d p ↔ IsMinAsymHamiltonianCycle d p.reverse := by
  rw [isMaxAsymHamiltonianCycle_def, isMinAsymHamiltonianCycle_def,
    SimpleGraph.Walk.isHamiltonianCycle_reverse]
  refine and_congr_right fun _ => ⟨fun hmax w q hq => ?_, fun hmin w q hq => ?_⟩
  · have hrev := hmax w q.reverse hq.reverse
    rw [asymWalkLength_reverse] at hrev ⊢
    linarith
  · have hrev := hmin w q.reverse hq.reverse
    rw [asymWalkLength_reverse, asymWalkLength_reverse] at hrev
    linarith

/-- Dual form of reversal duality: `p` is a shortest Hamiltonian circuit for `d` iff `p.reverse`
is a longest Hamiltonian circuit for `d`. -/
theorem isMinAsymHamiltonianCycle_iff_reverse_isMax {n : ℕ} (d : AsymPairSpace n) {v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk v v) :
    IsMinAsymHamiltonianCycle d p ↔ IsMaxAsymHamiltonianCycle d p.reverse := by
  rw [isMaxAsymHamiltonianCycle_iff_reverse_isMin]
  simp only [IsMinAsymHamiltonianCycle, SimpleGraph.Walk.reverse_reverse]

/-- Rotating the base vertex of a Hamiltonian circuit preserves maximization optimality. -/
theorem isMaxAsymHamiltonianCycle_rotate_iff {n : ℕ} (d : AsymPairSpace n) {u v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u u) (hv : v ∈ p.support) :
    IsMaxAsymHamiltonianCycle d (p.rotate v hv) ↔ IsMaxAsymHamiltonianCycle d p := by
  simp [IsMaxAsymHamiltonianCycle, SimpleGraph.Walk.isHamiltonianCycle_rotate hv,
    asymWalkLength_rotate]

/-- Rotating the base vertex of a Hamiltonian circuit preserves minimization optimality. -/
theorem isMinAsymHamiltonianCycle_rotate_iff {n : ℕ} (d : AsymPairSpace n) {u v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u u) (hv : v ∈ p.support) :
    IsMinAsymHamiltonianCycle d (p.rotate v hv) ↔ IsMinAsymHamiltonianCycle d p := by
  simp [IsMinAsymHamiltonianCycle, SimpleGraph.Walk.isHamiltonianCycle_rotate hv,
    asymWalkLength_rotate]

/-! ### 3. Directed Arcs of Hamiltonian Cycles and Subcycle Elimination -/

/-- The `Finset` of directed vertex pairs `(e.fst, e.snd)` traversed by a walk `p`. -/
def walkDirectedArcs {n : ℕ} {u v : Fin n} (p : (⊤ : SimpleGraph (Fin n)).Walk u v) :
    Finset (Fin n × Fin n) :=
  (p.darts.map fun e => (e.fst, e.snd)).toFinset

theorem walkDirectedArcs_def {n : ℕ} {u v : Fin n} (p : (⊤ : SimpleGraph (Fin n)).Walk u v) :
    walkDirectedArcs p = (p.darts.map fun e => (e.fst, e.snd)).toFinset := by rfl

@[simp, grind =]
theorem mem_walkDirectedArcs_iff {n : ℕ} {u v : Fin n} (p : (⊤ : SimpleGraph (Fin n)).Walk u v)
    (e : Fin n × Fin n) :
    e ∈ walkDirectedArcs p ↔ ∃ d ∈ p.darts, (d.fst, d.snd) = e := by
  simp [walkDirectedArcs]

private theorem nodup_map_fst_darts_of_isHamiltonianCycle {n : ℕ} {v : Fin n}
    {p : (⊤ : SimpleGraph (Fin n)).Walk v v} (hp : p.IsHamiltonianCycle) :
    (p.darts.map (·.fst)).Nodup := by
  rw [SimpleGraph.Walk.map_fst_darts, ← p.support_dropLast hp.not_nil]
  exact hp.isHamiltonian_dropLast.isPath.support_nodup

private theorem nodup_map_snd_darts_of_isHamiltonianCycle {n : ℕ} {v : Fin n}
    {p : (⊤ : SimpleGraph (Fin n)).Walk v v} (hp : p.IsHamiltonianCycle) :
    (p.darts.map (·.snd)).Nodup := by
  rw [SimpleGraph.Walk.map_snd_darts, ← p.support_tail_of_not_nil hp.not_nil]
  exact hp.isHamiltonian_tail.isPath.support_nodup

private theorem nodup_map_pair_darts_of_isHamiltonianCycle {n : ℕ} {v : Fin n}
    {p : (⊤ : SimpleGraph (Fin n)).Walk v v} (hp : p.IsHamiltonianCycle) :
    (p.darts.map fun e => (e.fst, e.snd)).Nodup := by
  have hfst : ((p.darts.map fun e => (e.fst, e.snd)).map Prod.fst).Nodup := by
    rw [List.map_map]
    exact nodup_map_fst_darts_of_isHamiltonianCycle hp
  exact List.Nodup.of_map Prod.fst hfst

/-- Every Hamiltonian cycle on `Fin n` traverses exactly `n` distinct directed arcs. -/
theorem card_walkDirectedArcs_of_isHamiltonianCycle {n : ℕ} {v : Fin n}
    {p : (⊤ : SimpleGraph (Fin n)).Walk v v} (hp : p.IsHamiltonianCycle) :
    (walkDirectedArcs p).card = n := by
  rw [walkDirectedArcs, List.toFinset_card_of_nodup
    (nodup_map_pair_darts_of_isHamiltonianCycle hp), List.length_map,
    SimpleGraph.Walk.length_darts, hp.length_eq, Fintype.card_fin]

/-- Along any Hamiltonian cycle `p`, `asymWalkLength d p` equals the sum of `asymEntry d e.1 e.2`
over `walkDirectedArcs p`. -/
theorem asymWalkLength_eq_sum_walkDirectedArcs_of_isHamiltonianCycle {n : ℕ}
    (d : AsymPairSpace n) {v : Fin n} {p : (⊤ : SimpleGraph (Fin n)).Walk v v}
    (hp : p.IsHamiltonianCycle) :
    asymWalkLength d p = ∑ e ∈ walkDirectedArcs p, asymEntry d e.1 e.2 := by
  rw [walkDirectedArcs,
    List.sum_toFinset _ (nodup_map_pair_darts_of_isHamiltonianCycle hp),
    List.map_map, asymWalkLength_def]
  rfl

private theorem list_eq_of_nodup_map {α β : Type*} {l : List α} {f : α → β}
    (hnodup : (l.map f).Nodup) {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hf : f x = f y) :
    x = y := by
  induction l with
  | nil => cases hx
  | cons a tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hx with rfl | hxtl <;> rcases List.mem_cons.mp hy with rfl | hytl
    · rfl
    · exact (hnodup.1 (hf ▸ List.mem_map_of_mem hytl)).elim
    · exact (hnodup.1 (hf.symm ▸ List.mem_map_of_mem hxtl)).elim
    · exact ih hnodup.2 hxtl hytl

/-- Out-degree-one property of Hamiltonian cycles: at most one directed arc in `walkDirectedArcs p`
can leave any given vertex `a`. -/
theorem walkDirectedArcs_snd_eq_of_fst_eq {n : ℕ} {v : Fin n}
    {p : (⊤ : SimpleGraph (Fin n)).Walk v v} (hp : p.IsHamiltonianCycle)
    {a b₁ b₂ : Fin n} (h₁ : (a, b₁) ∈ walkDirectedArcs p) (h₂ : (a, b₂) ∈ walkDirectedArcs p) :
    b₁ = b₂ := by
  rcases (mem_walkDirectedArcs_iff p (a, b₁)).mp h₁ with ⟨d₁, hd₁, heq₁⟩
  rcases (mem_walkDirectedArcs_iff p (a, b₂)).mp h₂ with ⟨d₂, hd₂, heq₂⟩
  have hfst₁ : d₁.fst = a := congrArg Prod.fst heq₁
  have hfst₂ : d₂.fst = a := congrArg Prod.fst heq₂
  have hd_eq := list_eq_of_nodup_map (nodup_map_fst_darts_of_isHamiltonianCycle hp)
    hd₁ hd₂ (hfst₁.trans hfst₂.symm)
  exact (congrArg Prod.snd heq₁).symm.trans (hd_eq ▸ congrArg Prod.snd heq₂)

/-- In-degree-one property of Hamiltonian cycles: at most one directed arc in `walkDirectedArcs p`
can enter any given vertex `b`. -/
theorem walkDirectedArcs_fst_eq_of_snd_eq {n : ℕ} {v : Fin n}
    {p : (⊤ : SimpleGraph (Fin n)).Walk v v} (hp : p.IsHamiltonianCycle)
    {a₁ a₂ b : Fin n} (h₁ : (a₁, b) ∈ walkDirectedArcs p) (h₂ : (a₂, b) ∈ walkDirectedArcs p) :
    a₁ = a₂ := by
  rcases (mem_walkDirectedArcs_iff p (a₁, b)).mp h₁ with ⟨d₁, hd₁, heq₁⟩
  rcases (mem_walkDirectedArcs_iff p (a₂, b)).mp h₂ with ⟨d₂, hd₂, heq₂⟩
  have hsnd₁ : d₁.snd = b := congrArg Prod.snd heq₁
  have hsnd₂ : d₂.snd = b := congrArg Prod.snd heq₂
  have hd_eq := list_eq_of_nodup_map (nodup_map_snd_darts_of_isHamiltonianCycle hp)
    hd₁ hd₂ (hsnd₁.trans hsnd₂.symm)
  exact (congrArg Prod.fst heq₁).symm.trans (hd_eq ▸ congrArg Prod.fst heq₂)

private theorem exists_dart_leaving_of_walk {n : ℕ} {S : Finset (Fin n)} {x y : Fin n}
    (w : (⊤ : SimpleGraph (Fin n)).Walk x y) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ d ∈ w.darts, d.fst ∈ S ∧ d.snd ∉ S := by
  induction w with
  | nil => exact (hy hx).elim
  | @cons a b _ h tl ih =>
    by_cases hb : b ∈ S
    · obtain ⟨d, hd, h1, h2⟩ := ih hb hy
      exact ⟨d, List.mem_cons_of_mem _ hd, h1, h2⟩
    · exact ⟨⟨(a, b), h⟩, List.mem_cons_self, hx, hb⟩

/-- Every Hamiltonian cycle `p` on `Fin n` crosses out of any nonempty proper vertex subset `S`:
if `x ∈ S` and `y ∉ S`, there is a directed arc `e ∈ walkDirectedArcs p` with `e.1 ∈ S` and
`e.2 ∉ S`. -/
theorem exists_mem_walkDirectedArcs_leaving_subset {n : ℕ} {v : Fin n}
    {p : (⊤ : SimpleGraph (Fin n)).Walk v v} (hp : p.IsHamiltonianCycle)
    {S : Finset (Fin n)} {x y : Fin n} (hx : x ∈ S) (hy : y ∉ S) :
    ∃ e ∈ walkDirectedArcs p, e.1 ∈ S ∧ e.2 ∉ S := by
  by_cases hv : v ∈ S
  · have hmem_y : y ∈ p.support := hp.mem_support y
    obtain ⟨d, hd, h1, h2⟩ := exists_dart_leaving_of_walk (p.takeUntil y hmem_y) hv hy
    have hd_p : d ∈ p.darts := by
      have hsplit : (p.takeUntil y hmem_y).append (p.dropUntil y hmem_y) = p := p.take_spec hmem_y
      rw [← hsplit, SimpleGraph.Walk.darts_append]
      exact List.mem_append_left _ hd
    exact ⟨(d.fst, d.snd), (mem_walkDirectedArcs_iff p _).mpr ⟨d, hd_p, rfl⟩, h1, h2⟩
  · have hmem_x : x ∈ p.support := hp.mem_support x
    obtain ⟨d, hd, h1, h2⟩ := exists_dart_leaving_of_walk (p.dropUntil x hmem_x) hx hv
    have hd_p : d ∈ p.darts := by
      have hsplit : (p.takeUntil x hmem_x).append (p.dropUntil x hmem_x) = p := p.take_spec hmem_x
      rw [← hsplit, SimpleGraph.Walk.darts_append]
      exact List.mem_append_right _ hd
    exact ⟨(d.fst, d.snd), (mem_walkDirectedArcs_iff p _).mpr ⟨d, hd_p, rfl⟩, h1, h2⟩

/-- Premature-closure exclusion: for `4 ≤ n`, no Hamiltonian cycle `p` on `Fin n` can contain all
three directed arcs `(a, b)`, `(b, c)`, `(c, a)` of a three-cycle, so at most two directed arcs of
any three-cycle can belong to `walkDirectedArcs p`. -/
theorem not_threeCycle_subset_walkDirectedArcs {n : ℕ} (hn : 4 ≤ n) {v : Fin n}
    {p : (⊤ : SimpleGraph (Fin n)).Walk v v} (hp : p.IsHamiltonianCycle)
    (a b c : Fin n) :
    ¬ ({(a, b), (b, c), (c, a)} : Finset (Fin n × Fin n)) ⊆ walkDirectedArcs p := by
  intro hsub
  let S : Finset (Fin n) := {a, b, c}
  have hS_card : S.card ≤ 3 := by
    calc S.card ≤ ({b, c} : Finset (Fin n)).card + 1 := Finset.card_insert_le a {b, c}
      _ ≤ ({c} : Finset (Fin n)).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le b {c}) 1
      _ = 3 := by simp
  have hS_ne_univ : S ≠ Finset.univ := fun heq => by
    have hc := congrArg Finset.card heq
    rw [Finset.card_univ, Fintype.card_fin] at hc
    omega
  have hex_out : ∃ y : Fin n, y ∉ S := by
    by_contra! hall
    exact hS_ne_univ (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨y, hy⟩ := hex_out
  have haS : a ∈ S := by simp [S]
  have hbS : b ∈ S := by simp [S]
  have hcS : c ∈ S := by simp [S]
  obtain ⟨⟨u, w⟩, huw_mem, huS, hw_not_S⟩ :=
    exists_mem_walkDirectedArcs_leaving_subset hp haS hy
  have hab : (a, b) ∈ walkDirectedArcs p := hsub (by simp)
  have hbc : (b, c) ∈ walkDirectedArcs p := hsub (by simp)
  have hca : (c, a) ∈ walkDirectedArcs p := hsub (by simp)
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at huS
  rcases huS with rfl | rfl | rfl
  · exact hw_not_S (walkDirectedArcs_snd_eq_of_fst_eq hp huw_mem hab ▸ hbS)
  · exact hw_not_S (walkDirectedArcs_snd_eq_of_fst_eq hp huw_mem hbc ▸ hcS)
  · exact hw_not_S (walkDirectedArcs_snd_eq_of_fst_eq hp huw_mem hca ▸ haS)

/-! ### 4. Six-Vertex Benchmark $\mathcal{G}^6_A$, Decomposition, and Global Optimality -/

/-- Skew-symmetric integer arc weights of the six-vertex benchmark $\mathcal{G}^6_A$
($A_1 = 0, \dots, A_6 = 5$). -/
def fig1WeightInt : Fin 6 → Fin 6 → ℤ := fun i j =>
  match i.1, j.1 with
  | 0, 1 => -3 | 1, 0 => 3 | 0, 2 => 3 | 2, 0 => -3 | 0, 3 => 2 | 3, 0 => -2
  | 0, 4 => -2 | 4, 0 => 2 | 0, 5 => 3 | 5, 0 => -3 | 1, 2 => 11 | 2, 1 => -11
  | 1, 3 => 11 | 3, 1 => -11 | 1, 4 => 0 | 4, 1 => 0 | 1, 5 => 8 | 5, 1 => -8
  | 2, 3 => -2 | 3, 2 => 2 | 2, 4 => -14 | 4, 2 => 14 | 2, 5 => -3 | 5, 2 => 3
  | 3, 4 => -9 | 4, 3 => 9 | 3, 5 => -1 | 5, 3 => 1 | 4, 5 => 8 | 5, 4 => -8
  | _, _ => 0

private theorem fig1WeightInt_skew : ∀ i j : Fin 6, fig1WeightInt j i = -fig1WeightInt i j := by
  decide

/-- The six-vertex asymmetric benchmark graph $\mathcal{G}^6_A \in \mathbb{R}_A^{\binom{6}{2}}$. -/
def fig1AsymGraph : AsymPairSpace 6 :=
  ofSkewFun (fun i j => (fig1WeightInt i j : ℝ))
    (fun i j => by exact_mod_cast fig1WeightInt_skew i j)

@[simp, grind =]
theorem asymEntry_fig1AsymGraph (i j : Fin 6) :
    asymEntry fig1AsymGraph i j = (fig1WeightInt i j : ℝ) :=
  asymEntry_ofSkewFun _ _ i j

/-- Explicit values of all $15$ ordered-pair entries of `fig1AsymGraph` ($\mathcal{G}^6_A$). -/
theorem asymEntry_fig1AsymGraph_values :
    asymEntry fig1AsymGraph 0 1 = -3 ∧ asymEntry fig1AsymGraph 0 2 = 3 ∧
    asymEntry fig1AsymGraph 0 3 = 2 ∧ asymEntry fig1AsymGraph 0 4 = -2 ∧
    asymEntry fig1AsymGraph 0 5 = 3 ∧ asymEntry fig1AsymGraph 1 2 = 11 ∧
    asymEntry fig1AsymGraph 1 3 = 11 ∧ asymEntry fig1AsymGraph 1 4 = 0 ∧
    asymEntry fig1AsymGraph 1 5 = 8 ∧ asymEntry fig1AsymGraph 2 3 = -2 ∧
    asymEntry fig1AsymGraph 2 4 = -14 ∧ asymEntry fig1AsymGraph 2 5 = -3 ∧
    asymEntry fig1AsymGraph 3 4 = -9 ∧ asymEntry fig1AsymGraph 3 5 = -1 ∧
    asymEntry fig1AsymGraph 4 5 = 8 := by
  simp only [asymEntry_fig1AsymGraph]; norm_num [fig1WeightInt]

private theorem fig1VertexSumInt :
    ∀ j : Fin 6, (∑ k : Fin 6, fig1WeightInt j k) = ![3, 33, -33, -21, 33, -15] j := by decide

/-- Vertex sums $\mathcal{S}_A(A_j)$ of `fig1AsymGraph` equal `![3, 33, -33, -21, 33, -15]`. -/
@[simp, grind =] theorem asymVertexSum_fig1AsymGraph (j : Fin 6) :
    asymVertexSum fig1AsymGraph j = (![3, 33, -33, -21, 33, -15] : Fin 6 → ℝ) j := by
  rw [asymVertexSum_def]; simp only [asymEntry_fig1AsymGraph]
  have hint := congrArg (Int.cast (R := ℝ)) (fig1VertexSumInt j)
  rw [Int.cast_sum] at hint; rw [hint]; fin_cases j <;> norm_num

/-- Explicit values of the six vertex sums $\mathcal{S}_A(A_1), \dots, \mathcal{S}_A(A_6)$ for
`fig1AsymGraph`. -/
theorem asymVertexSum_fig1AsymGraph_values :
    asymVertexSum fig1AsymGraph 0 = 3 ∧ asymVertexSum fig1AsymGraph 1 = 33 ∧
    asymVertexSum fig1AsymGraph 2 = -33 ∧ asymVertexSum fig1AsymGraph 3 = -21 ∧
    asymVertexSum fig1AsymGraph 4 = 33 ∧ asymVertexSum fig1AsymGraph 5 = -15 := by simp

/-- Closed-path-independent strongly transitive entries of `stProj 6 fig1AsymGraph`
($\mathcal{G}^6_{A, \mathrm{cpi}}$). -/
def fig2bStWeightInt : Fin 6 → Fin 6 → ℤ := fun i j =>
  (![3, 33, -33, -21, 33, -15] i - ![3, 33, -33, -21, 33, -15] j) / 6

@[grind =] theorem asymEntry_stProj_fig1AsymGraph (i j : Fin 6) :
    asymEntry (stProj 6 fig1AsymGraph) i j = (fig2bStWeightInt i j : ℝ) := by
  rw [asymEntry_stProj, asymVertexSum_fig1AsymGraph, asymVertexSum_fig1AsymGraph]
  fin_cases i <;> fin_cases j <;> norm_num [fig2bStWeightInt]

/-- Explicit values of all $15$ ordered-pair entries of `stProj 6 fig1AsymGraph`
($\mathcal{G}^6_{A, \mathrm{cpi}}$), including the triplet check
$d_{0, 4} + d_{4, 2} = -5 + 11 = 6 = d_{0, 2}$. -/
theorem asymEntry_stProj_fig1AsymGraph_values :
    asymEntry (stProj 6 fig1AsymGraph) 0 1 = -5 ∧ asymEntry (stProj 6 fig1AsymGraph) 0 2 = 6 ∧
    asymEntry (stProj 6 fig1AsymGraph) 0 3 = 4 ∧ asymEntry (stProj 6 fig1AsymGraph) 0 4 = -5 ∧
    asymEntry (stProj 6 fig1AsymGraph) 0 5 = 3 ∧ asymEntry (stProj 6 fig1AsymGraph) 1 2 = 11 ∧
    asymEntry (stProj 6 fig1AsymGraph) 1 3 = 9 ∧ asymEntry (stProj 6 fig1AsymGraph) 1 4 = 0 ∧
    asymEntry (stProj 6 fig1AsymGraph) 1 5 = 8 ∧ asymEntry (stProj 6 fig1AsymGraph) 2 3 = -2 ∧
    asymEntry (stProj 6 fig1AsymGraph) 2 4 = -11 ∧ asymEntry (stProj 6 fig1AsymGraph) 2 5 = -3 ∧
    asymEntry (stProj 6 fig1AsymGraph) 3 4 = -9 ∧ asymEntry (stProj 6 fig1AsymGraph) 3 5 = -1 ∧
    asymEntry (stProj 6 fig1AsymGraph) 4 5 = 8 := by
  simp only [asymEntry_stProj_fig1AsymGraph]; norm_num [fig2bStWeightInt]

/-- Exact cyclic projection decomposition of $\mathcal{G}^6_A$ into two anchored three-cycles:
$\mathbf{d}^6_{A, \mathrm{cyclic}} = 2 \mathbf{d}^6_{1, 2, 4} - 3 \mathbf{d}^6_{1, 3, 5}$,
representing the weight-$2$ three-cycle $A_1 \to A_2 \to A_4 \to A_1$ and the weight-$3$
three-cycle $A_1 \to A_5 \to A_3 \to A_1$. -/
theorem cyclicProj_fig1AsymGraph_eq :
    cyclicProj 6 fig1AsymGraph =
      (2 : ℝ) • threeCycleVec ⟨(1, 3), by decide, by decide⟩ -
        (3 : ℝ) • threeCycleVec ⟨(2, 4), by decide, by decide⟩ := by
  rw [ext_asymEntry]; intro i j
  rw [cyclicProj_eq_sub_stProj, asymEntry_sub, asymEntry_fig1AsymGraph,
    asymEntry_stProj_fig1AsymGraph, asymEntry_sub, asymEntry_smul, asymEntry_smul,
    asymEntry_threeCycleVec, asymEntry_threeCycleVec]
  fin_cases i <;> fin_cases j <;> norm_num [fig1WeightInt, fig2bStWeightInt]

/-- Integer cyclic arc weights of $\mathcal{G}^6_{A, \mathrm{cyclic}}$. -/
def fig2cCyclicWeightInt : Fin 6 → Fin 6 → ℤ := fun i j =>
  fig1WeightInt i j - fig2bStWeightInt i j

@[simp, grind =] theorem asymEntry_cyclicProj_fig1AsymGraph (i j : Fin 6) :
    asymEntry (cyclicProj 6 fig1AsymGraph) i j = (fig2cCyclicWeightInt i j : ℝ) := by
  rw [cyclicProj_eq_sub_stProj, asymEntry_sub, asymEntry_fig1AsymGraph,
    asymEntry_stProj_fig1AsymGraph]; simp [fig2cCyclicWeightInt]

/-- Explicit values of all $15$ ordered-pair entries of `cyclicProj 6 fig1AsymGraph`
($\mathcal{G}^6_{A, \mathrm{cyclic}}$). -/
theorem asymEntry_cyclicProj_fig1AsymGraph_values :
    asymEntry (cyclicProj 6 fig1AsymGraph) 0 1 = 2 ∧
    asymEntry (cyclicProj 6 fig1AsymGraph) 0 2 = -3 ∧
    asymEntry (cyclicProj 6 fig1AsymGraph) 0 3 = -2 ∧
    asymEntry (cyclicProj 6 fig1AsymGraph) 0 4 = 3 ∧
    asymEntry (cyclicProj 6 fig1AsymGraph) 0 5 = 0 ∧
    asymEntry (cyclicProj 6 fig1AsymGraph) 1 2 = 0 ∧
    asymEntry (cyclicProj 6 fig1AsymGraph) 1 3 = 2 ∧
    asymEntry (cyclicProj 6 fig1AsymGraph) 1 4 = 0 ∧
    asymEntry (cyclicProj 6 fig1AsymGraph) 1 5 = 0 ∧
    asymEntry (cyclicProj 6 fig1AsymGraph) 2 3 = 0 ∧
    asymEntry (cyclicProj 6 fig1AsymGraph) 2 4 = -3 ∧
    asymEntry (cyclicProj 6 fig1AsymGraph) 2 5 = 0 ∧
    asymEntry (cyclicProj 6 fig1AsymGraph) 3 4 = 0 ∧
    asymEntry (cyclicProj 6 fig1AsymGraph) 3 5 = 0 ∧
    asymEntry (cyclicProj 6 fig1AsymGraph) 4 5 = 0 := by
  simp only [asymEntry_cyclicProj_fig1AsymGraph]
  norm_num [fig2cCyclicWeightInt, fig1WeightInt, fig2bStWeightInt]

/-! ### Illustrative Walks in $\mathcal{G}^6_A$ -/

/-- Illustrative Hamiltonian circuit $0 \to 1 \to 3 \to 5 \to 2 \to 4 \to 0$
($A_1 \to A_2 \to A_4 \to A_6 \to A_3 \to A_5 \to A_1$) in $\mathcal{G}^6_A$. -/
def fig1IllustrativeTour : (⊤ : SimpleGraph (Fin 6)).Walk 0 0 :=
  .cons (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 0 1)
    (.cons (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 1 3)
      (.cons (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 3 5)
        (.cons (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 5 2)
          (.cons (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 2 4)
            (.cons (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 4 0) .nil)))))

theorem isHamiltonianCycle_fig1IllustrativeTour : fig1IllustrativeTour.IsHamiltonianCycle := by
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  refine ⟨?_, by decide⟩
  rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
  exact ⟨by decide, by simp [fig1IllustrativeTour], by decide⟩

@[simp, grind =] theorem asymWalkLength_fig1IllustrativeTour :
    asymWalkLength fig1AsymGraph fig1IllustrativeTour = -2 := by
  simp only [fig1IllustrativeTour, asymWalkLength_cons, asymWalkLength_nil,
    asymEntry_fig1AsymGraph]; norm_num [fig1WeightInt]

@[grind =] theorem asymWalkLength_fig1IllustrativeTour_reverse :
    asymWalkLength fig1AsymGraph fig1IllustrativeTour.reverse = 2 := by
  rw [asymWalkLength_reverse, asymWalkLength_fig1IllustrativeTour]; norm_num

/-- Illustrative closed non-Hamiltonian walk $0 \to 1 \to 5 \to 2 \to 4 \to 0$
($A_1 \to A_2 \to A_6 \to A_3 \to A_5 \to A_1$) of length $5$ skipping $A_4$. -/
def fig2ClosedNonHamiltonianWalk : (⊤ : SimpleGraph (Fin 6)).Walk 0 0 :=
  .cons (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 0 1)
    (.cons (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 1 5)
      (.cons (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 5 2)
        (.cons (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 2 4)
          (.cons (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 4 0) .nil))))

theorem not_isHamiltonianCycle_fig2ClosedNonHamiltonianWalk :
    ¬ fig2ClosedNonHamiltonianWalk.IsHamiltonianCycle := fun hp => by
  have hlen := hp.length_eq; simp [fig2ClosedNonHamiltonianWalk] at hlen

@[simp, grind =] theorem asymWalkLength_fig2ClosedNonHamiltonianWalk :
    asymWalkLength fig1AsymGraph fig2ClosedNonHamiltonianWalk = -4 := by
  simp only [fig2ClosedNonHamiltonianWalk, asymWalkLength_cons, asymWalkLength_nil,
    asymEntry_fig1AsymGraph]; norm_num [fig1WeightInt]

/-- Decomposition of the closed non-Hamiltonian walk $0 \to 1 \to 5 \to 2 \to 4 \to 0$: its length
is $-4$ in both `fig1AsymGraph` and `cyclicProj 6 fig1AsymGraph` and $0$ in
`stProj 6 fig1AsymGraph`. -/
theorem asymWalkLength_fig2ClosedNonHamiltonianWalk_decomp :
    asymWalkLength fig1AsymGraph fig2ClosedNonHamiltonianWalk = -4 ∧
    asymWalkLength (stProj 6 fig1AsymGraph) fig2ClosedNonHamiltonianWalk = 0 ∧
    asymWalkLength (cyclicProj 6 fig1AsymGraph) fig2ClosedNonHamiltonianWalk = -4 :=
  ⟨asymWalkLength_fig2ClosedNonHamiltonianWalk, asymWalkLength_stProj_closed_eq_zero _ _, by
    rw [← asymWalkLength_closed_eq_cyclicProj, asymWalkLength_fig2ClosedNonHamiltonianWalk]⟩

/-- Illustrative open non-simple walk $0 \to 1 \to 3 \to 2 \to 1 \to 4$
($A_1 \to A_2 \to A_4 \to A_3 \to A_2 \to A_5$) skipping $A_6$ and visiting $A_2$ twice. -/
def fig2OpenWalk : (⊤ : SimpleGraph (Fin 6)).Walk 0 4 :=
  .cons (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 0 1)
    (.cons (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 1 3)
      (.cons (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 3 2)
        (.cons (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 2 1)
          (.cons (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 1 4) .nil))))

theorem not_isPath_fig2OpenWalk : ¬ fig2OpenWalk.IsPath := by
  rw [SimpleGraph.Walk.isPath_def]; decide

/-- Open-walk decomposition check: `fig2OpenWalk` has length `-1` in `fig1AsymGraph`, length `4`
in `cyclicProj 6 fig1AsymGraph`, and direct `0 → 4` length `-5` in `stProj 6 fig1AsymGraph`,
satisfying `-1 = 4 + (-5)`. -/
theorem asymWalkLength_fig2OpenWalk_decomp :
    asymWalkLength fig1AsymGraph fig2OpenWalk = -1 ∧
    asymWalkLength (cyclicProj 6 fig1AsymGraph) fig2OpenWalk = 4 ∧
    asymEntry (stProj 6 fig1AsymGraph) 0 4 = -5 ∧
    asymWalkLength fig1AsymGraph fig2OpenWalk =
      asymWalkLength (cyclicProj 6 fig1AsymGraph) fig2OpenWalk +
        asymEntry (stProj 6 fig1AsymGraph) 0 4 := by
  refine ⟨?_, ?_, ?_, asymWalkLength_eq_cyclicProj_add_stProj fig1AsymGraph fig2OpenWalk⟩
  · simp only [fig2OpenWalk, asymWalkLength_cons, asymWalkLength_nil, asymEntry_fig1AsymGraph]
    norm_num [fig1WeightInt]
  · simp only [fig2OpenWalk, asymWalkLength_cons, asymWalkLength_nil,
      asymEntry_cyclicProj_fig1AsymGraph]
    norm_num [fig2cCyclicWeightInt, fig1WeightInt, fig2bStWeightInt]
  · simp only [asymEntry_stProj_fig1AsymGraph]; norm_num [fig2bStWeightInt]

/-- Three-cycle closed walk $4 \to 2 \to 0 \to 4$ ($A_5 \to A_3 \to A_1 \to A_5$) illustrating
optimal linear cancellation ($14 - 3 - 2 = 9$, canceled terms $11 - 6 - 5 = 0$, leaving
$3 + 3 + 3 = 9$). -/
def fig2CancellationThreeCycle : (⊤ : SimpleGraph (Fin 6)).Walk 4 4 :=
  .cons (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 4 2)
    (.cons (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 2 0)
      (.cons (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 0 4) .nil))

theorem asymWalkLength_fig2CancellationThreeCycle :
    asymWalkLength fig1AsymGraph fig2CancellationThreeCycle = 9 ∧
    asymWalkLength (stProj 6 fig1AsymGraph) fig2CancellationThreeCycle = 0 ∧
    asymWalkLength (cyclicProj 6 fig1AsymGraph) fig2CancellationThreeCycle = 9 := by
  have h9 : asymWalkLength fig1AsymGraph fig2CancellationThreeCycle = 9 := by
    simp only [fig2CancellationThreeCycle, asymWalkLength_cons, asymWalkLength_nil,
      asymEntry_fig1AsymGraph]; norm_num [fig1WeightInt]
  exact ⟨h9, asymWalkLength_stProj_closed_eq_zero _ _,
    by rw [← asymWalkLength_closed_eq_cyclicProj, h9]⟩

/-! ### Longest and Shortest Hamiltonian Circuits and Global Optimality -/

/-- Optimal longest Hamiltonian circuit $0 \to 4 \to 2 \to 5 \to 1 \to 3 \to 0$
($A_1 \to A_5 \to A_3 \to A_6 \to A_2 \to A_4 \to A_1$) in $\mathcal{G}^6_A$. -/
def fig3LongestTour : (⊤ : SimpleGraph (Fin 6)).Walk 0 0 :=
  .cons (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 0 4)
    (.cons (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 4 2)
      (.cons (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 2 5)
        (.cons (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 5 1)
          (.cons (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 1 3)
            (.cons (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 3 0) .nil)))))

/-- `fig3LongestTour` is a Hamiltonian cycle in `(⊤ : SimpleGraph (Fin 6))`. -/
theorem isHamiltonianCycle_fig3LongestTour : fig3LongestTour.IsHamiltonianCycle := by
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  refine ⟨?_, by decide⟩
  rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
  exact ⟨by decide, by simp [fig3LongestTour], by decide⟩

/-- The reversed tour `fig3LongestTour.reverse` is also a Hamiltonian cycle. -/
theorem isHamiltonianCycle_fig3LongestTour_reverse :
    fig3LongestTour.reverse.IsHamiltonianCycle := isHamiltonianCycle_fig3LongestTour.reverse

/-- In the cyclic projection `cyclicProj 6 fig1AsymGraph`, `fig3LongestTour` has length
`3 + 3 + 0 + 0 + 2 + 2 = 10`. -/
@[simp, grind =] theorem asymWalkLength_cyclicProj_fig3LongestTour :
    asymWalkLength (cyclicProj 6 fig1AsymGraph) fig3LongestTour = 10 := by
  simp only [fig3LongestTour, asymWalkLength_cons, asymWalkLength_nil,
    asymEntry_cyclicProj_fig1AsymGraph]
  norm_num [fig2cCyclicWeightInt, fig1WeightInt, fig2bStWeightInt]

/-- In `fig1AsymGraph` ($\mathcal{G}^6_A$), `fig3LongestTour` has length `10`. -/
@[simp, grind =] theorem asymWalkLength_fig1AsymGraph_fig3LongestTour :
    asymWalkLength fig1AsymGraph fig3LongestTour = 10 := by
  rw [asymWalkLength_closed_eq_cyclicProj, asymWalkLength_cyclicProj_fig3LongestTour]

/-- The reversed tour `fig3LongestTour.reverse` has length `-10` in `fig1AsymGraph`. -/
@[grind =] theorem asymWalkLength_fig1AsymGraph_fig3LongestTour_reverse :
    asymWalkLength fig1AsymGraph fig3LongestTour.reverse = -10 := by
  rw [asymWalkLength_reverse, asymWalkLength_fig1AsymGraph_fig3LongestTour]

/-- The three positive weight-$3$ directed arcs $0 \to 4 \to 2 \to 0$
($A_1 \to A_5 \to A_3 \to A_1$) in `cyclicProj 6 fig1AsymGraph`. -/
private def fig3PosArcsThree : Finset (Fin 6 × Fin 6) := {(0, 4), (4, 2), (2, 0)}

/-- The three positive weight-$2$ directed arcs $0 \to 1 \to 3 \to 0$
($A_1 \to A_2 \to A_4 \to A_1$) in `cyclicProj 6 fig1AsymGraph`. -/
private def fig3PosArcsTwo : Finset (Fin 6 × Fin 6) := {(0, 1), (1, 3), (3, 0)}

private theorem fig2cCyclicWeightInt_le_posArcs (e : Fin 6 × Fin 6) :
    fig2cCyclicWeightInt e.1 e.2 ≤
      (if e ∈ fig3PosArcsThree then (3 : ℤ) else 0) +
        (if e ∈ fig3PosArcsTwo then (2 : ℤ) else 0) := by revert e; decide

private theorem card_inter_le_two_of_not_subset {α : Type*} [DecidableEq α]
    {F T : Finset α} (hT : T.card = 3) (hnot : ¬ T ⊆ F) : (F ∩ T).card ≤ 2 := by
  have hle3 : (F ∩ T).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_right).trans hT.le
  have hne3 : (F ∩ T).card ≠ 3 := fun heq =>
    hnot ((Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      (by rw [hT, heq])) ▸ Finset.inter_subset_left)
  omega

/-- Global upper bound: every Hamiltonian cycle on `Fin 6` has length at most `10` in
`fig1AsymGraph`. -/
theorem asymWalkLength_fig1AsymGraph_le_ten {v : Fin 6}
    (p : (⊤ : SimpleGraph (Fin 6)).Walk v v) (hp : p.IsHamiltonianCycle) :
    asymWalkLength fig1AsymGraph p ≤ 10 := by
  rw [asymWalkLength_closed_eq_cyclicProj,
    asymWalkLength_eq_sum_walkDirectedArcs_of_isHamiltonianCycle _ hp]
  let F := walkDirectedArcs p
  have hpointwise : ∀ e ∈ F,
      asymEntry (cyclicProj 6 fig1AsymGraph) e.1 e.2 ≤
        (if e ∈ fig3PosArcsThree then (3 : ℝ) else 0) +
          (if e ∈ fig3PosArcsTwo then (2 : ℝ) else 0) := fun e _ => by
    rw [asymEntry_cyclicProj_fig1AsymGraph]
    have hint := fig2cCyclicWeightInt_le_posArcs e
    have hreal : (fig2cCyclicWeightInt e.1 e.2 : ℝ) ≤
        ((if e ∈ fig3PosArcsThree then (3 : ℤ) else 0) +
          (if e ∈ fig3PosArcsTwo then (2 : ℤ) else 0) : ℤ) := by exact_mod_cast hint
    simp only [Int.cast_add] at hreal
    refine hreal.trans ?_; gcongr <;> split_ifs <;> norm_num
  have hsum_le := Finset.sum_le_sum hpointwise
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter] at hsum_le
  have hfilter1 : F.filter (· ∈ fig3PosArcsThree) = F ∩ fig3PosArcsThree := by ext x; simp
  have hfilter2 : F.filter (· ∈ fig3PosArcsTwo) = F ∩ fig3PosArcsTwo := by ext x; simp
  rw [hfilter1, hfilter2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
    nsmul_eq_mul] at hsum_le
  have hcard1 : (F ∩ fig3PosArcsThree).card ≤ 2 :=
    card_inter_le_two_of_not_subset (by decide : fig3PosArcsThree.card = 3)
      (not_threeCycle_subset_walkDirectedArcs (by decide : 4 ≤ 6) hp 0 4 2)
  have hcard2 : (F ∩ fig3PosArcsTwo).card ≤ 2 :=
    card_inter_le_two_of_not_subset (by decide : fig3PosArcsTwo.card = 3)
      (not_threeCycle_subset_walkDirectedArcs (by decide : 4 ≤ 6) hp 0 1 3)
  have hc1_real : ((F ∩ fig3PosArcsThree).card : ℝ) ≤ 2 := by exact_mod_cast hcard1
  have hc2_real : ((F ∩ fig3PosArcsTwo).card : ℝ) ≤ 2 := by exact_mod_cast hcard2
  change ∑ e ∈ F, asymEntry (cyclicProj 6 fig1AsymGraph) e.1 e.2 ≤ 10
  linarith

/-- Global lower bound: every Hamiltonian cycle on `Fin 6` has length at least `-10` in
`fig1AsymGraph`. -/
theorem neg_ten_le_asymWalkLength_fig1AsymGraph {v : Fin 6}
    (p : (⊤ : SimpleGraph (Fin 6)).Walk v v) (hp : p.IsHamiltonianCycle) :
    -10 ≤ asymWalkLength fig1AsymGraph p := by
  have hrev := asymWalkLength_fig1AsymGraph_le_ten p.reverse hp.reverse
  rw [asymWalkLength_reverse] at hrev
  linarith

/-- Complete global optimality bounds on `fig1AsymGraph`: every Hamiltonian cycle on `Fin 6` has
length in `[-10, 10]`. -/
theorem asymWalkLength_fig1AsymGraph_bounds {v : Fin 6}
    (p : (⊤ : SimpleGraph (Fin 6)).Walk v v) (hp : p.IsHamiltonianCycle) :
    -10 ≤ asymWalkLength fig1AsymGraph p ∧ asymWalkLength fig1AsymGraph p ≤ 10 :=
  ⟨neg_ten_le_asymWalkLength_fig1AsymGraph p hp, asymWalkLength_fig1AsymGraph_le_ten p hp⟩

/-- `fig3LongestTour` achieves the global maximum tour length `10` over all Hamiltonian cycles in
`fig1AsymGraph` ($\mathcal{G}^6_A$). -/
theorem isMaxAsymHamiltonianCycle_fig3LongestTour :
    IsMaxAsymHamiltonianCycle fig1AsymGraph fig3LongestTour := by
  refine ⟨isHamiltonianCycle_fig3LongestTour, fun w q hq => ?_⟩
  rw [asymWalkLength_fig1AsymGraph_fig3LongestTour]
  exact asymWalkLength_fig1AsymGraph_le_ten q hq

/-- `fig3LongestTour.reverse` achieves the global minimum tour length `-10` over all Hamiltonian
cycles in `fig1AsymGraph` ($\mathcal{G}^6_A$). -/
theorem isMinAsymHamiltonianCycle_fig3LongestTour_reverse :
    IsMinAsymHamiltonianCycle fig1AsymGraph fig3LongestTour.reverse :=
  (isMaxAsymHamiltonianCycle_iff_reverse_isMin fig1AsymGraph fig3LongestTour).mp
    isMaxAsymHamiltonianCycle_fig3LongestTour

end Papers.arxiv_2204_13230
