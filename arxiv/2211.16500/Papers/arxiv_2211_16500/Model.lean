module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianqi Wu, "A sharp leading order
   asymptotic of the diameter of a long range percolation graph", arXiv:2211.16500,
   https://arxiv.org/abs/2211.16500. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Probability.Percolation.GraphPercolation
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Probability.ConditionalProbability

import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Critical Long-Range Percolation Model and Iterative Ball Expansion on $[N]^d$

This module formalizes the probability space, random graph carrier, lattice metrics, deterministic
iterative ball-expansion shells, and fresh-edge conditional independence structure for critical
($s = d$) long-range percolation on the finite $d$-dimensional hypercube
$[N]^d = \{0, 1, \dots, N\}^d$.

## Main declarations

- `Papers.arxiv_2211_16500.BoxVertex`, `Papers.arxiv_2211_16500.boxToInt`,
  `Papers.arxiv_2211_16500.boxL1Dist`, `Papers.arxiv_2211_16500.boxLInfDist`,
  `Papers.arxiv_2211_16500.boxL1Ball`: discrete box vertices $[N]^d$ (`Fin d → Fin (N + 1)`),
  embedding into $\mathbb{Z}^d$, and $\ell_1$ / $\ell_\infty$ distances and balls.
- `Papers.arxiv_2211_16500.BoxEdge`, `Papers.arxiv_2211_16500.lrpEdgeProb`,
  `Papers.arxiv_2211_16500.LRPConfig`, `Papers.arxiv_2211_16500.lrpMeasure`,
  `Papers.arxiv_2211_16500.lrpGraph`: unordered vertex pairs on $[N]^d$, critical connection
  probabilities, Bernoulli product measure, and open percolation subgraph.
- `Papers.arxiv_2211_16500.HasAllNearestNeighbors`: the full-measure event on which all
  $\ell_1$-nearest-neighbor edges are open, ensuring connectedness and bounded diameter.
- `Papers.arxiv_2211_16500.graphBall`, `Papers.arxiv_2211_16500.graphExpansion`,
  `Papers.arxiv_2211_16500.graphBoundary`, `Papers.arxiv_2211_16500.DisjointState`,
  `Papers.arxiv_2211_16500.ballProcess`: graph-metric balls, $m$-step expansions $B_m(U)$,
  boundary shells $\partial B_m(U)$, state space $\mathbf{S}$, and iterative expansion identities.
- `Papers.arxiv_2211_16500.crossingEdges`,
  `Papers.arxiv_2211_16500.ballProcess_eq_iff_of_eq_on_compl_crossingEdges`,
  `Papers.arxiv_2211_16500.map_domRestrict_crossingEdges_cond`,
  `Papers.arxiv_2211_16500.iIndepFun_boundaryAdjIndicator_cond`,
  `Papers.arxiv_2211_16500.integral_boundaryAdjIndicator_cond`,
  `Papers.arxiv_2211_16500.integral_card_graphBoundary_succ_cond`: fresh-edge Markov property,
  conditional mutual independence of next-shell attachment indicators, and conditional expectation
  of $|\partial B_{m+1}(U)|$.

## Source correspondence

- `LRP_arxiv_preprint.tex`:
  - : `Papers.arxiv_2211_16500.BoxVertex`,
    `Papers.arxiv_2211_16500.BoxEdge`, `Papers.arxiv_2211_16500.lrpEdgeProb`,
    `Papers.arxiv_2211_16500.lrpMeasure`, `Papers.arxiv_2211_16500.lrpGraph`,
    `Papers.arxiv_2211_16500.HasAllNearestNeighbors`,
    `Papers.arxiv_2211_16500.lrpMeasure_real_hasAllNearestNeighbors_eq_one`
  - , :
    `Papers.arxiv_2211_16500.graphBall`, `Papers.arxiv_2211_16500.graphExpansion`,
    `Papers.arxiv_2211_16500.graphBoundary`, `Papers.arxiv_2211_16500.DisjointState`,
    `Papers.arxiv_2211_16500.ballProcess`, `Papers.arxiv_2211_16500.graphExpansion_zero`,
    `Papers.arxiv_2211_16500.graphBoundary_zero`, `Papers.arxiv_2211_16500.graphExpansion_succ`,
    `Papers.arxiv_2211_16500.graphBoundary_succ`,
    `Papers.arxiv_2211_16500.crossingEdges`,
    `Papers.arxiv_2211_16500.iIndepFun_boundaryAdjIndicator_cond`,
    `Papers.arxiv_2211_16500.integral_card_graphBoundary_succ_cond`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_16500

open MeasureTheory ProbabilityTheory
open scoped ENNReal Sym2

/-! ### Discrete hypercube $[N]^d$, lattice embedding, and $\ell_1$ / $\ell_\infty$ metrics -/

section BoxLatticeAndMetrics

/-- Vertices of the $d$-dimensional discrete hypercube $[N]^d = \{0, 1, \dots, N\}^d$, represented
as coordinate functions `Fin d → Fin (N + 1)`. -/
abbrev BoxVertex (d N : ℕ) : Type := Fin d → Fin (N + 1)

/-- Cardinality of the discrete hypercube $[N]^d$ equals $(N + 1)^d$. -/
lemma card_boxVertex (d N : ℕ) : Fintype.card (BoxVertex d N) = (N + 1) ^ d := by
  simp [BoxVertex]

/-- Canonical coordinatewise embedding of `BoxVertex d N` into $\mathbb{Z}^d$ (`Fin d → ℤ`). -/
def boxToInt {d N : ℕ} (x : BoxVertex d N) : Fin d → ℤ :=
  fun i ↦ ((x i : ℕ) : ℤ)

/-- Definitional unfolding of `boxToInt`. -/
lemma boxToInt_def {d N : ℕ} (x : BoxVertex d N) :
    boxToInt x = fun i ↦ ((x i : ℕ) : ℤ) := rfl

@[simp, grind =]
lemma boxToInt_apply {d N : ℕ} (x : BoxVertex d N) (i : Fin d) :
    boxToInt x i = ((x i : ℕ) : ℤ) := rfl

/-- The coordinatewise embedding `boxToInt` is injective. -/
lemma boxToInt_injective {d N : ℕ} :
    Function.Injective (boxToInt (d := d) (N := N)) := fun _ _ h ↦
  funext fun i ↦ Fin.ext (Int.ofNat.inj (congr_fun h i))

@[simp]
lemma boxToInt_inj {d N : ℕ} {x y : BoxVertex d N} :
    boxToInt x = boxToInt y ↔ x = y :=
  boxToInt_injective.eq_iff

/-- Every coordinate of `boxToInt x` is nonnegative. -/
lemma boxToInt_nonneg {d N : ℕ} (x : BoxVertex d N) (i : Fin d) :
    0 ≤ boxToInt x i :=
  Nat.cast_nonneg (x i)

/-- Every coordinate of `boxToInt x` is at most $N$. -/
lemma boxToInt_le {d N : ℕ} (x : BoxVertex d N) (i : Fin d) :
    boxToInt x i ≤ (N : ℤ) := by
  simp only [boxToInt_apply]; have := (x i).isLt; omega

/-- Every integer lattice point $z \in \mathbb{Z}^d$ satisfying $0 \le z_i \le N$ for all $i$ lies
in the image of `boxToInt`. -/
lemma exists_boxToInt_eq {d N : ℕ} {z : Fin d → ℤ}
    (h0 : ∀ i : Fin d, 0 ≤ z i) (hN : ∀ i : Fin d, z i ≤ (N : ℤ)) :
    ∃ x : BoxVertex d N, boxToInt x = z := by
  refine ⟨fun i ↦ ⟨(z i).toNat, by have := h0 i; have := hN i; omega⟩, funext fun i ↦ ?_⟩
  simp only [boxToInt_apply]; have := h0 i; omega

/-- The $\ell_1$ distance $\|x - y\|_1 = \sum_{i=0}^{d-1} |x_i - y_i|$ on `BoxVertex d N`, induced
from `Combinatorics.Grid.intL1Dist` via `boxToInt`. -/
def boxL1Dist {d N : ℕ} (x y : BoxVertex d N) : ℕ :=
  Combinatorics.Grid.intL1Dist (boxToInt x) (boxToInt y)

/-- Definitional unfolding of `boxL1Dist`. -/
lemma boxL1Dist_def {d N : ℕ} (x y : BoxVertex d N) :
    boxL1Dist x y = Combinatorics.Grid.intL1Dist (boxToInt x) (boxToInt y) := rfl

@[simp, grind =]
lemma boxL1Dist_self {d N : ℕ} (x : BoxVertex d N) : boxL1Dist x x = 0 := by
  simp [boxL1Dist_def]

/-- Symmetry of `boxL1Dist`. -/
lemma boxL1Dist_comm {d N : ℕ} (x y : BoxVertex d N) :
    boxL1Dist x y = boxL1Dist y x :=
  Combinatorics.Grid.intL1Dist_comm (boxToInt x) (boxToInt y)

@[simp, grind =]
lemma boxL1Dist_eq_zero_iff {d N : ℕ} {x y : BoxVertex d N} :
    boxL1Dist x y = 0 ↔ x = y := by
  rw [boxL1Dist_def, Combinatorics.Grid.intL1Dist_eq_zero_iff, boxToInt_inj]

/-- `boxL1Dist x y` is strictly positive if and only if $x \ne y$. -/
lemma boxL1Dist_pos_iff {d N : ℕ} {x y : BoxVertex d N} :
    0 < boxL1Dist x y ↔ x ≠ y := by
  rw [Nat.pos_iff_ne_zero, ne_eq, boxL1Dist_eq_zero_iff]

/-- Triangle inequality for `boxL1Dist`. -/
lemma boxL1Dist_triangle {d N : ℕ} (x y z : BoxVertex d N) :
    boxL1Dist x z ≤ boxL1Dist x y + boxL1Dist y z :=
  Combinatorics.Grid.intL1Dist_triangle (boxToInt x) (boxToInt y) (boxToInt z)

/-- Integer cast expansion of `boxL1Dist` as $\sum_{i=0}^{d-1} |x_i - y_i|$. -/
lemma natCast_boxL1Dist {d N : ℕ} (x y : BoxVertex d N) :
    (boxL1Dist x y : ℤ) = ∑ i : Fin d, |boxToInt x i - boxToInt y i| :=
  Combinatorics.Grid.natCast_intL1Dist (boxToInt x) (boxToInt y)

/-- The $\ell_\infty$ distance $\|x - y\|_\infty = \max_{0 \le i < d} |x_i - y_i|$ on
`BoxVertex d N`, induced from `Combinatorics.Grid.intLInfDist` via `boxToInt`. -/
def boxLInfDist {d N : ℕ} (x y : BoxVertex d N) : ℕ :=
  Combinatorics.Grid.intLInfDist (boxToInt x) (boxToInt y)

/-- Definitional unfolding of `boxLInfDist`. -/
lemma boxLInfDist_def {d N : ℕ} (x y : BoxVertex d N) :
    boxLInfDist x y = Combinatorics.Grid.intLInfDist (boxToInt x) (boxToInt y) := rfl

@[simp, grind =]
lemma boxLInfDist_self {d N : ℕ} (x : BoxVertex d N) : boxLInfDist x x = 0 := by
  simp [boxLInfDist_def]

/-- Symmetry of `boxLInfDist`. -/
lemma boxLInfDist_comm {d N : ℕ} (x y : BoxVertex d N) :
    boxLInfDist x y = boxLInfDist y x :=
  Combinatorics.Grid.intLInfDist_comm (boxToInt x) (boxToInt y)

@[simp, grind =]
lemma boxLInfDist_eq_zero_iff {d N : ℕ} {x y : BoxVertex d N} :
    boxLInfDist x y = 0 ↔ x = y := by
  rw [boxLInfDist_def, Combinatorics.Grid.intLInfDist_eq_zero_iff, boxToInt_inj]

/-- `boxLInfDist x y` is strictly positive if and only if $x \ne y$. -/
lemma boxLInfDist_pos_iff {d N : ℕ} {x y : BoxVertex d N} :
    0 < boxLInfDist x y ↔ x ≠ y := by
  rw [Nat.pos_iff_ne_zero, ne_eq, boxLInfDist_eq_zero_iff]

/-- Triangle inequality for `boxLInfDist`. -/
lemma boxLInfDist_triangle {d N : ℕ} (x y z : BoxVertex d N) :
    boxLInfDist x z ≤ boxLInfDist x y + boxLInfDist y z :=
  Combinatorics.Grid.intLInfDist_triangle (boxToInt x) (boxToInt y) (boxToInt z)

/-- Coordinatewise characterization of `boxLInfDist x y ≤ r`. -/
lemma boxLInfDist_le_iff {d N : ℕ} {x y : BoxVertex d N} {r : ℕ} :
    boxLInfDist x y ≤ r ↔ ∀ i : Fin d, (boxToInt x i - boxToInt y i).natAbs ≤ r :=
  Combinatorics.Grid.intLInfDist_le_iff

/-- Metric comparison $\|x - y\|_\infty \le \|x - y\|_1$ on `BoxVertex d N`. -/
lemma boxLInfDist_le_boxL1Dist {d N : ℕ} (x y : BoxVertex d N) :
    boxLInfDist x y ≤ boxL1Dist x y :=
  Combinatorics.Grid.intLInfDist_le_intL1Dist (boxToInt x) (boxToInt y)

/-- Metric comparison $\|x - y\|_1 \le d \|x - y\|_\infty$ on `BoxVertex d N`. -/
lemma boxL1Dist_le_mul_boxLInfDist {d N : ℕ} (x y : BoxVertex d N) :
    boxL1Dist x y ≤ d * boxLInfDist x y :=
  Combinatorics.Grid.intL1Dist_le_mul_intLInfDist (boxToInt x) (boxToInt y)

/-- Every pair of vertices in $[N]^d$ has $\ell_\infty$ distance at most $N$. -/
theorem boxLInfDist_le {d N : ℕ} (x y : BoxVertex d N) :
    boxLInfDist x y ≤ N := by
  rw [boxLInfDist_le_iff]
  intro i
  have := boxToInt_nonneg x i; have := boxToInt_le x i
  have := boxToInt_nonneg y i; have := boxToInt_le y i
  omega

/-- Every pair of vertices in $[N]^d$ has $\ell_1$ distance at most $d N$. -/
theorem boxL1Dist_le {d N : ℕ} (x y : BoxVertex d N) :
    boxL1Dist x y ≤ d * N :=
  (boxL1Dist_le_mul_boxLInfDist x y).trans (Nat.mul_le_mul_left d (boxLInfDist_le x y))

/-- Closed $\ell_1$ ball $\{z \in [N]^d \mid \|z - x\|_1 \le R\}$ of radius $R$ centered at $x$ in
`BoxVertex d N`. -/
def boxL1Ball {d N : ℕ} (x : BoxVertex d N) (R : ℕ) : Finset (BoxVertex d N) :=
  Finset.univ.filter fun z ↦ boxL1Dist z x ≤ R

/-- Definitional unfolding of `boxL1Ball`. -/
lemma boxL1Ball_def {d N : ℕ} (x : BoxVertex d N) (R : ℕ) :
    boxL1Ball x R = Finset.univ.filter fun z ↦ boxL1Dist z x ≤ R := rfl

@[simp, grind =]
lemma mem_boxL1Ball {d N : ℕ} {x z : BoxVertex d N} {R : ℕ} :
    z ∈ boxL1Ball x R ↔ boxL1Dist z x ≤ R := by
  simp [boxL1Ball_def]

/-- Every vertex $x \in [N]^d$ belongs to its own $\ell_1$ ball `boxL1Ball x R`. -/
lemma self_mem_boxL1Ball {d N : ℕ} (x : BoxVertex d N) (R : ℕ) :
    x ∈ boxL1Ball x R := by
  simp

end BoxLatticeAndMetrics

/-! ### Critical long-range percolation probabilities, measure, and open graph -/

section LRPGraphAndMeasure

/-- Unordered pairs of distinct sites in $[N]^d$, realized as the edge set of the complete graph
`⊤ : SimpleGraph (BoxVertex d N)`. -/
abbrev BoxEdge (d N : ℕ) : Type := (⊤ : SimpleGraph (BoxVertex d N)).edgeSet

/-- Fintype instance on `BoxEdge d N` for finite-volume sums and products. -/
noncomputable instance instFintypeBoxEdge (d N : ℕ) : Fintype (BoxEdge d N) :=
  Fintype.ofFinite (BoxEdge d N)

/-- Membership of `s(x, y)` in `(⊤ : SimpleGraph (BoxVertex d N)).edgeSet` is $x \ne y$. -/
lemma mem_top_edgeSet_iff {d N : ℕ} {x y : BoxVertex d N} :
    s(x, y) ∈ (⊤ : SimpleGraph (BoxVertex d N)).edgeSet ↔ x ≠ y := by
  simp

/-- Symmetric lift of `boxL1Dist` to unordered vertex pairs `Sym2 (BoxVertex d N)`. -/
def sym2BoxL1Dist {d N : ℕ} (e : Sym2 (BoxVertex d N)) : ℕ :=
  Sym2.lift ⟨boxL1Dist, fun x y ↦ boxL1Dist_comm x y⟩ e

/-- Definitional unfolding of `sym2BoxL1Dist`. -/
lemma sym2BoxL1Dist_def {d N : ℕ} (e : Sym2 (BoxVertex d N)) :
    sym2BoxL1Dist e = Sym2.lift ⟨boxL1Dist, fun x y ↦ boxL1Dist_comm x y⟩ e := rfl

@[simp, grind =]
lemma sym2BoxL1Dist_mk {d N : ℕ} (x y : BoxVertex d N) :
    sym2BoxL1Dist s(x, y) = boxL1Dist x y := rfl

/-- Every edge $e \in \mathrm{BoxEdge}\,d\,N$ joins distinct vertices and hence has strictly
positive $\ell_1$ length. -/
lemma sym2BoxL1Dist_pos_of_mem_edgeSet {d N : ℕ} (e : BoxEdge d N) :
    0 < sym2BoxL1Dist e.1 := by
  rcases e with ⟨e, he⟩
  refine Sym2.ind (fun x y hxy ↦ ?_) e he
  rw [sym2BoxL1Dist_mk, boxL1Dist_pos_iff]
  exact mem_top_edgeSet_iff.mp hxy

/-- For every edge $e \in \mathrm{BoxEdge}\,d\,N$ and $\beta > 0$, the quantity
$1 - \exp(-\beta / \|e\|_1^d)$ lies in the unit interval $[0, 1]$. -/
lemma lrpEdgeProb_raw_mem_unitInterval {d N : ℕ} {β : ℝ} (hβ : 0 < β) (e : BoxEdge d N) :
    1 - Real.exp (-β / (sym2BoxL1Dist e.1 : ℝ) ^ d) ∈ unitInterval := by
  have hle : -β / (sym2BoxL1Dist e.1 : ℝ) ^ d ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le)
      (pow_nonneg (Nat.cast_nonneg (sym2BoxL1Dist e.1)) d)
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr hle), sub_le_self 1 (Real.exp_pos _).le⟩

/-- Critical ($s = d$) long-range percolation edge probability profile on $[N]^d$ with parameter
$\beta > 0$: nearest-neighbor edges ($\|x - y\|_1 = 1$) open with probability $1$, and non-nearest
edges ($\|x - y\|_1 > 1$) open with probability $1 - \exp(-\beta / \|x - y\|_1^d)$. -/
noncomputable def lrpEdgeProb (d N : ℕ) (β : ℝ) (hβ : 0 < β) (e : BoxEdge d N) : unitInterval :=
  if sym2BoxL1Dist e.1 = 1 then 1
  else ⟨1 - Real.exp (-β / (sym2BoxL1Dist e.1 : ℝ) ^ d), lrpEdgeProb_raw_mem_unitInterval hβ e⟩

/-- Definitional unfolding of `lrpEdgeProb`. -/
lemma lrpEdgeProb_def (d N : ℕ) (β : ℝ) (hβ : 0 < β) (e : BoxEdge d N) :
    lrpEdgeProb d N β hβ e =
      if sym2BoxL1Dist e.1 = 1 then 1
      else ⟨1 - Real.exp (-β / (sym2BoxL1Dist e.1 : ℝ) ^ d),
        lrpEdgeProb_raw_mem_unitInterval hβ e⟩ := rfl

/-- Real value of `lrpEdgeProb` on an unordered pair `s(x, y)` of distinct vertices. -/
@[simp, grind =]
lemma coe_lrpEdgeProb_mk {d N : ℕ} {β : ℝ} (hβ : 0 < β) {x y : BoxVertex d N}
    (he : s(x, y) ∈ (⊤ : SimpleGraph (BoxVertex d N)).edgeSet) :
    (lrpEdgeProb d N β hβ ⟨s(x, y), he⟩ : ℝ) =
      if boxL1Dist x y = 1 then 1 else 1 - Real.exp (-β / (boxL1Dist x y : ℝ) ^ d) := by
  rw [lrpEdgeProb_def]
  split_ifs with h <;> simp_all

/-- Any pair of vertices at $\ell_1$ distance $1$ determines a valid edge in `BoxEdge d N`. -/
lemma mem_top_edgeSet_of_boxL1Dist_eq_one {d N : ℕ} {x y : BoxVertex d N}
    (h : boxL1Dist x y = 1) :
    s(x, y) ∈ (⊤ : SimpleGraph (BoxVertex d N)).edgeSet := by
  rw [mem_top_edgeSet_iff]; rintro rfl; simp at h

/-- Nearest-neighbor edges ($\|x - y\|_1 = 1$) have edge probability $1$. -/
lemma lrpEdgeProb_eq_one_of_boxL1Dist_eq_one {d N : ℕ} {β : ℝ} (hβ : 0 < β)
    {x y : BoxVertex d N} (he : s(x, y) ∈ (⊤ : SimpleGraph (BoxVertex d N)).edgeSet)
    (h1 : boxL1Dist x y = 1) :
    lrpEdgeProb d N β hβ ⟨s(x, y), he⟩ = 1 := by
  ext; simp [h1]

/-- An edge `s(x, y)` has `lrpEdgeProb = 1` if and only if $\|x - y\|_1 = 1$. -/
lemma lrpEdgeProb_eq_one_iff {d N : ℕ} {β : ℝ} (hβ : 0 < β) {x y : BoxVertex d N}
    (he : s(x, y) ∈ (⊤ : SimpleGraph (BoxVertex d N)).edgeSet) :
    lrpEdgeProb d N β hβ ⟨s(x, y), he⟩ = 1 ↔ boxL1Dist x y = 1 := by
  rw [Subtype.ext_iff, coe_lrpEdgeProb_mk hβ he, Set.Icc.coe_one]
  split_ifs with h
  · simp [h]
  · simp only [h, iff_false, sub_eq_self]
    exact (Real.exp_pos _).ne'

/-- Non-nearest-neighbor edges ($\|x - y\|_1 \ne 1$) have connection probability
$1 - \exp(-\beta / \|x - y\|_1^d)$. -/
lemma coe_lrpEdgeProb_of_boxL1Dist_ne_one {d N : ℕ} {β : ℝ} (hβ : 0 < β)
    {x y : BoxVertex d N} (he : s(x, y) ∈ (⊤ : SimpleGraph (BoxVertex d N)).edgeSet)
    (hne : boxL1Dist x y ≠ 1) :
    (lrpEdgeProb d N β hβ ⟨s(x, y), he⟩ : ℝ) =
      1 - Real.exp (-β / (boxL1Dist x y : ℝ) ^ d) := by
  simp [hne]

/-- Exact closure probability $1 - p_{x, y}$ of an edge `s(x, y)`. -/
lemma one_sub_coe_lrpEdgeProb_mk {d N : ℕ} {β : ℝ} (hβ : 0 < β) {x y : BoxVertex d N}
    (he : s(x, y) ∈ (⊤ : SimpleGraph (BoxVertex d N)).edgeSet) :
    1 - (lrpEdgeProb d N β hβ ⟨s(x, y), he⟩ : ℝ) =
      if boxL1Dist x y = 1 then 0 else Real.exp (-β / (boxL1Dist x y : ℝ) ^ d) := by
  rw [coe_lrpEdgeProb_mk]; split_ifs <;> ring

/-- For every distinct pair $x \ne y$ in $[N]^d$, the edge-closure probability satisfies
$1 - p_{x, y} \le \exp(-\beta / \|x - y\|_1^d)$. -/
lemma one_sub_coe_lrpEdgeProb_le_exp {d N : ℕ} {β : ℝ} (hβ : 0 < β) {x y : BoxVertex d N}
    (he : s(x, y) ∈ (⊤ : SimpleGraph (BoxVertex d N)).edgeSet) :
    1 - (lrpEdgeProb d N β hβ ⟨s(x, y), he⟩ : ℝ) ≤
      Real.exp (-β / (boxL1Dist x y : ℝ) ^ d) := by
  rw [one_sub_coe_lrpEdgeProb_mk]
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- Boolean bond configuration space $\Omega_{d, N} = (\mathrm{BoxEdge}\,d\,N \to \mathrm{Bool})$
for long-range percolation on $[N]^d$. -/
abbrev LRPConfig (d N : ℕ) : Type := BoxEdge d N → Bool

/-- Product Bernoulli probability measure $\mathbb{P}_{d, N, \beta}$ on `LRPConfig d N` governed by
`lrpEdgeProb d N β hβ`. -/
noncomputable def lrpMeasure (d N : ℕ) (β : ℝ) (hβ : 0 < β) : Measure (LRPConfig d N) :=
  ProbabilityTheory.bernoulliProdMeasure (lrpEdgeProb d N β hβ)

/-- Definitional unfolding of `lrpMeasure`. -/
lemma lrpMeasure_def (d N : ℕ) (β : ℝ) (hβ : 0 < β) :
    lrpMeasure d N β hβ = ProbabilityTheory.bernoulliProdMeasure (lrpEdgeProb d N β hβ) := rfl

/-- `lrpMeasure d N β hβ` is a probability measure on `LRPConfig d N`. -/
instance instIsProbabilityMeasureLrpMeasure (d N : ℕ) (β : ℝ) (hβ : 0 < β) :
    IsProbabilityMeasure (lrpMeasure d N β hβ) := by
  rw [lrpMeasure_def]; infer_instance

/-- Realization $G(\omega)$ of the long-range percolation graph on `BoxVertex d N` associated to a
bond configuration $\omega \in \mathrm{LRPConfig}\,d\,N$. -/
def lrpGraph {d N : ℕ} (ω : LRPConfig d N) : SimpleGraph (BoxVertex d N) :=
  (⊤ : SimpleGraph (BoxVertex d N)).bondOpenGraph ω

/-- Definitional unfolding of `lrpGraph`. -/
lemma lrpGraph_def {d N : ℕ} (ω : LRPConfig d N) :
    lrpGraph ω = (⊤ : SimpleGraph (BoxVertex d N)).bondOpenGraph ω := rfl

@[simp, grind =]
lemma lrpGraph_adj {d N : ℕ} (ω : LRPConfig d N) (x y : BoxVertex d N) :
    (lrpGraph ω).Adj x y ↔
      ∃ h : x ≠ y, ω ⟨s(x, y), (⊤ : SimpleGraph (BoxVertex d N)).mem_edgeSet.mpr h⟩ = true :=
  Iff.rfl

/-- Constructive decidable adjacency instance on `lrpGraph ω`. -/
instance instDecidableRelLrpGraphAdj {d N : ℕ} (ω : LRPConfig d N) :
    DecidableRel (lrpGraph ω).Adj := fun x y ↦
  if h : x ≠ y then
    decidable_of_iff (ω ⟨s(x, y), (⊤ : SimpleGraph (BoxVertex d N)).mem_edgeSet.mpr h⟩ = true)
      ⟨fun hω ↦ ⟨h, hω⟩, fun ⟨_, hω⟩ ↦ hω⟩
  else
    isFalse fun ⟨hne, _⟩ ↦ h hne

end LRPGraphAndMeasure

/-! ### Full-measure nearest-neighbor subgraph, connectedness, and finite diameter -/

section NearestNeighborsAndConnectivity

/-- Event of configurations $\omega \in \mathrm{LRPConfig}\,d\,N$ in which all $\ell_1$
nearest-neighbor pairs ($\|x - y\|_1 = 1$) in $[N]^d$ are connected by an open edge in
`lrpGraph ω`. -/
def HasAllNearestNeighbors {d N : ℕ} (ω : LRPConfig d N) : Prop :=
  ∀ x y : BoxVertex d N, boxL1Dist x y = 1 → (lrpGraph ω).Adj x y

/-- Definitional unfolding of `HasAllNearestNeighbors`. -/
lemma hasAllNearestNeighbors_def {d N : ℕ} (ω : LRPConfig d N) :
    HasAllNearestNeighbors ω ↔
      ∀ x y : BoxVertex d N, boxL1Dist x y = 1 → (lrpGraph ω).Adj x y := Iff.rfl

/-- Under `HasAllNearestNeighbors ω`, the extended graph distance in `lrpGraph ω` is bounded above
by the $\ell_1$ distance `boxL1Dist x y`. -/
theorem HasAllNearestNeighbors.edist_le_boxL1Dist {d N : ℕ} {ω : LRPConfig d N}
    (hω : HasAllNearestNeighbors ω) (x y : BoxVertex d N) :
    (lrpGraph ω).edist x y ≤ (boxL1Dist x y : ℕ∞) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, boxL1Dist x y = n := ⟨boxL1Dist x y, rfl⟩
  induction n generalizing x with
  | zero =>
    rw [boxL1Dist_eq_zero_iff.mp hn]
    simp
  | succ m ih =>
    have hne : x ≠ y := by rintro rfl; simp at hn
    obtain ⟨i, hi⟩ : ∃ i : Fin d, x i ≠ y i := by
      by_contra! hall; exact hne (funext hall)
    have hlt_or : (x i : ℕ) < (y i : ℕ) ∨ (y i : ℕ) < (x i : ℕ) :=
      Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hi)
    let nextVal : Fin (N + 1) :=
      if hlt : (x i : ℕ) < (y i : ℕ) then ⟨(x i : ℕ) + 1, Nat.lt_of_le_of_lt hlt (y i).isLt⟩
      else ⟨(x i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (x i).isLt⟩
    let x' : BoxVertex d N := Function.update x i nextVal
    have hx'_ne : ∀ j : Fin d, j ≠ i → boxToInt x' j = boxToInt x j := fun j hj ↦ by
      simp [x', boxToInt, hj]
    have hx'_i : boxToInt x' i =
        if (x i : ℕ) < (y i : ℕ) then boxToInt x i + 1 else boxToInt x i - 1 := by
      simp only [x', boxToInt_apply, Function.update_self, nextVal]
      split_ifs with hlt
      · push_cast; rfl
      · have hx1 : 1 ≤ (x i : ℕ) := by omega
        rw [Nat.cast_sub hx1, Nat.cast_one]
    have hstep1 : boxL1Dist x x' = 1 := by
      have hcast : (boxL1Dist x x' : ℤ) = 1 := by
        rw [natCast_boxL1Dist, Finset.sum_eq_single i]
        · rw [hx'_i]
          split_ifs
          · rw [show boxToInt x i - (boxToInt x i + 1) = -1 by ring]; norm_num
          · rw [show boxToInt x i - (boxToInt x i - 1) = 1 by ring]; norm_num
        · intro j _ hj; rw [hx'_ne j hj, sub_self, abs_zero]
        · intro hi'; exact False.elim (hi' (Finset.mem_univ i))
      exact_mod_cast hcast
    have hdist' : boxL1Dist x' y = m := by
      have hcast : (boxL1Dist x' y : ℤ) = (boxL1Dist x y : ℤ) - 1 := by
        rw [natCast_boxL1Dist, natCast_boxL1Dist,
          ← Finset.add_sum_erase Finset.univ (fun j ↦ |boxToInt x' j - boxToInt y j|)
            (Finset.mem_univ i),
          ← Finset.add_sum_erase Finset.univ (fun j ↦ |boxToInt x j - boxToInt y j|)
            (Finset.mem_univ i)]
        have hrest : ∑ j ∈ Finset.univ.erase i, |boxToInt x' j - boxToInt y j| =
            ∑ j ∈ Finset.univ.erase i, |boxToInt x j - boxToInt y j| :=
          Finset.sum_congr rfl fun j hj ↦ by rw [hx'_ne j (Finset.ne_of_mem_erase hj)]
        rw [hrest, hx'_i]
        rcases hlt_or with hlt | hgt
        · simp only [hlt, ↓reduceIte]
          have hltZ : boxToInt x i < boxToInt y i := Nat.cast_lt.mpr hlt
          rw [abs_of_nonpos (by linarith), abs_of_neg (by linarith)]
          ring
        · have hnlt : ¬(x i : ℕ) < (y i : ℕ) := by omega
          simp only [hnlt, ↓reduceIte]
          have hgtZ : boxToInt y i < boxToInt x i := Nat.cast_lt.mpr hgt
          rw [abs_of_nonneg (by linarith), abs_of_pos (by linarith)]
          ring
      omega
    have hadj : (lrpGraph ω).Adj x x' := hω x x' hstep1
    calc
      (lrpGraph ω).edist x y ≤ (lrpGraph ω).edist x x' + (lrpGraph ω).edist x' y :=
        SimpleGraph.edist_triangle
      _ ≤ 1 + (m : ℕ∞) := by
        rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj, ← hdist']
        exact add_le_add le_rfl (ih x' hdist')
      _ = (boxL1Dist x y : ℕ∞) := by rw [hn, Nat.cast_add, Nat.cast_one, add_comm]

/-- Under `HasAllNearestNeighbors ω`, the `ℕ`-valued graph distance in `lrpGraph ω` is at most
`boxL1Dist x y`. -/
theorem HasAllNearestNeighbors.dist_le_boxL1Dist {d N : ℕ} {ω : LRPConfig d N}
    (hω : HasAllNearestNeighbors ω) (x y : BoxVertex d N) :
    (lrpGraph ω).dist x y ≤ boxL1Dist x y :=
  ENat.toNat_le_of_le_natCast (hω.edist_le_boxL1Dist x y)

/-- Under `HasAllNearestNeighbors ω`, the open graph `lrpGraph ω` on $[N]^d$ is connected. -/
theorem HasAllNearestNeighbors.connected {d N : ℕ} {ω : LRPConfig d N}
    (hω : HasAllNearestNeighbors ω) :
    (lrpGraph ω).Connected where
  preconnected x y := SimpleGraph.reachable_of_edist_ne_top <|
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hω.edist_le_boxL1Dist x y)
  nonempty := ⟨fun _ ↦ 0⟩

/-- Under `HasAllNearestNeighbors ω`, the extended diameter of `lrpGraph ω` is at most $d N$. -/
theorem HasAllNearestNeighbors.ediam_le {d N : ℕ} {ω : LRPConfig d N}
    (hω : HasAllNearestNeighbors ω) :
    (lrpGraph ω).ediam ≤ ((d * N : ℕ) : ℕ∞) :=
  SimpleGraph.ediam_le_of_edist_le fun x y ↦
    (hω.edist_le_boxL1Dist x y).trans (Nat.cast_le.mpr (boxL1Dist_le x y))

/-- Under `HasAllNearestNeighbors ω`, the extended diameter of `lrpGraph ω` is finite (`≠ ⊤`). -/
theorem HasAllNearestNeighbors.ediam_ne_top {d N : ℕ} {ω : LRPConfig d N}
    (hω : HasAllNearestNeighbors ω) :
    (lrpGraph ω).ediam ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top _) hω.ediam_le

/-- Under `HasAllNearestNeighbors ω`, the `ℕ`-valued diameter of `lrpGraph ω` is at most $d N$. -/
theorem HasAllNearestNeighbors.diam_le {d N : ℕ} {ω : LRPConfig d N}
    (hω : HasAllNearestNeighbors ω) :
    (lrpGraph ω).diam ≤ d * N :=
  ENat.toNat_le_of_le_natCast hω.ediam_le

/-- Every configuration $\omega$ with nonzero singleton mass under `lrpMeasure d N β hβ` contains
all $\ell_1$ nearest-neighbor edges. -/
theorem hasAllNearestNeighbors_of_lrpMeasure_singleton_ne_zero {d N : ℕ} {β : ℝ} (hβ : 0 < β)
    {ω : LRPConfig d N} (hω : lrpMeasure d N β hβ {ω} ≠ 0) :
    HasAllNearestNeighbors ω := by
  intro x y h1
  have hne : x ≠ y := by rintro rfl; simp at h1
  have he : s(x, y) ∈ (⊤ : SimpleGraph (BoxVertex d N)).edgeSet := mem_top_edgeSet_iff.mpr hne
  let e : BoxEdge d N := ⟨s(x, y), he⟩
  refine ⟨hne, ?_⟩
  cases hval : ω e with
  | true => rfl
  | false =>
    exfalso; apply hω
    have hnull : lrpMeasure d N β hβ {ω' : LRPConfig d N | ω' e = false} = 0 := by
      rw [lrpMeasure_def,
        ProbabilityTheory.bernoulliProdMeasure_eval_false (lrpEdgeProb d N β hβ) e,
        lrpEdgeProb_eq_one_of_boxL1Dist_eq_one hβ he h1]
      simp
    exact measure_mono_null (fun ω' hω' ↦ (Set.mem_singleton_iff.mp hω').symm ▸ hval) hnull

/-- Under `lrpMeasure d N β hβ`, `{ω | HasAllNearestNeighbors ω}` has `ℝ≥0∞` measure $1$. -/
theorem lrpMeasure_hasAllNearestNeighbors_eq_one (d N : ℕ) (β : ℝ) (hβ : 0 < β) :
    lrpMeasure d N β hβ {ω : LRPConfig d N | HasAllNearestNeighbors ω} = 1 := by
  have hcompl : lrpMeasure d N β hβ {ω : LRPConfig d N | HasAllNearestNeighbors ω}ᶜ = 0 := by
    have hsub : {ω : LRPConfig d N | HasAllNearestNeighbors ω}ᶜ =
        ⋃ ω ∈ {ω : LRPConfig d N | ¬HasAllNearestNeighbors ω}, ({ω} : Set (LRPConfig d N)) := by
      ext ω; simp
    rw [hsub, measure_biUnion_null_iff (Set.to_countable _)]
    intro ω hω
    by_contra hne
    exact hω (hasAllNearestNeighbors_of_lrpMeasure_singleton_ne_zero hβ hne)
  exact (prob_compl_eq_zero_iff (Set.to_countable _).measurableSet).mp hcompl

/-- Under `lrpMeasure d N β hβ`, `{ω | HasAllNearestNeighbors ω}` has real probability $1$. -/
theorem lrpMeasure_real_hasAllNearestNeighbors_eq_one (d N : ℕ) (β : ℝ) (hβ : 0 < β) :
    (lrpMeasure d N β hβ).real {ω : LRPConfig d N | HasAllNearestNeighbors ω} = 1 := by
  rw [measureReal_def, lrpMeasure_hasAllNearestNeighbors_eq_one, ENNReal.toReal_one]

/-- Almost every configuration under `lrpMeasure d N β hβ` satisfies `HasAllNearestNeighbors`. -/
theorem ae_hasAllNearestNeighbors (d N : ℕ) (β : ℝ) (hβ : 0 < β) :
    ∀ᵐ ω ∂lrpMeasure d N β hβ, HasAllNearestNeighbors ω := by
  rw [ae_iff]
  exact (prob_compl_eq_zero_iff (Set.to_countable _).measurableSet).mpr
    (lrpMeasure_hasAllNearestNeighbors_eq_one d N β hβ)

end NearestNeighborsAndConnectivity

/-! ### Graph balls, $m$-step expansions, boundary shells, and the `ballProcess` state chain -/

section BallExpansionAndProcess

/-- Closed graph-metric ball $B_m(x) = \{y \in [N]^d \mid d_{G(\omega)}(x, y) \le m\}$ of radius
$m \in \mathbb{N}$ centered at $x$ in `lrpGraph ω`, defined via `SimpleGraph.edist` so unreachable
vertices have distance $\infty$. -/
noncomputable def graphBall {d N : ℕ} (ω : LRPConfig d N) (m : ℕ) (x : BoxVertex d N) :
    Finset (BoxVertex d N) :=
  @Finset.filter (BoxVertex d N) (fun y ↦ (lrpGraph ω).edist x y ≤ (m : ℕ∞))
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `graphBall`. -/
lemma graphBall_def {d N : ℕ} (ω : LRPConfig d N) (m : ℕ) (x : BoxVertex d N) :
    graphBall ω m x =
      @Finset.filter (BoxVertex d N) (fun y ↦ (lrpGraph ω).edist x y ≤ (m : ℕ∞))
        (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
lemma mem_graphBall {d N : ℕ} {ω : LRPConfig d N} {m : ℕ} {x y : BoxVertex d N} :
    y ∈ graphBall ω m x ↔ (lrpGraph ω).edist x y ≤ (m : ℕ∞) := by
  rw [graphBall_def]
  exact (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ y).trans
    (and_iff_right (Finset.mem_univ y))

/-- When `lrpGraph ω` is connected, membership in `graphBall ω m x` coincides with
`(lrpGraph ω).dist x y ≤ m`. -/
lemma mem_graphBall_iff_dist_le {d N : ℕ} {ω : LRPConfig d N}
    (hconn : (lrpGraph ω).Connected) {m : ℕ} {x y : BoxVertex d N} :
    y ∈ graphBall ω m x ↔ (lrpGraph ω).dist x y ≤ m := by
  rw [mem_graphBall, ← (hconn x y).coe_dist_eq_edist, Nat.cast_le]

/-- Every vertex $x$ belongs to its own graph ball `graphBall ω m x`. -/
lemma self_mem_graphBall {d N : ℕ} (ω : LRPConfig d N) (m : ℕ) (x : BoxVertex d N) :
    x ∈ graphBall ω m x := by
  simp

/-- The radius-$0$ graph ball around $x$ is `{x}`. -/
@[simp]
lemma graphBall_zero {d N : ℕ} (ω : LRPConfig d N) (x : BoxVertex d N) :
    graphBall ω 0 x = {x} := by
  ext y
  rw [mem_graphBall, Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff,
    Finset.mem_singleton, eq_comm]

/-- The $m$-step expansion $B_m(U) = \{y \in [N]^d \mid \exists x \in U,\,
d_{G(\omega)}(x, y) \le m\}$ of $U \subseteq [N]^d$ in `lrpGraph ω`. -/
noncomputable def graphExpansion {d N : ℕ} (ω : LRPConfig d N) (m : ℕ)
    (U : Finset (BoxVertex d N)) : Finset (BoxVertex d N) :=
  @Finset.filter (BoxVertex d N) (fun y ↦ ∃ x ∈ U, (lrpGraph ω).edist x y ≤ (m : ℕ∞))
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `graphExpansion`. -/
lemma graphExpansion_def {d N : ℕ} (ω : LRPConfig d N) (m : ℕ)
    (U : Finset (BoxVertex d N)) :
    graphExpansion ω m U =
      @Finset.filter (BoxVertex d N) (fun y ↦ ∃ x ∈ U, (lrpGraph ω).edist x y ≤ (m : ℕ∞))
        (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
lemma mem_graphExpansion {d N : ℕ} {ω : LRPConfig d N} {m : ℕ}
    {U : Finset (BoxVertex d N)} {y : BoxVertex d N} :
    y ∈ graphExpansion ω m U ↔ ∃ x ∈ U, (lrpGraph ω).edist x y ≤ (m : ℕ∞) := by
  rw [graphExpansion_def]
  exact (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ y).trans
    (and_iff_right (Finset.mem_univ y))

/-- When `lrpGraph ω` is connected, `y ∈ graphExpansion ω m U` holds iff `∃ x ∈ U, dist x y ≤ m`. -/
lemma mem_graphExpansion_iff_dist_le {d N : ℕ} {ω : LRPConfig d N}
    (hconn : (lrpGraph ω).Connected) {m : ℕ} {U : Finset (BoxVertex d N)}
    {y : BoxVertex d N} :
    y ∈ graphExpansion ω m U ↔ ∃ x ∈ U, (lrpGraph ω).dist x y ≤ m := by
  rw [mem_graphExpansion]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  rw [← (hconn x y).coe_dist_eq_edist, Nat.cast_le]

@[simp]
lemma graphExpansion_singleton {d N : ℕ} (ω : LRPConfig d N) (m : ℕ) (x : BoxVertex d N) :
    graphExpansion ω m {x} = graphBall ω m x := by
  ext y; simp

/-- `graphExpansion ω m U` equals the union of `graphBall ω m x` over $x \in U$. -/
lemma graphExpansion_eq_biUnion_graphBall {d N : ℕ} (ω : LRPConfig d N) (m : ℕ)
    (U : Finset (BoxVertex d N)) :
    graphExpansion ω m U = U.biUnion (graphBall ω m) := by
  ext y; simp

/-- At $m = 0$, the $0$-step expansion $B_0(U)$ equals $U$. -/
@[simp, grind =]
theorem graphExpansion_zero {d N : ℕ} (ω : LRPConfig d N) (U : Finset (BoxVertex d N)) :
    graphExpansion ω 0 U = U := by
  ext y
  simp only [mem_graphExpansion, Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨y, hy, rfl⟩⟩

/-- Monotonicity of `graphExpansion` in the step radius $m$. -/
lemma graphExpansion_mono {d N : ℕ} (ω : LRPConfig d N) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (U : Finset (BoxVertex d N)) :
    graphExpansion ω m₁ U ⊆ graphExpansion ω m₂ U := fun _ hy ↦
  let ⟨x, hx, hdist⟩ := mem_graphExpansion.mp hy
  mem_graphExpansion.mpr ⟨x, hx, hdist.trans (Nat.cast_le.mpr hm)⟩

/-- Every initial set $U$ is contained in `graphExpansion ω m U` for all $m$. -/
lemma subset_graphExpansion {d N : ℕ} (ω : LRPConfig d N) (m : ℕ)
    (U : Finset (BoxVertex d N)) :
    U ⊆ graphExpansion ω m U := by
  simpa only [graphExpansion_zero] using graphExpansion_mono ω (Nat.zero_le m) U

/-- The $m$-step boundary shell $\partial B_m(U) = B_m(U) \setminus B_{m-1}(U)$ of
$U \subseteq [N]^d$ in `lrpGraph ω`, with $B_{-1}(U) = \emptyset$ so $\partial B_0(U) = B_0(U)$. -/
noncomputable def graphBoundary {d N : ℕ} (ω : LRPConfig d N) (m : ℕ)
    (U : Finset (BoxVertex d N)) : Finset (BoxVertex d N) :=
  match m with
  | 0 => graphExpansion ω 0 U
  | k + 1 => graphExpansion ω (k + 1) U \ graphExpansion ω k U

/-- Definitional pattern-matching unfolding of `graphBoundary`. -/
lemma graphBoundary_def {d N : ℕ} (ω : LRPConfig d N) (m : ℕ)
    (U : Finset (BoxVertex d N)) :
    graphBoundary ω m U =
      match m with
      | 0 => graphExpansion ω 0 U
      | k + 1 => graphExpansion ω (k + 1) U \ graphExpansion ω k U := by
  cases m <;> rfl

/-- At $m = 0$, the boundary shell $\partial B_0(U)$ equals $U$. -/
@[simp, grind =]
theorem graphBoundary_zero {d N : ℕ} (ω : LRPConfig d N) (U : Finset (BoxVertex d N)) :
    graphBoundary ω 0 U = U := by
  rw [graphBoundary, graphExpansion_zero]

/-- For $m + 1$, `graphBoundary ω (m + 1) U` is definitionally `B_{m+1}(U) \ B_m(U)`. -/
lemma graphBoundary_succ_eq_sdiff {d N : ℕ} (ω : LRPConfig d N) (m : ℕ)
    (U : Finset (BoxVertex d N)) :
    graphBoundary ω (m + 1) U = graphExpansion ω (m + 1) U \ graphExpansion ω m U := rfl

/-- Every boundary shell $\partial B_m(U)$ is a subset of $B_m(U)$. -/
lemma graphBoundary_subset_graphExpansion {d N : ℕ} (ω : LRPConfig d N) (m : ℕ)
    (U : Finset (BoxVertex d N)) :
    graphBoundary ω m U ⊆ graphExpansion ω m U := by
  cases m with
  | zero => exact Finset.Subset.refl _
  | succ _ => exact Finset.sdiff_subset

/-- Shell union identity $B_{m+1}(U) = B_m(U) \cup \partial B_{m+1}(U)$. -/
theorem graphExpansion_succ_eq_union_graphBoundary {d N : ℕ} (ω : LRPConfig d N) (m : ℕ)
    (U : Finset (BoxVertex d N)) :
    graphExpansion ω (m + 1) U = graphExpansion ω m U ∪ graphBoundary ω (m + 1) U :=
  (Finset.union_sdiff_of_subset (graphExpansion_mono ω (Nat.le_succ m) U)).symm

/-- Successive boundary shells $(\partial B_i(U))_{i \in \mathbb{N}}$ are pairwise disjoint. -/
lemma pairwiseDisjoint_graphBoundary {d N : ℕ} (ω : LRPConfig d N)
    (U : Finset (BoxVertex d N)) :
    Pairwise fun i j : ℕ ↦ Disjoint (graphBoundary ω i U) (graphBoundary ω j U) := by
  have hlt : ∀ {i j : ℕ}, i < j → Disjoint (graphBoundary ω i U) (graphBoundary ω j U) := by
    intro i j hij
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 1 := ⟨j - 1, by omega⟩
    exact Finset.disjoint_left.mpr fun x hxi hxj ↦ (Finset.mem_sdiff.mp hxj).2
      (graphExpansion_mono ω (by omega : i ≤ k) U (graphBoundary_subset_graphExpansion ω i U hxi))
  intro i j hij
  rcases lt_trichotomy i j with h | rfl | h
  · exact hlt h
  · exact absurd rfl hij
  · exact (hlt h).symm

/-- The expansion $B_m(U)$ decomposes as the disjoint union $\bigcup_{i=0}^m \partial B_i(U)$. -/
lemma biUnion_range_succ_graphBoundary {d N : ℕ} (ω : LRPConfig d N) (m : ℕ)
    (U : Finset (BoxVertex d N)) :
    (Finset.range (m + 1)).biUnion (fun i ↦ graphBoundary ω i U) = graphExpansion ω m U := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ih, Finset.union_comm,
      ← graphExpansion_succ_eq_union_graphBoundary]

/-- Shell cardinality decomposition $|B_m(U)| = \sum_{i=0}^m |\partial B_i(U)|$. -/
theorem card_graphExpansion_eq_sum_card_graphBoundary {d N : ℕ} (ω : LRPConfig d N) (m : ℕ)
    (U : Finset (BoxVertex d N)) :
    (graphExpansion ω m U).card =
      ∑ i ∈ Finset.range (m + 1), (graphBoundary ω i U).card := by
  rw [← biUnion_range_succ_graphBoundary, Finset.card_biUnion]
  exact fun _ _ _ _ hij ↦ pairwiseDisjoint_graphBoundary ω U hij

/-- State space $\mathbf{S}$ of the iterative ball-expansion process on $[N]^d$, consisting of pairs
`(explored, boundary)` of disjoint vertex subsets of `BoxVertex d N`. -/
@[ext]
structure DisjointState (d N : ℕ) where
  /-- Previously explored interior vertices $B_{m-1}(U) \subseteq [N]^d$. -/
  explored : Finset (BoxVertex d N)
  /-- Active frontier shell $\partial B_m(U) \subseteq [N]^d$. -/
  boundary : Finset (BoxVertex d N)
  /-- Disjointness of `explored` and `boundary`. -/
  disjoint : Disjoint explored boundary
  deriving DecidableEq

/-- `DisjointState d N` is finite, inheriting `Fintype` from pairs of disjoint finsets in
`BoxVertex d N`. -/
instance instFintypeDisjointState (d N : ℕ) : Fintype (DisjointState d N) :=
  Fintype.ofEquiv
    {p : Finset (BoxVertex d N) × Finset (BoxVertex d N) // Disjoint p.1 p.2}
    { toFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun s ↦ ⟨(s.explored, s.boundary), s.disjoint⟩
      left_inv := fun p ↦ by rcases p with ⟨⟨_, _⟩, _⟩; rfl
      right_inv := fun s ↦ by cases s; rfl }

/-- The $m$-step ball-expansion process $\mathbf{B}_m(U) = (B_{m-1}(U), \partial B_m(U))$ in
`DisjointState d N` (started at $\mathbf{B}_0(U) = (\emptyset, U)$). -/
noncomputable def ballProcess {d N : ℕ} (ω : LRPConfig d N) (m : ℕ)
    (U : Finset (BoxVertex d N)) : DisjointState d N :=
  match m with
  | 0 => ⟨∅, graphBoundary ω 0 U, by exact Finset.disjoint_empty_left _⟩
  | k + 1 => ⟨graphExpansion ω k U, graphBoundary ω (k + 1) U, by exact Finset.disjoint_sdiff⟩

/-- Definitional pattern-matching unfolding of `ballProcess`. -/
lemma ballProcess_def {d N : ℕ} (ω : LRPConfig d N) (m : ℕ)
    (U : Finset (BoxVertex d N)) :
    ballProcess ω m U =
      match m with
      | 0 => ⟨∅, graphBoundary ω 0 U, Finset.disjoint_empty_left _⟩
      | k + 1 => ⟨graphExpansion ω k U, graphBoundary ω (k + 1) U, Finset.disjoint_sdiff⟩ := by
  cases m <;> rfl

@[simp]
lemma ballProcess_zero {d N : ℕ} (ω : LRPConfig d N) (U : Finset (BoxVertex d N)) :
    ballProcess ω 0 U = ⟨∅, U, Finset.disjoint_empty_left U⟩ := by
  ext <;> simp [ballProcess]

@[simp]
lemma ballProcess_succ {d N : ℕ} (ω : LRPConfig d N) (m : ℕ)
    (U : Finset (BoxVertex d N)) :
    ballProcess ω (m + 1) U =
      ⟨graphExpansion ω m U, graphBoundary ω (m + 1) U, Finset.disjoint_sdiff⟩ := rfl

@[simp]
lemma ballProcess_boundary {d N : ℕ} (ω : LRPConfig d N) (m : ℕ)
    (U : Finset (BoxVertex d N)) :
    (ballProcess ω m U).boundary = graphBoundary ω m U := by
  cases m <;> rfl

/-- Iterative union identity $B_m(U) = B_{m-1}(U) \cup \partial B_m(U)$ expressed via
`ballProcess`. -/
theorem explored_union_boundary_ballProcess {d N : ℕ} (ω : LRPConfig d N) (m : ℕ)
    (U : Finset (BoxVertex d N)) :
    (ballProcess ω m U).explored ∪ (ballProcess ω m U).boundary = graphExpansion ω m U := by
  cases m with
  | zero => simp
  | succ k => exact (graphExpansion_succ_eq_union_graphBoundary ω k U).symm

private lemma mem_graphExpansion_succ_of_adj {d N : ℕ} {ω : LRPConfig d N} {k : ℕ}
    {U : Finset (BoxVertex d N)} {x y : BoxVertex d N}
    (hx : x ∈ graphExpansion ω k U) (hadj : (lrpGraph ω).Adj x y) :
    y ∈ graphExpansion ω (k + 1) U := by
  obtain ⟨u, hu, hux⟩ := mem_graphExpansion.mp hx
  refine mem_graphExpansion.mpr ⟨u, hu, ?_⟩
  calc
    (lrpGraph ω).edist u y ≤ (lrpGraph ω).edist u x + (lrpGraph ω).edist x y :=
      SimpleGraph.edist_triangle
    _ ≤ (k : ℕ∞) + 1 := by
      rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
      exact add_le_add hux le_rfl
    _ = ((k + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one]

/-- Iterative boundary shell identity:
$\partial B_{m+1}(U) = \{y \in B_m(U)^c \mid \exists x \in \partial B_m(U),\, x \sim_{\omega} y\}$.
-/
theorem graphBoundary_succ {d N : ℕ} (ω : LRPConfig d N) (m : ℕ)
    (U : Finset (BoxVertex d N)) :
    graphBoundary ω (m + 1) U =
      (graphExpansion ω m U)ᶜ.filter fun y ↦ ∃ x ∈ graphBoundary ω m U, (lrpGraph ω).Adj x y := by
  ext y
  simp only [graphBoundary_succ_eq_sdiff, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_compl]
  refine ⟨fun ⟨hy_succ, hy_not⟩ ↦ ⟨hy_not, ?_⟩,
    fun ⟨hy_not, x, hx_bd, hadj⟩ ↦
      ⟨mem_graphExpansion_succ_of_adj (graphBoundary_subset_graphExpansion ω m U hx_bd) hadj,
        hy_not⟩⟩
  obtain ⟨u, hu, hle⟩ := mem_graphExpansion.mp hy_succ
  have hnot_le : ¬(lrpGraph ω).edist u y ≤ (m : ℕ∞) := fun hm ↦
    hy_not (mem_graphExpansion.mpr ⟨u, hu, hm⟩)
  have heq : (lrpGraph ω).edist u y = ((m + 1 : ℕ) : ℕ∞) := by
    rcases hle.eq_or_lt with heq | hlt
    · exact heq
    · rw [Nat.cast_add, Nat.cast_one, ENat.lt_add_one_iff (ENat.natCast_ne_top m)] at hlt
      exact False.elim (hnot_le hlt)
  obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_eq_coe heq
  have hrev_len : w.reverse.length = m + 1 := by simp [hw]
  cases hrev : w.reverse with
  | nil => rw [hrev] at hrev_len; simp at hrev_len
  | @cons _ x _ hadj q =>
    rw [hrev, SimpleGraph.Walk.length_cons] at hrev_len
    have hux : (lrpGraph ω).edist u x ≤ (m : ℕ∞) :=
      (SimpleGraph.edist_le q.reverse).trans (by simp [show q.length = m by omega])
    have hx_in : x ∈ graphExpansion ω m U := mem_graphExpansion.mpr ⟨u, hu, hux⟩
    refine ⟨x, ?_, hadj.symm⟩
    cases m with
    | zero => exact hx_in
    | succ k =>
      exact Finset.mem_sdiff.mpr ⟨hx_in, fun hxk ↦
        hy_not (mem_graphExpansion_succ_of_adj hxk hadj.symm)⟩

/-- Membership characterization for the $(m+1)$-step boundary shell `graphBoundary ω (m + 1) U`. -/
lemma mem_graphBoundary_succ_iff {d N : ℕ} {ω : LRPConfig d N} {m : ℕ}
    {U : Finset (BoxVertex d N)} {y : BoxVertex d N} :
    y ∈ graphBoundary ω (m + 1) U ↔
      y ∉ graphExpansion ω m U ∧ ∃ x ∈ graphBoundary ω m U, (lrpGraph ω).Adj x y := by
  rw [graphBoundary_succ, Finset.mem_filter, Finset.mem_compl]

/-- Iterative expansion identity:
$B_{m+1}(U) = B_m(U) \cup \{y \in B_m(U)^c \mid \exists x \in \partial B_m(U),\, x \sim_\omega y\}$.
-/
theorem graphExpansion_succ {d N : ℕ} (ω : LRPConfig d N) (m : ℕ)
    (U : Finset (BoxVertex d N)) :
    graphExpansion ω (m + 1) U =
      graphExpansion ω m U ∪
        (graphExpansion ω m U)ᶜ.filter fun y ↦ ∃ x ∈ graphBoundary ω m U, (lrpGraph ω).Adj x y := by
  rw [graphExpansion_succ_eq_union_graphBoundary, graphBoundary_succ]

private lemma exists_boundary_crossing_of_hasAllNearestNeighbors {d N : ℕ} {ω : LRPConfig d N}
    (hω : HasAllNearestNeighbors ω) {m : ℕ} {U : Finset (BoxVertex d N)}
    (hU : U.Nonempty) (hproper : graphExpansion ω m U ≠ Finset.univ) :
    ∃ x ∈ graphBoundary ω m U, ∃ y ∈ graphBoundary ω (m + 1) U, (lrpGraph ω).Adj x y := by
  obtain ⟨u, hu⟩ := hU
  obtain ⟨z, hz⟩ : ∃ z : BoxVertex d N, z ∉ graphExpansion ω m U := by
    by_contra! hall; exact hproper (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨w⟩ := hω.connected u z
  have hwalk : ∀ {a b : BoxVertex d N} (p : (lrpGraph ω).Walk a b),
      a ∈ graphExpansion ω m U → b ∉ graphExpansion ω m U →
        ∃ x ∈ graphBoundary ω m U, ∃ y ∈ graphBoundary ω (m + 1) U, (lrpGraph ω).Adj x y := by
    intro a b p
    induction p with
    | nil => exact fun ha hb ↦ False.elim (hb ha)
    | @cons x y _ hadj _ ih =>
      intro hx hc
      by_cases hy : y ∈ graphExpansion ω m U
      · exact ih hy hc
      · have hx_bd : x ∈ graphBoundary ω m U := by
          cases m with
          | zero => exact hx
          | succ k =>
            exact Finset.mem_sdiff.mpr ⟨hx, fun hxk ↦
              hy (mem_graphExpansion_succ_of_adj hxk hadj)⟩
        exact ⟨x, hx_bd, y, mem_graphBoundary_succ_iff.mpr ⟨hy, x, hx_bd, hadj⟩, hadj⟩
  exact hwalk w (subset_graphExpansion ω m U hu) hz

/-- Under `HasAllNearestNeighbors ω`, if $U$ is nonempty and $B_m(U) \ne [N]^d$, then the active
boundary shell $\partial B_m(U)$ is nonempty. -/
theorem graphBoundary_nonempty_of_hasAllNearestNeighbors {d N : ℕ} {ω : LRPConfig d N}
    (hω : HasAllNearestNeighbors ω) {m : ℕ} {U : Finset (BoxVertex d N)}
    (hU : U.Nonempty) (hproper : graphExpansion ω m U ≠ Finset.univ) :
    (graphBoundary ω m U).Nonempty :=
  let ⟨x, hx, _⟩ := exists_boundary_crossing_of_hasAllNearestNeighbors hω hU hproper
  ⟨x, hx⟩

/-- Under `HasAllNearestNeighbors ω`, if $U$ is nonempty and $B_m(U) \ne [N]^d$, then the next
boundary shell $\partial B_{m+1}(U)$ is also nonempty. -/
theorem graphBoundary_succ_nonempty_of_hasAllNearestNeighbors {d N : ℕ} {ω : LRPConfig d N}
    (hω : HasAllNearestNeighbors ω) {m : ℕ} {U : Finset (BoxVertex d N)}
    (hU : U.Nonempty) (hproper : graphExpansion ω m U ≠ Finset.univ) :
    (graphBoundary ω (m + 1) U).Nonempty :=
  let ⟨_, _, y, hy, _⟩ := exists_boundary_crossing_of_hasAllNearestNeighbors hω hU hproper
  ⟨y, hy⟩

end BallExpansionAndProcess

/-! ### Fresh-edge Markov property and conditional independence of boundary indicators -/

section FreshEdgeMarkovProperty

/-- Fresh crossing edges in `BoxEdge d N` joining a site in `s.boundary` to a site outside
`s.explored ∪ s.boundary`. -/
def crossingEdges {d N : ℕ} (s : DisjointState d N) : Set (BoxEdge d N) :=
  {e : BoxEdge d N | ∃ x ∈ s.boundary, ∃ y ∈ (s.explored ∪ s.boundary)ᶜ, e.1 = s(x, y)}

/-- Definitional unfolding of `crossingEdges`. -/
lemma crossingEdges_def {d N : ℕ} (s : DisjointState d N) :
    crossingEdges s =
      {e : BoxEdge d N | ∃ x ∈ s.boundary, ∃ y ∈ (s.explored ∪ s.boundary)ᶜ, e.1 = s(x, y)} := rfl

@[simp, grind =]
lemma mem_crossingEdges {d N : ℕ} {s : DisjointState d N} {e : BoxEdge d N} :
    e ∈ crossingEdges s ↔
      ∃ x ∈ s.boundary, ∃ y ∈ (s.explored ∪ s.boundary)ᶜ, e.1 = s(x, y) := Iff.rfl

/-- Any site in `s.boundary` is distinct from any site in `(s.explored ∪ s.boundary)ᶜ`. -/
lemma ne_of_mem_boundary_of_mem_compl {d N : ℕ} {s : DisjointState d N}
    {x y : BoxVertex d N} (hx : x ∈ s.boundary) (hy : y ∈ (s.explored ∪ s.boundary)ᶜ) :
    x ≠ y := by
  rintro rfl
  exact Finset.mem_compl.mp hy (Finset.mem_union_right _ hx)

/-- Any pair $(x, y)$ with $x \in s.\mathrm{boundary}$ and $y \in (s.\mathrm{explored} \cup
s.\mathrm{boundary})^c$ forms a valid edge in `(⊤ : SimpleGraph (BoxVertex d N)).edgeSet`. -/
lemma mem_edgeSet_top_of_mem_boundary_of_mem_compl {d N : ℕ} {s : DisjointState d N}
    {x y : BoxVertex d N} (hx : x ∈ s.boundary) (hy : y ∈ (s.explored ∪ s.boundary)ᶜ) :
    s(x, y) ∈ (⊤ : SimpleGraph (BoxVertex d N)).edgeSet :=
  mem_top_edgeSet_iff.mpr (ne_of_mem_boundary_of_mem_compl hx hy)

/-- The unordered edge `s(x, y)` between $x \in s.\mathrm{boundary}$ and
$y \in (s.\mathrm{explored} \cup s.\mathrm{boundary})^c$ belongs to `crossingEdges s`. -/
lemma mk_mem_crossingEdges {d N : ℕ} {s : DisjointState d N} {x y : BoxVertex d N}
    (hx : x ∈ s.boundary) (hy : y ∈ (s.explored ∪ s.boundary)ᶜ) :
    (⟨s(x, y), mem_edgeSet_top_of_mem_boundary_of_mem_compl hx hy⟩ : BoxEdge d N) ∈
      crossingEdges s :=
  ⟨x, hx, y, hy, rfl⟩

private lemma notMem_crossingEdges_of_both_mem_union {d N : ℕ} {s : DisjointState d N}
    {a b : BoxVertex d N} (ha : a ∈ s.explored ∪ s.boundary)
    (hb : b ∈ s.explored ∪ s.boundary) (hab : a ≠ b) :
    (⟨s(a, b), mem_top_edgeSet_iff.mpr hab⟩ : BoxEdge d N) ∉ crossingEdges s := by
  rintro ⟨x, _, y, hy, heq⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Finset.mem_compl.mp hy hb
  · exact Finset.mem_compl.mp hy ha

private lemma notMem_crossingEdges_of_mem_explored {d N : ℕ} {s : DisjointState d N}
    {z y : BoxVertex d N} (hz : z ∈ s.explored) (hzy : z ≠ y) :
    (⟨s(z, y), mem_top_edgeSet_iff.mpr hzy⟩ : BoxEdge d N) ∉ crossingEdges s := by
  rintro ⟨x, hx, w, hw, heq⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Finset.disjoint_left.mp s.disjoint hz hx
  · exact Finset.mem_compl.mp hw (Finset.mem_union_left _ hz)

private lemma ballProcess_eq_of_eq_on_compl_crossingEdges {d N : ℕ} {m : ℕ}
    {U : Finset (BoxVertex d N)} {s : DisjointState d N} {ω ω' : LRPConfig d N}
    (heq : ∀ e ∉ crossingEdges s, ω e = ω' e) (hω : ballProcess ω m U = s) :
    ballProcess ω' m U = s := by
  cases m with
  | zero => simpa only [ballProcess_zero] using hω
  | succ k =>
    have hexpl : s.explored = graphExpansion ω k U := by rw [← hω]; rfl
    have hunion : s.explored ∪ s.boundary = graphExpansion ω (k + 1) U := by
      rw [← hω]; exact explored_union_boundary_ballProcess ω (k + 1) U
    have hsub : ∀ j ≤ k + 1, graphExpansion ω j U ⊆ graphExpansion ω' j U := by
      intro j hj y hy
      obtain ⟨u, hu, hdist⟩ := mem_graphExpansion.mp hy
      obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top
        (ne_top_of_le_ne_top (ENat.natCast_ne_top j) hdist)
      have hw_len : w.length ≤ j := Nat.cast_le.mp (hw ▸ hdist)
      have hwalk' : ∀ {a b : BoxVertex d N} (p : (lrpGraph ω).Walk a b),
          (lrpGraph ω).edist u a + (p.length : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) →
            (lrpGraph ω').edist a b ≤ (p.length : ℕ∞) := by
        intro a b p
        induction p with
        | nil => intro _; simp
        | @cons a c b hadj q ih =>
          intro hlen
          rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one] at hlen ⊢
          have hua : (lrpGraph ω).edist u a ≤ ((k + 1 : ℕ) : ℕ∞) := le_self_add.trans hlen
          have huc_step : (lrpGraph ω).edist u c ≤ (lrpGraph ω).edist u a + 1 :=
            SimpleGraph.edist_triangle.trans
              (by rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj])
          have huc : (lrpGraph ω).edist u c ≤ ((k + 1 : ℕ) : ℕ∞) :=
            huc_step.trans ((add_le_add le_rfl le_add_self).trans hlen)
          have ha_mem : a ∈ s.explored ∪ s.boundary :=
            hunion.symm ▸ mem_graphExpansion.mpr ⟨u, hu, hua⟩
          have hc_mem : c ∈ s.explored ∪ s.boundary :=
            hunion.symm ▸ mem_graphExpansion.mpr ⟨u, hu, huc⟩
          have hnot_cross := notMem_crossingEdges_of_both_mem_union ha_mem hc_mem hadj.ne
          have hadj' : (lrpGraph ω').Adj a c := by
            rcases hadj with ⟨hne, htrue⟩
            exact ⟨hne, (heq _ hnot_cross).symm.trans htrue⟩
          have hq_bound : (lrpGraph ω).edist u c + (q.length : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) :=
            (add_le_add huc_step le_rfl).trans (by rw [add_assoc, add_comm 1]; exact hlen)
          calc
            (lrpGraph ω').edist a b ≤ (lrpGraph ω').edist a c + (lrpGraph ω').edist c b :=
              SimpleGraph.edist_triangle
            _ ≤ 1 + (q.length : ℕ∞) := by
              rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj']
              exact add_le_add le_rfl (ih hq_bound)
            _ = (q.length : ℕ∞) + 1 := add_comm _ _
      have hw_le : (lrpGraph ω).edist u u + (w.length : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) := by
        rw [SimpleGraph.edist_self, zero_add]
        exact Nat.cast_le.mpr (hw_len.trans hj)
      exact mem_graphExpansion.mpr ⟨u, hu, (hwalk' w hw_le).trans (Nat.cast_le.mpr hw_len)⟩
    have hwalk_rev : ∀ {b v : BoxVertex d N} (q : (lrpGraph ω').Walk b v),
        v ∈ U → q.length ≤ k + 1 → (lrpGraph ω).edist v b ≤ (q.length : ℕ∞) := by
      intro b v q
      induction q with
      | nil => intro _ _; simp
      | @cons b z v hadj' r ih =>
        intro hv hlen
        rw [SimpleGraph.Walk.length_cons] at hlen ⊢
        have hr_le : r.length ≤ k := by omega
        have hvz : (lrpGraph ω).edist v z ≤ (r.length : ℕ∞) := ih hv (by omega)
        have hz_expl : z ∈ s.explored :=
          hexpl.symm ▸ mem_graphExpansion.mpr ⟨v, hv, hvz.trans (Nat.cast_le.mpr hr_le)⟩
        have hnot_cross := notMem_crossingEdges_of_mem_explored hz_expl hadj'.symm.ne
        have hadj : (lrpGraph ω).Adj z b := by
          rcases hadj'.symm with ⟨hne, htrue⟩
          exact ⟨hne, (heq _ hnot_cross).trans htrue⟩
        calc
          (lrpGraph ω).edist v b ≤ (lrpGraph ω).edist v z + (lrpGraph ω).edist z b :=
            SimpleGraph.edist_triangle
          _ ≤ (r.length : ℕ∞) + 1 := by
            rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
            exact add_le_add hvz le_rfl
          _ = ((r.length + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one]
    have hsup : ∀ j ≤ k + 1, graphExpansion ω' j U ⊆ graphExpansion ω j U := by
      intro j hj y hy
      obtain ⟨u, hu, hdist'⟩ := mem_graphExpansion.mp hy
      rw [SimpleGraph.edist_comm] at hdist'
      obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
        (ne_top_of_le_ne_top (ENat.natCast_ne_top j) hdist')
      have hp_len : p.length ≤ j := Nat.cast_le.mp (hp ▸ hdist')
      exact mem_graphExpansion.mpr
        ⟨u, hu, (hwalk_rev p hu (hp_len.trans hj)).trans (Nat.cast_le.mpr hp_len)⟩
    have hEq_k : graphExpansion ω' k U = graphExpansion ω k U :=
      Finset.Subset.antisymm (hsup k (Nat.le_succ k)) (hsub k (Nat.le_succ k))
    have hEq_succ : graphExpansion ω' (k + 1) U = graphExpansion ω (k + 1) U :=
      Finset.Subset.antisymm (hsup (k + 1) le_rfl) (hsub (k + 1) le_rfl)
    rw [← hω]
    ext <;> simp [ballProcess, graphBoundary_succ_eq_sdiff, hEq_k, hEq_succ]

/-- **Fresh-edge locality of `ballProcess`**: for any step $m \in \mathbb{N}$, initial set $U$,
and state $s \in \mathbf{S}$, the event `{ω | ballProcess ω m U = s}` depends only on coordinates
outside `crossingEdges s`. -/
theorem ballProcess_eq_iff_of_eq_on_compl_crossingEdges {d N : ℕ} (m : ℕ)
    (U : Finset (BoxVertex d N)) (s : DisjointState d N) {ω ω' : LRPConfig d N}
    (heq : ∀ e ∉ crossingEdges s, ω e = ω' e) :
    ballProcess ω m U = s ↔ ballProcess ω' m U = s :=
  ⟨ballProcess_eq_of_eq_on_compl_crossingEdges heq,
    ballProcess_eq_of_eq_on_compl_crossingEdges fun e he ↦ (heq e he).symm⟩

/-- The state event `{ω | ballProcess ω m U = s}` is the preimage of a measurable set along the
restriction `(crossingEdges s)ᶜ.domRestrict` to non-crossing edges. -/
theorem exists_preimage_domRestrict_compl_crossingEdges {d N : ℕ} (m : ℕ)
    (U : Finset (BoxVertex d N)) (s : DisjointState d N) :
    ∃ A : Set (((crossingEdges s)ᶜ : Set (BoxEdge d N)) → Bool),
      MeasurableSet A ∧
        {ω : LRPConfig d N | ballProcess ω m U = s} = (crossingEdges s)ᶜ.domRestrict ⁻¹' A := by
  let liftCompl : (((crossingEdges s)ᶜ : Set (BoxEdge d N)) → Bool) → LRPConfig d N :=
    fun z ↦ (ProbabilityTheory.splitSetMeasurableEquiv (crossingEdges s)ᶜ).symm
      (z, fun _ ↦ false)
  let A : Set (((crossingEdges s)ᶜ : Set (BoxEdge d N)) → Bool) :=
    liftCompl ⁻¹' {ω : LRPConfig d N | ballProcess ω m U = s}
  refine ⟨A, (Set.to_countable A).measurableSet, ?_⟩
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, A]
  refine ballProcess_eq_iff_of_eq_on_compl_crossingEdges m U s fun e he ↦ ?_
  have he' : e ∈ (crossingEdges s)ᶜ := he
  simp [liftCompl, he']

/-- The $\sigma$-algebra generated by `{ω | ballProcess ω m U = s}` is independent of the
$\sigma$-algebra of `crossingEdges s` under `lrpMeasure d N β hβ`. -/
theorem indep_ballProcess_eq_crossingEdges {d N : ℕ} {β : ℝ} (hβ : 0 < β) (m : ℕ)
    (U : Finset (BoxVertex d N)) (s : DisjointState d N) :
    ProbabilityTheory.Indep
      (MeasurableSpace.generateFrom {{ω : LRPConfig d N | ballProcess ω m U = s}})
      (MeasurableSpace.comap (crossingEdges s).domRestrict MeasurableSpace.pi)
      (lrpMeasure d N β hβ) := by
  obtain ⟨A, hA, hEq⟩ := exists_preimage_domRestrict_compl_crossingEdges m U s
  have hind := TauCeti.Probability.indep_blockSigma_of_disjoint
    (ProbabilityTheory.iIndepFun_eval_bernoulliProdMeasure (lrpEdgeProb d N β hβ))
    (fun e ↦ measurable_pi_apply e) (disjoint_compl_left (a := crossingEdges s))
  rw [TauCeti.Probability.blockSigma_eq_comap_restrict,
    TauCeti.Probability.blockSigma_eq_comap_restrict, ← lrpMeasure_def] at hind
  exact ProbabilityTheory.indep_of_indep_of_le_left hind
    (MeasurableSpace.generateFrom_singleton_le ⟨A, hA, hEq.symm⟩)

/-- For every measurable event $B$ on `crossingEdges s → Bool`, the state event
`{ω | ballProcess ω m U = s}` and `(crossingEdges s).domRestrict ⁻¹' B` are independent under
`lrpMeasure d N β hβ`. -/
theorem indepSet_ballProcess_eq_preimage_domRestrict_crossingEdges {d N : ℕ} {β : ℝ}
    (hβ : 0 < β) (m : ℕ) (U : Finset (BoxVertex d N)) (s : DisjointState d N)
    {B : Set (crossingEdges s → Bool)} (hB : MeasurableSet B) :
    ProbabilityTheory.IndepSet {ω : LRPConfig d N | ballProcess ω m U = s}
      ((crossingEdges s).domRestrict ⁻¹' B) (lrpMeasure d N β hβ) :=
  (indep_ballProcess_eq_crossingEdges hβ m U s).indepSet_of_measurableSet
    (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _)) ⟨B, hB, rfl⟩

private lemma measurable_domRestrict_crossingEdges {d N : ℕ} (s : DisjointState d N) :
    Measurable ((crossingEdges s).domRestrict : LRPConfig d N → (crossingEdges s → Bool)) :=
  Measurable.of_eval fun e : crossingEdges s ↦ measurable_pi_apply e.1

/-- **Fresh-edge conditional product law**: conditioned on any state event
`{ω | ballProcess ω m U = s}` of nonzero measure, the restriction of $\omega$ to `crossingEdges s`
still has the independent Bernoulli product law with parameters `lrpEdgeProb`. -/
theorem map_domRestrict_crossingEdges_cond {d N : ℕ} {β : ℝ} (hβ : 0 < β) (m : ℕ)
    (U : Finset (BoxVertex d N)) (s : DisjointState d N)
    (hs : lrpMeasure d N β hβ {ω | ballProcess ω m U = s} ≠ 0) :
    ((lrpMeasure d N β hβ)[|{ω | ballProcess ω m U = s}]).map (crossingEdges s).domRestrict =
      ProbabilityTheory.bernoulliProdMeasure
        (fun e : crossingEdges s ↦ lrpEdgeProb d N β hβ e) := by
  set P := lrpMeasure d N β hβ
  set E : Set (LRPConfig d N) := {ω | ballProcess ω m U = s}
  have hE_meas : MeasurableSet E := (Set.to_countable E).measurableSet
  have hdom_meas := measurable_domRestrict_crossingEdges s
  ext B hB
  rw [Measure.map_apply hdom_meas hB, ProbabilityTheory.cond_apply hE_meas,
    (indepSet_ballProcess_eq_preimage_domRestrict_crossingEdges hβ m U s hB).measure_inter_eq_mul,
    ← mul_assoc, ENNReal.inv_mul_cancel hs (measure_ne_top P E), one_mul,
    ← Measure.map_apply hdom_meas hB, lrpMeasure_def,
    ProbabilityTheory.map_domRestrict_bernoulliProdMeasure]

/-- Pointwise decomposition of $|\partial B_{m+1}(U)|$ on `{ω | ballProcess ω m U = s}` into the
sum of attachment indicators over exterior sites $y \in (s.\mathrm{explored} \cup
s.\mathrm{boundary})^c$. -/
theorem card_graphBoundary_succ_eq_sum_indicator_of_ballProcess_eq {d N : ℕ}
    {ω : LRPConfig d N} {m : ℕ} {U : Finset (BoxVertex d N)} {s : DisjointState d N}
    (h : ballProcess ω m U = s) :
    ((graphBoundary ω (m + 1) U).card : ℝ) =
      ∑ y ∈ (s.explored ∪ s.boundary)ᶜ,
        if (∃ x ∈ s.boundary, (lrpGraph ω).Adj x y) then (1 : ℝ) else 0 := by
  have hexp : graphExpansion ω m U = s.explored ∪ s.boundary := by
    rw [← h]; exact (explored_union_boundary_ballProcess ω m U).symm
  have hbd : graphBoundary ω m U = s.boundary := by rw [← h, ballProcess_boundary]
  rw [graphBoundary_succ, hexp, hbd, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs <;> simp

private noncomputable def crossingEdgesEquiv {d N : ℕ} (s : DisjointState d N) :
    (↥((s.explored ∪ s.boundary)ᶜ) × ↥s.boundary) ≃ crossingEdges s := by
  classical
  refine Equiv.ofBijective
    (fun p ↦ ⟨⟨s(p.2.1, p.1.1), mem_edgeSet_top_of_mem_boundary_of_mem_compl p.2.2 p.1.2⟩,
      mk_mem_crossingEdges p.2.2 p.1.2⟩) ⟨?_, ?_⟩
  · rintro ⟨⟨y₁, hy₁⟩, ⟨x₁, hx₁⟩⟩ ⟨⟨y₂, hy₂⟩, ⟨x₂, hx₂⟩⟩ hEq
    have hsym : s(x₁, y₁) = s(x₂, y₂) := congr_arg (fun z : crossingEdges s ↦ z.1.1) hEq
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact False.elim (Finset.mem_compl.mp hy₂ (Finset.mem_union_right _ hx₁))
  · rintro ⟨⟨e, he⟩, ⟨x, hx, y, hy, heq⟩⟩
    change e = s(x, y) at heq
    subst heq
    exact ⟨(⟨y, hy⟩, ⟨x, hx⟩), rfl⟩

private lemma crossingEdgesEquiv_val {d N : ℕ} (s : DisjointState d N)
    (y : ↥((s.explored ∪ s.boundary)ᶜ)) (x : ↥s.boundary) :
    ((crossingEdgesEquiv s (y, x)).1 : BoxEdge d N) =
      ⟨s(x.1, y.1), mem_edgeSet_top_of_mem_boundary_of_mem_compl x.2 y.2⟩ := rfl

private def sliceMap {d N : ℕ} (s : DisjointState d N) (ω : LRPConfig d N)
    (y : ↥((s.explored ∪ s.boundary)ᶜ)) (x : ↥s.boundary) : Bool :=
  ω ⟨s(x.1, y.1), mem_edgeSet_top_of_mem_boundary_of_mem_compl x.2 y.2⟩

private lemma measurable_sliceMap {d N : ℕ} (s : DisjointState d N) :
    Measurable (sliceMap s) :=
  Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ measurable_pi_apply _

private noncomputable abbrev crossingMeasure {d N : ℕ} {β : ℝ} (hβ : 0 < β)
    (s : DisjointState d N) (y : ↥((s.explored ∪ s.boundary)ᶜ)) : Measure (↥s.boundary → Bool) :=
  ProbabilityTheory.bernoulliProdMeasure fun x : ↥s.boundary ↦
    lrpEdgeProb d N β hβ ⟨s(x.1, y.1), mem_edgeSet_top_of_mem_boundary_of_mem_compl x.2 y.2⟩

private lemma map_sliceMap_crossingEdges_cond {d N : ℕ} {β : ℝ} (hβ : 0 < β) (m : ℕ)
    (U : Finset (BoxVertex d N)) (s : DisjointState d N)
    (hs : lrpMeasure d N β hβ {ω | ballProcess ω m U = s} ≠ 0) :
    ((lrpMeasure d N β hβ)[|{ω | ballProcess ω m U = s}]).map (sliceMap s) =
      Measure.pi (crossingMeasure hβ s) := by
  let κ := ↥((s.explored ∪ s.boundary)ᶜ)
  let B := ↥s.boundary
  let ψ : (crossingEdges s → Bool) ≃ (κ → B → Bool) :=
    (Equiv.arrowCongr (crossingEdgesEquiv s).symm (Equiv.refl Bool)).trans (Equiv.curry κ B Bool)
  have hslice_comp : sliceMap s = ψ ∘ (crossingEdges s).domRestrict := by ext; rfl
  have hψ_meas : Measurable ψ := Measurable.of_eval fun y ↦ Measurable.of_eval fun x ↦
    measurable_pi_apply (crossingEdgesEquiv s (y, x))
  rw [hslice_comp, ← Measure.map_map hψ_meas (measurable_domRestrict_crossingEdges s),
    map_domRestrict_crossingEdges_cond hβ m U s hs]
  classical
  let _ : Fintype (crossingEdges s) := Fintype.ofFinite (crossingEdges s)
  let _ : Fintype (κ → B → Bool) := Fintype.ofFinite (κ → B → Bool)
  have hmeas_all : ∀ S : Set (κ → B → Bool), MeasurableSet S :=
    fun S ↦ (Set.to_countable S).measurableSet
  ext A _
  have hU_eq : A = ⋃ w ∈ A.toFinset, ({w} : Set (κ → B → Bool)) := by ext; simp
  rw [hU_eq, measure_biUnion_finset
      (fun w _ w' _ hne ↦ Set.disjoint_singleton.mpr hne) (fun _ _ ↦ hmeas_all _),
    measure_biUnion_finset
      (fun w _ w' _ hne ↦ Set.disjoint_singleton.mpr hne) (fun _ _ ↦ hmeas_all _)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Measure.map_apply hψ_meas (hmeas_all _),
    show ψ ⁻¹' ({w} : Set (κ → B → Bool)) = {ψ.symm w} by ext; simp [Equiv.eq_symm_apply],
    ProbabilityTheory.bernoulliProdMeasure_singleton,
    show ({w} : Set (κ → B → Bool)) = Set.univ.pi (fun y : κ ↦ {w y}) by ext; simp [funext_iff],
    Measure.pi_pi]
  simp_rw [crossingMeasure, ProbabilityTheory.bernoulliProdMeasure_singleton]
  rw [← (crossingEdgesEquiv s).prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun y _ ↦ Finset.prod_congr rfl fun x _ ↦ ?_
  have heval : ψ.symm w (crossingEdgesEquiv s (y, x)) = w y x := by
    change (ψ (ψ.symm w)) y x = w y x; rw [ψ.apply_symm_apply]
  rw [heval, crossingEdgesEquiv_val]

/-- **Conditional mutual independence of next-shell attachment indicators**: under
`μ := (lrpMeasure d N β hβ)[|{ω | ballProcess ω m U = s}]` (assuming nonzero state probability),
the indicators `fun ω ↦ if (∃ x ∈ s.boundary, (lrpGraph ω).Adj x y) then (1 : ℝ) else 0` indexed by
exterior sites $y \in (s.\mathrm{explored} \cup s.\mathrm{boundary})^c$ are mutually independent. -/
theorem iIndepFun_boundaryAdjIndicator_cond {d N : ℕ} {β : ℝ} (hβ : 0 < β) (m : ℕ)
    (U : Finset (BoxVertex d N)) (s : DisjointState d N)
    (hs : lrpMeasure d N β hβ {ω | ballProcess ω m U = s} ≠ 0) :
    ProbabilityTheory.iIndepFun
      (fun (y : ↥((s.explored ∪ s.boundary)ᶜ)) (ω : LRPConfig d N) ↦
        if (∃ x ∈ s.boundary, (lrpGraph ω).Adj x y.1) then (1 : ℝ) else 0)
      ((lrpMeasure d N β hβ)[|{ω | ballProcess ω m U = s}]) := by
  set μ := (lrpMeasure d N β hβ)[|{ω | ballProcess ω m U = s}]
  let κ := ↥((s.explored ∪ s.boundary)ᶜ)
  let B := ↥s.boundary
  let g : κ → (B → Bool) → ℝ := fun _ u ↦ if (∃ x : B, u x = true) then (1 : ℝ) else 0
  have hg_meas : ∀ y : κ, Measurable (g y) := fun y ↦ measurable_of_countable (g y)
  have hmap := map_sliceMap_crossingEdges_cond hβ m U s hs
  have hind_pi : ProbabilityTheory.iIndepFun (fun y (w : κ → B → Bool) ↦ g y (w y))
      (Measure.pi (crossingMeasure hβ s)) :=
    ProbabilityTheory.iIndepFun_pi fun y ↦ (hg_meas y).aemeasurable
  have heq_ind :
      (fun (y : κ) (ω : LRPConfig d N) ↦
        if (∃ x ∈ s.boundary, (lrpGraph ω).Adj x y.1) then (1 : ℝ) else 0) =
      fun y ω ↦ g y (sliceMap s ω y) := by
    ext y ω
    have hiff : (∃ x ∈ s.boundary, (lrpGraph ω).Adj x y.1) ↔ ∃ x : B, sliceMap s ω y x = true :=
      ⟨fun ⟨x, hx, _, htrue⟩ ↦ ⟨⟨x, hx⟩, htrue⟩,
        fun ⟨⟨x, hx⟩, htrue⟩ ↦ ⟨x, hx, ne_of_mem_boundary_of_mem_compl hx y.2, htrue⟩⟩
    simp only [g, hiff]
  rw [heq_ind, ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hmeas_pre : ∀ i ∈ S, MeasurableSet ((fun w : κ → B → Bool ↦ g i (w i)) ⁻¹' sets i) :=
    fun i hi ↦ ((hg_meas i).comp (measurable_pi_apply i)) (hsets i hi)
  have hinter_meas : MeasurableSet (⋂ i ∈ S, (fun w : κ → B → Bool ↦ g i (w i)) ⁻¹' sets i) :=
    MeasurableSet.biInter S.countable_toSet hmeas_pre
  have hinter_eq :
      (⋂ i ∈ S, (fun ω ↦ g i (sliceMap s ω i)) ⁻¹' sets i) =
        sliceMap s ⁻¹' (⋂ i ∈ S, (fun w : κ → B → Bool ↦ g i (w i)) ⁻¹' sets i) := by
    ext; simp
  rw [hinter_eq, ← Measure.map_apply (measurable_sliceMap s) hinter_meas,
    hmap, hind_pi.measure_inter_preimage_eq_mul S hsets]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [← hmap, Measure.map_apply (measurable_sliceMap s) (hmeas_pre i hi)]
  rfl

/-- Conditional probability under `μ := (lrpMeasure d N β hβ)[|{ω | ballProcess ω m U = s}]` that
an exterior site $y \notin s.\mathrm{explored} \cup s.\mathrm{boundary}$ attaches to `s.boundary`.
-/
theorem cond_real_exists_boundary_adj {d N : ℕ} {β : ℝ} (hβ : 0 < β) (m : ℕ)
    (U : Finset (BoxVertex d N)) (s : DisjointState d N)
    (hs : lrpMeasure d N β hβ {ω | ballProcess ω m U = s} ≠ 0)
    {y : BoxVertex d N} (hy : y ∈ (s.explored ∪ s.boundary)ᶜ) :
    ((lrpMeasure d N β hβ)[|{ω | ballProcess ω m U = s}]).real
        {ω : LRPConfig d N | ∃ x ∈ s.boundary, (lrpGraph ω).Adj x y} =
      1 - ∏ x ∈ s.boundary.attach,
        (1 - (lrpEdgeProb d N β hβ
          ⟨s(x.1, y), mem_edgeSet_top_of_mem_boundary_of_mem_compl x.2 hy⟩ : ℝ)) := by
  set μ := (lrpMeasure d N β hβ)[|{ω | ballProcess ω m U = s}]
  have _ : IsProbabilityMeasure μ := ProbabilityTheory.cond_isProbabilityMeasure hs
  let yκ : ↥((s.explored ∪ s.boundary)ᶜ) := ⟨y, hy⟩
  have hmapY : μ.map (fun ω ↦ sliceMap s ω yκ) = crossingMeasure hβ s yκ := by
    change μ.map ((fun w ↦ w yκ) ∘ sliceMap s) = _
    rw [← Measure.map_map (measurable_pi_apply yκ) (measurable_sliceMap s),
      map_sliceMap_crossingEdges_cond hβ m U s hs,
      (MeasureTheory.measurePreserving_eval (crossingMeasure hβ s) yκ).map_eq]
  let ev : Set (LRPConfig d N) := {ω | ∃ x ∈ s.boundary, (lrpGraph ω).Adj x y}
  have hcompl_eq : evᶜ = (fun ω ↦ sliceMap s ω yκ) ⁻¹' ({fun _ ↦ false}) := by
    ext ω
    simp only [ev, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, Set.mem_preimage,
      Set.mem_singleton_iff, funext_iff, lrpGraph_adj]
    refine ⟨fun hall ⟨x, hx⟩ ↦ ?_, fun hall x hx _ htrue ↦ ?_⟩
    · cases hval : sliceMap s ω yκ ⟨x, hx⟩ with
      | false => rfl
      | true => exact False.elim (hall x hx (ne_of_mem_boundary_of_mem_compl hx hy) hval)
    · exact Bool.false_ne_true ((hall ⟨x, hx⟩).symm.trans htrue)
  have hsum : μ.real ev + μ.real evᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right (Set.to_countable ev).measurableSet.compl,
      Set.union_compl_self, probReal_univ]
  have hfn_meas : Measurable (fun ω : LRPConfig d N ↦ sliceMap s ω yκ) :=
    (measurable_pi_apply yκ).comp (measurable_sliceMap s)
  have hcompl_val : μ.real evᶜ =
      ∏ x ∈ s.boundary.attach,
        (1 - (lrpEdgeProb d N β hβ
          ⟨s(x.1, y), mem_edgeSet_top_of_mem_boundary_of_mem_compl x.2 hy⟩ : ℝ)) := by
    rw [hcompl_eq, ← map_measureReal_apply hfn_meas (measurableSet_singleton _),
      hmapY, crossingMeasure, ProbabilityTheory.bernoulliProdMeasure_real_singleton]
    simp only [Bool.false_eq_true, ↓reduceIte]; rfl
  linarith

/-- Conditional expectation under `μ := (lrpMeasure d N β hβ)[|{ω | ballProcess ω m U = s}]` of the
next-shell attachment indicator for an exterior site $y \in (s.\mathrm{explored} \cup
s.\mathrm{boundary})^c$. -/
theorem integral_boundaryAdjIndicator_cond {d N : ℕ} {β : ℝ} (hβ : 0 < β) (m : ℕ)
    (U : Finset (BoxVertex d N)) (s : DisjointState d N)
    (hs : lrpMeasure d N β hβ {ω | ballProcess ω m U = s} ≠ 0)
    {y : BoxVertex d N} (hy : y ∈ (s.explored ∪ s.boundary)ᶜ) :
    ∫ ω, (if (∃ x ∈ s.boundary, (lrpGraph ω).Adj x y) then (1 : ℝ) else 0)
        ∂(lrpMeasure d N β hβ)[|{ω | ballProcess ω m U = s}] =
      1 - ∏ x ∈ s.boundary.attach,
        (1 - (lrpEdgeProb d N β hβ
          ⟨s(x.1, y), mem_edgeSet_top_of_mem_boundary_of_mem_compl x.2 hy⟩ : ℝ)) := by
  let E : Set (LRPConfig d N) := {ω | ∃ x ∈ s.boundary, (lrpGraph ω).Adj x y}
  have hind_eq :
      (fun ω : LRPConfig d N ↦
        if (∃ x ∈ s.boundary, (lrpGraph ω).Adj x y) then (1 : ℝ) else 0) =
      E.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; split_ifs with h
    · rw [Set.indicator_of_mem (show ω ∈ E from h)]
    · rw [Set.indicator_of_notMem (show ω ∉ E from h)]
  rw [hind_eq, integral_indicator_const 1 (Set.to_countable E).measurableSet, smul_eq_mul, mul_one]
  exact cond_real_exists_boundary_adj hβ m U s hs hy

/-- Explicit exponential form of `integral_boundaryAdjIndicator_cond`. -/
theorem integral_boundaryAdjIndicator_cond_eq_exp {d N : ℕ} {β : ℝ} (hβ : 0 < β) (m : ℕ)
    (U : Finset (BoxVertex d N)) (s : DisjointState d N)
    (hs : lrpMeasure d N β hβ {ω | ballProcess ω m U = s} ≠ 0)
    {y : BoxVertex d N} (hy : y ∈ (s.explored ∪ s.boundary)ᶜ) :
    ∫ ω, (if (∃ x ∈ s.boundary, (lrpGraph ω).Adj x y) then (1 : ℝ) else 0)
        ∂(lrpMeasure d N β hβ)[|{ω | ballProcess ω m U = s}] =
      1 - ∏ x ∈ s.boundary,
        if boxL1Dist x y = 1 then (0 : ℝ) else Real.exp (-β / (boxL1Dist x y : ℝ) ^ d) := by
  rw [integral_boundaryAdjIndicator_cond hβ m U s hs hy]
  congr 1
  rw [← Finset.prod_attach s.boundary (fun x ↦
    if boxL1Dist x y = 1 then (0 : ℝ) else Real.exp (-β / (boxL1Dist x y : ℝ) ^ d))]
  exact Finset.prod_congr rfl fun x _ ↦
    one_sub_coe_lrpEdgeProb_mk hβ (mem_edgeSet_top_of_mem_boundary_of_mem_compl x.2 hy)

private lemma integral_finset_sum_lrpConfig {d N : ℕ} {ι : Type*} (μ : Measure (LRPConfig d N))
    [IsFiniteMeasure μ] (S : Finset ι) (f : ι → LRPConfig d N → ℝ) :
    ∫ ω, (∑ i ∈ S, f i ω) ∂μ = ∑ i ∈ S, ∫ ω, f i ω ∂μ := by
  classical
  let _ : Fintype (LRPConfig d N) := Fintype.ofFinite (LRPConfig d N)
  rw [integral_countable Integrable.of_finite, tsum_fintype]
  simp_rw [smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_countable Integrable.of_finite, tsum_fintype]
  simp_rw [smul_eq_mul]

/-- **Conditional expectation of $|\partial B_{m+1}(U)|$ given $\mathbf{B}_m(U) = s$**: under
`μ := (lrpMeasure d N β hβ)[|{ω | ballProcess ω m U = s}]`, the expected next-shell cardinality
equals the sum over exterior sites $y \notin s.\mathrm{explored} \cup s.\mathrm{boundary}$ of
$1 - \prod_{x \in s.\mathrm{boundary}} (1 - p_{x, y})$. -/
theorem integral_card_graphBoundary_succ_cond {d N : ℕ} {β : ℝ} (hβ : 0 < β) (m : ℕ)
    (U : Finset (BoxVertex d N)) (s : DisjointState d N)
    (hs : lrpMeasure d N β hβ {ω | ballProcess ω m U = s} ≠ 0) :
    ∫ ω, ((graphBoundary ω (m + 1) U).card : ℝ)
        ∂(lrpMeasure d N β hβ)[|{ω | ballProcess ω m U = s}] =
      ∑ y ∈ (s.explored ∪ s.boundary)ᶜ.attach,
        (1 - ∏ x ∈ s.boundary.attach,
          (1 - (lrpEdgeProb d N β hβ
            ⟨s(x.1, y.1), mem_edgeSet_top_of_mem_boundary_of_mem_compl x.2 y.2⟩ : ℝ))) := by
  set μ := (lrpMeasure d N β hβ)[|{ω | ballProcess ω m U = s}]
  have _ : IsProbabilityMeasure μ := ProbabilityTheory.cond_isProbabilityMeasure hs
  have hE_meas : MeasurableSet {ω : LRPConfig d N | ballProcess ω m U = s} :=
    (Set.to_countable _).measurableSet
  have hae : ∀ᵐ ω ∂μ,
      ((graphBoundary ω (m + 1) U).card : ℝ) =
        ∑ y ∈ (s.explored ∪ s.boundary)ᶜ,
          if (∃ x ∈ s.boundary, (lrpGraph ω).Adj x y) then (1 : ℝ) else 0 :=
    (ProbabilityTheory.ae_cond_mem hE_meas).mono fun _ hω ↦
      card_graphBoundary_succ_eq_sum_indicator_of_ballProcess_eq hω
  rw [integral_congr_ae hae, integral_finset_sum_lrpConfig μ,
    ← Finset.sum_attach (s.explored ∪ s.boundary)ᶜ]
  exact Finset.sum_congr rfl fun y _ ↦ integral_boundaryAdjIndicator_cond hβ m U s hs y.2

/-- Explicit exponential sum-product form of `integral_card_graphBoundary_succ_cond`. -/
theorem integral_card_graphBoundary_succ_cond_eq_exp {d N : ℕ} {β : ℝ} (hβ : 0 < β) (m : ℕ)
    (U : Finset (BoxVertex d N)) (s : DisjointState d N)
    (hs : lrpMeasure d N β hβ {ω | ballProcess ω m U = s} ≠ 0) :
    ∫ ω, ((graphBoundary ω (m + 1) U).card : ℝ)
        ∂(lrpMeasure d N β hβ)[|{ω | ballProcess ω m U = s}] =
      ∑ y ∈ (s.explored ∪ s.boundary)ᶜ,
        (1 - ∏ x ∈ s.boundary,
          if boxL1Dist x y = 1 then (0 : ℝ) else Real.exp (-β / (boxL1Dist x y : ℝ) ^ d)) := by
  rw [integral_card_graphBoundary_succ_cond hβ m U s hs,
    ← Finset.sum_attach (s.explored ∪ s.boundary)ᶜ (fun y ↦
      1 - ∏ x ∈ s.boundary,
        if boxL1Dist x y = 1 then (0 : ℝ) else Real.exp (-β / (boxL1Dist x y : ℝ) ^ d))]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← integral_boundaryAdjIndicator_cond hβ m U s hs y.2]
  exact integral_boundaryAdjIndicator_cond_eq_exp hβ m U s hs y.2

end FreshEdgeMarkovProperty

/-! ### Concrete intended-domain non-vacuity check ($d = 2, N = 3, \beta = 1$) -/

section NonVacuityWitness

/-- Intended-domain non-vacuity check on the $2$-dimensional hypercube $[3]^2$ ($16$ sites) at
parameter $\beta = 1$: `lrpMeasure 2 3 1 zero_lt_one` is a probability measure assigning real
probability $1$ to `{ω | HasAllNearestNeighbors ω}`, and starting from the origin $\{0\} \subseteq
[3]^2$, the initial state $s_0 = (\emptyset, \{0\}) \in \mathbf{S}$ satisfies
$\mathbb{P}(\mathbf{B}_0(\{0\}) = s_0) = 1 \ne 0$. -/
theorem lrpModel_nonvacuous_two_three :
    IsProbabilityMeasure (lrpMeasure 2 3 1 zero_lt_one) ∧
      (lrpMeasure 2 3 1 zero_lt_one).real {ω : LRPConfig 2 3 | HasAllNearestNeighbors ω} = 1 ∧
      (∃ s : DisjointState 2 3, s.boundary.Nonempty ∧
        lrpMeasure 2 3 1 zero_lt_one {ω | ballProcess ω 0 {fun _ ↦ 0} = s} ≠ 0) ∧
      ∃ ω : LRPConfig 2 3, HasAllNearestNeighbors ω ∧ (lrpGraph ω).Connected ∧
        (lrpGraph ω).ediam ≠ ⊤ ∧ (lrpGraph ω).diam ≤ 6 := by
  refine ⟨inferInstance, lrpMeasure_real_hasAllNearestNeighbors_eq_one 2 3 1 zero_lt_one, ?_, ?_⟩
  · refine ⟨⟨∅, {fun _ ↦ 0}, Finset.disjoint_empty_left _⟩, Finset.singleton_nonempty _, ?_⟩
    have huniv : {ω : LRPConfig 2 3 | ballProcess ω 0 {fun _ ↦ 0} =
        ⟨∅, {fun _ ↦ 0}, Finset.disjoint_empty_left _⟩} = Set.univ := by ext; simp
    rw [huniv, measure_univ]
    exact one_ne_zero
  · have hall : HasAllNearestNeighbors (fun _ : BoxEdge 2 3 ↦ true) := fun x y h1 ↦
      ⟨by rintro rfl; simp at h1, rfl⟩
    exact ⟨fun _ ↦ true, hall, hall.connected, hall.ediam_ne_top, hall.diam_le⟩

end NonVacuityWitness

end Papers.arxiv_2211_16500
