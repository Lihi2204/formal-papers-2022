module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditi Basu Bal, Xiaoyang Guo, Tom Needham,
   Anuj Srivastava, "Statistical Shape Analysis of Shape Graphs with Applications to Retinal
   Blood-Vessel Networks", arXiv:2211.15514 (v1), https://arxiv.org/abs/2211.15514. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2211_15514.Defs
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import PaperLib.Combinatorics.ElectricalNetwork.VoltageBounds

import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Internal Node Metrics for Planar Shape Graphs

This module formalizes the three internal node-to-node metrics on a shape graph introduced in
Section 3 of Aditi Basu Bal, Xiaoyang Guo, Tom Needham, and Anuj Srivastava,
*Statistical Shape Analysis of Shape Graphs with Applications to Retinal Blood-Vessel Networks*
(`arXiv:2211.15514v1`, `main.tex` lines 449–472), using only standard Lean axioms:

* **Internal Euclidean metric** $d^G_{\mathrm{euc}}(u, v) = \|F(u) - F(v)\|$ (`main.tex`
  lines 453–455): `internalEuclideanDist` and its metric axioms when the node placement is
  injective.
* **Internal geodesic (shortest-path) metric** $d^G_{\mathrm{geo}}(u, v)$ (`main.tex`
  lines 457–461): built on `Mathlib`'s `SimpleGraph.Walk`, including `walkLength`, bypass
  monotonicity (`walkLength_bypass_le`), minimum attainment by a simple path on finite graphs
  (`exists_isPath_walkLength_eq_internalGeodesicDist`), metric axioms, the chord-length inequality
  $d^G_{\mathrm{euc}} \le d^G_{\mathrm{geo}}$ (`internalEuclideanDist_le_internalGeodesicDist`),
  and direct instantiation on `PlanarShapeGraph` via `PlanarShapeGraph.simpleGraph` and
  `PlanarShapeGraph.edgeArcLength`.
* **Internal effective graph resistance metric** $d^G_{\mathrm{eff}}(u, v)$ (`main.tex`
  lines 463–470): built on `PaperLib`'s `ElectricalNetwork.ResistorNetwork`, matrix Laplacian
  $Q = S - W$, and Moore–Penrose effective resistance. Includes a proof that $Q$ is always singular
  on nonempty finite vertex sets (`graphLaplacian_det_eq_zero`, documenting why the printed
  $Q^{-1}$ on `main.tex` line 466 must be read as the Moore–Penrose pseudoinverse $Q^+$), the
  equivalence with Thomson's variational effective resistance, all metric axioms on connected
  networks, the geodesic upper bound $d^G_{\mathrm{eff}} \le d^G_{\mathrm{geo}}$
  (`internalEffectiveResistance_le_internalGeodesicDist`), and concrete non-vacuity witnesses on
  `twoBranchPlanarShapeGraph` and the 3-node unit triangle $K_3$.
-/

public section

namespace Papers.arxiv_2211_15514

open Set ElectricalNetwork
open scoped BigOperators

/-! ### Section 3.1: Internal Euclidean Metric $d^G_{\mathrm{euc}}$ -/

section EuclideanMetric

variable {V : Type*}

/-- Internal Euclidean distance $d^G_{\mathrm{euc}}(u, v) = \|F(u) - F(v)\|$ between nodes
$u, v \in V$ of a planar shape graph (`main.tex` lines 453–455). -/
noncomputable def internalEuclideanDist (nodePos : V → PlanarPoint) (u v : V) : ℝ :=
  dist (nodePos u) (nodePos v)

theorem internalEuclideanDist_def (nodePos : V → PlanarPoint) (u v : V) :
    internalEuclideanDist nodePos u v = dist (nodePos u) (nodePos v) := by
  rfl

/-- Norm formulation $d^G_{\mathrm{euc}}(u, v) = \|F(u) - F(v)\|$ matching `main.tex` line 454. -/
theorem internalEuclideanDist_eq_norm (nodePos : V → PlanarPoint) (u v : V) :
    internalEuclideanDist nodePos u v = ‖nodePos u - nodePos v‖ :=
  dist_eq_norm (nodePos u) (nodePos v)

theorem internalEuclideanDist_nonneg (nodePos : V → PlanarPoint) (u v : V) :
    0 ≤ internalEuclideanDist nodePos u v :=
  dist_nonneg

@[simp]
theorem internalEuclideanDist_self (nodePos : V → PlanarPoint) (u : V) :
    internalEuclideanDist nodePos u u = 0 :=
  dist_self (nodePos u)

theorem internalEuclideanDist_comm (nodePos : V → PlanarPoint) (u v : V) :
    internalEuclideanDist nodePos u v = internalEuclideanDist nodePos v u :=
  dist_comm (nodePos u) (nodePos v)

theorem internalEuclideanDist_triangle (nodePos : V → PlanarPoint) (u v w : V) :
    internalEuclideanDist nodePos u w ≤
      internalEuclideanDist nodePos u v + internalEuclideanDist nodePos v w :=
  dist_triangle (nodePos u) (nodePos v) (nodePos w)

/-- When the node placement `nodePos` is injective, `internalEuclideanDist` separates distinct
nodes and hence defines a metric on `V`. -/
theorem internalEuclideanDist_eq_zero_iff {nodePos : V → PlanarPoint}
    (hinj : Function.Injective nodePos) {u v : V} :
    internalEuclideanDist nodePos u v = 0 ↔ u = v := by
  rw [internalEuclideanDist_def, dist_eq_zero, hinj.eq_iff]

end EuclideanMetric

/-! ### Section 3.2: Internal Geodesic / Shortest-Path Metric $d^G_{\mathrm{geo}}$ -/

section GeodesicMetric

variable {V : Type*}

/-- Total weighted length $\sum_{a=1}^\ell \mathrm{length}(C_{k_a})$ of a walk in
`G : SimpleGraph V` with edge-length function `len : V → V → ℝ` (`main.tex` line 459). -/
def walkLength {G : SimpleGraph V} (len : V → V → ℝ) :
    ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := w) _ p => len u w + walkLength len p

@[simp]
theorem walkLength_nil {G : SimpleGraph V} (len : V → V → ℝ) (u : V) :
    walkLength len (SimpleGraph.Walk.nil (G := G) (u := u)) = 0 := by
  rfl

@[simp]
theorem walkLength_cons {G : SimpleGraph V} (len : V → V → ℝ) {u w v : V}
    (h : G.Adj u w) (p : G.Walk w v) :
    walkLength len (SimpleGraph.Walk.cons h p) = len u w + walkLength len p := by
  rfl

/-- `walkLength len p` equals the sum of `len` over the oriented darts of `p`. -/
theorem walkLength_eq_sum_darts {G : SimpleGraph V} (len : V → V → ℝ) {u v : V}
    (p : G.Walk u v) :
    walkLength len p = (p.darts.map fun d ↦ len d.fst d.snd).sum := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [walkLength_cons, ih]

/-- Every walk has nonnegative length when edge lengths are nonnegative. -/
theorem walkLength_nonneg {G : SimpleGraph V} {len : V → V → ℝ}
    (hlen : ∀ u v, 0 ≤ len u v) {u v : V} (p : G.Walk u v) :
    0 ≤ walkLength len p := by
  induction p with
  | nil => exact le_rfl
  | cons _ _ ih => exact add_nonneg (hlen _ _) ih

/-- Walk length is additive under walk concatenation. -/
@[simp]
theorem walkLength_append {G : SimpleGraph V} (len : V → V → ℝ) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    walkLength len (p.append q) = walkLength len p + walkLength len q := by
  induction p with
  | nil => simp
  | cons _ _ ih =>
    simp only [SimpleGraph.Walk.cons_append, walkLength_cons, ih, add_assoc]

/-- Reversing a walk preserves its length when `len` is symmetric. -/
theorem walkLength_reverse {G : SimpleGraph V} {len : V → V → ℝ}
    (hlen_symm : ∀ u v, len u v = len v u) {u v : V} (p : G.Walk u v) :
    walkLength len p.reverse = walkLength len p := by
  induction p with
  | nil => rfl
  | @cons a b c h q ih =>
    rw [SimpleGraph.Walk.reverse_cons, walkLength_append, ih, walkLength_cons, walkLength_cons,
      walkLength_nil, add_zero, hlen_symm b a, add_comm]

private theorem sublist_sum_le_sum {l₁ l₂ : List ℝ} (hsub : l₁.Sublist l₂)
    (hnonneg : ∀ x ∈ l₂, 0 ≤ x) :
    l₁.sum ≤ l₂.sum := by
  induction hsub with
  | slnil => exact le_rfl
  | cons a _ ih =>
    have ha : 0 ≤ a := hnonneg a List.mem_cons_self
    simp only [List.sum_cons]
    linarith [ih fun x hx ↦ hnonneg x (List.mem_cons_of_mem a hx)]
  | cons_cons a _ ih =>
    simp only [List.sum_cons]
    linarith [ih fun x hx ↦ hnonneg x (List.mem_cons_of_mem a hx)]

/-- Removing cycles via `SimpleGraph.Walk.bypass` never increases walk length when edge lengths
are nonnegative. -/
theorem walkLength_bypass_le [DecidableEq V] {G : SimpleGraph V} {len : V → V → ℝ}
    (hlen : ∀ u v, 0 ≤ len u v) {u v : V} (p : G.Walk u v) :
    walkLength len p.bypass ≤ walkLength len p := by
  rw [walkLength_eq_sum_darts, walkLength_eq_sum_darts]
  refine sublist_sum_le_sum (p.darts_bypass_sublist_darts.map _) ?_
  intro x hx
  rcases List.mem_map.mp hx with ⟨d, -, rfl⟩
  exact hlen d.fst d.snd

/-- Internal geodesic (shortest-path) distance $d^G_{\mathrm{geo}}(u, v)$ (`main.tex`
lines 457–461), defined as the infimum of `walkLength len p` over all walks `p : G.Walk u v`. -/
noncomputable def internalGeodesicDist (G : SimpleGraph V) (len : V → V → ℝ) (u v : V) : ℝ :=
  sInf {d : ℝ | ∃ p : G.Walk u v, d = walkLength len p}

theorem internalGeodesicDist_def (G : SimpleGraph V) (len : V → V → ℝ) (u v : V) :
    internalGeodesicDist G len u v = sInf {d : ℝ | ∃ p : G.Walk u v, d = walkLength len p} := by
  rfl

private theorem bddBelow_walkLengths {G : SimpleGraph V} {len : V → V → ℝ}
    (hlen : ∀ a b, 0 ≤ len a b) (u v : V) :
    BddBelow {d : ℝ | ∃ p : G.Walk u v, d = walkLength len p} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact walkLength_nonneg hlen p

/-- Every walk from `u` to `v` upper-bounds `internalGeodesicDist G len u v`. -/
theorem internalGeodesicDist_le_walkLength {G : SimpleGraph V} {len : V → V → ℝ}
    (hlen : ∀ a b, 0 ≤ len a b) {u v : V} (p : G.Walk u v) :
    internalGeodesicDist G len u v ≤ walkLength len p :=
  csInf_le (bddBelow_walkLengths hlen u v) ⟨p, rfl⟩

private theorem finite_path_subtype [Finite V] (G : SimpleGraph V) (u v : V) :
    Finite {p : G.Walk u v // p.IsPath} := by
  have := Fintype.ofFinite V
  let f : {p : G.Walk u v // p.IsPath} → Fin (Fintype.card V) → Option V :=
    fun ⟨p, _⟩ i ↦ p.support[i.val]?
  refine Finite.of_injective f ?_
  rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ h
  have hsup : p₁.support = p₂.support := by
    refine List.ext_getElem? fun i ↦ ?_
    by_cases hi : i < Fintype.card V
    · exact congrFun h ⟨i, hi⟩
    · have h1 : p₁.support.length ≤ i := by
        rw [SimpleGraph.Walk.length_support]; have := hp₁.length_lt; omega
      have h2 : p₂.support.length ≤ i := by
        rw [SimpleGraph.Walk.length_support]; have := hp₂.length_lt; omega
      rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]
  exact Subtype.ext (SimpleGraph.Walk.ext_support hsup)

/-- **Minimum attainment on finite graphs**: whenever `V` is finite, edge lengths are nonnegative,
and `u` reaches `v` in `G`, there exists a simple path `p : G.Walk u v` attaining
`walkLength len p = internalGeodesicDist G len u v`. -/
theorem exists_isPath_walkLength_eq_internalGeodesicDist [Finite V] {G : SimpleGraph V}
    {len : V → V → ℝ} (hlen : ∀ a b, 0 ≤ len a b) {u v : V} (hreach : G.Reachable u v) :
    ∃ p : G.Walk u v, p.IsPath ∧ walkLength len p = internalGeodesicDist G len u v := by
  classical
  have hfinPath : Finite {p : G.Walk u v // p.IsPath} := finite_path_subtype G u v
  have hfinSet : (Set.range fun p : {p : G.Walk u v // p.IsPath} ↦ walkLength len p.1).Finite :=
    Set.finite_range _
  obtain ⟨p₀⟩ := hreach
  have hne : (Set.range fun p : {p : G.Walk u v // p.IsPath} ↦ walkLength len p.1).Nonempty :=
    ⟨walkLength len p₀.bypass, ⟨p₀.bypass, p₀.bypass_isPath⟩, rfl⟩
  rcases hfinSet.isCompact.sInf_mem hne with ⟨⟨p, hp⟩, hp_eq⟩
  refine ⟨p, hp, le_antisymm ?_ (internalGeodesicDist_le_walkLength hlen p)⟩
  refine le_csInf ⟨walkLength len p, p, rfl⟩ ?_
  rintro _ ⟨q, rfl⟩
  have hle_bypass : walkLength len p ≤ walkLength len q.bypass := by
    dsimp only at hp_eq
    rw [hp_eq]
    exact csInf_le hfinSet.bddBelow ⟨⟨q.bypass, q.bypass_isPath⟩, rfl⟩
  exact hle_bypass.trans (walkLength_bypass_le hlen q)

/-- Corollary of minimum attainment: on a finite graph, `internalGeodesicDist G len u v` is
attained by some walk from `u` to `v`. -/
theorem internalGeodesicDist_mem_range [Finite V] {G : SimpleGraph V} {len : V → V → ℝ}
    (hlen : ∀ a b, 0 ≤ len a b) {u v : V} (hreach : G.Reachable u v) :
    ∃ p : G.Walk u v, walkLength len p = internalGeodesicDist G len u v := by
  obtain ⟨p, -, hp⟩ := exists_isPath_walkLength_eq_internalGeodesicDist hlen hreach
  exact ⟨p, hp⟩

theorem internalGeodesicDist_nonneg {G : SimpleGraph V} {len : V → V → ℝ}
    (hlen : ∀ a b, 0 ≤ len a b) (u v : V) :
    0 ≤ internalGeodesicDist G len u v := by
  by_cases hreach : G.Reachable u v
  · obtain ⟨p₀⟩ := hreach
    refine le_csInf ⟨walkLength len p₀, p₀, rfl⟩ ?_
    rintro _ ⟨p, rfl⟩
    exact walkLength_nonneg hlen p
  · have hemp : {d : ℝ | ∃ p : G.Walk u v, d = walkLength len p} = ∅ := by
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      exact fun p _ ↦ hreach ⟨p⟩
    rw [internalGeodesicDist_def, hemp, Real.sInf_empty]

@[simp]
theorem internalGeodesicDist_self {G : SimpleGraph V} {len : V → V → ℝ}
    (hlen : ∀ a b, 0 ≤ len a b) (u : V) :
    internalGeodesicDist G len u u = 0 := by
  refine le_antisymm ?_ (internalGeodesicDist_nonneg hlen u u)
  simpa using internalGeodesicDist_le_walkLength hlen (SimpleGraph.Walk.nil (G := G) (u := u))

theorem internalGeodesicDist_comm {G : SimpleGraph V} {len : V → V → ℝ}
    (hlen_symm : ∀ a b, len a b = len b a) (u v : V) :
    internalGeodesicDist G len u v = internalGeodesicDist G len v u := by
  have hset : {d : ℝ | ∃ p : G.Walk u v, d = walkLength len p} =
      {d : ℝ | ∃ p : G.Walk v u, d = walkLength len p} := by
    ext d
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.reverse, (walkLength_reverse hlen_symm p).symm⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p.reverse, (walkLength_reverse hlen_symm p).symm⟩
  rw [internalGeodesicDist_def, internalGeodesicDist_def, hset]

/-- Triangle inequality for `internalGeodesicDist` along reachable triples. -/
theorem internalGeodesicDist_triangle {G : SimpleGraph V} {len : V → V → ℝ}
    (hlen : ∀ a b, 0 ≤ len a b) {u v w : V}
    (huv : G.Reachable u v) (hvw : G.Reachable v w) :
    internalGeodesicDist G len u w ≤
      internalGeodesicDist G len u v + internalGeodesicDist G len v w := by
  obtain ⟨p₀⟩ := huv
  obtain ⟨q₀⟩ := hvw
  have hle_p : ∀ p : G.Walk u v,
      internalGeodesicDist G len u w - walkLength len p ≤ internalGeodesicDist G len v w := by
    intro p
    refine le_csInf ⟨walkLength len q₀, q₀, rfl⟩ ?_
    rintro _ ⟨q, rfl⟩
    have hpq := internalGeodesicDist_le_walkLength hlen (p.append q)
    rw [walkLength_append] at hpq
    linarith
  have hle_uv :
      internalGeodesicDist G len u w - internalGeodesicDist G len v w ≤
        internalGeodesicDist G len u v := by
    refine le_csInf ⟨walkLength len p₀, p₀, rfl⟩ ?_
    rintro _ ⟨p, rfl⟩
    linarith [hle_p p]
  linarith

/-- On a finite graph with strictly positive edge lengths, distinct reachable nodes have strictly
positive geodesic distance. -/
theorem internalGeodesicDist_pos_of_ne [Finite V] {G : SimpleGraph V} {len : V → V → ℝ}
    (hlen_nonneg : ∀ a b, 0 ≤ len a b) (hlen_pos : ∀ a b, G.Adj a b → 0 < len a b)
    {u v : V} (hreach : G.Reachable u v) (huv : u ≠ v) :
    0 < internalGeodesicDist G len u v := by
  obtain ⟨p, -, hp⟩ := exists_isPath_walkLength_eq_internalGeodesicDist hlen_nonneg hreach
  rw [← hp]
  cases p with
  | nil => exact False.elim (huv rfl)
  | cons hadj q =>
    rw [walkLength_cons]
    linarith [hlen_pos _ _ hadj, walkLength_nonneg hlen_nonneg q]

/-- On a finite graph with strictly positive edge lengths, `internalGeodesicDist` separates
distinct reachable nodes. -/
theorem internalGeodesicDist_eq_zero_iff [Finite V] {G : SimpleGraph V} {len : V → V → ℝ}
    (hlen_nonneg : ∀ a b, 0 ≤ len a b) (hlen_pos : ∀ a b, G.Adj a b → 0 < len a b)
    {u v : V} (hreach : G.Reachable u v) :
    internalGeodesicDist G len u v = 0 ↔ u = v := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; exact internalGeodesicDist_self hlen_nonneg u⟩
  by_contra huv
  exact (internalGeodesicDist_pos_of_ne hlen_nonneg hlen_pos hreach huv).ne' h0

/-- Chord-length lower bound for a single walk: if every edge length dominates the Euclidean
distance between its endpoints, then `internalEuclideanDist nodePos u v ≤ walkLength len p`. -/
theorem internalEuclideanDist_le_walkLength {G : SimpleGraph V} {nodePos : V → PlanarPoint}
    {len : V → V → ℝ} (hchord : ∀ ⦃a b : V⦄, G.Adj a b → dist (nodePos a) (nodePos b) ≤ len a b)
    {u v : V} (p : G.Walk u v) :
    internalEuclideanDist nodePos u v ≤ walkLength len p := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    exact (internalEuclideanDist_triangle nodePos a b c).trans
      (add_le_add (hchord hadj) ih)

/-- **Euclidean-vs-geodesic chord inequality**: whenever every edge length is at least the
Euclidean distance between its endpoints, $d^G_{\mathrm{euc}}(u, v) \le d^G_{\mathrm{geo}}(u, v)$
for all reachable nodes $u, v$. -/
theorem internalEuclideanDist_le_internalGeodesicDist {G : SimpleGraph V}
    {nodePos : V → PlanarPoint} {len : V → V → ℝ}
    (hchord : ∀ ⦃a b : V⦄, G.Adj a b → dist (nodePos a) (nodePos b) ≤ len a b)
    {u v : V} (hreach : G.Reachable u v) :
    internalEuclideanDist nodePos u v ≤ internalGeodesicDist G len u v := by
  obtain ⟨p₀⟩ := hreach
  refine le_csInf ⟨walkLength len p₀, p₀, rfl⟩ ?_
  rintro _ ⟨p, rfl⟩
  exact internalEuclideanDist_le_walkLength hchord p

/-! #### Instantiation on `PlanarShapeGraph` -/

/-- Underlying simple graph of a `PlanarShapeGraph`: two distinct nodes are adjacent if they are
the endpoints of at least one curve edge `e : E`. -/
def PlanarShapeGraph.simpleGraph {E : Type*} (G : PlanarShapeGraph V E) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e : E, (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hne, e, h | h⟩
    · exact ⟨hne.symm, e, Or.inr h⟩
    · exact ⟨hne.symm, e, Or.inl h⟩⟩
  loopless := ⟨fun u h ↦ h.1 rfl⟩

@[simp]
theorem PlanarShapeGraph.simpleGraph_adj {E : Type*} (G : PlanarShapeGraph V E) (u v : V) :
    G.simpleGraph.Adj u v ↔
      u ≠ v ∧ ∃ e : E, (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u) :=
  Iff.rfl

/-- Canonical symmetric edge arc-length function on a `PlanarShapeGraph`: for distinct adjacent
nodes `u ≠ v`, the infimum of arc lengths of curve edges joining `u` and `v` (and `0` when
`u = v` or no edge joins `u` and `v`). -/
noncomputable def PlanarShapeGraph.edgeArcLength {E : Type*}
    (G : PlanarShapeGraph V E) (u v : V) : ℝ :=
  sInf {l : ℝ | u ≠ v ∧ ∃ e : E,
    ((G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)) ∧ l = (G.edgeCurve e).arcLength}

theorem PlanarShapeGraph.edgeArcLength_def {E : Type*} (G : PlanarShapeGraph V E) (u v : V) :
    G.edgeArcLength u v =
      sInf {l : ℝ | u ≠ v ∧ ∃ e : E,
        ((G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)) ∧
          l = (G.edgeCurve e).arcLength} := by
  rfl

theorem PlanarShapeGraph.edgeArcLength_symm {E : Type*} (G : PlanarShapeGraph V E) (u v : V) :
    G.edgeArcLength u v = G.edgeArcLength v u := by
  have hset :
      {l : ℝ | u ≠ v ∧ ∃ e : E,
        ((G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)) ∧
          l = (G.edgeCurve e).arcLength} =
      {l : ℝ | v ≠ u ∧ ∃ e : E,
        ((G.src e = v ∧ G.dst e = u) ∨ (G.src e = u ∧ G.dst e = v)) ∧
          l = (G.edgeCurve e).arcLength} := by
    ext l
    simp only [Set.mem_ofPred_eq, ne_comm, or_comm]
  rw [PlanarShapeGraph.edgeArcLength_def, PlanarShapeGraph.edgeArcLength_def, hset]

theorem PlanarShapeGraph.edgeArcLength_nonneg {E : Type*} (G : PlanarShapeGraph V E) (u v : V) :
    0 ≤ G.edgeArcLength u v := by
  by_cases hadj : G.simpleGraph.Adj u v
  · rcases hadj with ⟨hne, e₀, he₀⟩
    refine le_csInf ⟨(G.edgeCurve e₀).arcLength, hne, e₀, he₀, rfl⟩ ?_
    rintro _ ⟨-, e, -, rfl⟩
    exact (G.edgeCurve e).arcLength_nonneg
  · have hemp :
        {l : ℝ | u ≠ v ∧ ∃ e : E,
          ((G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)) ∧
            l = (G.edgeCurve e).arcLength} = ∅ := by
      ext l
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
      intro hne e he _
      exact hadj ⟨hne, e, he⟩
    rw [PlanarShapeGraph.edgeArcLength_def, hemp, Real.sInf_empty]

@[simp]
theorem PlanarShapeGraph.edgeArcLength_self {E : Type*} (G : PlanarShapeGraph V E) (u : V) :
    G.edgeArcLength u u = 0 := by
  have hemp :
      {l : ℝ | u ≠ u ∧ ∃ e : E,
        ((G.src e = u ∧ G.dst e = u) ∨ (G.src e = u ∧ G.dst e = u)) ∧
          l = (G.edgeCurve e).arcLength} = ∅ := by
    ext l
    simp
  rw [PlanarShapeGraph.edgeArcLength_def, hemp, Real.sInf_empty]

/-- Any curve edge `e` joining distinct nodes `u` and `v` upper-bounds `G.edgeArcLength u v`. -/
theorem PlanarShapeGraph.edgeArcLength_le_of_edge {E : Type*} (G : PlanarShapeGraph V E)
    {u v : V} (hne : u ≠ v) (e : E)
    (he : (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)) :
    G.edgeArcLength u v ≤ (G.edgeCurve e).arcLength := by
  refine csInf_le ⟨0, ?_⟩ ⟨hne, e, he, rfl⟩
  rintro _ ⟨-, e', -, rfl⟩
  exact (G.edgeCurve e').arcLength_nonneg

/-- On a `PlanarShapeGraph` with finitely many edges, every adjacent pair has strictly positive
edge arc length. -/
theorem PlanarShapeGraph.edgeArcLength_pos_of_adj {E : Type*} [Finite E]
    (G : PlanarShapeGraph V E) {u v : V} (hadj : G.simpleGraph.Adj u v) :
    0 < G.edgeArcLength u v := by
  set S : Set ℝ := {l : ℝ | u ≠ v ∧ ∃ e : E,
    ((G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)) ∧ l = (G.edgeCurve e).arcLength}
  have hsub : S ⊆ Set.range fun e : E ↦ (G.edgeCurve e).arcLength := by
    rintro l ⟨-, e, -, rfl⟩
    exact ⟨e, rfl⟩
  have hfin : S.Finite := (Set.finite_range _).subset hsub
  rcases hadj with ⟨hne, e₀, he₀⟩
  have hneS : S.Nonempty := ⟨(G.edgeCurve e₀).arcLength, hne, e₀, he₀, rfl⟩
  rcases hfin.isCompact.sInf_mem hneS with ⟨-, e, -, heq⟩
  rw [PlanarShapeGraph.edgeArcLength_def]
  change 0 < sInf S
  rw [heq]
  exact (G.edgeCurve e).arcLength_pos

/-- For every adjacent pair of nodes in a `PlanarShapeGraph`, the Euclidean distance between their
positions is at most their edge arc length (by
`PlanarCurveEdge.norm_endPoint_sub_startPoint_le_arcLength`). -/
theorem PlanarShapeGraph.dist_nodePos_le_edgeArcLength {E : Type*} (G : PlanarShapeGraph V E)
    {u v : V} (hadj : G.simpleGraph.Adj u v) :
    dist (G.nodePos u) (G.nodePos v) ≤ G.edgeArcLength u v := by
  rcases hadj with ⟨hne, e₀, he₀⟩
  refine le_csInf ⟨(G.edgeCurve e₀).arcLength, hne, e₀, he₀, rfl⟩ ?_
  rintro _ ⟨-, e, ⟨hsrc, hdst⟩ | ⟨hsrc, hdst⟩, rfl⟩
  · have h := (G.edgeCurve e).norm_endPoint_sub_startPoint_le_arcLength
    rw [G.startPoint_eq e, G.endPoint_eq e, hsrc, hdst, ← dist_eq_norm, dist_comm] at h
    exact h
  · have h := (G.edgeCurve e).norm_endPoint_sub_startPoint_le_arcLength
    rw [G.startPoint_eq e, G.endPoint_eq e, hsrc, hdst, ← dist_eq_norm] at h
    exact h

/-- Direct chord-length inequality on any `PlanarShapeGraph`: for all reachable nodes `u, v`,
$d^G_{\mathrm{euc}}(u, v) \le d^G_{\mathrm{geo}}(u, v)$. -/
theorem PlanarShapeGraph.internalEuclideanDist_le_internalGeodesicDist {E : Type*}
    (G : PlanarShapeGraph V E) {u v : V} (hreach : G.simpleGraph.Reachable u v) :
    internalEuclideanDist G.nodePos u v ≤
      internalGeodesicDist G.simpleGraph G.edgeArcLength u v :=
  Papers.arxiv_2211_15514.internalEuclideanDist_le_internalGeodesicDist
    (fun _ _ hadj ↦ G.dist_nodePos_le_edgeArcLength hadj) hreach

end GeodesicMetric

/-! ### Section 3.3: Internal Effective Resistance Metric $d^G_{\mathrm{eff}}$ -/

section EffectiveResistanceMetric

variable {V : Type*}

/-- Resistor network associated to a graph `G : SimpleGraph V` and symmetric nonnegative edge-length
function `len : V → V → ℝ` (`main.tex` lines 468–469): conductance $w_{ij} = 1 / r_{ij}$ on edges
with positive resistance $r_{ij} = \mathrm{len}(i, j) > 0$, and $0$ otherwise. -/
noncomputable def shapeResistorNetwork (G : SimpleGraph V) (len : V → V → ℝ)
    (hlen_symm : ∀ u v, len u v = len v u) (_hlen_nonneg : ∀ u v, 0 ≤ len u v) :
    ResistorNetwork V where
  conductance u v :=
    @ite ℝ (G.Adj u v ∧ 0 < len u v) (Classical.propDecidable _) (1 / len u v) 0
  conductance_nonneg u v := by
    split_ifs with h
    · exact div_nonneg zero_le_one h.2.le
    · exact le_rfl
  conductance_symm u v := by
    have hiff : (G.Adj u v ∧ 0 < len u v) ↔ (G.Adj v u ∧ 0 < len v u) := by
      rw [G.adj_comm, hlen_symm u v]
    by_cases h₁ : G.Adj u v ∧ 0 < len u v
    · have h₂ : G.Adj v u ∧ 0 < len v u := hiff.mp h₁
      simp [h₁, h₂, hlen_symm u v]
    · have h₂ : ¬ (G.Adj v u ∧ 0 < len v u) := fun h ↦ h₁ (hiff.mpr h)
      simp [h₁, h₂]
  conductance_self u := by
    simp

theorem shapeResistorNetwork_conductance_def (G : SimpleGraph V) (len : V → V → ℝ)
    (hlen_symm : ∀ u v, len u v = len v u) (hlen_nonneg : ∀ u v, 0 ≤ len u v) (u v : V) :
    (shapeResistorNetwork G len hlen_symm hlen_nonneg).conductance u v =
      @ite ℝ (G.Adj u v ∧ 0 < len u v) (Classical.propDecidable _) (1 / len u v) 0 := by
  rfl

theorem shapeResistorNetwork_conductance_of_adj {G : SimpleGraph V} {len : V → V → ℝ}
    (hlen_symm : ∀ u v, len u v = len v u) (hlen_nonneg : ∀ u v, 0 ≤ len u v)
    {u v : V} (hadj : G.Adj u v) (hpos : 0 < len u v) :
    (shapeResistorNetwork G len hlen_symm hlen_nonneg).conductance u v = 1 / len u v := by
  rw [shapeResistorNetwork_conductance_def]
  simp [hadj, hpos]

theorem shapeResistorNetwork_conductance_of_not_adj {G : SimpleGraph V} {len : V → V → ℝ}
    (hlen_symm : ∀ u v, len u v = len v u) (hlen_nonneg : ∀ u v, 0 ≤ len u v)
    {u v : V} (hnadj : ¬ G.Adj u v) :
    (shapeResistorNetwork G len hlen_symm hlen_nonneg).conductance u v = 0 := by
  rw [shapeResistorNetwork_conductance_def]
  simp [hnadj]

/-- On every edge with positive length, the resistance of `shapeResistorNetwork` recovers
`len u v`. -/
theorem shapeResistorNetwork_resistance_of_adj {G : SimpleGraph V} {len : V → V → ℝ}
    (hlen_symm : ∀ u v, len u v = len v u) (hlen_nonneg : ∀ u v, 0 ≤ len u v)
    {u v : V} (hadj : G.Adj u v) (hpos : 0 < len u v) :
    (shapeResistorNetwork G len hlen_symm hlen_nonneg).resistance u v = len u v := by
  rw [ResistorNetwork.resistance_def,
    shapeResistorNetwork_conductance_of_adj hlen_symm hlen_nonneg hadj hpos,
    one_div, inv_inv]

/-- When edge lengths are strictly positive on `G.Adj`, the support graph of
`shapeResistorNetwork` coincides with `G`. -/
theorem shapeResistorNetwork_supportGraph {G : SimpleGraph V} {len : V → V → ℝ}
    (hlen_symm : ∀ u v, len u v = len v u) (hlen_nonneg : ∀ u v, 0 ≤ len u v)
    (hlen_pos : ∀ a b, G.Adj a b → 0 < len a b) :
    (shapeResistorNetwork G len hlen_symm hlen_nonneg).supportGraph = G := by
  ext u v
  rw [ResistorNetwork.supportGraph_adj]
  constructor
  · intro hpos
    by_contra hnadj
    rw [shapeResistorNetwork_conductance_of_not_adj hlen_symm hlen_nonneg hnadj] at hpos
    exact lt_irrefl 0 hpos
  · intro hadj
    rw [shapeResistorNetwork_conductance_of_adj hlen_symm hlen_nonneg hadj (hlen_pos u v hadj)]
    exact div_pos zero_lt_one (hlen_pos u v hadj)

theorem shapeResistorNetwork_connected_iff {G : SimpleGraph V} {len : V → V → ℝ}
    (hlen_symm : ∀ u v, len u v = len v u) (hlen_nonneg : ∀ u v, 0 ≤ len u v)
    (hlen_pos : ∀ a b, G.Adj a b → 0 < len a b) :
    (shapeResistorNetwork G len hlen_symm hlen_nonneg).Connected ↔ G.Connected := by
  rw [ResistorNetwork.connected_iff,
    shapeResistorNetwork_supportGraph hlen_symm hlen_nonneg hlen_pos]

/-- Weighted graph Laplacian matrix $Q = S - W$ of a finite resistor network (`main.tex`
lines 468–469), reusing `ElectricalNetwork.ResistorNetwork.laplacianMatrix`. -/
def graphLaplacian [Fintype V] [DecidableEq V] (N : ResistorNetwork V) : Matrix V V ℝ :=
  N.laplacianMatrix

theorem graphLaplacian_def [Fintype V] [DecidableEq V] (N : ResistorNetwork V) :
    graphLaplacian N = N.laplacianMatrix := by
  rfl

@[simp]
theorem graphLaplacian_apply [Fintype V] [DecidableEq V] (N : ResistorNetwork V) (i j : V) :
    graphLaplacian N i j =
      if i = j then ∑ k : V, N.conductance i k else -N.conductance i j := by
  rfl

/-- Explicit $Q = S - W$ decomposition (`main.tex` lines 468–469), where $S$ is the diagonal
matrix of vertex strengths $S_{ii} = \sum_j w_{ij}$ and $W_{ij} = w_{ij}$. -/
theorem graphLaplacian_eq_diagonal_sub [Fintype V] [DecidableEq V] (N : ResistorNetwork V) :
    graphLaplacian N =
      Matrix.diagonal (fun i ↦ ∑ j : V, N.conductance i j) - Matrix.of N.conductance := by
  ext i j
  simp only [graphLaplacian_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp [N.conductance_self i]
  · simp [hij]

/-- The all-ones vector lies in the kernel of the weighted graph Laplacian $Q$. -/
theorem graphLaplacian_mulVec_ones [Fintype V] [DecidableEq V] (N : ResistorNetwork V) :
    (graphLaplacian N).mulVec (fun _ ↦ (1 : ℝ)) = 0 :=
  N.laplacianMatrix_mulVec_const 1

/-- **Singularity of the weighted graph Laplacian $Q$** (`main.tex` line 466/468): on every
nonempty finite vertex set, $\det Q = 0$. Consequently $Q$ never admits an ordinary matrix inverse
$Q^{-1}$, and the printed formula $(\mathbf{e}_i - \mathbf{e}_j)^T Q^{-1}(\mathbf{e}_i -
\mathbf{e}_j)$ must be interpreted via the Moore–Penrose pseudoinverse $Q^+$. -/
theorem graphLaplacian_det_eq_zero [Fintype V] [DecidableEq V] [Nonempty V]
    (N : ResistorNetwork V) :
    (graphLaplacian N).det = 0 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hmul : (graphLaplacian N).adjugate.mulVec
      ((graphLaplacian N).mulVec (fun _ ↦ (1 : ℝ))) = 0 := by
    rw [graphLaplacian_mulVec_ones, Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
  simpa using congrFun hmul v₀

/-- Corollary of `graphLaplacian_det_eq_zero`: `graphLaplacian N` is never a unit in
`Matrix V V ℝ` on a nonempty finite vertex set. -/
theorem not_isUnit_graphLaplacian [Fintype V] [DecidableEq V] [Nonempty V]
    (N : ResistorNetwork V) :
    ¬ IsUnit (graphLaplacian N) := by
  intro hu
  have hdet : IsUnit (graphLaplacian N).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  rw [graphLaplacian_det_eq_zero] at hdet
  exact not_isUnit_zero hdet

/-- Internal effective graph resistance $d^G_{\mathrm{eff}}(u, v) =
(\mathbf{e}_u - \mathbf{e}_v)^T Q^+ (\mathbf{e}_u - \mathbf{e}_v)$ (`main.tex` lines 463–470),
reusing `ElectricalNetwork.ResistorNetwork.mpEffectiveResistance`. -/
noncomputable def internalEffectiveResistance [Fintype V] [DecidableEq V]
    (N : ResistorNetwork V) (u v : V) : ℝ :=
  N.mpEffectiveResistance u v

theorem internalEffectiveResistance_def [Fintype V] [DecidableEq V]
    (N : ResistorNetwork V) (u v : V) :
    internalEffectiveResistance N u v = N.mpEffectiveResistance u v := by
  rfl

/-- Quadratic-form formula $(\mathbf{e}_u - \mathbf{e}_v)^T Q^+ (\mathbf{e}_u - \mathbf{e}_v)$
for `internalEffectiveResistance` (`main.tex` line 466 with Moore–Penrose pseudoinverse $Q^+$). -/
theorem internalEffectiveResistance_eq_quadraticForm [Fintype V] [DecidableEq V]
    (N : ResistorNetwork V) (u v : V) :
    internalEffectiveResistance N u v =
      ((Pi.single u (1 : ℝ) : V → ℝ) - Pi.single v (1 : ℝ)) ⬝ᵥ
        (graphLaplacian N).hermitianPseudoInverse.mulVec
          ((Pi.single u (1 : ℝ) : V → ℝ) - Pi.single v (1 : ℝ)) := by
  rw [internalEffectiveResistance_def, ResistorNetwork.mpEffectiveResistance_def,
    graphLaplacian_def, unitDemand_eq_single_sub_single]

/-- Equivalence between Moore–Penrose effective resistance and Thomson's variational effective
resistance on reachable pairs. -/
theorem internalEffectiveResistance_eq_variational [Fintype V] [DecidableEq V]
    {N : ResistorNetwork V} {u v : V} (hreach : N.supportGraph.Reachable u v) :
    internalEffectiveResistance N u v = N.effectiveResistance u v :=
  N.mpEffectiveResistance_eq_effectiveResistance hreach

theorem internalEffectiveResistance_eq_variational_of_connected [Fintype V] [DecidableEq V]
    {N : ResistorNetwork V} (hconn : N.Connected) (u v : V) :
    internalEffectiveResistance N u v = N.effectiveResistance u v :=
  N.mpEffectiveResistance_eq_effectiveResistance_of_connected hconn u v

theorem internalEffectiveResistance_nonneg [Fintype V] [DecidableEq V]
    (N : ResistorNetwork V) (u v : V) :
    0 ≤ internalEffectiveResistance N u v :=
  N.mpEffectiveResistance_nonneg u v

@[simp]
theorem internalEffectiveResistance_self [Fintype V] [DecidableEq V]
    (N : ResistorNetwork V) (u : V) :
    internalEffectiveResistance N u u = 0 :=
  N.mpEffectiveResistance_self u

theorem internalEffectiveResistance_comm [Fintype V] [DecidableEq V]
    (N : ResistorNetwork V) (u v : V) :
    internalEffectiveResistance N u v = internalEffectiveResistance N v u :=
  N.mpEffectiveResistance_symm u v

theorem internalEffectiveResistance_triangle [Fintype V] [DecidableEq V]
    {N : ResistorNetwork V} {u v w : V}
    (huv : N.supportGraph.Reachable u v) (hvw : N.supportGraph.Reachable v w) :
    internalEffectiveResistance N u w ≤
      internalEffectiveResistance N u v + internalEffectiveResistance N v w :=
  N.mpEffectiveResistance_triangle huv hvw

theorem internalEffectiveResistance_triangle_of_connected [Fintype V] [DecidableEq V]
    {N : ResistorNetwork V} (hconn : N.Connected) (u v w : V) :
    internalEffectiveResistance N u w ≤
      internalEffectiveResistance N u v + internalEffectiveResistance N v w :=
  N.mpEffectiveResistance_triangle (hconn.preconnected u v) (hconn.preconnected v w)

theorem internalEffectiveResistance_pos_of_ne [Fintype V] [DecidableEq V]
    {N : ResistorNetwork V} {u v : V} (huv : u ≠ v) (hreach : N.supportGraph.Reachable u v) :
    0 < internalEffectiveResistance N u v :=
  N.mpEffectiveResistance_pos_of_ne_of_reachable huv hreach

theorem internalEffectiveResistance_pos_of_ne_of_connected [Fintype V] [DecidableEq V]
    {N : ResistorNetwork V} (hconn : N.Connected) {u v : V} (huv : u ≠ v) :
    0 < internalEffectiveResistance N u v :=
  N.mpEffectiveResistance_pos_of_ne_of_reachable huv (hconn.preconnected u v)

/-- On a connected network, `internalEffectiveResistance` separates distinct vertices and hence
defines a metric on `V`. -/
theorem internalEffectiveResistance_eq_zero_iff [Fintype V] [DecidableEq V]
    {N : ResistorNetwork V} (hconn : N.Connected) {u v : V} :
    internalEffectiveResistance N u v = 0 ↔ u = v := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; exact internalEffectiveResistance_self N u⟩
  by_contra huv
  exact (internalEffectiveResistance_pos_of_ne_of_connected hconn huv).ne' h0

/-- Single-edge resistance bound: if `0 < N.conductance u v`, then routing a unit flow along the
single edge `(u, v)` gives `N.effectiveResistance u v ≤ N.resistance u v`. -/
private theorem effectiveResistance_le_resistance_of_pos [Fintype V]
    {N : ResistorNetwork V} {u v : V} (hc : 0 < N.conductance u v) :
    N.effectiveResistance u v ≤ N.resistance u v := by
  classical
  have huv : u ≠ v := fun h ↦ by
    subst h
    linarith [N.conductance_self u]
  let θ : V → V → ℝ := fun x y ↦
    (if x = u ∧ y = v then (1 : ℝ) else 0) - (if x = v ∧ y = u then 1 else 0)
  have hflow : N.IsFlow θ := by
    refine ⟨fun x y ↦ ?_, fun x y hc0 ↦ ?_⟩
    · dsimp only [θ]
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩
        simp [huv, huv.symm]
      · by_cases h2 : x = v ∧ y = u
        · rcases h2 with ⟨rfl, rfl⟩
          simp [huv, huv.symm]
        · simp [h1, h2, and_comm]
    · have h1 : ¬ (x = u ∧ y = v) := by
        rintro ⟨rfl, rfl⟩
        linarith
      have h2 : ¬ (x = v ∧ y = u) := by
        rintro ⟨rfl, rfl⟩
        rw [N.conductance_symm] at hc0
        linarith
      simp [θ, h1, h2]
  have hdiv : ∀ x : V, flowDivergence θ x = unitDemand u v x := fun x ↦ by
    rw [flowDivergence_apply]
    simp only [θ, Finset.sum_sub_distrib]
    have hs1 : (∑ y : V, if x = u ∧ y = v then (1 : ℝ) else 0) = if x = u then 1 else 0 := by
      by_cases hxu : x = u
      · simp only [hxu, true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · simp [hxu]
    have hs2 : (∑ y : V, if x = v ∧ y = u then (1 : ℝ) else 0) = if x = v then 1 else 0 := by
      by_cases hxv : x = v
      · simp only [hxv, true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · simp [hxv]
    rw [hs1, hs2, unitDemand_def]
  have henergy : N.flowEnergy θ = N.resistance u v := by
    rw [ResistorNetwork.flowEnergy_def]
    have hterm : ∀ x y : V, N.resistance x y * (θ x y) ^ 2 =
        if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then N.resistance u v else 0 := fun x y ↦ by
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩
        have h2 : ¬ (x = y ∧ y = x) := fun ⟨h, _⟩ ↦ huv h
        simp [θ, h2]
      · by_cases h2 : x = v ∧ y = u
        · rcases h2 with ⟨rfl, rfl⟩
          rw [N.resistance_symm]
          simp [θ, h1]
        · simp [θ, h1, h2]
    simp_rw [hterm]
    have hrow : ∀ x : V,
        (∑ y : V, if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then N.resistance u v else 0) =
          (if x = u then N.resistance u v else 0) + (if x = v then N.resistance u v else 0) :=
      fun x ↦ by
        by_cases hxu : x = u
        · subst hxu
          simp only [↓reduceIte, huv, false_and, or_false, true_and, Finset.sum_ite_eq',
            Finset.mem_univ, add_zero]
        · by_cases hxv : x = v
          · subst hxv
            simp only [huv.symm, false_and, false_or, true_and, ↓reduceIte, Finset.sum_ite_eq',
              Finset.mem_univ, zero_add]
          · simp [hxu, hxv]
    simp only [hrow, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  exact (N.effectiveResistance_le_flowEnergy ⟨hflow, hdiv⟩).trans_eq henergy

/-- Walk-length upper bound for effective resistance on `shapeResistorNetwork`: every walk `p`
from `u` to `v` satisfies $d^G_{\mathrm{eff}}(u, v) \le \mathrm{walkLength}(\mathrm{len}, p)$. -/
theorem internalEffectiveResistance_le_walkLength [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {len : V → V → ℝ}
    (hlen_symm : ∀ a b, len a b = len b a) (hlen_nonneg : ∀ a b, 0 ≤ len a b)
    (hlen_pos : ∀ a b, G.Adj a b → 0 < len a b) {u v : V} (p : G.Walk u v) :
    internalEffectiveResistance (shapeResistorNetwork G len hlen_symm hlen_nonneg) u v ≤
      walkLength len p := by
  set N := shapeResistorNetwork G len hlen_symm hlen_nonneg
  have hsup : N.supportGraph = G :=
    shapeResistorNetwork_supportGraph hlen_symm hlen_nonneg hlen_pos
  rw [internalEffectiveResistance_eq_variational (by rw [hsup]; exact ⟨p⟩)]
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    have hab : N.supportGraph.Reachable a b := by
      rw [hsup]
      exact hadj.reachable
    have hbc : N.supportGraph.Reachable b c := by
      rw [hsup]
      exact ⟨q⟩
    have htri := ResistorNetwork.effectiveResistance_triangle hab hbc
    have hc : 0 < N.conductance a b := by
      rw [← ResistorNetwork.supportGraph_adj, hsup]
      exact hadj
    have hstep : N.effectiveResistance a b ≤ len a b := by
      have h1 := effectiveResistance_le_resistance_of_pos hc
      rwa [shapeResistorNetwork_resistance_of_adj hlen_symm hlen_nonneg hadj
        (hlen_pos a b hadj)] at h1
    rw [walkLength_cons]
    linarith

/-- **Geodesic upper bound for effective resistance** ($d^G_{\mathrm{eff}} \le d^G_{\mathrm{geo}}$):
for a resistor network whose edge resistances are `len`, effective resistance between any
reachable pair never exceeds the shortest-path geodesic distance. -/
theorem internalEffectiveResistance_le_internalGeodesicDist [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {len : V → V → ℝ}
    (hlen_symm : ∀ a b, len a b = len b a) (hlen_nonneg : ∀ a b, 0 ≤ len a b)
    (hlen_pos : ∀ a b, G.Adj a b → 0 < len a b) {u v : V} (hreach : G.Reachable u v) :
    internalEffectiveResistance (shapeResistorNetwork G len hlen_symm hlen_nonneg) u v ≤
      internalGeodesicDist G len u v := by
  obtain ⟨p₀⟩ := hreach
  refine le_csInf ⟨walkLength len p₀, p₀, rfl⟩ ?_
  rintro _ ⟨p, rfl⟩
  exact internalEffectiveResistance_le_walkLength hlen_symm hlen_nonneg hlen_pos p

theorem internalEffectiveResistance_le_internalGeodesicDist_of_connected [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {len : V → V → ℝ}
    (hlen_symm : ∀ a b, len a b = len b a) (hlen_nonneg : ∀ a b, 0 ≤ len a b)
    (hlen_pos : ∀ a b, G.Adj a b → 0 < len a b) (hconn : G.Connected) (u v : V) :
    internalEffectiveResistance (shapeResistorNetwork G len hlen_symm hlen_nonneg) u v ≤
      internalGeodesicDist G len u v :=
  internalEffectiveResistance_le_internalGeodesicDist hlen_symm hlen_nonneg hlen_pos
    (hconn.preconnected u v)

end EffectiveResistanceMetric

/-! ### Section 3.4: Concrete Non-Vacuity Witnesses -/

section Witnesses

private theorem twoBranch_adj_iff (u v : Fin 3) :
    twoBranchPlanarShapeGraph.simpleGraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by
  rw [PlanarShapeGraph.simpleGraph_adj]
  simp only [twoBranchPlanarShapeGraph_src, twoBranchPlanarShapeGraph_dst]
  constructor
  · rintro ⟨_, e, h | h⟩
    · fin_cases e
      · exact Or.inl ⟨h.1.symm, h.2.symm⟩
      · exact Or.inr (Or.inr (Or.inl ⟨h.1.symm, h.2.symm⟩))
    · fin_cases e
      · exact Or.inr (Or.inl ⟨h.2.symm, h.1.symm⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨h.2.symm, h.1.symm⟩))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by decide, 0, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨by decide, 0, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨by decide, 1, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨by decide, 1, Or.inr ⟨rfl, rfl⟩⟩

private theorem norm_planarPt_sub (x₁ y₁ x₂ y₂ : ℝ) :
    ‖planarPt x₁ y₁ - planarPt x₂ y₂‖ = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, planarPt_apply_zero, planarPt_apply_one, Real.norm_eq_abs, sq_abs]

private theorem twoBranch_edgeArcLength_of_adj {u v : Fin 3}
    (hadj : twoBranchPlanarShapeGraph.simpleGraph.Adj u v) :
    twoBranchPlanarShapeGraph.edgeArcLength u v = 1 := by
  have h1 : ∀ e : Fin 2, (twoBranchPlanarShapeGraph.edgeCurve e).arcLength = 1 := fun e ↦ by
    rw [twoBranchPlanarShapeGraph_edgeCurve]
    fin_cases e
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, segmentPlanarCurveEdge_arcLength,
        norm_planarPt_sub]
      norm_num
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
        segmentPlanarCurveEdge_arcLength, norm_planarPt_sub]
      norm_num
  rcases hadj with ⟨hne, e₀, he₀⟩
  refine le_antisymm ?_ ?_
  · exact (twoBranchPlanarShapeGraph.edgeArcLength_le_of_edge hne e₀ he₀).trans_eq (h1 e₀)
  · refine le_csInf ⟨(twoBranchPlanarShapeGraph.edgeCurve e₀).arcLength, hne, e₀, he₀, rfl⟩ ?_
    rintro _ ⟨-, e, -, rfl⟩
    rw [h1 e]

/-- Concrete witness on `twoBranchPlanarShapeGraph` (nodes `(0,0), (1,0), (0,1)` and two orthogonal
unit-length edges meeting at `0`):
- $d_{\mathrm{euc}}(1, 2) = \sqrt{2}$,
- $d_{\mathrm{geo}}(1, 2) = 2$,
- $d_{\mathrm{eff}}(1, 2) = 2$ (series resistors on a tree),
- strict chord inequality $d_{\mathrm{euc}}(1, 2) < d_{\mathrm{geo}}(1, 2)$, and
- singular Laplacian $\det Q = 0$. -/
theorem twoBranchPlanarShapeGraph_metrics_witness :
    let G := twoBranchPlanarShapeGraph
    let N := shapeResistorNetwork G.simpleGraph G.edgeArcLength
      G.edgeArcLength_symm G.edgeArcLength_nonneg
    internalEuclideanDist G.nodePos 1 2 = Real.sqrt 2 ∧
      internalGeodesicDist G.simpleGraph G.edgeArcLength 1 2 = 2 ∧
      internalEffectiveResistance N 1 2 = 2 ∧
      internalEuclideanDist G.nodePos 1 2 <
        internalGeodesicDist G.simpleGraph G.edgeArcLength 1 2 ∧
      (graphLaplacian N).det = 0 := by
  intro G N
  have h10 : G.simpleGraph.Adj 1 0 := (twoBranch_adj_iff 1 0).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h02 : G.simpleGraph.Adj 0 2 :=
    (twoBranch_adj_iff 0 2).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hlen_pos : ∀ a b : Fin 3, G.simpleGraph.Adj a b → 0 < G.edgeArcLength a b := fun a b h ↦ by
    rw [twoBranch_edgeArcLength_of_adj h]
    exact zero_lt_one
  have hsup : N.supportGraph = G.simpleGraph :=
    shapeResistorNetwork_supportGraph G.edgeArcLength_symm G.edgeArcLength_nonneg hlen_pos
  have heuc : internalEuclideanDist G.nodePos 1 2 = Real.sqrt 2 := by
    rw [internalEuclideanDist_eq_norm]
    simp [G, norm_planarPt_sub]
    norm_num
  let hwalk12 : G.simpleGraph.Walk 1 2 :=
    SimpleGraph.Walk.cons h10 (SimpleGraph.Walk.cons h02 SimpleGraph.Walk.nil)
  have hgeo_le : internalGeodesicDist G.simpleGraph G.edgeArcLength 1 2 ≤ 2 := by
    have h := internalGeodesicDist_le_walkLength G.edgeArcLength_nonneg hwalk12
    rw [walkLength_cons, walkLength_cons, walkLength_nil,
      twoBranch_edgeArcLength_of_adj h10, twoBranch_edgeArcLength_of_adj h02] at h
    linarith
  have hpot : N.IsUnitPotential 1 2 ![1, 2, 0] := by
    rw [ResistorNetwork.isUnitPotential_iff_of_ne _ (by decide : (1 : Fin 3) ≠ 2)]
    have hc : ∀ a b : Fin 3,
        N.conductance a b =
          if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)
          then (1 : ℝ) else 0 := fun a b ↦ by
      by_cases hab : G.simpleGraph.Adj a b
      · have hcond : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) :=
          (twoBranch_adj_iff a b).mp hab
        rw [shapeResistorNetwork_conductance_of_adj G.edgeArcLength_symm
          G.edgeArcLength_nonneg hab (hlen_pos a b hab),
          twoBranch_edgeArcLength_of_adj hab]
        simp [hcond]
      · have hcond : ¬ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) :=
          fun h ↦ hab ((twoBranch_adj_iff a b).mpr h)
        rw [shapeResistorNetwork_conductance_of_not_adj G.edgeArcLength_symm
          G.edgeArcLength_nonneg hab]
        simp [hcond]
    refine ⟨?_, ?_, fun x hx1 hx2 ↦ ?_⟩
    · simp only [ResistorNetwork.netCurrent_apply, Fin.sum_univ_three, hc]
      norm_num
    · simp only [ResistorNetwork.netCurrent_apply, Fin.sum_univ_three, hc]
      norm_num
    · have hx0 : x = 0 := by omega
      subst hx0
      simp only [ResistorNetwork.netCurrent_apply, Fin.sum_univ_three, hc]
      norm_num
  have heff : internalEffectiveResistance N 1 2 = 2 := by
    rw [internalEffectiveResistance_eq_variational (by rw [hsup]; exact ⟨hwalk12⟩),
      ResistorNetwork.effectiveResistance_eq_of_isUnitPotential hpot]
    norm_num
  have hgeo : internalGeodesicDist G.simpleGraph G.edgeArcLength 1 2 = 2 := by
    have hle := internalEffectiveResistance_le_internalGeodesicDist G.edgeArcLength_symm
      G.edgeArcLength_nonneg hlen_pos ⟨hwalk12⟩
    change internalEffectiveResistance N 1 2 ≤ _ at hle
    linarith
  have hlt : internalEuclideanDist G.nodePos 1 2 <
      internalGeodesicDist G.simpleGraph G.edgeArcLength 1 2 := by
    rw [heuc, hgeo]
    have hsq : Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  exact ⟨heuc, hgeo, heff, hlt, graphLaplacian_det_eq_zero N⟩

/-- Concrete witness on the 3-node unit triangle $K_3$ (`⊤ : SimpleGraph (Fin 3)` with unit edge
lengths): parallel paths strictly reduce effective resistance below geodesic distance
($d_{\mathrm{eff}}(0, 1) = 2/3 < 1 = d_{\mathrm{geo}}(0, 1)$), while $\det Q = 0$. -/
theorem triangle_effectiveResistance_lt_geodesic_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    let len : Fin 3 → Fin 3 → ℝ := fun u v ↦ if u = v then 0 else 1
    have hsymm : ∀ u v, len u v = len v u := fun u v ↦ by
      by_cases h : u = v
      · subst h; rfl
      · simp [len, h, Ne.symm h]
    have hnonneg : ∀ u v, 0 ≤ len u v := fun u v ↦ by
      by_cases h : u = v <;> simp [len, h]
    let N := shapeResistorNetwork G len hsymm hnonneg
    N.Connected ∧
      (graphLaplacian N).det = 0 ∧
      internalEffectiveResistance N 0 1 = 2 / 3 ∧
      internalGeodesicDist G len 0 1 = 1 ∧
      internalEffectiveResistance N 0 1 < internalGeodesicDist G len 0 1 := by
  intro G len hsymm hnonneg N
  have hpos : ∀ a b : Fin 3, G.Adj a b → 0 < len a b := fun a b hab ↦ by
    have hne : a ≠ b := hab
    simp [len, hne]
  have hsup : N.supportGraph = G := shapeResistorNetwork_supportGraph hsymm hnonneg hpos
  have hconn : N.Connected := by
    rw [shapeResistorNetwork_connected_iff hsymm hnonneg hpos]
    exact SimpleGraph.Connected.mk fun u v ↦ by
      by_cases huv : u = v
      · subst huv; exact SimpleGraph.Reachable.rfl
      · exact SimpleGraph.Adj.reachable (show G.Adj u v from huv)
  have hc : ∀ a b : Fin 3, N.conductance a b = if a = b then (0 : ℝ) else 1 := fun a b ↦ by
    by_cases hab : a = b
    · subst hab
      simp [N.conductance_self a]
    · have hadj : G.Adj a b := hab
      rw [shapeResistorNetwork_conductance_of_adj hsymm hnonneg hadj (hpos a b hadj)]
      simp [len, hab]
  have hpot : N.IsUnitPotential 0 1 ![2 / 3, 0, 1 / 3] := by
    rw [ResistorNetwork.isUnitPotential_iff_of_ne _ (by decide : (0 : Fin 3) ≠ 1)]
    refine ⟨?_, ?_, fun x hx0 hx1 ↦ ?_⟩
    · simp only [ResistorNetwork.netCurrent_apply, Fin.sum_univ_three, hc]
      norm_num
    · simp only [ResistorNetwork.netCurrent_apply, Fin.sum_univ_three, hc]
      norm_num
    · have hx2 : x = 2 := by omega
      subst hx2
      simp only [ResistorNetwork.netCurrent_apply, Fin.sum_univ_three, hc]
      norm_num
  have heff : internalEffectiveResistance N 0 1 = 2 / 3 := by
    rw [internalEffectiveResistance_eq_variational_of_connected hconn 0 1,
      ResistorNetwork.effectiveResistance_eq_of_isUnitPotential hpot]
    norm_num
  have h01 : G.Adj 0 1 := by decide
  have hgeo : internalGeodesicDist G len 0 1 = 1 := by
    refine le_antisymm ?_ ?_
    · have h := internalGeodesicDist_le_walkLength hnonneg
        (SimpleGraph.Walk.cons h01 SimpleGraph.Walk.nil)
      simpa [len] using h
    · refine le_csInf ⟨1, SimpleGraph.Walk.cons h01 SimpleGraph.Walk.nil, by simp [len]⟩ ?_
      rintro _ ⟨p, rfl⟩
      cases p with
      | cons hadj q =>
        rename_i b
        have h0b : (0 : Fin 3) ≠ b := hadj
        rw [walkLength_cons]
        have h1 : len 0 b = 1 := by simp [len, h0b]
        linarith [walkLength_nonneg hnonneg q]
  refine ⟨hconn, graphLaplacian_det_eq_zero N, heff, hgeo, ?_⟩
  linarith

end Witnesses

end Papers.arxiv_2211_15514
