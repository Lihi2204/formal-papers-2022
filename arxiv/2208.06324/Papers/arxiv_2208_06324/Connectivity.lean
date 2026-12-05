module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Etgar, Nati Linial, "On the
   connectivity and diameter of geodetic graphs", arXiv:2208.06324,
   https://arxiv.org/abs/2208.06324, DOI: https://doi.org/10.1016/j.ejc.2023.103886. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06324.Components
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Three-Connectivity of Geodetic Graphs with Minimum Degree Three

This module completes the formalization of Section 2 of Asaf Etgar and
Nati Linial, *On the Connectivity and Diameter of Geodetic Graphs* (`arXiv:2208.06324`), proving
that every `2`-vertex-connected geodetic graph in which every vertex has degree at least `3` is
`3`-vertex-connected, without any finiteness assumption on the vertex type or vertex degrees.

## Main declarations

* `Papers.arxiv_2208_06324.IsGraphContraction`, `Papers.arxiv_2208_06324.linfGridGraph`,
  `Papers.arxiv_2208_06324.phiMap`, `Papers.arxiv_2208_06324.distDiff`,
  `Papers.arxiv_2208_06324.diagSlice`, `Papers.arxiv_2208_06324.rightDiagSlice`,
  `Papers.arxiv_2208_06324.leftDiagSlice`: graph contractions, the `ℓ_∞`-grid on `ℤ × ℤ`, the
  contraction `φ : V → ℤ × ℤ`, and the diagonal level slices `R_j`, `L_j`.
* `Papers.arxiv_2208_06324.neighborsInPhi`, `Papers.arxiv_2208_06324.neighborsInPhi_left`,
  `Papers.arxiv_2208_06324.exists_adj_diagSlice`: diagonal adjacency step bounds (`|k - j| ≤ 2`,
  SE/SW coordinates when `|k - j| = 2`) and existence of diagonal-jump edges across an empty
  intermediate slice.
* `Papers.arxiv_2208_06324.noAntipodalDistanceDiff`, `Papers.arxiv_2208_06324.findSquare`,
  `Papers.arxiv_2208_06324.findSquare_neg`: antipodal emptiness across opposite components and
  uniqueness of neighbors in `R_ℓ` / `R_{-ℓ}` when `R_{ℓ-1}` / `R_{1-ℓ}` is empty.
* `Papers.arxiv_2208_06324.isVertexConnected_three_of_isVertexConnected_two`,
  `Papers.arxiv_2208_06324.isVertexConnected_three_of_isVertexConnected_two_of_degree`,
  `Papers.arxiv_2208_06324.isVertexConnected_three_of_isVertexConnected_two_of_minDegree`:
  every `2`-vertex-connected geodetic graph with minimum degree at least `3` is
  `3`-vertex-connected, in general `encard`, locally finite `degree`, and finite `minDegree` forms.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2208.06324`):
* Section 2 (`main.tex:124-156`): `IsGraphContraction`, `IsGraphContraction.dist_le`,
  `IsGraphContraction.connected_image`, `linfGridGraph`, `phiMap`, `phiMap_isGraphContraction`,
  `connected_induce_image_phiMap_componentSet`, `distDiff`, `diagSlice`, `rightDiagSlice`,
  `leftDiagSlice`.
* Section 2 (`main.tex:157-163`, ): `neighborsInPhi`,
  `neighborsInPhi_left`.
* Section 2 (`main.tex:164-170`, ):
  `exists_adj_diagSlice_of_inter_nonempty`, `exists_adj_diagSlice`.
* Section 2 (`main.tex:173-180`, ):
  `noAntipodalDistanceDiff`.
* Section 2 (`main.tex:184-196`, ): `findSquare_mem`, `findSquare`,
  `findSquare_neg`.
* Section 2 (`main.tex:96-98`, `main.tex:204-211`, ):
  `isVertexConnected_three_of_isVertexConnected_two`,
  `isVertexConnected_three_of_isVertexConnected_two_of_degree`,
  `isVertexConnected_three_of_isVertexConnected_two_of_minDegree`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_06324

open SimpleGraph

/-! ### 1. Graph Contractions, `ℤ²_∞`, `φ`, and Diagonal Level Slices -/

section ContractionAndSlices

/-- A **graph contraction** from `Γ` to `Ω` is a map `f : V₁ → V₂` sending adjacent vertices
either to adjacent vertices or to the same vertex. -/
def IsGraphContraction {V₁ V₂ : Type*} (Γ : SimpleGraph V₁) (Ω : SimpleGraph V₂)
    (f : V₁ → V₂) : Prop := ∀ ⦃u v : V₁⦄, Γ.Adj u v → Ω.Adj (f u) (f v) ∨ f u = f v

/-- Definitional expansion of `IsGraphContraction`. -/
theorem isGraphContraction_def {V₁ V₂ : Type*} (Γ : SimpleGraph V₁) (Ω : SimpleGraph V₂)
    (f : V₁ → V₂) :
    IsGraphContraction Γ Ω f ↔ ∀ ⦃u v : V₁⦄, Γ.Adj u v → Ω.Adj (f u) (f v) ∨ f u = f v := Iff.rfl

/-- Characterization of `IsGraphContraction`. -/
@[simp, grind =]
theorem isGraphContraction_iff {V₁ V₂ : Type*} {Γ : SimpleGraph V₁} {Ω : SimpleGraph V₂}
    {f : V₁ → V₂} :
    IsGraphContraction Γ Ω f ↔ ∀ ⦃u v : V₁⦄, Γ.Adj u v → Ω.Adj (f u) (f v) ∨ f u = f v := Iff.rfl

private noncomputable def contractionWalk {V₁ V₂ : Type*} {Γ : SimpleGraph V₁} {Ω : SimpleGraph V₂}
    {f : V₁ → V₂} (hf : IsGraphContraction Γ Ω f) : ∀ {u v : V₁}, Γ.Walk u v → Ω.Walk (f u) (f v)
  | _, _, .nil => .nil
  | u, _, .cons (v := w) hadj p => by
    classical
    exact if h : f u = f w then (contractionWalk hf p).copy h.symm rfl
      else .cons ((hf hadj).resolve_right h) (contractionWalk hf p)

private lemma contractionWalk_length_le {V₁ V₂ : Type*} {Γ : SimpleGraph V₁} {Ω : SimpleGraph V₂}
    {f : V₁ → V₂} (hf : IsGraphContraction Γ Ω f) {u v : V₁} (p : Γ.Walk u v) :
    (contractionWalk hf p).length ≤ p.length := by
  induction p with
  | nil => simp [contractionWalk]
  | @cons u w _ hadj p ih => dsimp [contractionWalk]; split_ifs <;> simp <;> omega

/-- A graph contraction preserves vertex reachability. -/
theorem IsGraphContraction.reachable {V₁ V₂ : Type*} {Γ : SimpleGraph V₁} {Ω : SimpleGraph V₂}
    {f : V₁ → V₂} (hf : IsGraphContraction Γ Ω f) {u v : V₁} (h : Γ.Reachable u v) :
    Ω.Reachable (f u) (f v) := h.elim fun p ↦ ⟨contractionWalk hf p⟩

/-- A graph contraction is non-expanding on graph distances between reachable vertices. -/
theorem IsGraphContraction.dist_le {V₁ V₂ : Type*} {Γ : SimpleGraph V₁} {Ω : SimpleGraph V₂}
    {f : V₁ → V₂} (hf : IsGraphContraction Γ Ω f) {u v : V₁} (h : Γ.Reachable u v) :
    Ω.dist (f u) (f v) ≤ Γ.dist u v := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist; rw [← hp]
  exact (Ω.dist_le (contractionWalk hf p)).trans (contractionWalk_length_le hf p)

private noncomputable def contractionInducedWalk {V₁ V₂ : Type*} {Γ : SimpleGraph V₁}
    {Ω : SimpleGraph V₂} {f : V₁ → V₂} (hf : IsGraphContraction Γ Ω f) :
    ∀ {u v : V₁}, Γ.Walk u v → (Ω.induce (Set.range f)).Walk ⟨f u, ⟨u, rfl⟩⟩ ⟨f v, ⟨v, rfl⟩⟩
  | _, _, .nil => .nil
  | u, _, .cons (v := w) hadj p => by
    classical
    exact if h : f u = f w then (contractionInducedWalk hf p).copy (Subtype.ext h.symm) rfl
      else .cons (induce_adj.2 ((hf hadj).resolve_right h)) (contractionInducedWalk hf p)

/-- The induced image of a connected graph under a graph contraction is connected. -/
theorem IsGraphContraction.connected_image {V₁ V₂ : Type*} {Γ : SimpleGraph V₁}
    {Ω : SimpleGraph V₂} {f : V₁ → V₂} (hf : IsGraphContraction Γ Ω f) (hΓ : Γ.Connected) :
    (Ω.induce (Set.range f)).Connected := by
  rw [connected_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨_, u, rfl⟩ ⟨_, v, rfl⟩; obtain ⟨p⟩ := hΓ.preconnected u v
    exact ⟨contractionInducedWalk hf p⟩
  · obtain ⟨u⟩ := hΓ.nonempty; exact ⟨⟨f u, u, rfl⟩⟩

/-- The `ℓ_∞`-grid graph `ℤ²_∞` on `ℤ × ℤ`, where `p` and `q` are adjacent iff
`max |p.1 - q.1| |p.2 - q.2| = 1`. -/
def linfGridGraph : SimpleGraph (ℤ × ℤ) where
  Adj p q := max (p.1 - q.1).natAbs (p.2 - q.2).natAbs = 1
  symm := ⟨fun p q h ↦ by
    rw [← Int.natAbs_neg (q.1 - p.1), neg_sub, ← Int.natAbs_neg (q.2 - p.2), neg_sub]; exact h⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩

/-- Definitional expansion of `linfGridGraph`. -/
theorem linfGridGraph_def :
    linfGridGraph =
      { Adj := fun p q ↦ max (p.1 - q.1).natAbs (p.2 - q.2).natAbs = 1
        symm := ⟨fun p q h ↦ by
          rw [← Int.natAbs_neg (q.1 - p.1), neg_sub, ← Int.natAbs_neg (q.2 - p.2), neg_sub]
          exact h⟩
        loopless := ⟨fun _ h ↦ by simp at h⟩ } := rfl

/-- Adjacency characterization in `linfGridGraph`. -/
@[simp, grind =]
theorem linfGridGraph_adj (p q : ℤ × ℤ) :
    linfGridGraph.Adj p q ↔ max (p.1 - q.1).natAbs (p.2 - q.2).natAbs = 1 := Iff.rfl

/-- The visualization contraction `φ : V → ℤ × ℤ` associated to a cut pair `{x, y}` and a
component vertex set `A₁`. -/
noncomputable def phiMap {V : Type*} (G : SimpleGraph V) (x y : V) (A₁ : Set V) (v : V) :
    ℤ × ℤ :=
  @ite _ (v ∈ A₁ ∨ v = x ∨ v = y) (Classical.propDecidable _)
    ((G.dist x v : ℤ), (G.dist y v : ℤ))
    (-(G.dist y v : ℤ) + (G.dist x y : ℤ), -(G.dist x v : ℤ) + (G.dist x y : ℤ))

/-- Definitional expansion of `phiMap G x y A₁ v`. -/
theorem phiMap_def {V : Type*} (G : SimpleGraph V) (x y : V) (A₁ : Set V) (v : V) :
    phiMap G x y A₁ v =
      @ite _ (v ∈ A₁ ∨ v = x ∨ v = y) (Classical.propDecidable _)
        ((G.dist x v : ℤ), (G.dist y v : ℤ))
        (-(G.dist y v : ℤ) + (G.dist x y : ℤ), -(G.dist x v : ℤ) + (G.dist x y : ℤ)) := rfl

/-- Formula for `phiMap` on `A₁ ∪ {x, y}`. -/
theorem phiMap_of_mem_left {V : Type*} (G : SimpleGraph V) (x y : V) (A₁ : Set V) {v : V}
    (hv : v ∈ A₁ ∨ v = x ∨ v = y) :
    phiMap G x y A₁ v = ((G.dist x v : ℤ), (G.dist y v : ℤ)) := by dsimp [phiMap]; split_ifs; rfl

/-- Formula for `phiMap` outside `A₁` (which agrees on `{x, y}` as well). -/
theorem phiMap_of_notMem_left {V : Type*} (G : SimpleGraph V) (x y : V) (A₁ : Set V) {v : V}
    (hv : v ∉ A₁) :
    phiMap G x y A₁ v =
      (-(G.dist y v : ℤ) + (G.dist x y : ℤ), -(G.dist x v : ℤ) + (G.dist x y : ℤ)) := by
  dsimp [phiMap]; split_ifs with h
  · rcases h with hA | rfl | rfl
    · exact (hv hA).elim
    · simp [SimpleGraph.dist_comm]
    · simp
  · rfl

/-- Image of the cut vertex `x` under `phiMap` is `(0, d(x, y))`. -/
@[simp]
theorem phiMap_left_endpoint {V : Type*} (G : SimpleGraph V) (x y : V) (A₁ : Set V) :
    phiMap G x y A₁ x = (0, (G.dist x y : ℤ)) := by
  rw [phiMap_of_mem_left G x y A₁ (.inr (.inl rfl)), G.dist_self, SimpleGraph.dist_comm]; rfl

/-- Image of the cut vertex `y` under `phiMap` is `(d(x, y), 0)`. -/
@[simp]
theorem phiMap_right_endpoint {V : Type*} (G : SimpleGraph V) (x y : V) (A₁ : Set V) :
    phiMap G x y A₁ y = ((G.dist x y : ℤ), 0) := by
  rw [phiMap_of_mem_left G x y A₁ (.inr (.inr rfl)), G.dist_self]; rfl

/-- Along the `x, y`-geodesic, `phiMap` maps the `i`-th vertex to `(i, d(x, y) - i)`. -/
theorem phiMap_geodesicWalk_getVert {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (x y : V) (A₁ : Set V) {i : ℕ} (hi : i ≤ G.dist x y)
    (hmem : (hconn.geodesicWalk x y).getVert i ∈ A₁ ∨
      (hconn.geodesicWalk x y).getVert i = x ∨
      (hconn.geodesicWalk x y).getVert i = y) :
    phiMap G x y A₁ ((hconn.geodesicWalk x y).getVert i) =
      ((i : ℤ), ((G.dist x y : ℤ) - (i : ℤ))) := by
  let p := hconn.geodesicWalk x y
  have hp_geo : p.IsGeodesic := hconn.isGeodesic_geodesicWalk x y
  have hlen : p.length = G.dist x y := hp_geo
  have hd1 : G.dist x (p.getVert i) = i := by
    simpa using hp_geo.dist_getVert (Nat.zero_le i) (hlen ▸ hi)
  have hd2 : G.dist (p.getVert i) y = G.dist x y - i := by
    have h := hp_geo.dist_getVert (show i ≤ p.length by omega) le_rfl
    rwa [p.getVert_length, hlen] at h
  have hmem' : p.getVert i ∈ A₁ ∨ p.getVert i = x ∨ p.getVert i = y := hmem
  change phiMap G x y A₁ (p.getVert i) = _
  rw [phiMap_of_mem_left _ _ _ _ hmem', hd1, SimpleGraph.dist_comm (u := y), hd2]
  exact Prod.ext rfl (by omega)

private lemma adj_dist_diff_le_one {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (a : V) {u v : V} (hadj : G.Adj u v) :
    (G.dist a u : ℤ) - (G.dist a v : ℤ) ≤ 1 ∧ (G.dist a v : ℤ) - (G.dist a u : ℤ) ≤ 1 := by
  have h1 := hconn.dist_triangle (u := a) (v := v) (w := u)
  have h2 := hconn.dist_triangle (u := a) (v := u) (w := v)
  rw [dist_eq_one_iff_adj.mpr hadj] at h2; rw [dist_eq_one_iff_adj.mpr hadj.symm] at h1; omega

private lemma linfGridGraph_adj_of_diff_le_one {a₁ b₁ a₂ b₂ : ℤ}
    (ha : a₁ - a₂ ≤ 1 ∧ a₂ - a₁ ≤ 1) (hb : b₁ - b₂ ≤ 1 ∧ b₂ - b₁ ≤ 1) :
    linfGridGraph.Adj (a₁, b₁) (a₂, b₂) ∨ (a₁, b₁) = (a₂, b₂) := by
  by_cases heq : (a₁, b₁) = (a₂, b₂); · exact .inr heq
  left; rw [linfGridGraph_adj]
  have : a₁ ≠ a₂ ∨ b₁ ≠ b₂ := by by_contra h; push Not at h; exact heq (Prod.ext h.1 h.2)
  omega

/-- `phiMap` relative to a component `C` of `G \ {x, y}` is a graph contraction from `G` into
`linfGridGraph`. -/
theorem phiMap_isGraphContraction {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {x y : V} (C : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) :
    IsGraphContraction G linfGridGraph (phiMap G x y (componentSet G x y C)) := by
  intro u v hadj
  have hdux := adj_dist_diff_le_one hconn x hadj; have hduy := adj_dist_diff_le_one hconn y hadj
  let A₁ := componentSet G x y C
  by_cases hboth : (u ∈ A₁ ∨ u = x ∨ u = y) ∧ (v ∈ A₁ ∨ v = x ∨ v = y)
  · rw [phiMap_of_mem_left G x y A₁ hboth.1, phiMap_of_mem_left G x y A₁ hboth.2]
    exact linfGridGraph_adj_of_diff_le_one hdux hduy
  · have hunot : u ∉ A₁ := fun hu ↦ hboth ⟨.inl hu, adj_mem_set_of_componentSet hu hadj⟩
    have hvnot : v ∉ A₁ := fun hv ↦ hboth ⟨adj_mem_set_of_componentSet hv hadj.symm, .inl hv⟩
    rw [phiMap_of_notMem_left G x y A₁ hunot, phiMap_of_notMem_left G x y A₁ hvnot]
    exact linfGridGraph_adj_of_diff_le_one ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

/-- The `phiMap`-image of any connected component `C` of `G \ {x, y}` induces a connected subgraph
of `linfGridGraph`. -/
theorem connected_induce_image_phiMap_componentSet {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {x y : V}
    (C₁ C : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) :
    (linfGridGraph.induce
      (phiMap G x y (componentSet G x y C₁) '' componentSet G x y C)).Connected := by
  let A := componentSet G x y C
  let f : A → ℤ × ℤ := fun v ↦ phiMap G x y (componentSet G x y C₁) v.1
  have hcon : IsGraphContraction (G.induce A) linfGridGraph f := fun _ _ huv ↦
    phiMap_isGraphContraction hconn C₁ huv
  have himg : Set.range f = phiMap G x y (componentSet G x y C₁) '' A := by ext p; simp [f]
  rw [← himg]; exact hcon.connected_image (connected_induce_componentSet G x y C)

/-- Signed distance difference `d(v, y) - d(v, x) : ℤ`. -/
noncomputable def distDiff {V : Type*} (G : SimpleGraph V) (x y v : V) : ℤ :=
  (G.dist v y : ℤ) - (G.dist v x : ℤ)

/-- Definitional expansion of `distDiff G x y v`. -/
theorem distDiff_def {V : Type*} (G : SimpleGraph V) (x y v : V) :
    distDiff G x y v = (G.dist v y : ℤ) - (G.dist v x : ℤ) := rfl

/-- The signed distance difference at `x` equals `d(x, y)`. -/
@[simp] theorem distDiff_left {V : Type*} (G : SimpleGraph V) (x y : V) :
    distDiff G x y x = (G.dist x y : ℤ) := by simp [distDiff]

/-- The signed distance difference at `y` equals `-d(x, y)`. -/
@[simp] theorem distDiff_right {V : Type*} (G : SimpleGraph V) (x y : V) :
    distDiff G x y y = -(G.dist x y : ℤ) := by simp [distDiff, SimpleGraph.dist_comm]

/-- Triangle-inequality bound `|distDiff G x y v| ≤ d(x, y)` in a connected graph. -/
theorem abs_distDiff_le {V : Type*} {G : SimpleGraph V} (hconn : G.Connected) (x y v : V) :
    |distDiff G x y v| ≤ G.dist x y := by
  have h1 := hconn.dist_triangle (u := v) (v := x) (w := y)
  have h2 := hconn.dist_triangle (u := v) (v := y) (w := x)
  rw [SimpleGraph.dist_comm (u := y) (v := x)] at h2; rw [distDiff]
  exact abs_le.mpr ⟨by omega, by omega⟩

/-- Adjacent vertices differ in `distDiff G x y` by at most `2`. -/
theorem natAbs_sub_distDiff_le_of_adj {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (x y : V) {u v : V} (hadj : G.Adj u v) :
    (distDiff G x y v - distDiff G x y u).natAbs ≤ 2 := by
  have hdx := adj_dist_diff_le_one hconn x hadj; have hdy := adj_dist_diff_le_one hconn y hadj
  rw [distDiff, distDiff, SimpleGraph.dist_comm (u := u) (v := y),
    SimpleGraph.dist_comm (u := v) (v := y), SimpleGraph.dist_comm (u := u) (v := x),
    SimpleGraph.dist_comm (u := v) (v := x)]
  omega

/-- The `j`-th diagonal slice of a vertex set `A` with respect to `(x, y)`, augmented with
`x` when `j = G.dist x y` and `y` when `j = -G.dist x y`. -/
def diagSlice {V : Type*} (G : SimpleGraph V) (x y : V) (A : Set V) (j : ℤ) : Set V :=
  {v ∈ A | distDiff G x y v = j} ∪
    {v | (v = x ∧ j = (G.dist x y : ℤ)) ∨ (v = y ∧ j = -(G.dist x y : ℤ))}

/-- Right-hand diagonal slice `R_j` for component vertex set `A₁`. -/
abbrev rightDiagSlice {V : Type*} (G : SimpleGraph V) (x y : V) (A₁ : Set V) (j : ℤ) : Set V :=
  diagSlice G x y A₁ j

/-- Left-hand diagonal slice `L_j` for component vertex set `A₂`. -/
abbrev leftDiagSlice {V : Type*} (G : SimpleGraph V) (x y : V) (A₂ : Set V) (j : ℤ) : Set V :=
  diagSlice G x y A₂ j

/-- Definitional expansion of `diagSlice G x y A j`. -/
theorem diagSlice_def {V : Type*} (G : SimpleGraph V) (x y : V) (A : Set V) (j : ℤ) :
    diagSlice G x y A j =
      {v ∈ A | distDiff G x y v = j} ∪
        {v | (v = x ∧ j = (G.dist x y : ℤ)) ∨ (v = y ∧ j = -(G.dist x y : ℤ))} := rfl

/-- Membership characterization for `diagSlice G x y A j`. -/
@[simp, grind =]
theorem mem_diagSlice_iff {V : Type*} {G : SimpleGraph V} {x y : V} {A : Set V} {j : ℤ} {v : V} :
    v ∈ diagSlice G x y A j ↔ (v ∈ A ∧ distDiff G x y v = j) ∨
      (v = x ∧ j = (G.dist x y : ℤ)) ∨ (v = y ∧ j = -(G.dist x y : ℤ)) := by simp [diagSlice]

/-- Every vertex in `diagSlice G x y A j` has `distDiff G x y v = j`. -/
theorem distDiff_eq_of_mem_diagSlice {V : Type*} {G : SimpleGraph V} {x y : V} {A : Set V}
    {j : ℤ} {v : V} (hv : v ∈ diagSlice G x y A j) : distDiff G x y v = j := by
  rw [mem_diagSlice_iff] at hv; rcases hv with ⟨_, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [*]

/-- For strict interior indices `|j| < d(x, y)`, `diagSlice G x y A j` agrees with
`{v ∈ A | distDiff G x y v = j}`. -/
theorem mem_diagSlice_iff_of_abs_lt {V : Type*} {G : SimpleGraph V} {x y : V} {A : Set V}
    {j : ℤ} (hj : |j| < G.dist x y) {v : V} :
    v ∈ diagSlice G x y A j ↔ v ∈ A ∧ distDiff G x y v = j := by
  rw [mem_diagSlice_iff]; refine ⟨fun h ↦ h.elim id fun hxy ↦ ?_, .inl⟩
  rw [abs_lt] at hj; rcases hxy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega

/-- The cut vertex `x` always belongs to `diagSlice G x y A (d(x, y))`. -/
theorem left_mem_diagSlice {V : Type*} (G : SimpleGraph V) (x y : V) (A : Set V) :
    x ∈ diagSlice G x y A (G.dist x y : ℤ) := by simp

/-- The cut vertex `y` always belongs to `diagSlice G x y A (-d(x, y))`. -/
theorem right_mem_diagSlice {V : Type*} (G : SimpleGraph V) (x y : V) (A : Set V) :
    y ∈ diagSlice G x y A (-(G.dist x y : ℤ)) := by simp

private lemma mem_left_of_mem_diagSlice {V : Type*} {G : SimpleGraph V} {x y : V} {A₁ : Set V}
    {j : ℤ} {v : V} (hv : v ∈ diagSlice G x y A₁ j) : v ∈ A₁ ∨ v = x ∨ v = y := by
  rw [mem_diagSlice_iff] at hv
  rcases hv with ⟨h, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
  · exact .inl h
  · exact .inr (.inl h1)
  · exact .inr (.inr h2)

/-- Every vertex in `rightDiagSlice G x y A₁ j` maps under `phiMap` onto the diagonal line
`η = ξ + j`. -/
theorem phiMap_mem_diagSlice_left {V : Type*} (G : SimpleGraph V) (x y : V) (A₁ : Set V)
    {j : ℤ} {v : V} (hv : v ∈ rightDiagSlice G x y A₁ j) :
    (phiMap G x y A₁ v).2 = (phiMap G x y A₁ v).1 + j := by
  have hd := distDiff_eq_of_mem_diagSlice hv
  rw [phiMap_of_mem_left G x y A₁ (mem_left_of_mem_diagSlice hv), distDiff,
    SimpleGraph.dist_comm (u := v) (v := y), SimpleGraph.dist_comm (u := v) (v := x)] at *
  omega

/-- Every vertex in `leftDiagSlice G x y A₂ j` (with `Disjoint A₁ A₂`) maps under `phiMap` onto
the diagonal line `η = ξ + j`. -/
theorem phiMap_mem_diagSlice_right {V : Type*} (G : SimpleGraph V) (x y : V)
    {A₁ A₂ : Set V} (hdisj : Disjoint A₁ A₂) {j : ℤ} {v : V} (hv : v ∈ leftDiagSlice G x y A₂ j) :
    (phiMap G x y A₁ v).2 = (phiMap G x y A₁ v).1 + j := by
  have hd := distDiff_eq_of_mem_diagSlice hv
  rw [mem_diagSlice_iff] at hv
  rcases hv with ⟨hA₂, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [phiMap_of_notMem_left G x y A₁ (Set.disjoint_right.mp hdisj hA₂), distDiff,
      SimpleGraph.dist_comm (u := v) (v := y), SimpleGraph.dist_comm (u := v) (v := x)] at *
    omega
  · simp
  · simp

private lemma neighborsInPhi_coords {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (x y : V) {u v : V} (hadj : G.Adj u v) {j k : ℤ}
    (hu : distDiff G x y u = j) (hv : distDiff G x y v = k) :
    (k - j).natAbs ≤ 2 ∧
      (k = j - 2 →
        (G.dist x v : ℤ) = (G.dist x u : ℤ) + 1 ∧ (G.dist y v : ℤ) = (G.dist y u : ℤ) - 1) ∧
      (k = j + 2 →
        (G.dist x v : ℤ) = (G.dist x u : ℤ) - 1 ∧ (G.dist y v : ℤ) = (G.dist y u : ℤ) + 1) := by
  have hdx := adj_dist_diff_le_one hconn x hadj; have hdy := adj_dist_diff_le_one hconn y hadj
  rw [distDiff, SimpleGraph.dist_comm (u := u) (v := y),
    SimpleGraph.dist_comm (u := u) (v := x)] at hu
  rw [distDiff, SimpleGraph.dist_comm (u := v) (v := y),
    SimpleGraph.dist_comm (u := v) (v := x)] at hv
  refine ⟨by omega, fun _ ↦ ⟨by omega, by omega⟩, fun _ ↦ ⟨by omega, by omega⟩⟩

/-- **Diagonal neighbor step lemma** (`rightDiagSlice`): adjacent vertices in `R_j` and `R_k`
satisfy `|k - j| ≤ 2`, and when `|k - j| = 2`, the edge under `φ` is one of the two SE/SW
diagonal steps `(ξ, ξ + j) ~ (ξ ± 1, ξ + j ∓ 1)`. -/
theorem neighborsInPhi {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (x y : V) (A₁ : Set V) {u v : V} (hadj : G.Adj u v) {j k : ℤ}
    (hu : u ∈ rightDiagSlice G x y A₁ j) (hv : v ∈ rightDiagSlice G x y A₁ k) :
    (k - j).natAbs ≤ 2 ∧
      (k = j - 2 → phiMap G x y A₁ v = ((phiMap G x y A₁ u).1 + 1, (phiMap G x y A₁ u).2 - 1)) ∧
      (k = j + 2 → phiMap G x y A₁ v = ((phiMap G x y A₁ u).1 - 1, (phiMap G x y A₁ u).2 + 1)) := by
  have hco := neighborsInPhi_coords hconn x y hadj
    (distDiff_eq_of_mem_diagSlice hu) (distDiff_eq_of_mem_diagSlice hv)
  rw [phiMap_of_mem_left G x y A₁ (mem_left_of_mem_diagSlice hu),
    phiMap_of_mem_left G x y A₁ (mem_left_of_mem_diagSlice hv)]
  exact ⟨hco.1, fun h ↦ Prod.ext (hco.2.1 h).1 (hco.2.1 h).2,
    fun h ↦ Prod.ext (hco.2.2 h).1 (hco.2.2 h).2⟩

/-- **Diagonal neighbor step lemma** (`leftDiagSlice`): adjacent vertices in `L_j` and `L_k`
satisfy `|k - j| ≤ 2`, and when `|k - j| = 2`, the edge under `φ` is one of the two SE/SW
diagonal steps `(ξ, ξ + j) ~ (ξ ± 1, ξ + j ∓ 1)`. -/
theorem neighborsInPhi_left {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (x y : V) {A₁ A₂ : Set V} (hdisj : Disjoint A₁ A₂) (hx1 : x ∉ A₁) (hy1 : y ∉ A₁)
    {u v : V} (hadj : G.Adj u v) {j k : ℤ}
    (hu : u ∈ leftDiagSlice G x y A₂ j) (hv : v ∈ leftDiagSlice G x y A₂ k) :
    (k - j).natAbs ≤ 2 ∧
      (k = j - 2 → phiMap G x y A₁ v = ((phiMap G x y A₁ u).1 + 1, (phiMap G x y A₁ u).2 - 1)) ∧
      (k = j + 2 → phiMap G x y A₁ v = ((phiMap G x y A₁ u).1 - 1, (phiMap G x y A₁ u).2 + 1)) := by
  have hco := neighborsInPhi_coords hconn x y hadj
    (distDiff_eq_of_mem_diagSlice hu) (distDiff_eq_of_mem_diagSlice hv)
  have hnot {k' : ℤ} (w : V) (hw : w ∈ leftDiagSlice G x y A₂ k') : w ∉ A₁ := by
    rw [mem_diagSlice_iff] at hw
    rcases hw with ⟨h, _⟩ | ⟨hux, _⟩ | ⟨huy, _⟩
    · exact Set.disjoint_right.mp hdisj h
    · exact hux ▸ hx1
    · exact huy ▸ hy1
  rw [phiMap_of_notMem_left G x y A₁ (hnot u hu), phiMap_of_notMem_left G x y A₁ (hnot v hv)]
  exact ⟨hco.1, fun h ↦ by obtain ⟨h1, h2⟩ := hco.2.1 h; exact Prod.ext (by omega) (by omega),
    fun h ↦ by obtain ⟨h1, h2⟩ := hco.2.2 h; exact Prod.ext (by omega) (by omega)⟩

/-- **Existence of diagonal jump edges** (interior component version): in a connected component
`A`, if `A ∩ diagSlice j` and `A ∩ diagSlice (j - 2)` are nonempty while `A ∩ diagSlice (j - 1)` is
empty, there is an edge between `A ∩ diagSlice j` and `A ∩ diagSlice (j - 2)`. -/
theorem exists_adj_diagSlice_of_inter_nonempty {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {x y : V} {A : Set V} (hA : (G.induce A).Connected) {j : ℤ}
    (hj : (A ∩ diagSlice G x y A j).Nonempty)
    (hj2 : (A ∩ diagSlice G x y A (j - 2)).Nonempty)
    (hempty : A ∩ diagSlice G x y A (j - 1) = ∅) :
    ∃ u ∈ A ∩ diagSlice G x y A j, ∃ v ∈ A ∩ diagSlice G x y A (j - 2), G.Adj u v := by
  classical
  obtain ⟨u₀, hu₀A, hu₀j⟩ := hj; obtain ⟨v₀, hv₀A, hv₀j2⟩ := hj2
  obtain ⟨p⟩ := hA.preconnected ⟨u₀, hu₀A⟩ ⟨v₀, hv₀A⟩
  obtain ⟨d, _, hds, hdt⟩ := p.exists_boundary_dart ({w : A | j ≤ distDiff G x y w.1})
    (by change j ≤ distDiff G x y u₀; rw [distDiff_eq_of_mem_diagSlice hu₀j])
    (by change ¬ (j ≤ distDiff G x y v₀); rw [distDiff_eq_of_mem_diagSlice hv₀j2]; omega)
  change j ≤ distDiff G x y d.fst.1 at hds; change ¬ (j ≤ distDiff G x y d.snd.1) at hdt
  have hadj_G : G.Adj d.fst.1 d.snd.1 := d.adj
  have hstep := natAbs_sub_distDiff_le_of_adj hconn x y hadj_G
  rcases show distDiff G x y d.snd.1 = j - 1 ∨ distDiff G x y d.snd.1 = j - 2 by omega with h1 | h2
  · have hmem : d.snd.1 ∈ A ∩ diagSlice G x y A (j - 1) :=
      ⟨d.snd.2, by rw [mem_diagSlice_iff]; exact .inl ⟨d.snd.2, h1⟩⟩
    rw [hempty] at hmem; exact hmem.elim
  · refine ⟨d.fst.1, ⟨d.fst.2, by rw [mem_diagSlice_iff]; exact .inl ⟨d.fst.2, by omega⟩⟩,
      d.snd.1, ⟨d.snd.2, by rw [mem_diagSlice_iff]; exact .inl ⟨d.snd.2, h2⟩⟩, hadj_G⟩

/-- **Existence of diagonal jump edges** (full slice version): in a 2-vertex-connected graph,
if `diagSlice G x y (componentSet G x y C) j` and `diagSlice G x y (componentSet G x y C) (j - 2)`
are nonempty while `diagSlice G x y (componentSet G x y C) (j - 1)` is empty, there exists an edge
between the slices `j` and `j - 2`. -/
theorem exists_adj_diagSlice {V : Type*} {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) {x y : V} (hxy : x ≠ y)
    (C : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) {j : ℤ}
    (hj : (diagSlice G x y (componentSet G x y C) j).Nonempty)
    (hj2 : (diagSlice G x y (componentSet G x y C) (j - 2)).Nonempty)
    (hempty : diagSlice G x y (componentSet G x y C) (j - 1) = ∅) :
    ∃ u ∈ diagSlice G x y (componentSet G x y C) j,
      ∃ v ∈ diagSlice G x y (componentSet G x y C) (j - 2), G.Adj u v := by
  classical
  have hconn := h2.connected (by simp); let A := componentSet G x y C
  have hA : (G.induce A).Connected := connected_induce_componentSet G x y C
  have hinter_empty : A ∩ diagSlice G x y A (j - 1) = ∅ := by rw [hempty, Set.inter_empty]
  obtain ⟨u₀, hu₀⟩ := hj; obtain ⟨v₀, hv₀⟩ := hj2
  have hj_le : j ≤ G.dist x y := by
    have := abs_le.mp (abs_distDiff_le hconn x y u₀)
    rw [distDiff_eq_of_mem_diagSlice hu₀] at this; exact this.2
  have hj2_ge : -(G.dist x y : ℤ) ≤ j - 2 := by
    have := abs_le.mp (abs_distDiff_le hconn x y v₀)
    rw [distDiff_eq_of_mem_diagSlice hv₀] at this; exact this.1
  by_cases h1 : G.dist x y = 1
  · have hj1 : j = 1 := by omega
    subst hj1; exact ⟨x, by simp [h1], y, by simp [h1], G.dist_eq_one_iff_adj.mp h1⟩
  have htop_or : (A ∩ diagSlice G x y A j).Nonempty ∨
      ∃ u ∈ diagSlice G x y A j, ∃ v ∈ diagSlice G x y A (j - 2), G.Adj u v := by
    rw [mem_diagSlice_iff] at hu₀
    rcases hu₀ with ⟨huA, hdu⟩ | ⟨_, hjeq⟩ | ⟨_, hjeq⟩
    · exact .inl ⟨u₀, huA, by simp [A, huA, hdu]⟩
    · obtain ⟨w, hwA, hxw⟩ := exists_adj_left_componentSet h2 hxy C
      have hstep := natAbs_sub_distDiff_le_of_adj hconn x y hxw
      have habs := abs_le.mp (abs_distDiff_le hconn x y w); simp only [distDiff_left] at hstep
      rcases show distDiff G x y w = (G.dist x y : ℤ) ∨
          distDiff G x y w = (G.dist x y : ℤ) - 1 ∨
          distDiff G x y w = (G.dist x y : ℤ) - 2 by omega with h_t | h_m | h_b
      · exact .inl ⟨w, hwA, by simp [A, hwA, h_t, hjeq]⟩
      · have hmem : w ∈ diagSlice G x y A (j - 1) := mem_diagSlice_iff.mpr (.inl ⟨hwA, by omega⟩)
        rw [hempty] at hmem; exact hmem.elim
      · exact .inr ⟨x, by simp [hjeq], w, by simp [A, hwA, h_b, hjeq], hxw⟩
    · omega
  have hbot_or : (A ∩ diagSlice G x y A (j - 2)).Nonempty ∨
      ∃ u ∈ diagSlice G x y A j, ∃ v ∈ diagSlice G x y A (j - 2), G.Adj u v := by
    rw [mem_diagSlice_iff] at hv₀
    rcases hv₀ with ⟨hvA, hdv⟩ | ⟨_, hj2eq⟩ | ⟨_, hj2eq⟩
    · exact .inl ⟨v₀, hvA, by simp [A, hvA, hdv]⟩
    · omega
    · obtain ⟨w, hwA, hwy⟩ := exists_adj_right_componentSet h2 hxy C
      have hstep := natAbs_sub_distDiff_le_of_adj hconn x y hwy
      have habs := abs_le.mp (abs_distDiff_le hconn x y w); simp only [distDiff_right] at hstep
      rcases show distDiff G x y w = -(G.dist x y : ℤ) ∨
          distDiff G x y w = 1 - (G.dist x y : ℤ) ∨
          distDiff G x y w = 2 - (G.dist x y : ℤ) by omega with h_b | h_m | h_t
      · exact .inl ⟨w, hwA, by simp [A, hwA, h_b, hj2eq]⟩
      · have hmem : w ∈ diagSlice G x y A (j - 1) := mem_diagSlice_iff.mpr (.inl ⟨hwA, by omega⟩)
        rw [hempty] at hmem; exact hmem.elim
      · have hj_eq : j = 2 - (G.dist x y : ℤ) := by omega
        exact .inr ⟨w, by simp [A, hwA, h_t, hj_eq], y, by simp [A, hj2eq], hwy⟩
  rcases htop_or with htop | hdone
  · rcases hbot_or with hbot | hdone
    · obtain ⟨a, ha, b, hb, hadj⟩ :=
        exists_adj_diagSlice_of_inter_nonempty hconn hA htop hbot hinter_empty
      exact ⟨a, ha.2, b, hb.2, hadj⟩
    · exact hdone
  · exact hdone

end ContractionAndSlices

/-! ### 2. Antipodal Emptiness, `findSquare`, and Three-Connectivity -/

section NoTwoConnected

private lemma dist_add_dist_le_length_of_mem_support {V : Type*} {G : SimpleGraph V}
    {u v z : V} {p : G.Walk u v} (hz : z ∈ p.support) :
    G.dist u z + G.dist z v ≤ p.length := by
  classical
  have h1 : G.dist u z ≤ (p.takeUntil z hz).length := G.dist_le _
  have h2 : G.dist z v ≤ (p.dropUntil z hz).length := G.dist_le _
  have hlen : (p.takeUntil z hz).length + (p.dropUntil z hz).length = p.length := by
    rw [← Walk.length_append, p.take_spec hz]
  omega

/-- **No antipodal distance difference**: if `|j| < G.dist x y`, then two distinct components
`C₁ ≠ C₂` of `G \ {x, y}` cannot simultaneously witness `j` in `C₁` and `-j` in `C₂`. -/
theorem noAntipodalDistanceDiff {V : Type*} {G : SimpleGraph V} (hgeo : G.IsGeodetic)
    {x y : V} (C₁ C₂ : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) (hne : C₁ ≠ C₂)
    {j : ℤ} (hj : |j| < G.dist x y) :
    diagSlice G x y (componentSet G x y C₁) j = ∅ ∨
      diagSlice G x y (componentSet G x y C₂) (-j) = ∅ := by
  classical
  by_contra hcon; push Not at hcon
  obtain ⟨⟨v, hv⟩, ⟨u, hu⟩⟩ := hcon
  rw [mem_diagSlice_iff_of_abs_lt hj] at hv
  rw [mem_diagSlice_iff_of_abs_lt (by simpa using hj)] at hu
  obtain ⟨hvC₁, hdv⟩ := hv; obtain ⟨huC₂, hdu⟩ := hu; rw [abs_lt] at hj
  have hsum : G.dist u x + G.dist x v = G.dist u y + G.dist y v := by
    rw [distDiff, SimpleGraph.dist_comm (u := v) (v := y),
      SimpleGraph.dist_comm (u := v) (v := x)] at hdv
    rw [distDiff] at hdu; omega
  let w_x : G.Walk u v := (hgeo.connected.geodesicWalk u x).append (hgeo.connected.geodesicWalk x v)
  let w_y : G.Walk u v := (hgeo.connected.geodesicWalk u y).append (hgeo.connected.geodesicWalk y v)
  have hwx_len : w_x.length = G.dist u x + G.dist x v := by simp [w_x]
  have hwy_len : w_y.length = G.dist u y + G.dist y v := by simp [w_y]
  have hle_dist : G.dist u x + G.dist x v ≤ G.dist u v := by
    let r := hgeo.connected.geodesicWalk u v
    have hr_len : r.length = G.dist u v := hgeo.connected.geodesicWalk_length u v
    obtain ⟨d, hd_darts, hd_fst, hd_snd⟩ := r.exists_boundary_dart (componentSet G x y C₂) huC₂
      (Set.disjoint_left.mp (componentSet_disjoint hne) hvC₁)
    have hs_supp : d.snd ∈ r.support := r.dart_snd_mem_support_of_mem_darts hd_darts
    rcases adj_mem_set_of_componentSet hd_fst d.adj with h | h | h
    · exact (hd_snd h).elim
    · have := dist_add_dist_le_length_of_mem_support (h ▸ hs_supp); omega
    · have := dist_add_dist_le_length_of_mem_support (h ▸ hs_supp); omega
  have hwx_geo : w_x.IsGeodesic := by
    rw [Walk.isGeodesic_iff, hwx_len]; exact le_antisymm hle_dist (hwx_len ▸ G.dist_le w_x)
  have hwy_geo : w_y.IsGeodesic := by
    rw [Walk.isGeodesic_iff, hwy_len]
    exact le_antisymm (hsum ▸ hle_dist) (hwy_len ▸ G.dist_le w_y)
  have hy_wx : y ∈ w_x.support := (IsGeodetic.eq_of_isGeodesic hgeo hwx_geo hwy_geo) ▸
    (Walk.mem_support_append_iff _ _).mpr (.inl (Walk.end_mem_support _))
  rw [Walk.mem_support_append_iff] at hy_wx
  rcases hy_wx with hy1 | hy2
  · have hsp := dist_add_dist_le_length_of_mem_support hy1
    rw [hgeo.connected.geodesicWalk_length, SimpleGraph.dist_comm (u := y) (v := x)] at hsp
    rw [distDiff] at hdu; omega
  · have hsp := dist_add_dist_le_length_of_mem_support hy2
    rw [hgeo.connected.geodesicWalk_length, SimpleGraph.dist_comm (u := y) (v := v),
      SimpleGraph.dist_comm (u := x) (v := v)] at hsp
    rw [distDiff] at hdv; omega

private lemma adj_diagSlice_top_sub_two_false {V : Type*} {G : SimpleGraph V}
    (hgeo : G.IsGeodetic) {x y v u : V} (hv_ne : v ≠ x) (hadj : G.Adj v u)
    (hdv : distDiff G x y v = (G.dist x y : ℤ))
    (hdu : distDiff G x y u = (G.dist x y : ℤ) - 2) : False := by
  classical
  have hdvx_pos : 1 ≤ G.dist v x := hgeo.connected.pos_dist_of_ne hv_ne
  have htri_y := hgeo.connected.dist_triangle (u := v) (v := u) (w := y)
  have htri_x := hgeo.connected.dist_triangle (u := u) (v := v) (w := x)
  rw [dist_eq_one_iff_adj.mpr hadj] at htri_y; rw [dist_eq_one_iff_adj.mpr hadj.symm] at htri_x
  rw [distDiff] at hdv hdu
  let w₁ : G.Walk v y := (hgeo.connected.geodesicWalk v x).append (hgeo.connected.geodesicWalk x y)
  let w₂ : G.Walk v y := Walk.cons hadj (hgeo.connected.geodesicWalk u y)
  have hw₁_geo : w₁.IsGeodesic := by
    rw [Walk.isGeodesic_iff, Walk.length_append, hgeo.connected.geodesicWalk_length,
      hgeo.connected.geodesicWalk_length]; omega
  have hw₂_geo : w₂.IsGeodesic := by
    rw [Walk.isGeodesic_iff, Walk.length_cons, hgeo.connected.geodesicWalk_length]; omega
  have hx_w₂ : x ∈ w₂.support := (IsGeodetic.eq_of_isGeodesic hgeo hw₁_geo hw₂_geo) ▸
    (Walk.mem_support_append_iff _ _).mpr (.inl (Walk.end_mem_support _))
  rw [Walk.support_cons, List.mem_cons] at hx_w₂
  rcases hx_w₂ with rfl | hx_sub
  · exact hv_ne rfl
  · have hsp := dist_add_dist_le_length_of_mem_support hx_sub
    rw [hgeo.connected.geodesicWalk_length] at hsp; omega

/-- Stronger core form of `findSquare`: assuming only `diagSlice G x y A (ℓ - 1) = ∅` (together
with `2`-vertex-connectivity and geodeticity), `diagSlice G x y A ℓ = {x}`. -/
theorem findSquare_mem {V : Type*} {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (hgeo : G.IsGeodetic) {x y : V} (hxy : x ≠ y)
    (C : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent)
    (hR1 : diagSlice G x y (componentSet G x y C) ((G.dist x y : ℤ) - 1) = ∅) :
    diagSlice G x y (componentSet G x y C) (G.dist x y : ℤ) = {x} := by
  classical
  let A := componentSet G x y C
  apply Set.eq_singleton_iff_unique_mem.mpr
  refine ⟨left_mem_diagSlice G x y A, fun v hv ↦ ?_⟩
  rw [mem_diagSlice_iff] at hv
  rcases hv with ⟨hvA, hdv⟩ | ⟨hvx, _⟩ | ⟨_, heq⟩
  · exfalso
    obtain ⟨u, huA, huy⟩ := exists_adj_right_componentSet h2 hxy C
    have hu_ne_x : u ≠ x := fun h ↦ notMem_componentSet_left G x y C (h ▸ huA)
    have hduy : G.dist u y = 1 := dist_eq_one_iff_adj.mpr huy
    have hdux_pos : 1 ≤ G.dist u x := hgeo.connected.pos_dist_of_ne hu_ne_x
    have htri := hgeo.connected.dist_triangle (u := x) (v := u) (w := y)
    rw [SimpleGraph.dist_comm (u := x) (v := u), hduy] at htri
    have hdu_lt : distDiff G x y u < G.dist x y := by
      by_cases h1 : G.dist x y = 1
      · have hu_ne0 : distDiff G x y u ≠ 0 := fun h0 ↦ by
          have hmem : u ∈ diagSlice G x y A ((G.dist x y : ℤ) - 1) := by simp [A, huA, h0, h1]
          rw [hR1] at hmem; exact hmem
        rw [distDiff, hduy] at hu_ne0 ⊢; omega
      · have hpos : 1 ≤ G.dist x y := hgeo.connected.pos_dist_of_ne hxy
        rw [distDiff, hduy]; omega
    obtain ⟨q, hqA⟩ := exists_walk_in_componentSet hvA huA
    obtain ⟨d, hd_darts, hdf, hds⟩ := q.exists_boundary_dart
      {w | distDiff G x y w = (G.dist x y : ℤ)} hdv (fun h ↦ hdu_lt.ne h)
    have hdf_A : d.fst ∈ A := hqA d.fst (q.dart_fst_mem_support_of_mem_darts hd_darts)
    have hds_A : d.snd ∈ A := hqA d.snd (q.dart_snd_mem_support_of_mem_darts hd_darts)
    have hstep := natAbs_sub_distDiff_le_of_adj hgeo.connected x y d.adj
    have habs := abs_le.mp (abs_distDiff_le hgeo.connected x y d.snd)
    change distDiff G x y d.fst = (G.dist x y : ℤ) at hdf
    change distDiff G x y d.snd ≠ (G.dist x y : ℤ) at hds
    have hds_ne_mid : distDiff G x y d.snd ≠ (G.dist x y : ℤ) - 1 := fun hmid ↦ by
      have hmem : d.snd ∈ diagSlice G x y A ((G.dist x y : ℤ) - 1) := by simp [A, hds_A, hmid]
      rw [hR1] at hmem; exact hmem
    exact adj_diagSlice_top_sub_two_false hgeo
      (fun h ↦ by rw [h] at hdf_A; exact notMem_componentSet_left G x y C hdf_A)
      d.adj hdf (by omega)
  · exact hvx
  · have hpos : 1 ≤ G.dist x y := hgeo.connected.pos_dist_of_ne hxy; omega

private lemma findSquare_core {V : Type*} {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (hgeo : G.IsGeodetic) {x y : V} (hxy : x ≠ y)
    (C : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent)
    (hR1 : diagSlice G x y (componentSet G x y C) ((G.dist x y : ℤ) - 1) = ∅) :
    diagSlice G x y (componentSet G x y C) (G.dist x y : ℤ) = {x} ∧
      ∀ z : V, (z ∈ componentSet G x y C ∨ z ∈ (hgeo.connected.geodesicWalk x y).support) →
        G.Adj x z → z = (hgeo.connected.geodesicWalk x y).getVert 1 := by
  classical
  have htop := findSquare_mem h2 hgeo hxy C hR1
  refine ⟨htop, fun z hz hadj ↦ ?_⟩
  let piWalk := hgeo.connected.geodesicWalk x y
  have hpi_geo : piWalk.IsGeodesic := hgeo.connected.isGeodesic_geodesicWalk x y
  rcases hz with hzC | hz_pi
  · have hz_ne_x : z ≠ x := fun h ↦ notMem_componentSet_left G x y C (h ▸ hzC)
    have hzx : G.dist z x = 1 := dist_eq_one_iff_adj.mpr hadj.symm
    have htri1 := hgeo.connected.dist_triangle (u := z) (v := x) (w := y)
    have htri2 := hgeo.connected.dist_triangle (u := x) (v := z) (w := y)
    rw [hzx] at htri1; rw [SimpleGraph.dist_comm (u := x) (v := z), hzx] at htri2
    rcases show distDiff G x y z = (G.dist x y : ℤ) ∨
        distDiff G x y z = (G.dist x y : ℤ) - 1 ∨
        distDiff G x y z = (G.dist x y : ℤ) - 2 by rw [distDiff, hzx]; omega with
      h_top | h_mid | h_bot
    · have hz_top : z ∈ diagSlice G x y (componentSet G x y C) (G.dist x y : ℤ) := by
        simp [hzC, h_top]
      rw [htop, Set.mem_singleton_iff] at hz_top; exact (hz_ne_x hz_top).elim
    · have hz_mid : z ∈ diagSlice G x y (componentSet G x y C) ((G.dist x y : ℤ) - 1) := by
        simp [hzC, h_mid]
      rw [hR1] at hz_mid; exact hz_mid.elim
    · have h1 : 1 ≤ G.dist x y := hgeo.connected.pos_dist_of_ne hxy
      have hdzy : G.dist z y = G.dist x y - 1 := by rw [distDiff, hzx] at h_bot; omega
      let q : G.Walk x y := Walk.cons hadj (hgeo.connected.geodesicWalk z y)
      have hq_geo : q.IsGeodesic := by
        rw [Walk.isGeodesic_iff, Walk.length_cons, hgeo.connected.geodesicWalk_length, hdzy]; omega
      simpa [q] using congrArg (fun r : G.Walk x y ↦ r.getVert 1)
        (IsGeodetic.geodesicWalk_unique hgeo hq_geo)
  · obtain ⟨k, rfl, hkl⟩ := Walk.mem_support_iff_exists_getVert.mp hz_pi
    have hdk : G.dist x (piWalk.getVert k) = k := by
      simpa using hpi_geo.dist_getVert (Nat.zero_le k) hkl
    rw [dist_eq_one_iff_adj.mpr hadj] at hdk; rw [← hdk]

/-- **Square-elimination lemma** (`R_ℓ = {x}`): whenever `R_{ℓ-1} = ∅`, we already have
`R_ℓ = {x}` (generalizing the assumption `R_{ℓ-1} = R_{ℓ-3} = ∅`), and in particular `x₁` (the
second vertex of `geodesicWalk x y`, which equals `y` if `ℓ = 1`) is the only neighbor of `x` in
`A ∪ Π`. -/
theorem findSquare {V : Type*} {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (hgeo : G.IsGeodetic) {x y : V} (hxy : x ≠ y)
    (C : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent)
    (hR1 : diagSlice G x y (componentSet G x y C) ((G.dist x y : ℤ) - 1) = ∅) :
    diagSlice G x y (componentSet G x y C) (G.dist x y : ℤ) = {x} ∧
      ∀ z : V, (z ∈ componentSet G x y C ∨ z ∈ (hgeo.connected.geodesicWalk x y).support) →
        G.Adj x z → z = (hgeo.connected.geodesicWalk x y).getVert 1 :=
  findSquare_core h2 hgeo hxy C hR1

private lemma diagSlice_swapComponentIso {V : Type*} {G : SimpleGraph V} (x y : V)
    (C : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) (k : ℤ) :
    diagSlice G y x (componentSet G y x ((swapComponentIso G x y).connectedComponentEquiv C)) k =
      diagSlice G x y (componentSet G x y C) (-k) := by
  ext v; simp only [mem_diagSlice_iff, componentSet_swapComponentIso, distDiff,
    SimpleGraph.dist_comm (u := y) (v := x)]
  constructor <;> rintro (⟨hA, hd⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩)
  · exact .inl ⟨hA, by omega⟩
  · exact .inr (.inr ⟨rfl, by omega⟩)
  · exact .inr (.inl ⟨rfl, by omega⟩)
  · exact .inl ⟨hA, by omega⟩
  · exact .inr (.inr ⟨rfl, by omega⟩)
  · exact .inr (.inl ⟨rfl, by omega⟩)

/-- Symmetric form of `findSquare` for `R_{-ℓ} = {y}` whenever `R_{1-ℓ} = ∅`. -/
theorem findSquare_neg {V : Type*} {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (hgeo : G.IsGeodetic) {x y : V} (hxy : x ≠ y)
    (C : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent)
    (hR1 : diagSlice G x y (componentSet G x y C) (1 - (G.dist x y : ℤ)) = ∅) :
    diagSlice G x y (componentSet G x y C) (-(G.dist x y : ℤ)) = {y} ∧
      ∀ z : V, (z ∈ componentSet G x y C ∨ z ∈ (hgeo.connected.geodesicWalk x y).support) →
        G.Adj y z → z = (hgeo.connected.geodesicWalk x y).penultimate := by
  classical
  let C' := (swapComponentIso G x y).connectedComponentEquiv C
  have hR1' : diagSlice G y x (componentSet G y x C') ((G.dist y x : ℤ) - 1) = ∅ := by
    rw [diagSlice_swapComponentIso, SimpleGraph.dist_comm (u := y) (v := x)]
    convert hR1 using 2; omega
  obtain ⟨htop, hadj⟩ := findSquare h2 hgeo hxy.symm C' hR1'
  rw [diagSlice_swapComponentIso, SimpleGraph.dist_comm (u := y) (v := x)] at htop
  refine ⟨htop, fun z hz hyz ↦ ?_⟩
  have hrev : (hgeo.connected.geodesicWalk x y).reverse = hgeo.connected.geodesicWalk y x :=
    IsGeodetic.geodesicWalk_unique hgeo (hgeo.connected.isGeodesic_geodesicWalk x y).reverse
  have hpen : (hgeo.connected.geodesicWalk x y).penultimate =
      (hgeo.connected.geodesicWalk y x).getVert 1 := by simp [← hrev, Walk.snd_reverse]
  rw [hpen]; refine hadj z ?_ hyz
  rcases hz with hzC | hz_pi
  · rw [componentSet_swapComponentIso]; exact .inl hzC
  · right; rwa [← hrev, Walk.support_reverse, List.mem_reverse]

private lemma diagSlice_top_sub_one_nonempty {V : Type*} {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (hgeo : G.IsGeodetic) {x y : V} (hxy : x ≠ y)
    (h2l : 2 ≤ G.dist x y)
    (C₁ C₂ : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) (h12 : C₁ ≠ C₂)
    (hx₁_A₁ : (hgeo.connected.geodesicWalk x y).getVert 1 ∈ componentSet G x y C₁)
    (hL_sub2 : diagSlice G x y (componentSet G x y C₂) ((G.dist x y : ℤ) - 2) = ∅) :
    (diagSlice G x y (componentSet G x y C₂) ((G.dist x y : ℤ) - 1)).Nonempty := by
  let A₂ := componentSet G x y C₂
  obtain ⟨v_x, hvx_A₂, hxv⟩ := exists_adj_left_componentSet h2 hxy C₂
  have hd1 : G.dist v_x x = 1 := dist_eq_one_iff_adj.mpr hxv.symm
  have htri1 := hgeo.connected.dist_triangle (u := v_x) (v := x) (w := y)
  have htri2 := hgeo.connected.dist_triangle (u := x) (v := v_x) (w := y)
  rw [hd1] at htri1; rw [SimpleGraph.dist_comm (u := x) (v := v_x), hd1] at htri2
  have hdvx_not_sub2 : distDiff G x y v_x ≠ (G.dist x y : ℤ) - 2 := by
    intro heq
    have hvy : G.dist v_x y = G.dist x y - 1 := by rw [distDiff, hd1] at heq; omega
    let q : G.Walk x y := Walk.cons hxv (hgeo.connected.geodesicWalk v_x y)
    have hq_geo : q.IsGeodesic := by
      rw [Walk.isGeodesic_iff, Walk.length_cons, hgeo.connected.geodesicWalk_length, hvy]; omega
    have hvx_eq : v_x = (hgeo.connected.geodesicWalk x y).getVert 1 := by
      simpa [q] using congrArg (fun r : G.Walk x y ↦ r.getVert 1)
        (IsGeodetic.geodesicWalk_unique hgeo hq_geo)
    exact Set.disjoint_left.mp (componentSet_disjoint h12) (hvx_eq ▸ hx₁_A₁) hvx_A₂
  have hdvx_cases : distDiff G x y v_x = (G.dist x y : ℤ) - 1 ∨
      distDiff G x y v_x = (G.dist x y : ℤ) := by rw [distDiff, hd1] at *; omega
  rcases hdvx_cases with hmid | htop
  · exact ⟨v_x, by simp [hvx_A₂, hmid]⟩
  · obtain ⟨v_y, hvy_A₂, hvy⟩ := exists_adj_right_componentSet h2 hxy C₂
    have hdvy1 : G.dist v_y y = 1 := dist_eq_one_iff_adj.mpr hvy
    have hdvy_lt : distDiff G x y v_y < (G.dist x y : ℤ) := by rw [distDiff, hdvy1]; omega
    obtain ⟨q, hqA₂⟩ := exists_walk_in_componentSet hvx_A₂ hvy_A₂
    obtain ⟨d, hd_darts, hdf, hds⟩ := q.exists_boundary_dart
      {w | distDiff G x y w = (G.dist x y : ℤ)} htop hdvy_lt.ne
    have hds_A₂ : d.snd ∈ A₂ := hqA₂ d.snd (q.dart_snd_mem_support_of_mem_darts hd_darts)
    have hstep := natAbs_sub_distDiff_le_of_adj hgeo.connected x y d.adj
    have habs := abs_le.mp (abs_distDiff_le hgeo.connected x y d.snd)
    change distDiff G x y d.fst = (G.dist x y : ℤ) at hdf
    change distDiff G x y d.snd ≠ (G.dist x y : ℤ) at hds
    have hds_ne_sub2 : distDiff G x y d.snd ≠ (G.dist x y : ℤ) - 2 := fun h2 ↦ by
      have hmem : d.snd ∈ diagSlice G x y A₂ ((G.dist x y : ℤ) - 2) := by simp [A₂, hds_A₂, h2]
      rw [hL_sub2] at hmem; exact hmem
    exact ⟨d.snd, by simp [A₂, hds_A₂, show distDiff G x y d.snd = (G.dist x y : ℤ) - 1 by omega]⟩

/-- **Three-connectivity of 2-vertex-connected geodetic graphs**: every 2-vertex-connected geodetic
graph `G` in which every vertex has degree at least `3` (`3 ≤ (G.neighborSet v).encard`) is
3-vertex-connected. No finiteness assumption on `V` or vertex degrees is needed. -/
theorem isVertexConnected_three_of_isVertexConnected_two {V : Type*} {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (hgeo : G.IsGeodetic)
    (hdeg : ∀ v : V, 3 ≤ (G.neighborSet v).encard) : G.IsVertexConnected 3 := by
  classical
  have hcard4 : (4 : ℕ∞) ≤ ENat.card V := by
    obtain ⟨v₀⟩ := h2.nonempty
    calc (4 : ℕ∞) = 3 + 1 := by norm_num
      _ ≤ (G.neighborSet v₀).encard + 1 := add_le_add (hdeg v₀) le_rfl
      _ = (insert v₀ (G.neighborSet v₀)).encard :=
        (Set.encard_insert_of_notMem fun h ↦ G.irrefl h).symm
      _ ≤ (Set.univ : Set V).encard := Set.encard_le_encard (Set.subset_univ _)
      _ = ENat.card V := Set.encard_univ V
  rw [isVertexConnected_iff]
  refine ⟨by norm_num at hcard4 ⊢; exact hcard4, ?_⟩
  by_contra hnot; push Not at hnot
  obtain ⟨s₀, hs₀, hcut₀⟩ := hnot
  have hs₀_ge2 : (2 : ℕ∞) ≤ s₀.encard := by
    by_contra! hlt; exact hcut₀ ((isVertexConnected_iff.mp h2).2 hlt)
  obtain ⟨x₀, y₀, hx₀y₀, rfl⟩ := Set.encard_eq_two.mp
    (le_antisymm (Order.le_of_lt_add_one hs₀) hs₀_ge2)
  let P : ℕ → Prop := fun ℓ ↦
    ∃ x y : V, x ≠ y ∧ G.dist x y = ℓ ∧ ¬ (G.induce ({x, y}ᶜ : Set V)).Preconnected
  have hP : ∃ ℓ, P ℓ := ⟨G.dist x₀ y₀, x₀, y₀, hx₀y₀, rfl, hcut₀⟩
  let ℓ := Nat.find hP
  obtain ⟨x, y, hxy, hdist_xy, hcut⟩ := Nat.find_spec hP
  have hmin : ∀ x' y' : V, x' ≠ y' → G.dist x' y' < ℓ →
      (G.induce ({x', y'}ᶜ : Set V)).Preconnected := fun x' y' hx'y' hlt ↦ by
    by_contra hcut'; exact Nat.find_min hP hlt ⟨x', y', hx'y', rfl, hcut'⟩
  have hℓ_pos : 1 ≤ ℓ := by
    change 1 ≤ Nat.find hP; rw [← hdist_xy]; exact hgeo.connected.pos_dist_of_ne hxy
  by_cases hℓ1 : ℓ = 1
  · have hd1 : G.dist x y = 1 := hdist_xy.trans hℓ1
    obtain ⟨C₁, C₂, h12, _⟩ := exists_two_components h2 hgeo hxy hcut
    have hanti := noAntipodalDistanceDiff hgeo C₁ C₂ h12 (j := 0) (by simp [hd1])
    have h_case (C : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent)
        (h0 : diagSlice G x y (componentSet G x y C) 0 = ∅) : False := by
      have hsq := findSquare_mem h2 hgeo hxy C (by simpa [hd1] using h0)
      obtain ⟨w, hwC, hwx⟩ := exists_adj_left_componentSet h2 hxy C
      have hw_ne_x : w ≠ x := fun h ↦ notMem_componentSet_left G x y C (h ▸ hwC)
      have hw_ne_y : w ≠ y := fun h ↦ notMem_componentSet_right G x y C (h ▸ hwC)
      have hdw_x : G.dist w x = 1 := dist_eq_one_iff_adj.mpr hwx.symm
      have hdw_y_pos : 1 ≤ G.dist w y := hgeo.connected.pos_dist_of_ne hw_ne_y
      have hdw_y_le : G.dist w y ≤ 2 := by
        have := hgeo.connected.dist_triangle (u := w) (v := x) (w := y); omega
      rcases show distDiff G x y w = 0 ∨ distDiff G x y w = 1 by rw [distDiff, hdw_x]; omega with
        hw0 | hw1
      · have hw0_mem : w ∈ diagSlice G x y (componentSet G x y C) 0 := by simp [hwC, hw0]
        rw [h0] at hw0_mem; exact hw0_mem
      · have hmem : w ∈ diagSlice G x y (componentSet G x y C) (G.dist x y : ℤ) := by
          simp [hwC, hw1, hd1]
        rw [hsq, Set.mem_singleton_iff] at hmem; exact hw_ne_x hmem
    rcases hanti with h0 | h0
    · exact h_case C₁ h0
    · exact h_case C₂ (by simpa using h0)
  · have h2l : 2 ≤ ℓ := by omega
    have h2dist : 2 ≤ G.dist x y := by rw [hdist_xy]; exact h2l
    let piWalk := hgeo.connected.geodesicWalk x y; let x₁ := piWalk.getVert 1
    have hx₁_not : x₁ ∉ ({x, y} : Set V) :=
      getVert_geodesicWalk_notMem_pair hgeo Nat.zero_lt_one (by omega)
    let C₁ := (G.induce ({x, y}ᶜ : Set V)).connectedComponentMk ⟨x₁, hx₁_not⟩
    have hx₁_C₁ : x₁ ∈ componentSet G x y C₁ := mem_componentSet_of_mem_compl hx₁_not
    obtain ⟨Ca, Cb, hCab, hall⟩ := exists_two_components h2 hgeo hxy hcut
    obtain ⟨C₂, h12⟩ : ∃ C₂, C₁ ≠ C₂ := by
      rcases hall C₁ with rfl | rfl
      · exact ⟨Cb, hCab⟩
      · exact ⟨Ca, hCab.symm⟩
    have hpi_geo : piWalk.IsGeodesic := hgeo.connected.isGeodesic_geodesicWalk x y
    have hpi_len : piWalk.length = G.dist x y := hpi_geo
    have hx₁_dist_y : G.dist x₁ y = G.dist x y - 1 := by
      have h := hpi_geo.dist_getVert (show 1 ≤ piWalk.length by omega) le_rfl
      rwa [piWalk.getVert_length, hpi_len] at h
    have hx₁_diff : distDiff G x y x₁ = (G.dist x y : ℤ) - 2 := by
      have hd1 : G.dist x x₁ = 1 := by
        simpa [x₁] using hpi_geo.dist_getVert (Nat.zero_le 1) (by omega)
      rw [distDiff, SimpleGraph.dist_comm (u := x₁) (v := x), hd1, hx₁_dist_y]; omega
    have hL_sub2 : diagSlice G x y (componentSet G x y C₂) (2 - (G.dist x y : ℤ)) = ∅ := by
      have hne : diagSlice G x y (componentSet G x y C₁) ((G.dist x y : ℤ) - 2) ≠ ∅ :=
        Set.nonempty_iff_ne_empty.mp ⟨x₁, by simp [hx₁_C₁, hx₁_diff]⟩
      rcases noAntipodalDistanceDiff hgeo C₁ C₂ h12 (j := (G.dist x y : ℤ) - 2)
          (by rw [abs_lt]; omega) with hem | hem
      · exact (hne hem).elim
      · convert hem using 2; omega
    let e := (swapComponentIso G x y).connectedComponentEquiv
    have hbot_ne : (diagSlice G x y (componentSet G x y C₂) (1 - (G.dist x y : ℤ))).Nonempty := by
      have hrev : piWalk.reverse = hgeo.connected.geodesicWalk y x :=
        IsGeodetic.geodesicWalk_unique hgeo (hgeo.connected.isGeodesic_geodesicWalk x y).reverse
      have hx₁' : (hgeo.connected.geodesicWalk y x).getVert 1 ∈ componentSet G y x (e C₁) := by
        rw [componentSet_swapComponentIso, ← hrev, Walk.getVert_reverse,
          show piWalk.length - 1 = G.dist x y - 1 by omega]
        exact (mem_componentSet_iff.mp hx₁_C₁).2 ▸
          mem_componentSet_getVert_geodesicWalk hgeo h2dist (by omega) (by omega)
      have hsub2' : diagSlice G y x (componentSet G y x (e C₂)) ((G.dist y x : ℤ) - 2) = ∅ := by
        rw [diagSlice_swapComponentIso, SimpleGraph.dist_comm (u := y) (v := x)]
        convert hL_sub2 using 2; omega
      obtain ⟨w, hw⟩ := diagSlice_top_sub_one_nonempty h2 hgeo hxy.symm
        (by simpa [SimpleGraph.dist_comm] using h2dist) (e C₁) (e C₂) (e.injective.ne h12)
        hx₁' hsub2'
      rw [diagSlice_swapComponentIso, SimpleGraph.dist_comm (u := y) (v := x)] at hw
      exact ⟨w, by convert hw using 2; omega⟩
    have hR1 : diagSlice G x y (componentSet G x y C₁) ((G.dist x y : ℤ) - 1) = ∅ := by
      rcases noAntipodalDistanceDiff hgeo C₁ C₂ h12 (j := (G.dist x y : ℤ) - 1)
          (by rw [abs_lt]; omega) with hem | hem
      · exact hem
      · exfalso
        have hbot' : diagSlice G x y (componentSet G x y C₂) (1 - (G.dist x y : ℤ)) = ∅ := by
          convert hem using 2; omega
        exact Set.nonempty_iff_ne_empty.mp hbot_ne hbot'
    have hsq := (findSquare_core h2 hgeo hxy C₁ hR1).2
    have hx₁_ne_y : x₁ ≠ y := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx₁_not; exact hx₁_not.2
    have hcut_x₁y : ¬ (G.induce ({x₁, y}ᶜ : Set V)).Preconnected := by
      have hsub : ¬ G.neighborSet x₁ ⊆ ({x, y} : Set V) := fun hle ↦ by
        have h32 : (3 : ℕ∞) ≤ 2 :=
          (hdeg x₁).trans ((Set.encard_le_encard hle).trans (Set.encard_pair hxy).le)
        norm_num at h32
      rw [Set.not_subset] at hsub; obtain ⟨w, hw_adj, hw_not⟩ := hsub
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw_not
      have hw_C₁ : w ∈ componentSet G x y C₁ :=
        mem_componentSet_of_adj hx₁_C₁ hw_adj hw_not.1 hw_not.2
      have hx_not_cut : x ∉ ({x₁, y} : Set V) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun heq ↦ hx₁_not (by simp [heq.symm]), hxy⟩
      have hw_not_cut : w ∉ ({x₁, y} : Set V) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hw_adj.ne', hw_not.2⟩
      intro hpre; obtain ⟨q⟩ := hpre ⟨x, hx_not_cut⟩ ⟨w, hw_not_cut⟩
      let q_G := (q.map (Embedding.induce ({x₁, y}ᶜ : Set V)).toHom).copy rfl rfl
      have hq_not (a : V) (ha : a ∈ ({x₁, y} : Set V)) : a ∉ q_G.support := fun hmem ↦ by
        rw [Walk.support_copy, Walk.support_map, List.mem_map] at hmem
        obtain ⟨⟨z, hz⟩, _, hza⟩ := hmem
        have : z = a := hza; rw [← this] at ha; exact hz ha
      obtain ⟨d, hd_darts, hd_fst, hd_snd⟩ := q_G.reverse.exists_boundary_dart
        (componentSet G x y C₁) hw_C₁ (notMem_componentSet_left G x y C₁)
      have hd_eq_x : d.snd = x := by
        rcases adj_mem_set_of_componentSet hd_fst d.adj with h | h | h
        · exact (hd_snd h).elim
        · exact h
        · have hy_supp := q_G.reverse.dart_snd_mem_support_of_mem_darts hd_darts
          rw [Walk.support_reverse, List.mem_reverse, h] at hy_supp
          exact (hq_not y (by simp) hy_supp).elim
      have hx₁_supp := hsq d.fst (.inl hd_fst) (hd_eq_x ▸ d.adj.symm) ▸
        q_G.reverse.dart_fst_mem_support_of_mem_darts hd_darts
      rw [Walk.support_reverse, List.mem_reverse] at hx₁_supp
      exact hq_not x₁ (by simp) hx₁_supp
    exact hcut_x₁y (hmin x₁ y hx₁_ne_y (by omega))

/-- **Degree form of 3-connectivity**: every locally finite 2-vertex-connected geodetic graph
in which every vertex has degree at least `3` is 3-vertex-connected. -/
theorem isVertexConnected_three_of_isVertexConnected_two_of_degree {V : Type*}
    {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)] (h2 : G.IsVertexConnected 2)
    (hgeo : G.IsGeodetic) (hdeg : ∀ v : V, 3 ≤ G.degree v) : G.IsVertexConnected 3 :=
  isVertexConnected_three_of_isVertexConnected_two h2 hgeo fun v ↦ by
    rw [G.encard_neighborSet v]; exact_mod_cast hdeg v

/-- **Minimum-degree form of 3-connectivity**: every finite 2-vertex-connected geodetic graph
with minimum degree `3 ≤ G.minDegree` is 3-vertex-connected. -/
theorem isVertexConnected_three_of_isVertexConnected_two_of_minDegree {V : Type*}
    {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2)
    (hgeo : G.IsGeodetic) (hmin : 3 ≤ G.minDegree) : G.IsVertexConnected 3 :=
  isVertexConnected_three_of_isVertexConnected_two_of_degree h2 hgeo fun v ↦
    hmin.trans (G.minDegree_le_degree v)

end NoTwoConnected
end Papers.arxiv_2208_06324
end
