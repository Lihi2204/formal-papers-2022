module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiran R. Bhutani, Ravi Kalpathy, Hosam
   Mahmoud, "Random multi-hooking networks", arXiv:2205.01148 (v1),
   https://arxiv.org/abs/2205.01148v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01148.BuildingSequence
public import PaperLib.Combinatorics.Graph.Degree
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Set.Card

/-!
# Multigraph Hooking Construction and Structural Recurrences

This module formalizes the multigraph model, single-step and multi-step hooking operations,
and exact structural recurrences from Sections 3, 4.1, 4.2, and 4.3 of Bhutani, Kalpathy, and
Mahmoud, *Random multi-hooking networks* (`arXiv:2205.01148v1`) under standard Lean axioms:

* multigraph vertex degrees via canonical `Graph.degree` (`PaperLib.Combinatorics.Graph.Degree`,
  counting self-loops twice and parallel edges with multiplicity on Mathlib's `Graph α β`),
  positivity on nontrivial connected multigraphs (`one_le_degree_of_connected`), and degree-count
  observables `degVerts`, `degCount`, minimum seed degree `minDeg`, and hook indicator
  `hookHasMinDeg`;
* distance-based invariants `nodeDepth`, `totalPathLength`, `avgDepth`, `natEccent`, and
  `graphDiam` via `Graph.toSimpleGraph`;
* the single-step hooking multigraph `hookStep G G₀ h L` fusing the hook $h \in V(G_0)$ of each
  copy $\ell \in L \subseteq V(G)$ with the latch $\ell$ (without requiring `[DecidableEq α₀]`),
  establishing exact structural recurrences for vertex count, edge count,
  vertex degrees, smallest-degree vertex count, and multi-step deterministic
  network trajectories `hookingGraph`;
* concrete instantiation of the 3-vertex, 4-edge seed multigraph `fig1Seed` of Figure 1.

## Main declarations

* `one_le_degree_of_connected`, `degVerts`, `degCount`, `minDeg`, `hookHasDeg`, `hookHasMinDeg`:
  degree-profile observables built on `Graph.degree`.
* `nodeDepth`, `totalPathLength`, `avgDepth`, `natEccent`, `graphDiam`: distance invariants.
* `fuseVertex`, `hookStep`, `ncard_vertexSet_hookStep`, `ncard_edgeSet_hookStep`,
  `degree_hookStep_inl`, `degree_hookStep_inr`, `degCount_hookStep_real`:
  single-step hooking construction and structural transition equations.
* `HookingVert`, `HookingEdge`, `hookingGraph`, `embedSeedVert`: multi-step hooking trajectory.
* `fig1Seed`: concrete realization of the Figure 1 seed multigraph.

## Source correspondence

* Section 3: `fuseVertex`, `hookStep`, `ncard_vertexSet_hookStep`, `hookingGraph`,
  `ncard_vertexSet_hookingGraph`, `fig1Seed`.
* Section 4.1 (`\label{Theo:deg}` step degree update): `degree_hookStep_inl`,
  `degree_hookStep_inr`.
* Section 4.2 (Edge count recurrence): `ncard_edgeSet_hookStep`, `ncard_edgeSet_hookingGraph`.
* Section 4.3: `minDeg`, `degCount`,
  `hookHasMinDeg`, `degCount_hookStep`, `degCount_hookStep_real`.

## Formalization Notes

None.
-/

public section

open Filter Finset Set
open scoped Graph

namespace Papers.arxiv_2205_01148

/-! ### Degree-profile and metric observables on `Graph` -/

/-- In a connected multigraph with at least two vertices, every vertex in `V(G)` has multigraph
degree at least `1`. -/
theorem one_le_degree_of_connected {α β : Type*} {G : Graph α β}
    (hconn : G.toSimpleGraph.Connected) (hcard : 2 ≤ V(G).ncard) (hV : V(G).Finite)
    (hE : E(G).Finite) {v : α} (hv : v ∈ V(G)) :
    1 ≤ G.degree v := by
  have : Finite V(G) := hV
  have : Finite E(G) := hE
  have hnt : V(G).Nontrivial := Set.one_lt_ncard_iff_nontrivial.mp (by omega)
  obtain ⟨w, hw, hne⟩ := hnt.exists_ne v
  obtain ⟨p⟩ := hconn ⟨v, hv⟩ ⟨w, hw⟩
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ u _ hadj _ =>
    obtain ⟨_, e, he⟩ := hadj
    have hpos : 0 < (G.incidenceSet v).ncard :=
      (Set.ncard_pos (hE.subset (G.incidenceSet_subset_edgeSet v))).mpr ⟨e, he.inc_left⟩
    rw [G.degree_eq_ncard_add_ncard_of_finite v]
    omega

/-- The set of vertices in `G` having multigraph degree `d`. -/
noncomputable def degVerts {α β : Type*} (G : Graph α β) (d : ℕ) : Set α :=
  {v ∈ V(G) | G.degree v = d}

/-- Unfolded definition of `degVerts`. -/
theorem degVerts_def {α β : Type*} (G : Graph α β) (d : ℕ) :
    degVerts G d = {v ∈ V(G) | G.degree v = d} := by
  rfl

@[simp]
theorem mem_degVerts {α β : Type*} {G : Graph α β} {d : ℕ} {v : α} :
    v ∈ degVerts G d ↔ v ∈ V(G) ∧ G.degree v = d := by
  rfl

/-- The number of vertices in `G` having multigraph degree `d`. -/
noncomputable def degCount {α β : Type*} (G : Graph α β) (d : ℕ) : ℕ :=
  (degVerts G d).ncard

/-- Unfolded definition of `degCount`. -/
theorem degCount_def {α β : Type*} (G : Graph α β) (d : ℕ) :
    degCount G d = (degVerts G d).ncard := by
  rfl

/-- The smallest multigraph degree `d*` among vertices of `G`. -/
noncomputable def minDeg {α β : Type*} (G : Graph α β) : ℕ :=
  sInf (G.degree '' V(G))

/-- Unfolded definition of `minDeg`. -/
theorem minDeg_def {α β : Type*} (G : Graph α β) :
    minDeg G = sInf (G.degree '' V(G)) := by
  rfl

/-- Indicator `𝕀_{A₀} ∈ {0, 1}` of whether vertex `h` has multigraph degree `d`. -/
noncomputable def hookHasDeg {α β : Type*} (G : Graph α β) (h : α) (d : ℕ) : ℕ :=
  by classical exact if G.degree h = d then 1 else 0

/-- Unfolded definition of `hookHasDeg`. -/
theorem hookHasDeg_def {α β : Type*} (G : Graph α β) (h : α) (d : ℕ) :
    hookHasDeg G h d = by classical exact if G.degree h = d then 1 else 0 := by
  rfl

@[simp]
theorem hookHasDeg_of_eq {α β : Type*} {G : Graph α β} {h : α} {d : ℕ}
    (hhd : G.degree h = d) :
    hookHasDeg G h d = 1 := by
  simp [hookHasDeg, hhd]

@[simp]
theorem hookHasDeg_of_ne {α β : Type*} {G : Graph α β} {h : α} {d : ℕ}
    (hhd : G.degree h ≠ d) :
    hookHasDeg G h d = 0 := by
  simp [hookHasDeg, hhd]

/-- Whenever `h ∈ V(G₀)` and `V(G₀)` is finite, `hookHasDeg G₀ h d ≤ degCount G₀ d`. -/
theorem hookHasDeg_le_degCount {α₀ β₀ : Type*} {G₀ : Graph α₀ β₀} {h : α₀}
    (hV₀ : V(G₀).Finite) (hh : h ∈ V(G₀)) (d : ℕ) :
    hookHasDeg G₀ h d ≤ degCount G₀ d := by
  unfold hookHasDeg
  split_ifs with hhd
  · have hfin : (degVerts G₀ d).Finite := hV₀.subset fun _ hm ↦ hm.1
    exact (Set.ncard_pos hfin).mpr ⟨h, hh, hhd⟩
  · exact Nat.zero_le _

/-- Indicator `𝕀_{A₀} ∈ {0, 1}` of whether the hook `h` attains the minimum seed degree `d*`. -/
noncomputable def hookHasMinDeg {α β : Type*} (G₀ : Graph α β) (h : α) : ℕ :=
  hookHasDeg G₀ h (minDeg G₀)

/-- Unfolded definition of `hookHasMinDeg`. -/
theorem hookHasMinDeg_def {α β : Type*} (G₀ : Graph α β) (h : α) :
    hookHasMinDeg G₀ h = hookHasDeg G₀ h (minDeg G₀) := by
  rfl

/-- If `v ∈ V(G)`, then `minDeg G ≤ G.degree v`. -/
theorem minDeg_le_of_mem {α β : Type*} {G : Graph α β} {v : α} (hv : v ∈ V(G)) :
    minDeg G ≤ G.degree v :=
  Nat.sInf_le ⟨v, hv, rfl⟩

/-- When `V(G)` is nonempty, some vertex of `G` attains `minDeg G`. -/
theorem exists_mem_vertexSet_degree_eq_minDeg {α β : Type*} {G : Graph α β}
    (hne : V(G).Nonempty) :
    ∃ v ∈ V(G), G.degree v = minDeg G :=
  Nat.sInf_mem (hne.image _)

/-- The depth `Δ(r, v)` of a vertex `v` relative to a reference vertex `r` in `G`, defined as the
shortest-path distance in `G.toSimpleGraph` (defaulting to `0` if `r ∉ V(G)` or `v ∉ V(G)`). -/
noncomputable def nodeDepth {α β : Type*} (G : Graph α β) (r v : α) : ℕ :=
  by
    classical
    exact if hr : r ∈ V(G) then
      if hv : v ∈ V(G) then G.toSimpleGraph.dist ⟨r, hr⟩ ⟨v, hv⟩ else 0
    else 0

/-- For vertices `r, v ∈ V(G)`, `nodeDepth G r v` equals `G.toSimpleGraph.dist ⟨r, hr⟩ ⟨v, hv⟩`. -/
theorem nodeDepth_of_mem {α β : Type*} {G : Graph α β} {r v : α}
    (hr : r ∈ V(G)) (hv : v ∈ V(G)) :
    nodeDepth G r v = G.toSimpleGraph.dist ⟨r, hr⟩ ⟨v, hv⟩ := by
  simp [nodeDepth, hr, hv]

/-- If `r ∉ V(G)`, `nodeDepth G r v` defaults to `0`. -/
theorem nodeDepth_of_notMem_left {α β : Type*} {G : Graph α β} {r v : α} (hr : r ∉ V(G)) :
    nodeDepth G r v = 0 := by
  simp [nodeDepth, hr]

/-- If `v ∉ V(G)`, `nodeDepth G r v` defaults to `0`. -/
theorem nodeDepth_of_notMem_right {α β : Type*} {G : Graph α β} {r v : α} (hv : v ∉ V(G)) :
    nodeDepth G r v = 0 := by
  simp [nodeDepth, hv]

@[simp]
theorem nodeDepth_self {α β : Type*} (G : Graph α β) (v : α) :
    nodeDepth G v v = 0 := by
  by_cases hv : v ∈ V(G) <;> simp [nodeDepth, hv]

/-- The total path length `T(G, r) = ∑_{v ∈ V(G)} Δ(r, v)` of `G` relative to `r`. -/
noncomputable def totalPathLength {α β : Type*} (G : Graph α β) (hV : V(G).Finite) (r : α) : ℕ :=
  ∑ v ∈ hV.toFinset, nodeDepth G r v

/-- Unfolded definition of `totalPathLength`. -/
theorem totalPathLength_def {α β : Type*} (G : Graph α β) (hV : V(G).Finite) (r : α) :
    totalPathLength G hV r = ∑ v ∈ hV.toFinset, nodeDepth G r v := by
  rfl

/-- The average depth `D(G, r) = T(G, r) / |V(G)|` of `G` relative to `r`. -/
noncomputable def avgDepth {α β : Type*} (G : Graph α β) (hV : V(G).Finite) (r : α) : ℝ :=
  (totalPathLength G hV r : ℝ) / (V(G).ncard : ℝ)

/-- Unfolded definition of `avgDepth`. -/
theorem avgDepth_def {α β : Type*} (G : Graph α β) (hV : V(G).Finite) (r : α) :
    avgDepth G hV r = (totalPathLength G hV r : ℝ) / (V(G).ncard : ℝ) := by
  rfl

/-- Natural-number eccentricity `C_G(v)` of a vertex `v` in `G` (defaulting to `0` if `v ∉ V(G)`).
-/
noncomputable def natEccent {α β : Type*} (G : Graph α β) (v : α) : ℕ :=
  by classical exact if hv : v ∈ V(G) then (G.toSimpleGraph.eccent ⟨v, hv⟩).toNat else 0

/-- For `v ∈ V(G)`, `natEccent G v` equals `(G.toSimpleGraph.eccent ⟨v, hv⟩).toNat`. -/
theorem natEccent_of_mem {α β : Type*} {G : Graph α β} {v : α} (hv : v ∈ V(G)) :
    natEccent G v = (G.toSimpleGraph.eccent ⟨v, hv⟩).toNat := by
  simp [natEccent, hv]

/-- For `v ∉ V(G)`, `natEccent G v` defaults to `0`. -/
theorem natEccent_of_notMem {α β : Type*} {G : Graph α β} {v : α} (hv : v ∉ V(G)) :
    natEccent G v = 0 := by
  simp [natEccent, hv]

/-- Diameter `diam(G)` of `G` via `G.toSimpleGraph.diam`. -/
noncomputable def graphDiam {α β : Type*} (G : Graph α β) : ℕ :=
  G.toSimpleGraph.diam

/-- Unfolded definition of `graphDiam`. -/
theorem graphDiam_def {α β : Type*} (G : Graph α β) :
    graphDiam G = G.toSimpleGraph.diam := by
  rfl

/-! ### Single-step hooking operation -/

/-- Fusion map identifying the hook `h` of copy `ℓ` with `Sum.inl ℓ` and sending every other
seed vertex `u ≠ h` to `Sum.inr (ℓ, u)`. -/
noncomputable def fuseVertex {α α₀ : Type*} (h : α₀) (ℓ : α) (u : α₀) : α ⊕ (α × α₀) :=
  by classical exact if u = h then Sum.inl ℓ else Sum.inr (ℓ, u)

@[simp]
theorem fuseVertex_hook {α α₀ : Type*} (h : α₀) (ℓ : α) :
    fuseVertex h ℓ h = Sum.inl ℓ := by
  simp [fuseVertex]

@[simp]
theorem fuseVertex_of_ne {α α₀ : Type*} {h u : α₀} (hu : u ≠ h) (ℓ : α) :
    fuseVertex h ℓ u = Sum.inr (ℓ, u) := by
  simp [fuseVertex, hu]

/-- For fixed `h` and latch `ℓ`, `fuseVertex h ℓ` is injective on seed vertices. -/
theorem fuseVertex_injective {α α₀ : Type*} (h : α₀) (ℓ : α) :
    Function.Injective (fuseVertex h ℓ) := by
  intro u₁ u₂ heq
  unfold fuseVertex at heq
  split_ifs at heq with h1 h2
  · exact h1.trans h2.symm
  · exact (Prod.mk.inj (Sum.inr.inj heq)).2

/-- Distinct latches `ℓ₁ ≠ ℓ₂` produce disjoint fused vertex images. -/
theorem fuseVertex_ne_of_latch_ne {α α₀ : Type*} {h : α₀} {ℓ₁ ℓ₂ : α}
    (hℓ : ℓ₁ ≠ ℓ₂) (u₁ u₂ : α₀) :
    fuseVertex h ℓ₁ u₁ ≠ fuseVertex h ℓ₂ u₂ := by
  unfold fuseVertex
  split_ifs <;> simp [hℓ]

/-- Single-step hooking multigraph `hookStep G G₀ h L`, obtained by attaching a copy of the seed
multigraph `G₀` at each latch `ℓ ∈ L ∩ V(G)` by fusing the seed's hook `h` with `ℓ`. -/
noncomputable def hookStep {α β α₀ β₀ : Type*}
    (G : Graph α β) (G₀ : Graph α₀ β₀) (h : α₀) (L : Set α) :
    Graph (α ⊕ (α × α₀)) (β ⊕ (α × β₀)) where
  vertexSet := (Sum.inl '' V(G)) ∪ (((L ∩ V(G)) ×ˢ (V(G₀) \ {h})).image Sum.inr)
  edgeSet := (Sum.inl '' E(G)) ∪ (((L ∩ V(G)) ×ˢ E(G₀)).image Sum.inr)
  IsLink e z₁ z₂ :=
    match e with
    | Sum.inl e' => ∃ x y, G.IsLink e' x y ∧ z₁ = Sum.inl x ∧ z₂ = Sum.inl y
    | Sum.inr (ℓ, e₀) =>
        ℓ ∈ L ∩ V(G) ∧ ∃ u v, G₀.IsLink e₀ u v ∧ z₁ = fuseVertex h ℓ u ∧ z₂ = fuseVertex h ℓ v
  isLink_symm := by
    rintro (e' | ⟨ℓ, e₀⟩) _
    · refine ⟨fun z₁ z₂ hlink ↦ ?_⟩
      obtain ⟨x, y, hxy, rfl, rfl⟩ := hlink
      exact ⟨y, x, hxy.symm, rfl, rfl⟩
    · refine ⟨fun z₁ z₂ hlink ↦ ?_⟩
      obtain ⟨hℓ, u, v, huv, rfl, rfl⟩ := hlink
      exact ⟨hℓ, v, u, huv.symm, rfl, rfl⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro (e' | ⟨ℓ, e₀⟩) z₁ z₂ w₁ w₂ h1 h2
    · obtain ⟨x₁, y₁, hxy1, rfl, rfl⟩ := h1
      obtain ⟨x₂, y₂, hxy2, rfl, rfl⟩ := h2
      rcases hxy1.left_eq_or_eq hxy2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · obtain ⟨_, u₁, v₁, huv1, rfl, rfl⟩ := h1
      obtain ⟨_, u₂, v₂, huv2, rfl, rfl⟩ := h2
      rcases huv1.left_eq_or_eq huv2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  edge_mem_iff_exists_isLink := by
    rintro (e' | ⟨ℓ, e₀⟩)
    · constructor
      · rintro (⟨x, hxE, heq⟩ | ⟨⟨_, _⟩, _, hcontra⟩)
        · cases heq
          obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet hxE
          exact ⟨Sum.inl u, Sum.inl v, u, v, huv, rfl, rfl⟩
        · cases hcontra
      · rintro ⟨_, _, u, v, huv, _, _⟩
        exact Or.inl ⟨e', huv.edge_mem, rfl⟩
    · constructor
      · rintro (⟨_, _, hcontra⟩ | ⟨⟨ℓ', e₀'⟩, hmem, heq⟩)
        · cases hcontra
        · cases heq
          obtain ⟨u, v, huv⟩ := G₀.exists_isLink_of_mem_edgeSet hmem.2
          exact ⟨fuseVertex h ℓ u, fuseVertex h ℓ v, hmem.1, u, v, huv, rfl, rfl⟩
      · rintro ⟨_, _, hℓ, u, v, huv, _, _⟩
        exact Or.inr ⟨(ℓ, e₀), ⟨hℓ, huv.edge_mem⟩, rfl⟩
  left_mem_of_isLink := by
    rintro (e' | ⟨ℓ, e₀⟩) z₁ z₂ hlink
    · obtain ⟨x, y, hxy, rfl, rfl⟩ := hlink
      exact Or.inl ⟨x, hxy.left_mem, rfl⟩
    · obtain ⟨hℓ, u, v, huv, rfl, rfl⟩ := hlink
      by_cases huh : u = h
      · subst huh
        rw [fuseVertex_hook]
        exact Or.inl ⟨ℓ, hℓ.2, rfl⟩
      · rw [fuseVertex_of_ne huh]
        exact Or.inr ⟨(ℓ, u), ⟨hℓ, huv.left_mem, huh⟩, rfl⟩

@[simp]
theorem mem_vertexSet_hookStep_inl {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α} {v : α} :
    Sum.inl v ∈ V(hookStep G G₀ h L) ↔ v ∈ V(G) := by
  simp [hookStep]

@[simp]
theorem mem_vertexSet_hookStep_inr {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α} {ℓ : α} {u : α₀} :
    Sum.inr (ℓ, u) ∈ V(hookStep G G₀ h L) ↔ ℓ ∈ L ∩ V(G) ∧ u ∈ V(G₀) ∧ u ≠ h := by
  simp [hookStep]

@[simp]
theorem isLink_hookStep_inl {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α}
    (e' : β) (z₁ z₂ : α ⊕ (α × α₀)) :
    (hookStep G G₀ h L).IsLink (Sum.inl e') z₁ z₂ ↔
      ∃ x y, G.IsLink e' x y ∧ z₁ = Sum.inl x ∧ z₂ = Sum.inl y := by
  rfl

@[simp]
theorem isLink_hookStep_inr {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α}
    (ℓ : α) (e₀ : β₀) (z₁ z₂ : α ⊕ (α × α₀)) :
    (hookStep G G₀ h L).IsLink (Sum.inr (ℓ, e₀)) z₁ z₂ ↔
      ℓ ∈ L ∩ V(G) ∧ ∃ u v, G₀.IsLink e₀ u v ∧ z₁ = fuseVertex h ℓ u ∧ z₂ = fuseVertex h ℓ v := by
  rfl

/-- Every seed vertex `u ∈ V(G₀)` fused at a valid latch `ℓ ∈ L ∩ V(G)` belongs to
`V(hookStep G G₀ h L)`. -/
theorem fuseVertex_mem_vertexSet_hookStep {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α}
    {ℓ : α} (hℓ : ℓ ∈ L ∩ V(G)) {u : α₀} (hu : u ∈ V(G₀)) :
    fuseVertex h ℓ u ∈ V(hookStep G G₀ h L) := by
  by_cases huh : u = h
  · subst huh
    simp [hℓ.2]
  · simp [huh, hℓ, hu]

/-- `hookStep G G₀ h L` has finite vertex set whenever `V(G)` and `V(G₀)` are finite. -/
theorem finite_vertexSet_hookStep {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α}
    (hV : V(G).Finite) (hV₀ : V(G₀).Finite) :
    V(hookStep G G₀ h L).Finite :=
  (hV.image Sum.inl).union (((hV.inter_of_right L).prod hV₀.sdiff).image Sum.inr)

/-- `hookStep G G₀ h L` has finite edge set whenever `V(G)`, `E(G)`, and `E(G₀)` are finite. -/
theorem finite_edgeSet_hookStep {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α}
    (hV : V(G).Finite) (hE : E(G).Finite) (hE₀ : E(G₀).Finite) :
    E(hookStep G G₀ h L).Finite :=
  (hE.image Sum.inl).union (((hV.inter_of_right L).prod hE₀).image Sum.inr)

/-- Exact vertex-count transition identity:
`|V(hookStep G G₀ h L)| = |V(G)| + |L| * (|V(G₀)| - 1)` whenever `L ⊆ V(G)` and `h ∈ V(G₀)`. -/
theorem ncard_vertexSet_hookStep {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α}
    (hV : V(G).Finite) (hV₀ : V(G₀).Finite) (hh : h ∈ V(G₀)) (hL : L ⊆ V(G)) :
    V(hookStep G G₀ h L).ncard = V(G).ncard + L.ncard * (V(G₀).ncard - 1) := by
  have hdisj : Disjoint (Sum.inl '' V(G)) (((L ∩ V(G)) ×ˢ (V(G₀) \ {h})).image Sum.inr) := by
    rw [Set.disjoint_left]
    rintro _ ⟨v, _, rfl⟩ ⟨⟨ℓ, u⟩, _, hcontra⟩
    cases hcontra
  have h1 : (Sum.inl '' V(G) : Set (α ⊕ (α × α₀))).Finite := hV.image Sum.inl
  have h2 : (((L ∩ V(G)) ×ˢ (V(G₀) \ {h})).image Sum.inr : Set (α ⊕ (α × α₀))).Finite :=
    ((hV.inter_of_right L).prod hV₀.sdiff).image Sum.inr
  change ((Sum.inl '' V(G)) ∪ (((L ∩ V(G)) ×ˢ (V(G₀) \ {h})).image Sum.inr)).ncard = _
  rw [Set.ncard_union_eq hdisj h1 h2,
    Set.ncard_image_of_injective _ (Sum.inl_injective (β := α × α₀)),
    Set.ncard_image_of_injective _ (Sum.inr_injective (α := α)),
    Set.ncard_prod, Set.inter_eq_left.mpr hL,
    Set.ncard_sdiff_singleton_of_mem hh]

/-- Exact edge-count transition identity:
`|E(hookStep G G₀ h L)| = |E(G)| + |L| * |E(G₀)|` whenever `L ⊆ V(G)`. -/
theorem ncard_edgeSet_hookStep {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α}
    (hV : V(G).Finite) (hE : E(G).Finite) (hE₀ : E(G₀).Finite) (hL : L ⊆ V(G)) :
    E(hookStep G G₀ h L).ncard = E(G).ncard + L.ncard * E(G₀).ncard := by
  have hdisj : Disjoint (Sum.inl '' E(G)) (((L ∩ V(G)) ×ˢ E(G₀)).image Sum.inr) := by
    rw [Set.disjoint_left]
    rintro _ ⟨e, _, rfl⟩ ⟨⟨ℓ, e₀⟩, _, hcontra⟩
    cases hcontra
  have h1 : (Sum.inl '' E(G) : Set (β ⊕ (α × β₀))).Finite := hE.image Sum.inl
  have h2 : (((L ∩ V(G)) ×ˢ E(G₀)).image Sum.inr : Set (β ⊕ (α × β₀))).Finite :=
    ((hV.inter_of_right L).prod hE₀).image Sum.inr
  change ((Sum.inl '' E(G)) ∪ (((L ∩ V(G)) ×ˢ E(G₀)).image Sum.inr)).ncard = _
  rw [Set.ncard_union_eq hdisj h1 h2,
    Set.ncard_image_of_injective _ (Sum.inl_injective (β := α × β₀)),
    Set.ncard_image_of_injective _ (Sum.inr_injective (α := β)),
    Set.ncard_prod, Set.inter_eq_left.mpr hL]

/-! ### Exact degree updates and smallest-degree count transition -/

private lemma inc_hookStep_inl_iff {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α}
    (e : β ⊕ (α × β₀)) (v : α) :
    (hookStep G G₀ h L).Inc e (Sum.inl v) ↔
      (∃ e', e = Sum.inl e' ∧ G.Inc e' v) ∨
      (∃ e₀, e = Sum.inr (v, e₀) ∧ v ∈ L ∩ V(G) ∧ G₀.Inc e₀ h) := by
  cases e with
  | inl e' =>
    simp [Graph.Inc]
  | inr p =>
    rcases p with ⟨ℓ, e₀⟩
    simp only [Graph.Inc, isLink_hookStep_inr, reduceCtorEq, false_and, exists_false,
      Sum.inr.injEq, Prod.mk.injEq, false_or]
    constructor
    · rintro ⟨z₂, hℓ, u, w, huw, hfuse, _⟩
      have hℓv : ℓ = v ∧ u = h := by
        unfold fuseVertex at hfuse
        split_ifs at hfuse with huh
        exact ⟨(Sum.inl.inj hfuse).symm, huh⟩
      rcases hℓv with ⟨rfl, rfl⟩
      exact ⟨e₀, ⟨rfl, rfl⟩, hℓ, w, huw⟩
    · rintro ⟨e₀', ⟨rfl, rfl⟩, hℓ, w, huw⟩
      exact ⟨fuseVertex h ℓ w, hℓ, h, w, huw, (fuseVertex_hook h ℓ).symm, rfl⟩

private lemma isLoopAt_hookStep_inl_iff {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α}
    (e : β ⊕ (α × β₀)) (v : α) :
    (hookStep G G₀ h L).IsLoopAt e (Sum.inl v) ↔
      (∃ e', e = Sum.inl e' ∧ G.IsLoopAt e' v) ∨
      (∃ e₀, e = Sum.inr (v, e₀) ∧ v ∈ L ∩ V(G) ∧ G₀.IsLoopAt e₀ h) := by
  cases e with
  | inl e' =>
    simp [← Graph.isLink_self_iff]
  | inr p =>
    rcases p with ⟨ℓ, e₀⟩
    simp only [Graph.IsLoopAt, isLink_hookStep_inr, reduceCtorEq, false_and, exists_false,
      Sum.inr.injEq, Prod.mk.injEq, false_or]
    constructor
    · rintro ⟨hℓ, u, w, huw, hfuse1, hfuse2⟩
      have hu : ℓ = v ∧ u = h := by
        unfold fuseVertex at hfuse1
        split_ifs at hfuse1 with huh
        exact ⟨(Sum.inl.inj hfuse1).symm, huh⟩
      have hw : ℓ = v ∧ w = h := by
        unfold fuseVertex at hfuse2
        split_ifs at hfuse2 with hwh
        exact ⟨(Sum.inl.inj hfuse2).symm, hwh⟩
      rcases hu with ⟨rfl, rfl⟩
      rcases hw with ⟨_, rfl⟩
      exact ⟨e₀, ⟨rfl, rfl⟩, hℓ, huw⟩
    · rintro ⟨e₀', ⟨rfl, rfl⟩, hℓ, huw⟩
      exact ⟨hℓ, h, h, huw, (fuseVertex_hook h ℓ).symm, (fuseVertex_hook h ℓ).symm⟩

/-- Degree update for an existing vertex `Sum.inl v` after hooking: if `v ∈ L ∩ V(G)`, its
degree increases by `G₀.degree h`; otherwise its degree is unchanged. -/
theorem degree_hookStep_inl {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α}
    (hE : E(G).Finite) (hE₀ : E(G₀).Finite) (v : α) :
    (hookStep G G₀ h L).degree (Sum.inl v) =
      G.degree v + by classical exact if v ∈ L ∩ V(G) then G₀.degree h else 0 := by
  classical
  have : Finite E(G) := hE
  have : Finite E(G₀) := hE₀
  have hinc_set :
      (hookStep G G₀ h L).incidenceSet (Sum.inl v) =
        (Sum.inl '' G.incidenceSet v) ∪
          if v ∈ L ∩ V(G) then ((fun e₀ ↦ Sum.inr (v, e₀)) '' G₀.incidenceSet h) else ∅ := by
    ext e
    simp only [Graph.mem_incidenceSet, inc_hookStep_inl_iff]
    split_ifs with hv <;>
      simp only [Set.mem_union, Set.mem_image, Set.mem_empty_iff_false, or_false,
        Graph.mem_incidenceSet] <;>
      grind
  have hloop_set :
      (hookStep G G₀ h L).loopSet (Sum.inl v) =
        (Sum.inl '' G.loopSet v) ∪
          if v ∈ L ∩ V(G) then ((fun e₀ ↦ Sum.inr (v, e₀)) '' G₀.loopSet h) else ∅ := by
    ext e
    simp only [Graph.mem_loopSet, isLoopAt_hookStep_inl_iff]
    split_ifs with hv <;>
      simp only [Set.mem_union, Set.mem_image, Set.mem_empty_iff_false, or_false,
        Graph.mem_loopSet] <;>
      grind
  have hinc_fin : (G.incidenceSet v).Finite := hE.subset (G.incidenceSet_subset_edgeSet v)
  have hinc0_fin : (G₀.incidenceSet h).Finite := hE₀.subset (G₀.incidenceSet_subset_edgeSet h)
  have hloop_fin : (G.loopSet v).Finite :=
    hE.subset ((G.loopSet_subset_incidenceSet v).trans (G.incidenceSet_subset_edgeSet v))
  have hloop0_fin : (G₀.loopSet h).Finite :=
    hE₀.subset ((G₀.loopSet_subset_incidenceSet h).trans (G₀.incidenceSet_subset_edgeSet h))
  have hinc_step_fin : ((hookStep G G₀ h L).incidenceSet (Sum.inl v)).Finite := by
    rw [hinc_set]
    refine (hinc_fin.image _).union ?_
    split_ifs
    · exact hinc0_fin.image _
    · exact Set.finite_empty
  have hdisj1 : Disjoint (Sum.inl '' G.incidenceSet v)
      ((fun e₀ ↦ Sum.inr (v, e₀)) '' G₀.incidenceSet h) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, _, rfl⟩ ⟨_, _, hcontra⟩
    cases hcontra
  have hdisj2 : Disjoint (Sum.inl '' G.loopSet v)
      ((fun e₀ ↦ Sum.inr (v, e₀)) '' G₀.loopSet h) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, _, rfl⟩ ⟨_, _, hcontra⟩
    cases hcontra
  have hinj : Function.Injective (fun e₀ : β₀ ↦ (Sum.inr (v, e₀) : β ⊕ (α × β₀))) := fun _ _ h ↦
    (Prod.mk.inj (Sum.inr.inj h)).2
  rw [(hookStep G G₀ h L).degree_eq_ncard_add_ncard hinc_step_fin,
    G.degree_eq_ncard_add_ncard_of_finite v, G₀.degree_eq_ncard_add_ncard_of_finite h,
    hinc_set, hloop_set]
  split_ifs with hv
  · rw [Set.ncard_union_eq hdisj1 (hinc_fin.image _) (hinc0_fin.image _),
      Set.ncard_union_eq hdisj2 (hloop_fin.image _) (hloop0_fin.image _),
      Set.ncard_image_of_injective _ (Sum.inl_injective (β := α × β₀)),
      Set.ncard_image_of_injective _ hinj,
      Set.ncard_image_of_injective _ (Sum.inl_injective (β := α × β₀)),
      Set.ncard_image_of_injective _ hinj]
    ring
  · simp [Set.ncard_image_of_injective _ (Sum.inl_injective (β := α × β₀))]

/-- Degree preservation for a newly added non-hook vertex `Sum.inr (ℓ, u)` (`ℓ ∈ L ∩ V(G)`,
`u ≠ h`): its multigraph degree in `hookStep G G₀ h L` equals `G₀.degree u`. -/
theorem degree_hookStep_inr {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α}
    {ℓ : α} (hℓ : ℓ ∈ L ∩ V(G)) {u : α₀} (huh : u ≠ h) :
    (hookStep G G₀ h L).degree (Sum.inr (ℓ, u)) = G₀.degree u := by
  have hinj : Function.Injective (fun e₀ : β₀ ↦ (Sum.inr (ℓ, e₀) : β ⊕ (α × β₀))) := fun _ _ h ↦
    (Prod.mk.inj (Sum.inr.inj h)).2
  have hinc_set :
      (hookStep G G₀ h L).incidenceSet (Sum.inr (ℓ, u)) =
        (fun e₀ ↦ Sum.inr (ℓ, e₀)) '' G₀.incidenceSet u := by
    ext e
    cases e with
    | inl e' => simp [Graph.Inc]
    | inr p =>
      rcases p with ⟨ℓ', e₀⟩
      simp only [Graph.mem_incidenceSet, Graph.Inc, isLink_hookStep_inr, Set.mem_image]
      constructor
      · rintro ⟨z₂, hℓ', w₁, w₂, hw, hfuse, _⟩
        have h1 : ℓ' = ℓ ∧ w₁ = u := by
          unfold fuseVertex at hfuse
          split_ifs at hfuse with hw1
          cases hfuse
          exact ⟨rfl, rfl⟩
        rcases h1 with ⟨rfl, rfl⟩
        exact ⟨e₀, ⟨w₂, hw⟩, rfl⟩
      · rintro ⟨e₀', ⟨w₂, hw⟩, heq⟩
        cases heq
        exact ⟨fuseVertex h ℓ w₂, hℓ, u, w₂, hw, (fuseVertex_of_ne huh ℓ).symm, rfl⟩
  have hloop_set :
      (hookStep G G₀ h L).loopSet (Sum.inr (ℓ, u)) =
        (fun e₀ ↦ Sum.inr (ℓ, e₀)) '' G₀.loopSet u := by
    ext e
    cases e with
    | inl e' => simp [← Graph.isLink_self_iff]
    | inr p =>
      rcases p with ⟨ℓ', e₀⟩
      simp only [Graph.mem_loopSet, Graph.IsLoopAt, isLink_hookStep_inr, Set.mem_image]
      constructor
      · rintro ⟨hℓ', w₁, w₂, hw, hfuse1, hfuse2⟩
        have h1 : ℓ' = ℓ ∧ w₁ = u := by
          unfold fuseVertex at hfuse1
          split_ifs at hfuse1 with hw1
          cases hfuse1
          exact ⟨rfl, rfl⟩
        have h2 : w₂ = u := by
          unfold fuseVertex at hfuse2
          split_ifs at hfuse2 with hw2
          cases hfuse2
          rfl
        rcases h1 with ⟨rfl, rfl⟩
        subst h2
        exact ⟨e₀, hw, rfl⟩
      · rintro ⟨e₀', hw, heq⟩
        cases heq
        exact ⟨hℓ, u, u, hw, (fuseVertex_of_ne huh ℓ).symm, (fuseVertex_of_ne huh ℓ).symm⟩
  rw [Graph.degree_def, Graph.degree_def, Graph.eDegree_def, Graph.eDegree_def, hinc_set, hloop_set,
    hinj.encard_image, hinj.encard_image]

/-- Minimum-degree preservation under hooking: if every vertex of `G` and every non-hook vertex
of `G₀` has multigraph degree at least `d`, then every vertex of `hookStep G G₀ h L` has
multigraph degree at least `d`. -/
theorem le_degree_hookStep {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α}
    (hE : E(G).Finite) (hE₀ : E(G₀).Finite) {d : ℕ}
    (hG : ∀ v ∈ V(G), d ≤ G.degree v)
    (hG₀ : ∀ u ∈ V(G₀), u ≠ h → d ≤ G₀.degree u) :
    ∀ z ∈ V(hookStep G G₀ h L), d ≤ (hookStep G G₀ h L).degree z := by
  rintro (v | ⟨ℓ, u⟩) hz
  · rw [mem_vertexSet_hookStep_inl] at hz
    rw [degree_hookStep_inl hE hE₀ v]
    exact le_trans (hG v hz) (Nat.le_add_right _ _)
  · rw [mem_vertexSet_hookStep_inr] at hz
    rw [degree_hookStep_inr hz.1 hz.2.2]
    exact hG₀ u hz.2.1 hz.2.2

/-- Exact update of the degree-`d` vertex count when `1 ≤ G₀.degree h`, `L ⊆ V(G)`, and
every vertex of `G` has multigraph degree at least `d`: latches of degree `d` gain
`G₀.degree h ≥ 1` edges and leave `degVerts`, while each of the `|L|` copies contributes
`degCount G₀ d - hookHasDeg G₀ h d` new vertices of degree `d`. -/
theorem degCount_hookStep {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α}
    (hV : V(G).Finite) (hV₀ : V(G₀).Finite) (hE : E(G).Finite) (hE₀ : E(G₀).Finite)
    (hh : h ∈ V(G₀)) (hh_deg : 1 ≤ G₀.degree h) (hL : L ⊆ V(G))
    {d : ℕ} (hd : ∀ v ∈ V(G), d ≤ G.degree v) :
    degCount (hookStep G G₀ h L) d =
      (degCount G d - (L ∩ degVerts G d).ncard) +
        L.ncard * (degCount G₀ d - hookHasDeg G₀ h d) := by
  classical
  have hset :
      degVerts (hookStep G G₀ h L) d =
        (Sum.inl '' (degVerts G d \ L)) ∪
          (((L ∩ V(G)) ×ˢ (degVerts G₀ d \ {h})).image Sum.inr) := by
    ext (v | ⟨ℓ, u⟩)
    · simp only [mem_degVerts, mem_vertexSet_hookStep_inl,
        degree_hookStep_inl hE hE₀ v, Set.mem_union, Set.mem_image, Sum.inl.injEq,
        exists_eq_right, Set.mem_sdiff, reduceCtorEq, and_false, exists_false, or_false]
      constructor
      · rintro ⟨hv, hdeg⟩
        by_cases hvL : v ∈ L
        · have hvLV : v ∈ L ∩ V(G) := ⟨hvL, hv⟩
          simp only [hvLV, ↓reduceIte] at hdeg
          have hdv : d ≤ G.degree v := hd v hv
          omega
        · have hvLV : v ∉ L ∩ V(G) := fun hm ↦ hvL hm.1
          simp only [hvLV, ↓reduceIte, add_zero] at hdeg
          exact ⟨⟨hv, hdeg⟩, hvL⟩
      · rintro ⟨⟨hv, hdeg⟩, hvL⟩
        have hvLV : v ∉ L ∩ V(G) := fun hm ↦ hvL hm.1
        simp [hv, hvLV, hdeg]
    · simp only [mem_degVerts, mem_vertexSet_hookStep_inr, Set.mem_union, Set.mem_image,
        reduceCtorEq, and_false, exists_false, Sum.inr.injEq, false_or, Set.mem_prod,
        Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨hℓ, hu, huh⟩, hdeg⟩
        rw [degree_hookStep_inr hℓ huh] at hdeg
        exact ⟨(ℓ, u), ⟨hℓ, ⟨hu, hdeg⟩, huh⟩, rfl⟩
      · rintro ⟨⟨ℓ', u'⟩, ⟨hℓ, ⟨hu, hdeg⟩, huh⟩, heq⟩
        cases heq
        rw [degree_hookStep_inr hℓ huh]
        exact ⟨⟨hℓ, hu, huh⟩, hdeg⟩
  have hdisj : Disjoint (Sum.inl '' (degVerts G d \ L))
      (((L ∩ V(G)) ×ˢ (degVerts G₀ d \ {h})).image Sum.inr) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, _, rfl⟩ ⟨_, _, hcontra⟩
    cases hcontra
  have hdegV_fin : (degVerts G d).Finite := hV.subset fun _ h ↦ h.1
  have hdegV0_fin : (degVerts G₀ d).Finite := hV₀.subset fun _ h ↦ h.1
  have h1 : (Sum.inl '' (degVerts G d \ L) : Set (α ⊕ (α × α₀))).Finite :=
    hdegV_fin.sdiff.image Sum.inl
  have h2 : (((L ∩ V(G)) ×ˢ (degVerts G₀ d \ {h})).image Sum.inr : Set (α ⊕ (α × α₀))).Finite :=
    ((hV.inter_of_right L).prod hdegV0_fin.sdiff).image Sum.inr
  have hdiff1 : (degVerts G d \ L).ncard = degCount G d - (L ∩ degVerts G d).ncard := by
    rw [Set.ncard_sdiff'' (hdegV_fin.inter_of_left L), Set.inter_comm, degCount]
  have hdiff2 : (degVerts G₀ d \ {h}).ncard = degCount G₀ d - hookHasDeg G₀ h d := by
    by_cases hhd : G₀.degree h = d
    · have hh_mem : h ∈ degVerts G₀ d := ⟨hh, hhd⟩
      simp [hhd, degCount, Set.ncard_sdiff_singleton_of_mem hh_mem]
    · have hh_nmem : h ∉ degVerts G₀ d := fun hm ↦ hhd hm.2
      simp [hhd, degCount, Set.sdiff_singleton_eq_self hh_nmem]
  rw [degCount_def (hookStep G G₀ h L) d, hset, Set.ncard_union_eq hdisj h1 h2,
    Set.ncard_image_of_injective _ (Sum.inl_injective (β := α × α₀)),
    Set.ncard_image_of_injective _ (Sum.inr_injective (α := α)),
    Set.ncard_prod, Set.inter_eq_left.mpr hL, hdiff1, hdiff2]

/-- Real-valued stochastic recurrence form for `degCount` in a single hooking step when every
vertex of `G` has multigraph degree at least `d`:
`X' = X + (X₀ - 1 - 𝕀_{A₀}) * H + (X₀ - 𝕀_{A₀}) * (k - H)` where `H = |L ∩ degVerts G d|`. -/
theorem degCount_hookStep_real {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α}
    (hV : V(G).Finite) (hV₀ : V(G₀).Finite) (hE : E(G).Finite) (hE₀ : E(G₀).Finite)
    (hh : h ∈ V(G₀)) (hh_deg : 1 ≤ G₀.degree h) (hL : L ⊆ V(G))
    {d : ℕ} (hd : ∀ v ∈ V(G), d ≤ G.degree v) :
    (degCount (hookStep G G₀ h L) d : ℝ) =
      (degCount G d : ℝ) +
        ((degCount G₀ d : ℝ) - 1 - (hookHasDeg G₀ h d : ℝ)) *
           ((L ∩ degVerts G d).ncard : ℝ) +
        ((degCount G₀ d : ℝ) - (hookHasDeg G₀ h d : ℝ)) *
          ((L.ncard : ℝ) - ((L ∩ degVerts G d).ncard : ℝ)) := by
  have hH_le_X : (L ∩ degVerts G d).ncard ≤ degCount G d :=
    Set.ncard_le_ncard Set.inter_subset_right (hV.subset fun _ h ↦ h.1)
  have hA : hookHasDeg G₀ h d ≤ degCount G₀ d := hookHasDeg_le_degCount hV₀ hh d
  have hnat := degCount_hookStep hV hV₀ hE hE₀ hh hh_deg hL hd
  have hcast : (degCount (hookStep G G₀ h L) d : ℝ) =
      ((degCount G d - (L ∩ degVerts G d).ncard : ℕ) : ℝ) +
        (L.ncard : ℝ) * ((degCount G₀ d - hookHasDeg G₀ h d : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [hcast, Nat.cast_sub hH_le_X, Nat.cast_sub hA]
  ring

/-! ### Multi-step deterministic hooking realization -/

/-- Edge-type `ULift` of a multigraph `G : Graph α β` into `Graph α (ULift.{w} β)`, preserving
the vertex set `V(G)` definitionally and lifting edges via `ULift.up`. -/
@[expose]
def uliftEdgeGraph.{u, v, w} {α : Type u} {β : Type v} (G : Graph α β) :
    Graph α (ULift.{w} β) where
  vertexSet := V(G)
  edgeSet := ULift.up '' E(G)
  IsLink e x y := G.IsLink e.down x y
  isLink_symm := fun _ he ↦ by
    rcases he with ⟨_, he', rfl⟩
    exact G.isLink_symm he'
  eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h1 h2 ↦
    G.eq_or_eq_of_isLink_of_isLink h1 h2
  edge_mem_iff_exists_isLink := fun e ↦ by
    constructor
    · rintro ⟨_, he', rfl⟩
      exact G.exists_isLink_of_mem_edgeSet he'
    · intro h
      exact ⟨e.down, (G.edge_mem_iff_exists_isLink e.down).mpr h, rfl⟩
  left_mem_of_isLink := fun _ _ _ h ↦ G.left_mem_of_isLink h

@[simp]
theorem vertexSet_uliftEdgeGraph.{u, v, w} {α : Type u} {β : Type v} (G : Graph α β) :
    V(uliftEdgeGraph.{u, v, w} G) = V(G) := by
  rfl

@[simp]
theorem edgeSet_uliftEdgeGraph.{u, v, w} {α : Type u} {β : Type v} (G : Graph α β) :
    E(uliftEdgeGraph.{u, v, w} G) = ULift.up '' E(G) := by
  rfl

@[simp]
theorem isLink_uliftEdgeGraph.{u, v, w} {α : Type u} {β : Type v} (G : Graph α β)
    (e : ULift.{w} β) (x y : α) :
    (uliftEdgeGraph.{u, v, w} G).IsLink e x y ↔ G.IsLink e.down x y := by
  rfl

@[simp]
theorem adj_uliftEdgeGraph.{u, v, w} {α : Type u} {β : Type v} (G : Graph α β) (x y : α) :
    (uliftEdgeGraph.{u, v, w} G).Adj x y ↔ G.Adj x y :=
  ⟨fun ⟨e, h⟩ ↦ ⟨e.down, h⟩, fun ⟨e, h⟩ ↦ ⟨ULift.up e, h⟩⟩

@[simp]
theorem toSimpleGraph_uliftEdgeGraph.{u, v, w} {α : Type u} {β : Type v} (G : Graph α β) :
    (uliftEdgeGraph.{u, v, w} G).toSimpleGraph = G.toSimpleGraph := by
  ext x y
  simp only [Graph.toSimpleGraph_adj, adj_uliftEdgeGraph]
  exact and_congr_right fun _ ↦ Iff.rfl

@[simp]
theorem degree_uliftEdgeGraph.{u, v, w} {α : Type u} {β : Type v} (G : Graph α β)
    (x : α) :
    (uliftEdgeGraph.{u, v, w} G).degree x = G.degree x := by
  have hinj : Function.Injective (ULift.up : β → ULift.{w} β) := fun _ _ h ↦ ULift.up.inj h
  have hinc : (uliftEdgeGraph.{u, v, w} G).incidenceSet x = ULift.up '' G.incidenceSet x := by
    ext ⟨e⟩
    simp [Graph.Inc]
  have hloop : (uliftEdgeGraph.{u, v, w} G).loopSet x = ULift.up '' G.loopSet x := by
    ext ⟨e⟩
    simp [← Graph.isLink_self_iff]
  rw [Graph.degree_def, Graph.degree_def, Graph.eDegree_def, Graph.eDegree_def, hinc, hloop,
    hinj.encard_image, hinj.encard_image]

@[simp]
theorem degVerts_uliftEdgeGraph.{u, v, w} {α : Type u} {β : Type v} (G : Graph α β) (d : ℕ) :
    degVerts (uliftEdgeGraph.{u, v, w} G) d = degVerts G d := by
  ext x
  simp

@[simp]
theorem degCount_uliftEdgeGraph.{u, v, w} {α : Type u} {β : Type v} (G : Graph α β) (d : ℕ) :
    degCount (uliftEdgeGraph.{u, v, w} G) d = degCount G d := by
  simp [degCount]

/-- Edge cardinality is preserved under `uliftEdgeGraph`. -/
theorem ncard_edgeSet_uliftEdgeGraph.{u, v, w} {α : Type u} {β : Type v} (G : Graph α β) :
    E(uliftEdgeGraph.{u, v, w} G).ncard = E(G).ncard :=
  Set.ncard_image_of_injective E(G) fun _ _ h ↦ ULift.up.inj h

@[simp]
theorem nodeDepth_uliftEdgeGraph.{u, v, w} {α : Type u} {β : Type v} (G : Graph α β) (r x : α) :
    nodeDepth (uliftEdgeGraph.{u, v, w} G) r x = nodeDepth G r x := by
  have hr_iff : r ∈ V(uliftEdgeGraph.{u, v, w} G) ↔ r ∈ V(G) := Iff.rfl
  have hx_iff : x ∈ V(uliftEdgeGraph.{u, v, w} G) ↔ x ∈ V(G) := Iff.rfl
  by_cases hr : r ∈ V(G)
  · by_cases hx : x ∈ V(G)
    · rw [nodeDepth_of_mem (hr_iff.mpr hr) (hx_iff.mpr hx), nodeDepth_of_mem hr hx,
        toSimpleGraph_uliftEdgeGraph]
      rfl
    · rw [nodeDepth_of_notMem_right (hx ∘ hx_iff.mp), nodeDepth_of_notMem_right hx]
  · rw [nodeDepth_of_notMem_left (hr ∘ hr_iff.mp), nodeDepth_of_notMem_left hr]

@[simp]
theorem totalPathLength_uliftEdgeGraph.{u, v, w} {α : Type u} {β : Type v} (G : Graph α β)
    (hV : V(G).Finite) (r : α) :
    totalPathLength (uliftEdgeGraph.{u, v, w} G) hV r = totalPathLength G hV r := by
  simp [totalPathLength]

@[simp]
theorem avgDepth_uliftEdgeGraph.{u, v, w} {α : Type u} {β : Type v} (G : Graph α β)
    (hV : V(G).Finite) (r : α) :
    avgDepth (uliftEdgeGraph.{u, v, w} G) hV r = avgDepth G hV r := by
  simp [avgDepth]

@[simp]
theorem natEccent_uliftEdgeGraph.{u, v, w} {α : Type u} {β : Type v} (G : Graph α β) (x : α) :
    natEccent (uliftEdgeGraph.{u, v, w} G) x = natEccent G x := by
  have hx_iff : x ∈ V(uliftEdgeGraph.{u, v, w} G) ↔ x ∈ V(G) := Iff.rfl
  by_cases hx : x ∈ V(G)
  · rw [natEccent_of_mem (hx_iff.mpr hx), natEccent_of_mem hx, toSimpleGraph_uliftEdgeGraph]
    rfl
  · rw [natEccent_of_notMem (hx ∘ hx_iff.mp), natEccent_of_notMem hx]

@[simp]
theorem graphDiam_uliftEdgeGraph.{u, v, w} {α : Type u} {β : Type v} (G : Graph α β) :
    graphDiam (uliftEdgeGraph.{u, v, w} G) = graphDiam G := by
  rw [graphDiam_def, graphDiam_def, toSimpleGraph_uliftEdgeGraph]
  rfl

/-- Ambient vertex type at step `n` of a multi-hooking network starting from vertex type `α₀`. -/
abbrev HookingVert.{u} (α₀ : Type u) : ℕ → Type u
  | 0 => α₀
  | n + 1 => HookingVert α₀ n ⊕ (HookingVert α₀ n × α₀)

/-- Ambient edge type at step `n` of a multi-hooking network starting from `(α₀, β₀)`. -/
abbrev HookingEdge.{u, v} (α₀ : Type u) (β₀ : Type v) : ℕ → Type (max u v)
  | 0 => ULift.{u} β₀
  | n + 1 => HookingEdge α₀ β₀ n ⊕ (HookingVert α₀ n × β₀)

/-- Deterministic `n`-step multi-hooking network `hookingGraph G₀ h L_seq n` generated from seed
`G₀` with hook `h` and step-by-step latch sets `L_seq n : Set (HookingVert α₀ n)`. -/
@[expose]
noncomputable def hookingGraph.{u, v} {α₀ : Type u} {β₀ : Type v}
    (G₀ : Graph α₀ β₀) (h : α₀) (L_seq : ∀ n, Set (HookingVert α₀ n)) :
    (n : ℕ) → Graph (HookingVert α₀ n) (HookingEdge α₀ β₀ n)
  | 0 => uliftEdgeGraph.{u, v, u} G₀
  | n + 1 => hookStep (hookingGraph G₀ h L_seq n) G₀ h (L_seq n)

@[simp]
theorem hookingGraph_zero.{u, v} {α₀ : Type u} {β₀ : Type v}
    (G₀ : Graph α₀ β₀) (h : α₀) (L_seq : ∀ n, Set (HookingVert α₀ n)) :
    hookingGraph G₀ h L_seq 0 = uliftEdgeGraph.{u, v, u} G₀ := by
  rfl

@[simp]
theorem hookingGraph_succ.{u, v} {α₀ : Type u} {β₀ : Type v}
    (G₀ : Graph α₀ β₀) (h : α₀) (L_seq : ∀ n, Set (HookingVert α₀ n)) (n : ℕ) :
    hookingGraph G₀ h L_seq (n + 1) = hookStep (hookingGraph G₀ h L_seq n) G₀ h (L_seq n) := by
  rfl

/-- Canonical embedding of the initial seed vertices `V(G₀)` into step `n` along `Sum.inl`. -/
@[expose]
def embedSeedVert {α₀ : Type*} : (n : ℕ) → α₀ → HookingVert α₀ n
  | 0, v => v
  | n + 1, v => Sum.inl (embedSeedVert n v)

@[simp]
theorem embedSeedVert_zero {α₀ : Type*} (v : α₀) :
    embedSeedVert 0 v = v := by
  rfl

@[simp]
theorem embedSeedVert_succ {α₀ : Type*} (n : ℕ) (v : α₀) :
    embedSeedVert (n + 1) v = Sum.inl (embedSeedVert n v) := by
  rfl

/-- Every seed vertex `v ∈ V(G₀)` remains in `V(hookingGraph G₀ h L_seq n)` under `embedSeedVert`.
-/
theorem embedSeedVert_mem_vertexSet {α₀ β₀ : Type*}
    {G₀ : Graph α₀ β₀} (h : α₀) (L_seq : ∀ n, Set (HookingVert α₀ n))
    {v : α₀} (hv : v ∈ V(G₀)) (n : ℕ) :
    embedSeedVert n v ∈ V(hookingGraph G₀ h L_seq n) := by
  induction n with
  | zero => exact hv
  | succ n ih => simp [ih]

/-- `hookingGraph G₀ h L_seq n` has finite vertex set whenever `V(G₀)` is finite. -/
theorem finite_vertexSet_hookingGraph {α₀ β₀ : Type*}
    {G₀ : Graph α₀ β₀} (h : α₀) (L_seq : ∀ n, Set (HookingVert α₀ n))
    (hV₀ : V(G₀).Finite) (n : ℕ) :
    V(hookingGraph G₀ h L_seq n).Finite := by
  induction n with
  | zero => exact hV₀
  | succ n ih => exact finite_vertexSet_hookStep ih hV₀

/-- `hookingGraph G₀ h L_seq n` has finite edge set whenever `V(G₀)` and `E(G₀)` are finite. -/
theorem finite_edgeSet_hookingGraph {α₀ β₀ : Type*}
    {G₀ : Graph α₀ β₀} (h : α₀) (L_seq : ∀ n, Set (HookingVert α₀ n))
    (hV₀ : V(G₀).Finite) (hE₀ : E(G₀).Finite) (n : ℕ) :
    E(hookingGraph G₀ h L_seq n).Finite := by
  induction n with
  | zero => exact hE₀.image ULift.up
  | succ n ih =>
    exact finite_edgeSet_hookStep (finite_vertexSet_hookingGraph h L_seq hV₀ n) ih hE₀

/-- Every vertex in `hookingGraph G₀ h L_seq n` has multigraph degree at least `minDeg G₀`. -/
theorem minDeg_le_degree_hookingGraph {α₀ β₀ : Type*}
    {G₀ : Graph α₀ β₀} (h : α₀) (L_seq : ∀ n, Set (HookingVert α₀ n))
    (hV₀ : V(G₀).Finite) (hE₀ : E(G₀).Finite) (n : ℕ) :
    ∀ z ∈ V(hookingGraph G₀ h L_seq n),
      minDeg G₀ ≤ (hookingGraph G₀ h L_seq n).degree z := by
  induction n with
  | zero =>
    intro z hz
    simp only [hookingGraph_zero, vertexSet_uliftEdgeGraph, degree_uliftEdgeGraph] at hz ⊢
    exact minDeg_le_of_mem hz
  | succ n ih =>
    exact le_degree_hookStep (finite_edgeSet_hookingGraph h L_seq hV₀ hE₀ n) hE₀ ih
      fun _ hu _ ↦ minDeg_le_of_mem hu

/-- Along any valid latch sequence (`L_seq m ⊆ V(G_m)` with `(L_seq m).ncard = k m`), the vertex
cardinality of `hookingGraph G₀ h L_seq n` equals `hookingOrder V(G₀).ncard k n`. -/
theorem ncard_vertexSet_hookingGraph {α₀ β₀ : Type*}
    {G₀ : Graph α₀ β₀} {h : α₀} {k : ℕ → ℕ} {L_seq : ∀ n, Set (HookingVert α₀ n)}
    (hV₀ : V(G₀).Finite) (hh : h ∈ V(G₀))
    (hL : ∀ m, L_seq m ⊆ V(hookingGraph G₀ h L_seq m))
    (hcard : ∀ m, (L_seq m).ncard = k m) (n : ℕ) :
    V(hookingGraph G₀ h L_seq n).ncard = hookingOrder V(G₀).ncard k n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hookingGraph_succ, hookingOrder_succ,
      ncard_vertexSet_hookStep (finite_vertexSet_hookingGraph h L_seq hV₀ n) hV₀ hh (hL n),
      ih, hcard n]

/-- Along any valid latch sequence (`L_seq m ⊆ V(G_m)` with `(L_seq m).ncard = k m`), the edge
cardinality of `hookingGraph G₀ h L_seq n` equals `E(G₀).ncard * (1 + ∑ i ∈ Finset.range n, k i)`.
-/
theorem ncard_edgeSet_hookingGraph {α₀ β₀ : Type*}
    {G₀ : Graph α₀ β₀} {h : α₀} {k : ℕ → ℕ} {L_seq : ∀ n, Set (HookingVert α₀ n)}
    (hV₀ : V(G₀).Finite) (hE₀ : E(G₀).Finite)
    (hL : ∀ m, L_seq m ⊆ V(hookingGraph G₀ h L_seq m))
    (hcard : ∀ m, (L_seq m).ncard = k m) (n : ℕ) :
    E(hookingGraph G₀ h L_seq n).ncard = E(G₀).ncard * (1 + ∑ i ∈ Finset.range n, k i) := by
  induction n with
  | zero =>
    rw [hookingGraph_zero, ncard_edgeSet_uliftEdgeGraph]
    simp
  | succ n ih =>
    rw [hookingGraph_succ,
      ncard_edgeSet_hookStep (finite_vertexSet_hookingGraph h L_seq hV₀ n)
        (finite_edgeSet_hookingGraph h L_seq hV₀ hE₀ n) hE₀ (hL n),
      ih, hcard n, Finset.sum_range_succ]
    ring

/-! ### Concrete 3-vertex, 4-edge seed multigraph -/

/-- The 3-vertex, 4-edge illustrative seed multigraph $G_0$ with vertices `{0, 1, 2}`, hook `0`,
one self-loop `0` at `0`, one bridge edge `1` between `0` and `1`, and two parallel edges `2, 3`
between `1` and `2`. -/
@[expose]
def fig1Seed : Graph (Fin 3) (Fin 4) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y :=
    match e with
    | 0 => x = 0 ∧ y = 0
    | 1 => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
    | 2 => (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)
    | 3 => (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)
  isLink_symm := by
    intro e _
    refine ⟨fun x y h ↦ ?_⟩
    fin_cases e <;> grind
  eq_or_eq_of_isLink_of_isLink := by
    intro e x y v w h1 h2
    fin_cases e <;> grind
  edge_mem_iff_exists_isLink := by
    intro e
    fin_cases e <;> simp [exists_or]
  left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _

@[simp]
theorem vertexSet_fig1Seed : V(fig1Seed) = Set.univ := by
  rfl

@[simp]
theorem edgeSet_fig1Seed : E(fig1Seed) = Set.univ := by
  rfl

/-- `fig1Seed` has `3` vertices. -/
theorem fig1Seed_ncard_vertexSet : V(fig1Seed).ncard = 3 := by
  simp

/-- `fig1Seed` has `4` edges. -/
theorem fig1Seed_ncard_edgeSet : E(fig1Seed).ncard = 4 := by
  simp

/-- Vertex `0` (the hook) of `fig1Seed` has multigraph degree `3` (one self-loop plus one bridge).
-/
theorem fig1Seed_degree_zero : fig1Seed.degree 0 = 3 := by
  have hinc : fig1Seed.incidenceSet 0 = ({0, 1} : Set (Fin 4)) := by
    ext e
    fin_cases e <;> simp [Graph.Inc, fig1Seed]
  have hloop : fig1Seed.loopSet 0 = ({0} : Set (Fin 4)) := by
    ext e
    fin_cases e <;> simp [← Graph.isLink_self_iff, fig1Seed]
  rw [fig1Seed.degree_eq_ncard_add_ncard (Set.toFinite _), hinc, hloop]
  simp

/-- Vertex `1` of `fig1Seed` has multigraph degree `3`. -/
theorem fig1Seed_degree_one : fig1Seed.degree 1 = 3 := by
  have hinc : fig1Seed.incidenceSet 1 = ({1, 2, 3} : Set (Fin 4)) := by
    ext e
    fin_cases e <;> simp [Graph.Inc, fig1Seed]
  have hloop : fig1Seed.loopSet 1 = (∅ : Set (Fin 4)) := by
    ext e
    fin_cases e <;> simp [← Graph.isLink_self_iff, fig1Seed]
  rw [fig1Seed.degree_eq_ncard_add_ncard (Set.toFinite _), hinc, hloop]
  simp

/-- Vertex `2` of `fig1Seed` has multigraph degree `2`. -/
theorem fig1Seed_degree_two : fig1Seed.degree 2 = 2 := by
  have hinc : fig1Seed.incidenceSet 2 = ({2, 3} : Set (Fin 4)) := by
    ext e
    fin_cases e <;> simp [Graph.Inc, fig1Seed]
  have hloop : fig1Seed.loopSet 2 = (∅ : Set (Fin 4)) := by
    ext e
    fin_cases e <;> simp [← Graph.isLink_self_iff, fig1Seed]
  rw [fig1Seed.degree_eq_ncard_add_ncard (Set.toFinite _), hinc, hloop]
  simp

/-- `fig1Seed` has minimum degree `2`. -/
theorem fig1Seed_minDeg : minDeg fig1Seed = 2 := by
  apply le_antisymm
  · rw [← fig1Seed_degree_two]
    exact minDeg_le_of_mem (Set.mem_univ (2 : Fin 3))
  · refine le_csInf ⟨3, ⟨0, Set.mem_univ _, fig1Seed_degree_zero⟩⟩ ?_
    rintro _ ⟨v, _, rfl⟩
    fin_cases v
    · simp [fig1Seed_degree_zero]
    · simp [fig1Seed_degree_one]
    · simp [fig1Seed_degree_two]

/-- Unique minimum-degree vertex count `X₀ = 1` in `fig1Seed`. -/
theorem fig1Seed_degCount_minDeg : degCount fig1Seed (minDeg fig1Seed) = 1 := by
  rw [fig1Seed_minDeg]
  have hset : degVerts fig1Seed 2 = ({2} : Set (Fin 3)) := by
    ext v
    fin_cases v
    · simp [fig1Seed_degree_zero]
    · simp [fig1Seed_degree_one]
    · simp [fig1Seed_degree_two]
  simp [degCount, hset]

/-- The hook `0` of `fig1Seed` does not attain the minimum degree `2`, so `hookHasMinDeg = 0`. -/
theorem fig1Seed_hookHasMinDeg : hookHasMinDeg fig1Seed 0 = 0 := by
  simp [hookHasMinDeg, fig1Seed_minDeg, fig1Seed_degree_zero]

end Papers.arxiv_2205_01148
