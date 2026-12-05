module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo-Jun Yuan, Shaowei Sun, Dijian Wang,
   "Hermitian adjacency matrices of mixed multigraphs", arXiv:2206.12777 (v1),
   https://arxiv.org/abs/2206.12777. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Biadjacency
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2206_12777.SixthRoot

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Directed Multigraphs, Mixed Multigraphs, and Hermitian Adjacency Spectra

Core objects and spectral invariants for Hermitian adjacency matrices of mixed multigraphs
over the Eisenstein integers, adapted from Section 1 of Bo-Jun Yuan, Shaowei Sun, and Dijian
Wang, *Hermitian adjacency matrices of mixed multigraphs* (`arXiv:2206.12777v1`).

## Main declarations

* `Papers.arxiv_2206_12777.DirectedMultigraph`,
  `Papers.arxiv_2206_12777.DirectedMultigraph.moharAdjMatrix`,
  `Papers.arxiv_2206_12777.DirectedMultigraph.digonFinTwo`,
  `Papers.arxiv_2206_12777.DirectedMultigraph.isolatedFinTwo`: loopless directed multigraphs,
  Mohar's $N^\alpha(D)$, and $\alpha = \mathrm{i}$ vs $\alpha = \omega$ digon comparison.
* `Papers.arxiv_2206_12777.MixedMultigraph`,
  `Papers.arxiv_2206_12777.MixedMultigraph.edgeWeight`,
  `Papers.arxiv_2206_12777.MixedMultigraph.hermitianAdjMatrix`,
  `Papers.arxiv_2206_12777.MixedMultigraph.toDirectedMultigraph`: loopless digon-free mixed
  multigraphs built on `Graph α β`, their Hermitian adjacency matrices $N(M)$, and embedding
  into `DirectedMultigraph`.
* `Papers.arxiv_2206_12777.MixedMultigraph.charpoly`,
  `Papers.arxiv_2206_12777.MixedMultigraph.charpolyCoeff`,
  `Papers.arxiv_2206_12777.MixedMultigraph.spectrumMultiset`,
  `Papers.arxiv_2206_12777.MixedMultigraph.AreCospectral`,
  `Papers.arxiv_2206_12777.MixedMultigraph.AreAntispectral`: characteristic polynomial,
  coefficient expansion, real eigenvalue multiset, cospectrality, and antispectrality.

## Source correspondence

* Section 1 (lines 148–162): `DirectedMultigraph`, `DirectedMultigraph.moharAdjMatrix`,
  `DirectedMultigraph.moharAdjMatrix_I_digonFinTwo_eq_isolatedFinTwo`,
  `DirectedMultigraph.moharAdjMatrix_sixthRootOmega_digonFinTwo_offdiag`.
* Section 1 (lines 127–135, 169–192) & Section 2.1 (line 203): `MixedMultigraph`,
  `MixedMultigraph.ofGraph`, `MixedMultigraph.IsSimple`, `MixedMultigraph.edgeWeight`,
  `MixedMultigraph.hermitianAdjMatrix`, `MixedMultigraph.hermitianAdjMatrix_apply_piecewise`,
  `MixedMultigraph.toDirectedMultigraph`,
  `MixedMultigraph.toDirectedMultigraph_moharAdjMatrix_sixthRootOmega`,
  `MixedMultigraph.charpoly`, `MixedMultigraph.spectrumMultiset`,
  `MixedMultigraph.AreCospectral`, `MixedMultigraph.AreAntispectral`.
* Section 2.2 (line 271): `MixedMultigraph.areAntispectral_iff_charpolyCoeff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_12777

open Set Polynomial
open scoped Graph Matrix

universe u v u' v'

/-! ### Mohar's $\alpha$-Hermitian Adjacency Matrix for Directed Multigraphs -/

/-- A loopless directed multigraph on vertex type `α` and arc type `β`, where each arc has unique
distinct initial and terminal vertices in `vertexSet`. -/
structure DirectedMultigraph (α : Type u) (β : Type v) where
  /-- The vertex set of the directed multigraph. -/
  vertexSet : Set α
  /-- Directed arc incidence predicate: `isArc a u v` means `a` is an arc from `u` to `v`. -/
  isArc : β → α → α → Prop
  /-- Every arc connects distinct vertices. -/
  ne_of_isArc : ∀ ⦃a u v⦄, isArc a u v → u ≠ v
  /-- The initial vertex of an arc lies in `vertexSet`. -/
  left_mem_of_isArc : ∀ ⦃a u v⦄, isArc a u v → u ∈ vertexSet
  /-- The terminal vertex of an arc lies in `vertexSet`. -/
  right_mem_of_isArc : ∀ ⦃a u v⦄, isArc a u v → v ∈ vertexSet
  /-- Each arc has a unique ordered pair of endpoints. -/
  unique_ends : ∀ ⦃a u₁ v₁ u₂ v₂⦄, isArc a u₁ v₁ → isArc a u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂

namespace DirectedMultigraph

variable {α : Type u} {β : Type v} (D : DirectedMultigraph α β)

@[ext] theorem ext {D₁ D₂ : DirectedMultigraph α β} (hv : D₁.vertexSet = D₂.vertexSet)
    (ha : ∀ a u v, D₁.isArc a u v ↔ D₂.isArc a u v) : D₁ = D₂ := by
  cases D₁; cases D₂; cases hv
  have h : _ = _ := funext fun a ↦ funext fun u ↦ funext fun v ↦ propext (ha a u v)
  cases h; rfl

/-- The number $e(u, v)$ of arcs directed from `u` to `v` in `D`. -/
noncomputable def arcCount (u v : α) : ℕ := {a | D.isArc a u v}.ncard
theorem arcCount_def (u v : α) : D.arcCount u v = {a | D.isArc a u v}.ncard := (rfl)
@[simp, grind =] theorem arcCount_self (u : α) : D.arcCount u u = 0 := by
  have hempty : {a | D.isArc a u u} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ha ↦ D.ne_of_isArc ha rfl
  rw [arcCount_def, hempty, Set.ncard_empty]

/-- Mohar's $\alpha$-Hermitian adjacency matrix $N^\alpha(D)$ with $(u, v)$-entry
$e(u, v)\alpha + e(v, u)\overline{\alpha}$. -/
noncomputable def moharAdjMatrix (w : ℂ) : Matrix D.vertexSet D.vertexSet ℂ :=
  Matrix.of fun u v ↦ (D.arcCount u.1 v.1 : ℂ) * w + (D.arcCount v.1 u.1 : ℂ) * star w
theorem moharAdjMatrix_def (w : ℂ) :
    D.moharAdjMatrix w = Matrix.of fun u v ↦
      (D.arcCount u.1 v.1 : ℂ) * w + (D.arcCount v.1 u.1 : ℂ) * star w := (rfl)
@[simp, grind =] theorem moharAdjMatrix_apply (w : ℂ) (u v : D.vertexSet) :
    D.moharAdjMatrix w u v =
      (D.arcCount u.1 v.1 : ℂ) * w + (D.arcCount v.1 u.1 : ℂ) * star w := (rfl)
@[grind =] theorem moharAdjMatrix_apply_self (w : ℂ) (u : D.vertexSet) :
    D.moharAdjMatrix w u u = 0 := by simp [moharAdjMatrix_apply]

/-- For every complex parameter $w$, Mohar's adjacency matrix $N^w(D)$ is Hermitian. -/
theorem isHermitian_moharAdjMatrix (w : ℂ) : (D.moharAdjMatrix w).IsHermitian := by
  refine Matrix.IsHermitian.ext fun u v ↦ ?_
  simp only [moharAdjMatrix_apply, star_add, star_mul, star_natCast, star_star]; ring

/-- Two-vertex directed multigraph consisting of a single digon `{(0, 1), (1, 0)}`. -/
def digonFinTwo : DirectedMultigraph (Fin 2) Bool where
  vertexSet := Set.univ
  isArc a u v := (a = true ∧ u = 0 ∧ v = 1) ∨ (a = false ∧ u = 1 ∧ v = 0)
  ne_of_isArc _ _ _ h := by rcases h with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> decide
  left_mem_of_isArc _ _ _ _ := Set.mem_univ _
  right_mem_of_isArc _ _ _ _ := Set.mem_univ _
  unique_ends _ _ _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases h₂ with ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩ <;> first | exact ⟨rfl, rfl⟩ | cases h

/-- Two isolated vertices on `Fin 2` with no arcs. -/
def isolatedFinTwo : DirectedMultigraph (Fin 2) Bool where
  vertexSet := Set.univ
  isArc _ _ _ := False
  ne_of_isArc _ _ _ h := h.elim
  left_mem_of_isArc _ _ _ h := h.elim
  right_mem_of_isArc _ _ _ h := h.elim
  unique_ends _ _ _ _ _ h := h.elim

private theorem digonFinTwo_arcCount_zero_one : digonFinTwo.arcCount 0 1 = 1 := by
  have hs : {a | digonFinTwo.isArc a 0 1} = ({true} : Set Bool) := by ext a; simp [digonFinTwo]
  rw [arcCount_def, hs, Set.ncard_singleton]
private theorem digonFinTwo_arcCount_one_zero : digonFinTwo.arcCount 1 0 = 1 := by
  have hs : {a | digonFinTwo.isArc a 1 0} = ({false} : Set Bool) := by ext a; simp [digonFinTwo]
  rw [arcCount_def, hs, Set.ncard_singleton]

@[simp] theorem digonFinTwo_vertexSet : digonFinTwo.vertexSet = Set.univ := (rfl)
@[simp] theorem isolatedFinTwo_vertexSet : isolatedFinTwo.vertexSet = Set.univ := (rfl)

/-- For $\alpha = \mathrm{i}$, Mohar's Hermitian adjacency matrix of a two-vertex digon is the zero
matrix and coincides with that of two isolated vertices despite `digonFinTwo ≠ isolatedFinTwo`. -/
theorem moharAdjMatrix_I_digonFinTwo_eq_isolatedFinTwo :
    digonFinTwo ≠ isolatedFinTwo ∧ digonFinTwo.moharAdjMatrix Complex.I = 0 ∧
      isolatedFinTwo.moharAdjMatrix Complex.I = 0 := by
  have hne : digonFinTwo ≠ isolatedFinTwo := fun h ↦ by
    have : digonFinTwo.isArc true 0 1 ↔ isolatedFinTwo.isArc true 0 1 := by rw [h]
    simp [digonFinTwo, isolatedFinTwo] at this
  have h0 : digonFinTwo.moharAdjMatrix Complex.I = 0 := by
    ext ⟨u, _⟩ ⟨v, _⟩; fin_cases u <;> fin_cases v <;>
      simp [digonFinTwo_arcCount_zero_one, digonFinTwo_arcCount_one_zero]
  have h1 : isolatedFinTwo.moharAdjMatrix Complex.I = 0 := by
    ext ⟨u, _⟩ ⟨v, _⟩; simp [arcCount_def, isolatedFinTwo]
  exact ⟨hne, h0, h1⟩

/-- For $\alpha = \omega$, a digon contributes `1` to the off-diagonal entries of $N^\omega$. -/
theorem moharAdjMatrix_sixthRootOmega_digonFinTwo_offdiag
    (u v : digonFinTwo.vertexSet) (hu : u.1 = 0) (hv : v.1 = 1) :
    digonFinTwo.moharAdjMatrix sixthRootOmega u v = 1 ∧
      digonFinTwo.moharAdjMatrix sixthRootOmega v u = 1 := by
  constructor <;>
    · rw [moharAdjMatrix_apply, hu, hv, digonFinTwo_arcCount_zero_one,
        digonFinTwo_arcCount_one_zero]
      simpa using sixthRootOmega_add_star

end DirectedMultigraph

/-! ### Mixed Multigraphs and Their Hermitian Adjacency Matrices -/

/-- A loopless digon-free mixed multigraph built on Mathlib's `Graph α β`. -/
structure MixedMultigraph (α : Type u) (β : Type v) where
  /-- The underlying undirected multigraph $G(M)$. -/
  underlyingGraph : Graph α β
  /-- Directed arc incidence predicate: `isArc e u v` means `e` is an arc from `u` to `v`. -/
  isArc : β → α → α → Prop
  /-- The underlying multigraph has no loops. -/
  loopless : underlyingGraph.Loopless
  /-- Every directed arc is a link of the underlying multigraph. -/
  isArc_isLink : ∀ ⦃e u v⦄, isArc e u v → underlyingGraph.IsLink e u v
  /-- Digon-freeness: no pair of vertices admits arcs in both directions. -/
  no_digon : ∀ ⦃e₁ e₂ u v⦄, isArc e₁ u v → ¬ isArc e₂ v u

scoped instance instLooplessUnderlyingGraph {α : Type u} {β : Type v} (M : MixedMultigraph α β) :
    M.underlyingGraph.Loopless := M.loopless

namespace MixedMultigraph

section Core

variable {α : Type u} {β : Type v} (M : MixedMultigraph α β)

theorem ext_of_underlyingGraph_eq {M₁ M₂ : MixedMultigraph α β}
    (hg : M₁.underlyingGraph = M₂.underlyingGraph)
    (ha : ∀ e u v, M₁.isArc e u v ↔ M₂.isArc e u v) : M₁ = M₂ := by
  cases M₁; cases M₂; cases hg
  have h : _ = _ := funext fun e ↦ funext fun u ↦ funext fun v ↦ propext (ha e u v)
  cases h; rfl

@[ext] theorem ext {M₁ M₂ : MixedMultigraph α β}
    (hv : V(M₁.underlyingGraph) = V(M₂.underlyingGraph))
    (hl : ∀ e u v, M₁.underlyingGraph.IsLink e u v ↔ M₂.underlyingGraph.IsLink e u v)
    (ha : ∀ e u v, M₁.isArc e u v ↔ M₂.isArc e u v) : M₁ = M₂ :=
  ext_of_underlyingGraph_eq (Graph.ext hv hl) ha

/-- The vertex set $V(M)$ of a mixed multigraph. -/
def vertexSet : Set α := V(M.underlyingGraph)
@[simp] theorem vertexSet_def : M.vertexSet = V(M.underlyingGraph) := (rfl)
/-- The total edge set $E(G(M))$ of a mixed multigraph. -/
def edgeSet : Set β := E(M.underlyingGraph)
@[simp] theorem edgeSet_def : M.edgeSet = E(M.underlyingGraph) := (rfl)
/-- The order $|V(M)|$ of a mixed multigraph. -/
noncomputable def order : ℕ := M.vertexSet.ncard
theorem order_def : M.order = M.vertexSet.ncard := (rfl)
/-- The set $A(M)$ of directed arcs of `M`. -/
def arcSet : Set β := {e | ∃ u v, M.isArc e u v}
theorem arcSet_def : M.arcSet = {e | ∃ u v, M.isArc e u v} := (rfl)
@[simp, grind =] theorem mem_arcSet_iff (e : β) : e ∈ M.arcSet ↔ ∃ u v, M.isArc e u v := Iff.rfl
/-- The set $E(M)$ of undirected edges of `M`. -/
def undirEdgeSet : Set β := M.edgeSet \ M.arcSet
theorem undirEdgeSet_def : M.undirEdgeSet = M.edgeSet \ M.arcSet := (rfl)
@[simp, grind =] theorem mem_undirEdgeSet_iff (e : β) :
    e ∈ M.undirEdgeSet ↔ e ∈ M.edgeSet ∧ e ∉ M.arcSet := Iff.rfl
/-- `M.isUndir e u v` holds when `e` links `u` and `v` in `G(M)` and is not oriented as an arc. -/
def isUndir (e : β) (u v : α) : Prop := M.underlyingGraph.IsLink e u v ∧ e ∉ M.arcSet
theorem isUndir_def (e : β) (u v : α) :
    M.isUndir e u v ↔ M.underlyingGraph.IsLink e u v ∧ e ∉ M.arcSet := Iff.rfl
@[grind =] theorem isUndir_iff (e : β) (u v : α) :
    M.isUndir e u v ↔ M.underlyingGraph.IsLink e u v ∧ e ∉ M.arcSet := Iff.rfl
theorem isUndir_symm {e : β} {u v : α} (h : M.isUndir e u v) : M.isUndir e v u := ⟨h.1.symm, h.2⟩
theorem isUndir_comm (e : β) (u v : α) : M.isUndir e u v ↔ M.isUndir e v u :=
  ⟨M.isUndir_symm, M.isUndir_symm⟩
theorem arcSet_subset_edgeSet : M.arcSet ⊆ M.edgeSet :=
  fun _ ⟨_, _, huv⟩ ↦ (M.isArc_isLink huv).edge_mem
theorem undirEdgeSet_subset_edgeSet : M.undirEdgeSet ⊆ M.edgeSet := Set.sdiff_subset
theorem undirEdgeSet_union_arcSet : M.undirEdgeSet ∪ M.arcSet = M.edgeSet :=
  Set.sdiff_union_of_subset M.arcSet_subset_edgeSet
theorem disjoint_undirEdgeSet_arcSet : Disjoint M.undirEdgeSet M.arcSet := disjoint_sdiff_self_left

theorem isArc_eq_and_eq_of_isArc {e : β} {u v u' v' : α}
    (h₁ : M.isArc e u v) (h₂ : M.isArc e u' v') : u = u' ∧ v = v' :=
  ((M.isArc_isLink h₁).eq_and_eq_or_eq_and_eq (M.isArc_isLink h₂)).resolve_right
    fun ⟨rfl, rfl⟩ ↦ M.no_digon h₁ h₂
theorem isUndir_not_isArc {e : β} {u v : α} (h : M.isUndir e u v) (u' v' : α) :
    ¬ M.isArc e u' v' := fun ha ↦ h.2 ⟨u', v', ha⟩

/-- Three-way orientation trichotomy for any underlying link `M.underlyingGraph.IsLink e u v`. -/
theorem isLink_trichotomy {e : β} {u v : α} (h : M.underlyingGraph.IsLink e u v) :
    M.isUndir e u v ∨ M.isArc e u v ∨ M.isArc e v u := by
  classical
  by_cases ha : e ∈ M.arcSet
  · rcases ha with ⟨x, y, hxy⟩
    exact (h.eq_and_eq_or_eq_and_eq (M.isArc_isLink hxy)).elim
      (fun ⟨rfl, rfl⟩ ↦ Or.inr (Or.inl hxy)) (fun ⟨rfl, rfl⟩ ↦ Or.inr (Or.inr hxy))
  · exact Or.inl ⟨h, ha⟩
theorem isLink_iff_isUndir_or_isArc (e : β) (u v : α) :
    M.underlyingGraph.IsLink e u v ↔ M.isUndir e u v ∨ M.isArc e u v ∨ M.isArc e v u :=
  ⟨M.isLink_trichotomy, fun h ↦
    h.elim (·.1) fun h' ↦ h'.elim (M.isArc_isLink ·) fun hb ↦ (M.isArc_isLink hb).symm⟩

/-- Number of undirected edges $e\{u, v\}$ between `u` and `v`. -/
noncomputable def undirEdgeCount (u v : α) : ℕ := {e | M.isUndir e u v}.ncard
theorem undirEdgeCount_def (u v : α) : M.undirEdgeCount u v = {e | M.isUndir e u v}.ncard := (rfl)
theorem undirEdgeCount_symm (u v : α) : M.undirEdgeCount u v = M.undirEdgeCount v u := by
  simp_rw [undirEdgeCount_def, M.isUndir_comm]
/-- Number of directed arcs $e(u, v)$ from `u` to `v`. -/
noncomputable def arcCount (u v : α) : ℕ := {e | M.isArc e u v}.ncard
theorem arcCount_def (u v : α) : M.arcCount u v = {e | M.isArc e u v}.ncard := (rfl)
theorem arcCount_eq_zero_or_eq_zero (u v : α) :
    M.arcCount u v = 0 ∨ M.arcCount v u = 0 := by
  classical
  by_cases h : ({e | M.isArc e u v} : Set β).Nonempty
  · obtain ⟨e, he⟩ := h
    have hempty : {e' | M.isArc e' v u} = (∅ : Set β) :=
      Set.eq_empty_of_forall_notMem fun _ h' ↦ M.no_digon he h'
    exact Or.inr (by rw [arcCount_def, hempty, Set.ncard_empty])
  · rw [Set.not_nonempty_iff_eq_empty] at h; exact Or.inl (by rw [arcCount_def, h, Set.ncard_empty])

/-- For a finite-edge mixed multigraph, $e\{u, v\} + e(u, v) + e(v, u)$ equals the underlying edge
multiplicity between `u` and `v`. -/
theorem undirEdgeCount_add_arcCount_eq_edgeMultiplicity [Finite M.edgeSet] (u v : α) :
    M.undirEdgeCount u v + M.arcCount u v + M.arcCount v u =
      M.underlyingGraph.edgeMultiplicity u v := by
  have hfinL := M.underlyingGraph.finite_linkEdgeSet (Set.toFinite M.edgeSet) u v
  have hU : {e | M.isUndir e u v} ⊆ M.underlyingGraph.linkEdgeSet u v :=
    fun e h ↦ (M.underlyingGraph.mem_linkEdgeSet_iff u v e).mpr h.1
  have hF : {e | M.isArc e u v} ⊆ M.underlyingGraph.linkEdgeSet u v :=
    fun e h ↦ (M.underlyingGraph.mem_linkEdgeSet_iff u v e).mpr (M.isArc_isLink h)
  have hB : {e | M.isArc e v u} ⊆ M.underlyingGraph.linkEdgeSet u v :=
    fun e h ↦ (M.underlyingGraph.mem_linkEdgeSet_iff u v e).mpr (M.isArc_isLink h).symm
  have hunion : M.underlyingGraph.linkEdgeSet u v =
      {e | M.isUndir e u v} ∪ ({e | M.isArc e u v} ∪ {e | M.isArc e v u}) := by
    ext e; simp only [Graph.mem_linkEdgeSet_iff, Set.mem_union, Set.mem_ofPred_eq]
    exact M.isLink_iff_isUndir_or_isArc e u v
  have hd1 : Disjoint {e | M.isUndir e u v} ({e | M.isArc e u v} ∪ {e | M.isArc e v u}) :=
    Set.disjoint_left.mpr fun _ hu hfb ↦
      hfb.elim (M.isUndir_not_isArc hu u v) (M.isUndir_not_isArc hu v u)
  have hd2 : Disjoint {e | M.isArc e u v} {e | M.isArc e v u} :=
    Set.disjoint_left.mpr fun _ hf hb ↦ M.no_digon hf hb
  rw [Graph.edgeMultiplicity_def, hunion,
    Set.ncard_union_eq hd1 (hfinL.subset hU) ((hfinL.subset hF).union (hfinL.subset hB)),
    Set.ncard_union_eq hd2 (hfinL.subset hF) (hfinL.subset hB), ← add_assoc,
    ← undirEdgeCount_def, ← arcCount_def, ← arcCount_def]

/-- View a loopless undirected multigraph `G` as a mixed multigraph with no directed arcs. -/
def ofGraph (G : Graph α β) [G.Loopless] : MixedMultigraph α β where
  underlyingGraph := G
  isArc _ _ _ := False
  loopless := ‹G.Loopless›
  isArc_isLink _ _ _ h := h.elim
  no_digon _ _ _ _ h := h.elim
@[simp, grind =] theorem ofGraph_underlyingGraph (G : Graph α β) [G.Loopless] :
    (ofGraph G).underlyingGraph = G := (rfl)
@[simp, grind =] theorem ofGraph_isArc (G : Graph α β) [G.Loopless] (e : β) (u v : α) :
    (ofGraph G).isArc e u v ↔ False := Iff.rfl
@[simp] theorem ofGraph_arcSet (G : Graph α β) [G.Loopless] : (ofGraph G).arcSet = ∅ := by
  ext e; simp
@[simp] theorem ofGraph_undirEdgeSet (G : Graph α β) [G.Loopless] :
    (ofGraph G).undirEdgeSet = E(G) := by ext e; simp [undirEdgeSet, edgeSet]
@[simp] theorem ofGraph_isUndir (G : Graph α β) [G.Loopless] (e : β) (u v : α) :
    (ofGraph G).isUndir e u v ↔ G.IsLink e u v := by simp [isUndir]

/-- A mixed multigraph is simple when its underlying multigraph is simple. -/
def IsSimple (M : MixedMultigraph α β) : Prop := M.underlyingGraph.Simple
theorem isSimple_def (M : MixedMultigraph α β) : M.IsSimple ↔ M.underlyingGraph.Simple := Iff.rfl
@[simp, grind =] theorem isSimple_iff (M : MixedMultigraph α β) :
    M.IsSimple ↔ M.underlyingGraph.Simple := Iff.rfl

/-- Oriented weight $N_e$ of edge `e` traversed from `u` to `v`: `1` if undirected, $\omega$ if
directed from `u` to `v`, $\overline{\omega}$ if directed from `v` to `u`, and `0` otherwise. -/
noncomputable def edgeWeight (e : β) (u v : α) : ℂ :=
  @ite ℂ (M.isUndir e u v) (Classical.propDecidable _) 1
    (@ite ℂ (M.isArc e u v) (Classical.propDecidable _) sixthRootOmega
      (@ite ℂ (M.isArc e v u) (Classical.propDecidable _) (star sixthRootOmega) 0))
theorem edgeWeight_def (e : β) (u v : α) :
    M.edgeWeight e u v =
      @ite ℂ (M.isUndir e u v) (Classical.propDecidable _) 1
        (@ite ℂ (M.isArc e u v) (Classical.propDecidable _) sixthRootOmega
          (@ite ℂ (M.isArc e v u) (Classical.propDecidable _) (star sixthRootOmega) 0)) :=
  (rfl)
@[simp, grind =] theorem edgeWeight_of_isUndir {e : β} {u v : α} (h : M.isUndir e u v) :
    M.edgeWeight e u v = 1 := by
  classical rw [edgeWeight_def, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
@[simp, grind =] theorem edgeWeight_of_isArc {e : β} {u v : α} (h : M.isArc e u v) :
    M.edgeWeight e u v = sixthRootOmega := by
  classical
  rw [edgeWeight_def, ite_eq_right_iff.mpr fun hu ↦ absurd h (M.isUndir_not_isArc hu u v),
    ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
@[simp, grind =] theorem edgeWeight_of_isArc_rev {e : β} {u v : α} (h : M.isArc e v u) :
    M.edgeWeight e u v = star sixthRootOmega := by
  classical
  rw [edgeWeight_def, ite_eq_right_iff.mpr fun hu ↦ absurd h (M.isUndir_not_isArc hu v u),
    ite_eq_right_iff.mpr fun hf ↦ absurd hf (M.no_digon h),
    ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
@[simp, grind =] theorem edgeWeight_of_not_isLink {e : β} {u v : α}
    (h : ¬ M.underlyingGraph.IsLink e u v) : M.edgeWeight e u v = 0 := by
  classical
  rw [edgeWeight_def, ite_eq_right_iff.mpr fun hu ↦ absurd hu.1 h,
    ite_eq_right_iff.mpr fun hf ↦ absurd (M.isArc_isLink hf) h,
    ite_eq_right_iff.mpr fun hb ↦ absurd (M.isArc_isLink hb).symm h]
theorem edgeWeight_symm (e : β) (u v : α) : M.edgeWeight e v u = star (M.edgeWeight e u v) := by
  by_cases hlink : M.underlyingGraph.IsLink e u v
  · rcases M.isLink_trichotomy hlink with hu | hf | hb
    · rw [M.edgeWeight_of_isUndir (M.isUndir_symm hu), M.edgeWeight_of_isUndir hu, star_one]
    · rw [M.edgeWeight_of_isArc_rev hf, M.edgeWeight_of_isArc hf]
    · rw [M.edgeWeight_of_isArc hb, M.edgeWeight_of_isArc_rev hb, star_star]
  · rw [M.edgeWeight_of_not_isLink (fun h ↦ hlink h.symm), M.edgeWeight_of_not_isLink hlink,
      star_zero]
theorem edgeWeight_mem_sixthRootsSet {e : β} {u v : α} (h : M.underlyingGraph.IsLink e u v) :
    M.edgeWeight e u v ∈ sixthRootsSet := by
  rcases M.isLink_trichotomy h with hu | hf | hb
  · rw [M.edgeWeight_of_isUndir hu]; exact one_mem_sixthRootsSet
  · rw [M.edgeWeight_of_isArc hf]; exact sixthRootOmega_mem_sixthRootsSet
  · rw [M.edgeWeight_of_isArc_rev hb]; exact star_sixthRootOmega_mem_sixthRootsSet
theorem edgeWeight_mem_alphabet {e : β} {u v : α} (h : M.underlyingGraph.IsLink e u v) :
    M.edgeWeight e u v ∈ ({1, sixthRootOmega, star sixthRootOmega} : Set ℂ) := by
  rcases M.isLink_trichotomy h with hu | hf | hb
  · rw [M.edgeWeight_of_isUndir hu]; simp
  · rw [M.edgeWeight_of_isArc hf]; simp
  · rw [M.edgeWeight_of_isArc_rev hb]; simp
@[simp] theorem edgeWeight_ne_zero {e : β} {u v : α} (h : M.underlyingGraph.IsLink e u v) :
    M.edgeWeight e u v ≠ 0 := ne_zero_of_mem_sixthRootsSet (M.edgeWeight_mem_sixthRootsSet h)
theorem edgeWeight_mul_symm {e : β} {u v : α} (h : M.underlyingGraph.IsLink e u v) :
    M.edgeWeight e u v * M.edgeWeight e v u = 1 := by
  rw [M.edgeWeight_symm e u v]
  exact mul_star_of_mem_sixthRootsSet (M.edgeWeight_mem_sixthRootsSet h)
theorem ofGraph_edgeWeight {G : Graph α β} [G.Loopless] {e : β} {u v : α}
    (h : G.IsLink e u v) : (ofGraph G).edgeWeight e u v = 1 :=
  (ofGraph G).edgeWeight_of_isUndir ((ofGraph_isUndir G e u v).mpr h)

/-- The Hermitian adjacency matrix $N(M)$ of `M`, indexed by `M.vertexSet`, with $(u, v)$-entry
$e\{u, v\} + e(u, v)\omega + e(v, u)\overline{\omega}$. -/
noncomputable def hermitianAdjMatrix : Matrix M.vertexSet M.vertexSet ℂ :=
  Matrix.of fun u v ↦ (M.undirEdgeCount u.1 v.1 : ℂ) +
    (M.arcCount u.1 v.1 : ℂ) * sixthRootOmega +
    (M.arcCount v.1 u.1 : ℂ) * star sixthRootOmega
theorem hermitianAdjMatrix_def :
    M.hermitianAdjMatrix = Matrix.of fun u v ↦ (M.undirEdgeCount u.1 v.1 : ℂ) +
      (M.arcCount u.1 v.1 : ℂ) * sixthRootOmega +
      (M.arcCount v.1 u.1 : ℂ) * star sixthRootOmega := (rfl)
@[simp, grind =] theorem hermitianAdjMatrix_apply (u v : M.vertexSet) :
    M.hermitianAdjMatrix u v = (M.undirEdgeCount u.1 v.1 : ℂ) +
      (M.arcCount u.1 v.1 : ℂ) * sixthRootOmega +
      (M.arcCount v.1 u.1 : ℂ) * star sixthRootOmega := (rfl)

/-- Four-branch piecewise formula for $N(M)_{uv}$. -/
theorem hermitianAdjMatrix_apply_piecewise (u v : M.vertexSet) :
    M.hermitianAdjMatrix u v =
      if M.undirEdgeCount u.1 v.1 ≠ 0 ∧ M.arcCount u.1 v.1 = 0 ∧ M.arcCount v.1 u.1 = 0 then
        (M.undirEdgeCount u.1 v.1 : ℂ)
      else if M.arcCount u.1 v.1 ≠ 0 then
        (M.undirEdgeCount u.1 v.1 : ℂ) + (M.arcCount u.1 v.1 : ℂ) * sixthRootOmega
      else if M.arcCount v.1 u.1 ≠ 0 then
        (M.undirEdgeCount u.1 v.1 : ℂ) + (M.arcCount v.1 u.1 : ℂ) * star sixthRootOmega
      else 0 := by
  rcases M.arcCount_eq_zero_or_eq_zero u.1 v.1 with huv | hvu
  · by_cases hvu' : M.arcCount v.1 u.1 = 0
    · by_cases hu : M.undirEdgeCount u.1 v.1 = 0 <;> simp [hermitianAdjMatrix_apply, huv, hvu', hu]
    · simp [hermitianAdjMatrix_apply, huv, hvu']
  · by_cases huv' : M.arcCount u.1 v.1 = 0
    · by_cases hu : M.undirEdgeCount u.1 v.1 = 0 <;> simp [hermitianAdjMatrix_apply, huv', hvu, hu]
    · simp [hermitianAdjMatrix_apply, huv', hvu]

@[grind =] theorem hermitianAdjMatrix_apply_self (u : M.vertexSet) :
    M.hermitianAdjMatrix u u = 0 := by
  have hu : {e | M.isUndir e u.1 u.1} = (∅ : Set β) :=
    Set.eq_empty_of_forall_notMem fun e h ↦ M.loopless.not_isLoopAt e u.1 h.1
  have ha : {e | M.isArc e u.1 u.1} = (∅ : Set β) :=
    Set.eq_empty_of_forall_notMem fun e h ↦ M.loopless.not_isLoopAt e u.1 (M.isArc_isLink h)
  rw [hermitianAdjMatrix_apply, undirEdgeCount_def, arcCount_def, hu, ha]; simp

/-- Edge-sum formula for $N(M)_{uv}$ over `M.underlyingGraph.linkEdgeSet u.1 v.1`. -/
theorem hermitianAdjMatrix_apply_eq_sum_edgeWeight [Finite M.edgeSet] (u v : M.vertexSet) :
    M.hermitianAdjMatrix u v =
      ∑ e ∈ (M.underlyingGraph.finite_linkEdgeSet
          (M.edgeSet_def ▸ Set.toFinite M.edgeSet) u.1 v.1).toFinset,
        M.edgeWeight e u.1 v.1 := by
  classical
  have hfinL := M.underlyingGraph.finite_linkEdgeSet
    (M.edgeSet_def ▸ Set.toFinite M.edgeSet) u.1 v.1
  have hfinU : {e | M.isUndir e u.1 v.1}.Finite :=
    hfinL.subset fun e h ↦ (M.underlyingGraph.mem_linkEdgeSet_iff u.1 v.1 e).mpr h.1
  have hfinF : {e | M.isArc e u.1 v.1}.Finite :=
    hfinL.subset fun e h ↦ (M.underlyingGraph.mem_linkEdgeSet_iff u.1 v.1 e).mpr (M.isArc_isLink h)
  have hfinB : {e | M.isArc e v.1 u.1}.Finite :=
    hfinL.subset fun e h ↦
      (M.underlyingGraph.mem_linkEdgeSet_iff u.1 v.1 e).mpr (M.isArc_isLink h).symm
  have hsplit : hfinL.toFinset = hfinU.toFinset ∪ (hfinF.toFinset ∪ hfinB.toFinset) := by
    ext e; simp only [Set.Finite.mem_toFinset, Finset.mem_union, Graph.mem_linkEdgeSet_iff,
      Set.mem_ofPred_eq]; exact M.isLink_iff_isUndir_or_isArc e u.1 v.1
  have hd1 : Disjoint hfinU.toFinset (hfinF.toFinset ∪ hfinB.toFinset) := by
    rw [Finset.disjoint_left]; intro e he hfb; rw [Set.Finite.mem_toFinset] at he
    rw [Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hfb
    exact hfb.elim (M.isUndir_not_isArc he u.1 v.1) (M.isUndir_not_isArc he v.1 u.1)
  have hd2 : Disjoint hfinF.toFinset hfinB.toFinset := by
    rw [Finset.disjoint_left]; intro e hf hb; rw [Set.Finite.mem_toFinset] at hf hb
    exact M.no_digon hf hb
  rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2,
    Finset.sum_congr rfl fun e he ↦ M.edgeWeight_of_isUndir (hfinU.mem_toFinset.mp he),
    Finset.sum_congr rfl fun e he ↦ M.edgeWeight_of_isArc (hfinF.mem_toFinset.mp he),
    Finset.sum_congr rfl fun e he ↦ M.edgeWeight_of_isArc_rev (hfinB.mem_toFinset.mp he),
    Finset.sum_const, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul,
    mul_one, ← Set.ncard_coe_finset, ← Set.ncard_coe_finset, ← Set.ncard_coe_finset,
    hfinU.coe_toFinset, hfinF.coe_toFinset, hfinB.coe_toFinset,
    ← undirEdgeCount_def, ← arcCount_def, ← arcCount_def, hermitianAdjMatrix_apply, add_assoc]

/-- The Hermitian adjacency matrix $N(M)$ is Hermitian: $N(M)^* = N(M)$. -/
theorem isHermitian_hermitianAdjMatrix : M.hermitianAdjMatrix.IsHermitian := by
  refine Matrix.IsHermitian.ext fun u v ↦ ?_
  simp only [hermitianAdjMatrix_apply, star_add, star_mul, star_natCast, star_star]
  rw [M.undirEdgeCount_symm]; ring

/-- View `M` as a loopless directed multigraph on `β ⊕ (β × Bool)` by replacing each undirected
edge with an opposite-arc digon. -/
noncomputable def toDirectedMultigraph : DirectedMultigraph α (β ⊕ (β × Bool)) where
  vertexSet := M.vertexSet
  isArc
    | .inl e, u, v => M.isArc e u v
    | .inr (e, b), u, v => ∃ he : e ∈ M.undirEdgeSet,
        let hex := M.underlyingGraph.exists_isLink_of_mem_edgeSet (M.undirEdgeSet_subset_edgeSet he)
        match b with
        | true => u = hex.choose ∧ v = hex.choose_spec.choose
        | false => u = hex.choose_spec.choose ∧ v = hex.choose
  ne_of_isArc
    | .inl _, _, _, h => (M.isArc_isLink h).ne
    | .inr ⟨_, b⟩, _, _, ⟨he, h⟩ => by
      have hl := (M.underlyingGraph.exists_isLink_of_mem_edgeSet
        (M.undirEdgeSet_subset_edgeSet he)).choose_spec.choose_spec
      cases b <;> rw [h.1, h.2] <;> [exact hl.symm.ne; exact hl.ne]
  left_mem_of_isArc
    | .inl _, _, _, h => (M.isArc_isLink h).left_mem
    | .inr ⟨_, b⟩, _, _, ⟨he, h⟩ => by
      have hl := (M.underlyingGraph.exists_isLink_of_mem_edgeSet
        (M.undirEdgeSet_subset_edgeSet he)).choose_spec.choose_spec
      cases b <;> rw [h.1] <;> [exact hl.right_mem; exact hl.left_mem]
  right_mem_of_isArc
    | .inl _, _, _, h => (M.isArc_isLink h).right_mem
    | .inr ⟨_, b⟩, _, _, ⟨he, h⟩ => by
      have hl := (M.underlyingGraph.exists_isLink_of_mem_edgeSet
        (M.undirEdgeSet_subset_edgeSet he)).choose_spec.choose_spec
      cases b <;> rw [h.2] <;> [exact hl.left_mem; exact hl.right_mem]
  unique_ends
    | .inl _, _, _, _, _, h₁, h₂ => M.isArc_eq_and_eq_of_isArc h₁ h₂
    | .inr ⟨_, b⟩, _, _, _, _, ⟨_, h₁⟩, ⟨_, h₂⟩ => by
      cases b <;> exact ⟨h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm⟩
@[simp] theorem toDirectedMultigraph_vertexSet :
    M.toDirectedMultigraph.vertexSet = M.vertexSet := (rfl)

theorem toDirectedMultigraph_arcCount [Finite M.edgeSet] (u v : α) :
    M.toDirectedMultigraph.arcCount u v = M.arcCount u v + M.undirEdgeCount u v := by
  let hex (e : β) (he : e ∈ M.undirEdgeSet) :=
    M.underlyingGraph.exists_isLink_of_mem_edgeSet (M.undirEdgeSet_subset_edgeSet he)
  let T : Set β := {e | ∃ he : e ∈ M.undirEdgeSet, u = (hex e he).choose ∧
    v = (hex e he).choose_spec.choose}
  let F : Set β := {e | ∃ he : e ∈ M.undirEdgeSet, u = (hex e he).choose_spec.choose ∧
    v = (hex e he).choose}
  let fA : β → β ⊕ (β × Bool) := Sum.inl
  let fT : β → β ⊕ (β × Bool) := fun e ↦ Sum.inr (e, true)
  let fF : β → β ⊕ (β × Bool) := fun e ↦ Sum.inr (e, false)
  have hT_sub : T ⊆ {e | M.isUndir e u v} := fun e ⟨he, hu, hv⟩ ↦
    ⟨hu ▸ hv ▸ (hex e he).choose_spec.choose_spec, he.2⟩
  have hF_sub : F ⊆ {e | M.isUndir e u v} := fun e ⟨he, hu, hv⟩ ↦
    ⟨hu ▸ hv ▸ (hex e he).choose_spec.choose_spec.symm, he.2⟩
  have hU_eq : {e | M.isUndir e u v} = T ∪ F := Set.Subset.antisymm
    (fun e h ↦ (h.1.eq_and_eq_or_eq_and_eq (hex e ⟨h.1.edge_mem, h.2⟩).choose_spec.choose_spec).imp
      (fun h' ↦ ⟨⟨h.1.edge_mem, h.2⟩, h'⟩) (fun h' ↦ ⟨⟨h.1.edge_mem, h.2⟩, h'⟩))
    (Set.union_subset hT_sub hF_sub)
  have hTF_disj : Disjoint T F := Set.disjoint_left.mpr fun e ⟨he, hu1, _⟩ ⟨_, hu2, _⟩ ↦
    (hex e he).choose_spec.choose_spec.ne (hu1.symm.trans hu2)
  have hD_eq : {a | M.toDirectedMultigraph.isArc a u v} =
      (fA '' {e | M.isArc e u v}) ∪ (fT '' T ∪ fF '' F) := by
    ext a; refine ⟨fun ha ↦ ?_, ?_⟩
    · rcases a with e | ⟨e, b⟩; · exact Or.inl ⟨e, ha, rfl⟩
      rcases ha with ⟨he, hb⟩; cases b <;>
        [exact Or.inr (Or.inr ⟨e, ⟨he, hb⟩, rfl⟩); exact Or.inr (Or.inl ⟨e, ⟨he, hb⟩, rfl⟩)]
    · rintro (⟨e, he, rfl⟩ | ⟨e, ⟨he, hb⟩, rfl⟩ | ⟨e, ⟨he, hb⟩, rfl⟩) <;>
        [exact he; exact ⟨he, hb⟩; exact ⟨he, hb⟩]
  have hfinL := M.underlyingGraph.finite_linkEdgeSet (M.edgeSet_def ▸ Set.toFinite M.edgeSet) u v
  have hfA : {e | M.isArc e u v}.Finite :=
    hfinL.subset fun e h ↦ (M.underlyingGraph.mem_linkEdgeSet_iff u v e).mpr (M.isArc_isLink h)
  have hfU : {e | M.isUndir e u v}.Finite :=
    hfinL.subset fun e h ↦ (M.underlyingGraph.mem_linkEdgeSet_iff u v e).mpr h.1
  have hd_tf : Disjoint (fT '' T) (fF '' F) := Set.disjoint_left.mpr fun _ ⟨_, _, heq⟩ ⟨_, _, h⟩ ↦
    by cases (Prod.mk.inj (Sum.inr.inj (heq.trans h.symm))).2
  have hd_a : Disjoint (fA '' {e | M.isArc e u v}) (fT '' T ∪ fF '' F) :=
    Set.disjoint_left.mpr fun _ ⟨_, _, heq⟩ h ↦ by
      rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases heq.trans h.symm
  rw [DirectedMultigraph.arcCount_def, hD_eq,
    Set.ncard_union_eq hd_a (hfA.image _) (((hfU.subset hT_sub).image _).union
      ((hfU.subset hF_sub).image _)),
    Set.ncard_union_eq hd_tf ((hfU.subset hT_sub).image _) ((hfU.subset hF_sub).image _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).1),
    Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).1),
    ← Set.ncard_union_eq hTF_disj (hfU.subset hT_sub) (hfU.subset hF_sub),
    ← hU_eq, ← arcCount_def, ← undirEdgeCount_def]

/-- Viewing each undirected edge as a digon identifies Mohar's $\omega$-Hermitian adjacency matrix
`M.toDirectedMultigraph.moharAdjMatrix sixthRootOmega` entrywise with `M.hermitianAdjMatrix`. -/
theorem toDirectedMultigraph_moharAdjMatrix_sixthRootOmega [Finite M.edgeSet]
    (u v : M.vertexSet) :
    M.toDirectedMultigraph.moharAdjMatrix sixthRootOmega
        ⟨u.1, M.toDirectedMultigraph_vertexSet.symm ▸ u.2⟩
        ⟨v.1, M.toDirectedMultigraph_vertexSet.symm ▸ v.2⟩ =
      M.hermitianAdjMatrix u v := by
  rw [DirectedMultigraph.moharAdjMatrix_apply, hermitianAdjMatrix_apply,
    M.toDirectedMultigraph_arcCount, M.toDirectedMultigraph_arcCount, M.undirEdgeCount_symm v.1 u.1]
  push_cast; linear_combination (M.undirEdgeCount u.1 v.1 : ℂ) * sixthRootOmega_add_star

end Core

/-! ### Characteristic Polynomial, Spectrum Multiset, Cospectrality, and Antispectrality -/

section Spectral

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}

section OneGraph

variable (M : MixedMultigraph α β)

/-- Characteristic polynomial $\Phi(M, \lambda) = \det(\lambda I - N(M))$ of a finite-vertex mixed
multigraph. -/
noncomputable def charpoly [Finite M.vertexSet] : ℂ[X] :=
  @Matrix.charpoly ℂ _ M.vertexSet (Classical.decEq _) (Fintype.ofFinite _) M.hermitianAdjMatrix
theorem charpoly_def [Finite M.vertexSet] :
    M.charpoly = @Matrix.charpoly ℂ _ M.vertexSet (Classical.decEq _) (Fintype.ofFinite _)
      M.hermitianAdjMatrix := (rfl)
theorem charpoly_eq_matrix_charpoly [Fintype M.vertexSet] [DecidableEq M.vertexSet] :
    M.charpoly = M.hermitianAdjMatrix.charpoly := by
  have hD : Classical.decEq M.vertexSet = ‹DecidableEq M.vertexSet› := Subsingleton.elim _ _
  have hF : Fintype.ofFinite M.vertexSet = ‹Fintype M.vertexSet› := Subsingleton.elim _ _
  rw [charpoly_def, hD, hF]

variable [Finite M.vertexSet]

/-- Characteristic coefficient $c_i$ in $\Phi(M, \lambda) = \sum_{i=0}^n c_i \lambda^{n-i}$, equal
to `0` for $i > n$. -/
noncomputable def charpolyCoeff (i : ℕ) : ℂ :=
  if i ≤ M.order then M.charpoly.coeff (M.order - i) else 0
theorem charpolyCoeff_def (i : ℕ) :
    M.charpolyCoeff i = if i ≤ M.order then M.charpoly.coeff (M.order - i) else 0 := (rfl)
theorem charpolyCoeff_of_le {i : ℕ} (hi : i ≤ M.order) :
    M.charpolyCoeff i = M.charpoly.coeff (M.order - i) := by simp [charpolyCoeff, hi]
@[simp] theorem charpolyCoeff_of_gt {i : ℕ} (hi : M.order < i) : M.charpolyCoeff i = 0 := by
  simp [charpolyCoeff, Nat.not_le.mpr hi]

/-- Multiset of real eigenvalues of $N(M)$ counted with multiplicity. -/
noncomputable def spectrumMultiset : Multiset ℝ :=
  let _instF : Fintype M.vertexSet := Fintype.ofFinite M.vertexSet
  let _instD : DecidableEq M.vertexSet := Classical.decEq M.vertexSet
  Finset.univ.val.map M.isHermitian_hermitianAdjMatrix.eigenvalues
theorem spectrumMultiset_def : M.spectrumMultiset =
    let _instF : Fintype M.vertexSet := Fintype.ofFinite M.vertexSet
    let _instD : DecidableEq M.vertexSet := Classical.decEq M.vertexSet
    Finset.univ.val.map M.isHermitian_hermitianAdjMatrix.eigenvalues := (rfl)

@[simp, grind =] theorem card_spectrumMultiset : M.spectrumMultiset.card = M.order := by
  let _instF := Fintype.ofFinite M.vertexSet; let _instD := Classical.decEq M.vertexSet
  simp [spectrumMultiset, order_def, Set.ncard_def]
theorem charpoly_eq_prod_spectrumMultiset :
    M.charpoly = (M.spectrumMultiset.map fun r : ℝ ↦ X - C (r : ℂ)).prod := by
  let _instF := Fintype.ofFinite M.vertexSet; let _instD := Classical.decEq M.vertexSet
  rw [charpoly_def, spectrumMultiset_def, Multiset.map_map,
    M.isHermitian_hermitianAdjMatrix.charpoly_eq]; rfl
theorem roots_charpoly_eq_spectrumMultiset :
    M.charpoly.roots = M.spectrumMultiset.map Complex.ofReal := by
  have hmap : (M.spectrumMultiset.map fun r : ℝ ↦ (X : ℂ[X]) - C (r : ℂ)) =
      (M.spectrumMultiset.map Complex.ofReal).map (fun z : ℂ ↦ X - C z) :=
    (Multiset.map_map (fun z : ℂ ↦ (X : ℂ[X]) - C z) Complex.ofReal M.spectrumMultiset).symm
  rw [M.charpoly_eq_prod_spectrumMultiset, hmap, Polynomial.roots_multiset_prod_X_sub_C]
@[simp, grind =] theorem natDegree_charpoly : M.charpoly.natDegree = M.order := by
  let _instF := Fintype.ofFinite M.vertexSet; let _instD := Classical.decEq M.vertexSet
  rw [charpoly_def, Matrix.charpoly_natDegree_eq_dim]; simp [order_def, Set.ncard_def]
theorem monic_charpoly : M.charpoly.Monic := by
  let _instF := Fintype.ofFinite M.vertexSet; let _instD := Classical.decEq M.vertexSet
  exact Matrix.charpoly_monic M.hermitianAdjMatrix
@[simp] theorem charpolyCoeff_zero : M.charpolyCoeff 0 = 1 := by
  rw [M.charpolyCoeff_of_le (Nat.zero_le _), Nat.sub_zero, ← M.natDegree_charpoly]
  exact M.monic_charpoly.leadingCoeff

/-- Expansion $\Phi(M, \lambda) = \sum_{i=0}^n c_i \lambda^{n-i}$ in terms of `M.charpolyCoeff`. -/
theorem charpoly_eq_sum_charpolyCoeff :
    M.charpoly = ∑ i ∈ Finset.range (M.order + 1), C (M.charpolyCoeff i) * X ^ (M.order - i) := by
  have hsum : M.charpoly = ∑ k ∈ Finset.range (M.order + 1), C (M.charpoly.coeff k) * X ^ k := by
    conv_lhs => rw [M.charpoly.as_sum_range_C_mul_X_pow]
    rw [M.natDegree_charpoly]
  rw [hsum]; refine Finset.sum_bij (fun k _ ↦ M.order - k)
    (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hk; omega))
    (fun k₁ hk₁ k₂ hk₂ _ ↦ by rw [Finset.mem_range] at hk₁ hk₂; omega)
    (fun j hj ↦ ⟨M.order - j, Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega),
      by rw [Finset.mem_range] at hj; omega⟩)
    (fun k hk ↦ by
      rw [Finset.mem_range] at hk
      rw [M.charpolyCoeff_of_le (by omega), show M.order - (M.order - k) = k by omega])
end OneGraph

private theorem spectrumMultiset_eq_of_charpoly_eq (M : MixedMultigraph α β)
    (M' : MixedMultigraph α' β') [Finite M.vertexSet] [Finite M'.vertexSet]
    (h : M.charpoly = M'.charpoly) : M.spectrumMultiset = M'.spectrumMultiset := by
  have hroots : M.charpoly.roots = M'.charpoly.roots := congrArg Polynomial.roots h
  rw [M.roots_charpoly_eq_spectrumMultiset, M'.roots_charpoly_eq_spectrumMultiset] at hroots
  exact Multiset.map_injective Complex.ofReal_injective hroots

section Conj
variable (M : MixedMultigraph α β) (M' : MixedMultigraph α' β')
variable [Fintype M.vertexSet] [DecidableEq M.vertexSet] [Finite M'.vertexSet]
variable (e : M.vertexSet ≃ M'.vertexSet)

/-- Characteristic polynomial invariance under invertible conjugation `P⁻¹ * N(M) * P`. -/
theorem charpoly_eq_of_conj (P : Matrix M.vertexSet M.vertexSet ℂ) (hP : IsUnit P.det)
    (hconj : Matrix.reindex e e (P⁻¹ * M.hermitianAdjMatrix * P) = M'.hermitianAdjMatrix) :
    M'.charpoly = M.charpoly := by
  let _instF' := Fintype.ofFinite M'.vertexSet; let _instD' := Classical.decEq M'.vertexSet
  rw [M'.charpoly_eq_matrix_charpoly, M.charpoly_eq_matrix_charpoly, ← hconj,
    Matrix.charpoly_reindex]
  let u : (Matrix M.vertexSet M.vertexSet ℂ)ˣ := P.nonsingInvUnit hP
  have hinv : P⁻¹ * M.hermitianAdjMatrix * P = u.val⁻¹ * M.hermitianAdjMatrix * u.val := rfl
  rw [hinv, Matrix.charpoly_units_conj']
theorem spectrumMultiset_eq_of_conj (P : Matrix M.vertexSet M.vertexSet ℂ) (hP : IsUnit P.det)
    (hconj : Matrix.reindex e e (P⁻¹ * M.hermitianAdjMatrix * P) = M'.hermitianAdjMatrix) :
    M'.spectrumMultiset = M.spectrumMultiset :=
  spectrumMultiset_eq_of_charpoly_eq M' M (charpoly_eq_of_conj M M' e P hP hconj)
theorem charpoly_eq_of_unitary_conj (U : Matrix.unitaryGroup M.vertexSet ℂ)
    (hconj : Matrix.reindex e e ((U : Matrix M.vertexSet M.vertexSet ℂ)⁻¹ *
      M.hermitianAdjMatrix * (U : Matrix M.vertexSet M.vertexSet ℂ)) = M'.hermitianAdjMatrix) :
    M'.charpoly = M.charpoly :=
  charpoly_eq_of_conj M M' e U.1
    (Matrix.isUnit_iff_isUnit_det _ |>.mp (Unitary.toUnits U).isUnit) hconj
theorem spectrumMultiset_eq_of_unitary_conj (U : Matrix.unitaryGroup M.vertexSet ℂ)
    (hconj : Matrix.reindex e e ((U : Matrix M.vertexSet M.vertexSet ℂ)⁻¹ *
      M.hermitianAdjMatrix * (U : Matrix M.vertexSet M.vertexSet ℂ)) = M'.hermitianAdjMatrix) :
    M'.spectrumMultiset = M.spectrumMultiset :=
  spectrumMultiset_eq_of_charpoly_eq M' M (charpoly_eq_of_unitary_conj M M' e U hconj)
end Conj

section TwoFinite
variable (M : MixedMultigraph α β) (M' : MixedMultigraph α' β')
variable [Finite M.vertexSet] [Finite M'.vertexSet]

theorem charpoly_eq_of_equiv (e : M.vertexSet ≃ M'.vertexSet)
    (he : ∀ u v : M.vertexSet, M'.hermitianAdjMatrix (e u) (e v) = M.hermitianAdjMatrix u v) :
    M'.charpoly = M.charpoly := by
  let _instF := Fintype.ofFinite M.vertexSet; let _instD := Classical.decEq M.vertexSet
  let _instF' := Fintype.ofFinite M'.vertexSet; let _instD' := Classical.decEq M'.vertexSet
  have hre : Matrix.reindex e e M.hermitianAdjMatrix = M'.hermitianAdjMatrix := by
    ext u v; simpa only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply] using
      (he (e.symm u) (e.symm v)).symm
  rw [M'.charpoly_eq_matrix_charpoly, M.charpoly_eq_matrix_charpoly, ← hre,
    Matrix.charpoly_reindex]
theorem spectrumMultiset_eq_of_equiv (e : M.vertexSet ≃ M'.vertexSet)
    (he : ∀ u v : M.vertexSet, M'.hermitianAdjMatrix (e u) (e v) = M.hermitianAdjMatrix u v) :
    M'.spectrumMultiset = M.spectrumMultiset :=
  spectrumMultiset_eq_of_charpoly_eq M' M (charpoly_eq_of_equiv M M' e he)

/-- Two finite mixed multigraphs are *cospectral* if they have the same real spectrum multiset. -/
def AreCospectral : Prop := M.spectrumMultiset = M'.spectrumMultiset
theorem areCospectral_def : M.AreCospectral M' ↔ M.spectrumMultiset = M'.spectrumMultiset := Iff.rfl
theorem areCospectral_iff_charpoly_eq : M.AreCospectral M' ↔ M.charpoly = M'.charpoly :=
  ⟨fun h ↦ by rw [M.charpoly_eq_prod_spectrumMultiset, M'.charpoly_eq_prod_spectrumMultiset, h],
   spectrumMultiset_eq_of_charpoly_eq M M'⟩

/-- Two finite mixed multigraphs are *antispectral* if negating every eigenvalue of `M` yields the
spectrum multiset of `M'`. -/
def AreAntispectral : Prop := M'.spectrumMultiset = M.spectrumMultiset.map Neg.neg
theorem areAntispectral_def :
    M.AreAntispectral M' ↔ M'.spectrumMultiset = M.spectrumMultiset.map Neg.neg := Iff.rfl
theorem areAntispectral_iff_count :
    M.AreAntispectral M' ↔ ∀ r : ℝ, M.spectrumMultiset.count r = M'.spectrumMultiset.count (-r) :=
  by
  classical
  rw [areAntispectral_def, Multiset.ext]; refine ⟨fun h r ↦ ?_, fun h r ↦ ?_⟩
  · simpa only [Multiset.count_map_eq_count' _ _ neg_injective] using (h (-r)).symm
  · have h' := h (-r); rw [neg_neg] at h'
    have hm : (M.spectrumMultiset.map Neg.neg).count r = M.spectrumMultiset.count (-r) := by
      conv_lhs => rw [← neg_neg r]
      exact Multiset.count_map_eq_count' Neg.neg M.spectrumMultiset neg_injective (-r)
    rw [hm, h']
theorem areAntispectral_iff_count_mem (hord : M.order = M'.order) :
    M.AreAntispectral M' ↔
      ∀ r ∈ M.spectrumMultiset, M.spectrumMultiset.count r = M'.spectrumMultiset.count (-r) := by
  classical
  refine ⟨fun h r _ ↦ (areAntispectral_iff_count M M').mp h r, fun h ↦ ?_⟩
  rw [areAntispectral_def]; refine (Multiset.eq_of_le_of_card_le ?_ (by simp [hord])).symm
  rw [Multiset.le_iff_count]; intro r
  have hm : (M.spectrumMultiset.map Neg.neg).count r = M.spectrumMultiset.count (-r) := by
    conv_lhs => rw [← neg_neg r]
    exact Multiset.count_map_eq_count' Neg.neg M.spectrumMultiset neg_injective (-r)
  rw [hm]; by_cases hr : -r ∈ M.spectrumMultiset
  · have hc := h (-r) hr; rw [neg_neg] at hc; omega
  · rw [Multiset.count_eq_zero.mpr hr]; exact Nat.zero_le _

private theorem comp_neg_X_prod_X_sub_C (s : Multiset ℝ) :
    C ((-1 : ℂ) ^ s.card) * ((s.map fun r : ℝ ↦ (X : ℂ[X]) - C (r : ℂ)).prod).comp (-X) =
      ((s.map Neg.neg).map fun r : ℝ ↦ (X : ℂ[X]) - C (r : ℂ)).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.mul_comp, Multiset.card_cons, pow_succ',
      map_mul, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons]
    have hlin : C (-1 : ℂ) * ((X - C (a : ℂ)).comp (-X)) = X - C ((-a : ℝ) : ℂ) := by
      simp [Polynomial.sub_comp]; ring
    linear_combination C (-1 : ℂ) * ((X - C (a : ℂ)).comp (-X)) * ih +
      ((s.map Neg.neg).map fun r : ℝ ↦ (X : ℂ[X]) - C (r : ℂ)).prod * hlin

private theorem coeff_comp_neg_X (p : ℂ[X]) (k : ℕ) :
    (p.comp (-X)).coeff k = (-1 : ℂ) ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => rw [Polynomial.add_comp, coeff_add, coeff_add, ihp, ihq, mul_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp, show (-X : ℂ[X]) = C (-1 : ℂ) * X by simp, mul_pow, ← C_pow, ← mul_assoc,
      ← C_mul, coeff_C_mul, coeff_C_mul, coeff_X_pow]
    split_ifs with h <;> simp [h, mul_comm]

theorem areAntispectral_iff_charpoly_comp_neg_X :
    M.AreAntispectral M' ↔ M'.charpoly = C ((-1 : ℂ) ^ M.order) * M.charpoly.comp (-X) := by
  have hcomp : C ((-1 : ℂ) ^ M.order) * M.charpoly.comp (-X) =
      ((M.spectrumMultiset.map Neg.neg).map fun r : ℝ ↦ (X : ℂ[X]) - C (r : ℂ)).prod := by
    rw [← M.card_spectrumMultiset, M.charpoly_eq_prod_spectrumMultiset]
    exact comp_neg_X_prod_X_sub_C M.spectrumMultiset
  refine ⟨fun h ↦ by rw [hcomp, M'.charpoly_eq_prod_spectrumMultiset, h], fun h ↦ ?_⟩
  have hroots : M'.charpoly.roots =
      (C ((-1 : ℂ) ^ M.order) * M.charpoly.comp (-X)).roots := congrArg Polynomial.roots h
  have hmap : ((M.spectrumMultiset.map Neg.neg).map fun r : ℝ ↦ (X : ℂ[X]) - C (r : ℂ)) =
      ((M.spectrumMultiset.map Neg.neg).map Complex.ofReal).map (fun z : ℂ ↦ X - C z) :=
    (Multiset.map_map (fun z : ℂ ↦ (X : ℂ[X]) - C z) Complex.ofReal
      (M.spectrumMultiset.map Neg.neg)).symm
  rw [hcomp, hmap, Polynomial.roots_multiset_prod_X_sub_C,
    M'.roots_charpoly_eq_spectrumMultiset] at hroots
  exact Multiset.map_injective Complex.ofReal_injective hroots

/-- Characteristic-coefficient criterion for antispectrality: two mixed multigraphs of the same
order $n$ are antispectral if and only if $c'_j = (-1)^j c_j$ for all $j \le n$. -/
theorem areAntispectral_iff_charpolyCoeff (hord : M.order = M'.order) :
    M.AreAntispectral M' ↔
      ∀ j ≤ M.order, M'.charpolyCoeff j = (-1 : ℂ) ^ j * M.charpolyCoeff j := by
  rw [areAntispectral_iff_charpoly_comp_neg_X M M']
  have hcoeff : ∀ k : ℕ, (C ((-1 : ℂ) ^ M.order) * M.charpoly.comp (-X)).coeff k =
      (-1 : ℂ) ^ (M.order - k) * M.charpoly.coeff k := fun k ↦ by
    rw [coeff_C_mul, coeff_comp_neg_X, ← mul_assoc, ← pow_add]
    by_cases hk : k ≤ M.order
    · rw [show M.order + k = (M.order - k) + 2 * k by omega, pow_add, pow_mul, neg_one_sq, one_pow,
        mul_one]
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [M.natDegree_charpoly]; omega), mul_zero, mul_zero]
  refine ⟨fun h j hj ↦ ?_, fun h ↦ ?_⟩
  · have hc := congrArg (fun p : ℂ[X] ↦ p.coeff (M.order - j)) h
    rw [hcoeff (M.order - j), show M.order - (M.order - j) = j by omega] at hc
    rw [M'.charpolyCoeff_of_le (hord ▸ hj), M.charpolyCoeff_of_le hj, ← hord]; exact hc
  · ext k; rw [hcoeff k]; by_cases hk : k ≤ M.order
    · have h' := h (M.order - k) (by omega)
      rwa [M'.charpolyCoeff_of_le (by omega), M.charpolyCoeff_of_le (by omega), ← hord,
        show M.order - (M.order - k) = k by omega] at h'
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [M'.natDegree_charpoly, ← hord]; omega),
        coeff_eq_zero_of_natDegree_lt (by rw [M.natDegree_charpoly]; omega), mul_zero]
theorem areAntispectral_iff_charpolyCoeff_even_odd (hord : M.order = M'.order) :
    M.AreAntispectral M' ↔
      (∀ j ≤ M.order, Even j → M'.charpolyCoeff j = M.charpolyCoeff j) ∧
      (∀ j ≤ M.order, Odd j → M'.charpolyCoeff j = -M.charpolyCoeff j) := by
  rw [areAntispectral_iff_charpolyCoeff M M' hord]
  refine ⟨fun h ↦ ⟨fun j hj hev ↦ by simpa [hev.neg_one_pow] using h j hj,
    fun j hj hod ↦ by simpa [hod.neg_one_pow] using h j hj⟩, fun ⟨hev, hod⟩ j hj ↦ ?_⟩
  rcases Nat.even_or_odd j with hj0 | hj1
  · simpa [hj0.neg_one_pow] using hev j hj hj0
  · simpa [hj1.neg_one_pow] using hod j hj hj1
end TwoFinite

theorem AreCospectral.order_eq {M : MixedMultigraph α β} {M' : MixedMultigraph α' β'}
    [Finite M.vertexSet] [Finite M'.vertexSet] (h : M.AreCospectral M') : M.order = M'.order := by
  rw [← M.card_spectrumMultiset, ← M'.card_spectrumMultiset, h]
theorem AreCospectral.refl (M : MixedMultigraph α β) [Finite M.vertexSet] :
    M.AreCospectral M := by
  rw [areCospectral_def]
theorem AreCospectral.symm {M : MixedMultigraph α β} {M' : MixedMultigraph α' β'}
    [Finite M.vertexSet] [Finite M'.vertexSet] (h : M.AreCospectral M') : M'.AreCospectral M :=
  Eq.symm h
theorem AreCospectral.trans {α'' β'' : Type*} {M : MixedMultigraph α β}
    {M' : MixedMultigraph α' β'} {M'' : MixedMultigraph α'' β''}
    [Finite M.vertexSet] [Finite M'.vertexSet] [Finite M''.vertexSet]
    (h₁ : M.AreCospectral M') (h₂ : M'.AreCospectral M'') : M.AreCospectral M'' := Eq.trans h₁ h₂
theorem AreAntispectral.symm {M : MixedMultigraph α β} {M' : MixedMultigraph α' β'}
    [Finite M.vertexSet] [Finite M'.vertexSet] (h : M.AreAntispectral M') :
    M'.AreAntispectral M := by
  rw [areAntispectral_def, h, Multiset.map_map]
  simp only [Function.comp_def, neg_neg, Multiset.map_id']
theorem AreAntispectral.order_eq {M : MixedMultigraph α β} {M' : MixedMultigraph α' β'}
    [Finite M.vertexSet] [Finite M'.vertexSet] (h : M.AreAntispectral M') : M.order = M'.order := by
  rw [← M.card_spectrumMultiset, ← M'.card_spectrumMultiset, h, Multiset.card_map]

end Spectral

end MixedMultigraph

end Papers.arxiv_2206_12777
