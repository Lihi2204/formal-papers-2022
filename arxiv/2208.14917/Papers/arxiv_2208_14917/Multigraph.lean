module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kenichi Bannai and Makiko Sasada, "Varadhan's Decomposition of Shift-Invariant Closed Uniform Forms
for Large Scale Interacting Systems on General Crystal Lattices", arXiv:2208.14917 (v1),
https://arxiv.org/abs/2208.14917v1. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.ENat.Lattice
public import TauCeti.Combinatorics.Graph.Serre.Basic

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith

/-!
# Symmetric Directed Multigraphs, Paths, Distances, and Locales

Symmetric directed multigraphs (allowing self-inverse edges), bridge to `TauCeti.SerreGraph` for
strictly symmetric multigraphs, local finiteness, paths, extended and natural-number graph
distances, balls, diameter, associated graphs and simple graphs, and locales.

## Main declarations

- `Papers.arxiv_2208_14917.SymMultigraph`, `SymMultigraph.IsStrictlySymmetric`,
  `SymMultigraph.toSerreGraph`, `SymMultigraph.ofSerreGraph`,
  `SymMultigraph.ofSerreGraph_isStrictlySymmetric`.
- `Papers.arxiv_2208_14917.SymMultigraph.outEdges`, `SymMultigraph.IsLocallyFinite`,
  `SymMultigraph.IsFinite`, `SymMultigraph.isFinite_iff_finite_V_of_isLocallyFinite`.
- `Papers.arxiv_2208_14917.SymMultigraph.Path`, `Path.length`, `Path.append`, `Path.reverse`,
  `Path.edges`, `Path.vertices`, `Path.single`, `Path.length_append`, `Path.length_reverse`.
- `Papers.arxiv_2208_14917.SymMultigraph.IsConnectedSubset`, `SymMultigraph.IsConnected`,
  `SymMultigraph.inducedSubgraph`, `SymMultigraph.isConnected_inducedSubgraph_iff`.
- `Papers.arxiv_2208_14917.SymMultigraph.edist`, `SymMultigraph.dist`, `SymMultigraph.ball`,
  `SymMultigraph.setBall`, `SymMultigraph.diam`, `SymMultigraph.setEdist`,
  `SymMultigraph.ball_finite`, `SymMultigraph.setBall_finite`,
  `SymMultigraph.ball_isConnectedSubset`, `SymMultigraph.finite_of_diam_le`.
- `Papers.arxiv_2208_14917.SymMultigraph.IsLoop`, `SymMultigraph.IsGraph`,
  `SymMultigraph.IsSimpleGraph`, `SymMultigraph.assocGraph`, `SymMultigraph.assocSimpleGraph`,
  `SymMultigraph.edist_assocGraph`, `SymMultigraph.edist_assocSimpleGraph`,
  `SymMultigraph.IsLocale`.

## Source correspondence

- `\label{subsec: graphs}` (`arXiv:2208.14917v1`, Section 2.1): symmetric directed multigraphs
  (`SymMultigraph`), paths, distances, balls, associated graphs, and `\label{def: locale}`
  (`SymMultigraph.IsLocale`).
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2208_14917

/-! ### Symmetric directed multigraphs -/

/-- A symmetric directed multigraph: vertices `V`, directed edges `E`, origin `o`, target `t`,
and involutive inversion `inv` exchanging origin and target. -/
structure SymMultigraph where
  /-- The type of vertices. -/
  V : Type u
  /-- The type of directed edges. -/
  E : Type v
  /-- The origin vertex of a directed edge. -/
  o : E → V
  /-- The target vertex of a directed edge. -/
  t : E → V
  /-- The inversion map sending each edge to its opposite edge. -/
  inv : E → E
  /-- Edge inversion is an involution. -/
  inv_inv : ∀ e, inv (inv e) = e
  /-- The origin of the inverted edge is the target of the original edge. -/
  o_inv : ∀ e, o (inv e) = t e
  /-- The target of the inverted edge is the origin of the original edge. -/
  t_inv : ∀ e, t (inv e) = o e

namespace SymMultigraph
variable (X : SymMultigraph.{u, v})

@[simp, grind =] theorem inv_inv_apply (e : X.E) : X.inv (X.inv e) = e := X.inv_inv e
@[simp, grind =] theorem o_inv_apply (e : X.E) : X.o (X.inv e) = X.t e := X.o_inv e
@[simp, grind =] theorem t_inv_apply (e : X.E) : X.t (X.inv e) = X.o e := X.t_inv e

/-- Edge inversion is injective. -/
theorem inv_injective : Function.Injective X.inv := Function.Involutive.injective X.inv_inv
/-- Edge inversion is bijective. -/
theorem inv_bijective : Function.Bijective X.inv := Function.Involutive.bijective X.inv_inv
/-- A symmetric multigraph is strictly symmetric if no edge equals its own inverse. -/
def IsStrictlySymmetric : Prop := ∀ e : X.E, X.inv e ≠ e
/-- Definitional expansion of `SymMultigraph.IsStrictlySymmetric`. -/
theorem isStrictlySymmetric_def : X.IsStrictlySymmetric ↔ ∀ e : X.E, X.inv e ≠ e := Iff.rfl

/-- View a strictly symmetric multigraph as a `TauCeti.SerreGraph`. -/
def toSerreGraph (h : X.IsStrictlySymmetric) : TauCeti.SerreGraph.{u, v} where
  V := X.V; E := X.E; src := X.o; rev := X.inv; rev_rev := X.inv_inv; rev_ne := h
@[simp, grind =] theorem toSerreGraph_V (h : X.IsStrictlySymmetric) :
    (X.toSerreGraph h).V = X.V := rfl
@[simp, grind =] theorem toSerreGraph_E (h : X.IsStrictlySymmetric) :
    (X.toSerreGraph h).E = X.E := rfl
@[simp, grind =] theorem toSerreGraph_src (h : X.IsStrictlySymmetric) (e : X.E) :
    (X.toSerreGraph h).src e = X.o e := rfl
@[simp, grind =] theorem toSerreGraph_rev (h : X.IsStrictlySymmetric) (e : X.E) :
    (X.toSerreGraph h).rev e = X.inv e := rfl
@[simp, grind =] theorem toSerreGraph_tgt (h : X.IsStrictlySymmetric) (e : X.E) :
    (X.toSerreGraph h).tgt e = X.t e := X.o_inv e

/-- View a `TauCeti.SerreGraph` as a symmetric multigraph. -/
def ofSerreGraph (Γ : TauCeti.SerreGraph.{u, v}) : SymMultigraph.{u, v} where
  V := Γ.V; E := Γ.E; o := Γ.src; t := Γ.tgt; inv := Γ.rev
  inv_inv := Γ.rev_rev; o_inv := Γ.src_rev; t_inv := Γ.tgt_rev
@[simp, grind =] theorem ofSerreGraph_V (Γ : TauCeti.SerreGraph.{u, v}) :
    (ofSerreGraph Γ).V = Γ.V := rfl
@[simp, grind =] theorem ofSerreGraph_E (Γ : TauCeti.SerreGraph.{u, v}) :
    (ofSerreGraph Γ).E = Γ.E := rfl
@[simp, grind =] theorem ofSerreGraph_o (Γ : TauCeti.SerreGraph.{u, v}) (e : Γ.E) :
    (ofSerreGraph Γ).o e = Γ.src e := rfl
@[simp, grind =] theorem ofSerreGraph_t (Γ : TauCeti.SerreGraph.{u, v}) (e : Γ.E) :
    (ofSerreGraph Γ).t e = Γ.tgt e := rfl
@[simp, grind =] theorem ofSerreGraph_inv (Γ : TauCeti.SerreGraph.{u, v}) (e : Γ.E) :
    (ofSerreGraph Γ).inv e = Γ.rev e := rfl
/-- Every symmetric multigraph arising from a `TauCeti.SerreGraph` is strictly symmetric. -/
theorem ofSerreGraph_isStrictlySymmetric (Γ : TauCeti.SerreGraph.{u, v}) :
    (ofSerreGraph Γ).IsStrictlySymmetric := Γ.rev_ne

/-! ### Outgoing edges, local finiteness, and finiteness -/

/-- The set of directed edges originating at a vertex `x`. -/
def outEdges (x : X.V) : Set X.E := {e | X.o e = x}
/-- Definitional expansion of `SymMultigraph.outEdges`. -/
theorem outEdges_def (x : X.V) : X.outEdges x = {e | X.o e = x} := rfl
@[simp, grind =] theorem mem_outEdges {X : SymMultigraph.{u, v}} {x : X.V} {e : X.E} :
    e ∈ X.outEdges x ↔ X.o e = x := Iff.rfl
/-- A multigraph is locally finite if every vertex has only finitely many outgoing edges. -/
def IsLocallyFinite : Prop := ∀ x : X.V, (X.outEdges x).Finite
/-- Definitional expansion of `SymMultigraph.IsLocallyFinite`. -/
theorem isLocallyFinite_def : X.IsLocallyFinite ↔ ∀ x : X.V, (X.outEdges x).Finite := Iff.rfl
/-- A multigraph is finite if both its vertex type and edge type are finite. -/
def IsFinite : Prop := Finite X.V ∧ Finite X.E
/-- Definitional expansion of `SymMultigraph.IsFinite`. -/
theorem isFinite_def : X.IsFinite ↔ Finite X.V ∧ Finite X.E := Iff.rfl
/-- A locally finite multigraph is finite if and only if its vertex set is finite. -/
theorem isFinite_iff_finite_V_of_isLocallyFinite {X : SymMultigraph.{u, v}}
    (hlf : X.IsLocallyFinite) : X.IsFinite ↔ Finite X.V := by
  refine ⟨fun h ↦ h.1, fun hV ↦ ⟨hV, Set.finite_univ_iff.mp ?_⟩⟩
  have hEq : (Set.univ : Set X.E) = ⋃ x : X.V, X.outEdges x := by ext e; simp
  rw [hEq]; exact Set.finite_iUnion hlf

/-! ### Paths -/

/-- A directed path from `x` to `y` in a symmetric multigraph `X`. -/
inductive Path (X : SymMultigraph.{u, v}) : X.V → X.V → Type (max u v) where
  /-- The empty path of length `0` at a vertex `x`. -/
  | nil {x : X.V} : Path X x x
  /-- Prepend an edge `e` from `x` to `y` to a path from `y` to `z`. -/
  | cons {x y z : X.V} (e : X.E) (ho : X.o e = x) (ht : X.t e = y) (p : Path X y z) :
      Path X x z

namespace Path
variable {X : SymMultigraph.{u, v}}
/-- The length (number of edges) of a path. -/
def length : ∀ {x y : X.V}, X.Path x y → ℕ
  | _, _, nil => 0
  | _, _, cons _ _ _ p => p.length + 1
@[simp, grind =] theorem length_nil {x : X.V} : (Path.nil (X := X) (x := x)).length = 0 := rfl
@[simp, grind =] theorem length_cons {x y z : X.V} (e : X.E) (ho : X.o e = x) (ht : X.t e = y)
    (p : X.Path y z) : (Path.cons e ho ht p).length = p.length + 1 := rfl
/-- A single-edge path from `X.o e` to `X.t e`. -/
def single (e : X.E) : X.Path (X.o e) (X.t e) := cons e rfl rfl nil
@[simp, grind =] theorem length_single (e : X.E) : (single (X := X) e).length = 1 := rfl
/-- Concatenation of two paths. -/
def append : ∀ {x y z : X.V}, X.Path x y → X.Path y z → X.Path x z
  | _, _, _, nil, q => q
  | _, _, _, cons e ho ht p, q => cons e ho ht (p.append q)
@[simp, grind =] theorem nil_append {x y : X.V} (q : X.Path x y) : Path.nil.append q = q := rfl
@[simp, grind =] theorem append_nil : ∀ {x y : X.V} (p : X.Path x y), p.append Path.nil = p
  | _, _, nil => rfl
  | _, _, cons e ho ht p => by simp [append, append_nil p]
@[simp, grind =] theorem cons_append {x y z w : X.V} (e : X.E) (ho : X.o e = x) (ht : X.t e = y)
    (p : X.Path y z) (q : X.Path z w) :
    (Path.cons e ho ht p).append q = Path.cons e ho ht (p.append q) := rfl
/-- Concatenating paths adds their lengths. -/
@[simp, grind =] theorem length_append : ∀ {x y z : X.V} (p : X.Path x y) (q : X.Path y z),
    (p.append q).length = p.length + q.length
  | _, _, _, nil, _ => by simp
  | _, _, _, cons _ _ _ p, q => by simp [length_append p q, Nat.add_right_comm]
/-- The reverse of a path, obtained by inverting each edge and reversing their order. -/
def reverse : ∀ {x y : X.V}, X.Path x y → X.Path y x
  | _, _, nil => nil
  | _, _, cons e ho ht p => p.reverse.append (cons (X.inv e) (by simp [ht]) (by simp [ho]) nil)
@[simp, grind =] theorem reverse_nil {x : X.V} :
    (Path.nil (X := X) (x := x)).reverse = Path.nil := rfl
/-- Reversing a path preserves its length. -/
@[simp, grind =] theorem length_reverse :
    ∀ {x y : X.V} (p : X.Path x y), p.reverse.length = p.length
  | _, _, nil => rfl
  | _, _, cons _ _ _ p => by simp [reverse, length_reverse p]
/-- The list of edges traversed by a path. -/
def edges : ∀ {x y : X.V}, X.Path x y → List X.E
  | _, _, nil => []
  | _, _, cons e _ _ p => e :: p.edges
@[simp, grind =] theorem edges_nil {x : X.V} : (Path.nil (X := X) (x := x)).edges = [] := rfl
@[simp, grind =] theorem edges_cons {x y z : X.V} (e : X.E) (ho : X.o e = x) (ht : X.t e = y)
    (p : X.Path y z) : (Path.cons e ho ht p).edges = e :: p.edges := rfl
@[simp, grind =] theorem edges_append : ∀ {x y z : X.V} (p : X.Path x y) (q : X.Path y z),
    (p.append q).edges = p.edges ++ q.edges
  | _, _, _, nil, _ => rfl
  | _, _, _, cons _ _ _ p, q => by simp [edges_append p q]
@[simp, grind =] theorem length_edges : ∀ {x y : X.V} (p : X.Path x y),
    p.edges.length = p.length
  | _, _, nil => rfl
  | _, _, cons _ _ _ p => by simp [length_edges p]
/-- The list of vertices visited by a path, starting from its origin and ending at its target. -/
def vertices : ∀ {x y : X.V}, X.Path x y → List X.V
  | x, _, nil => [x]
  | x, _, cons _ _ _ p => x :: p.vertices
@[simp, grind =] theorem vertices_nil {x : X.V} :
    (Path.nil (X := X) (x := x)).vertices = [x] := rfl
@[simp, grind =] theorem vertices_cons {x y z : X.V} (e : X.E) (ho : X.o e = x) (ht : X.t e = y)
    (p : X.Path y z) : (Path.cons e ho ht p).vertices = x :: p.vertices := rfl
/-- A path of length `0` has equal endpoints. -/
theorem eq_of_length_zero : ∀ {x y : X.V} (p : X.Path x y), p.length = 0 → x = y
  | _, _, nil, _ => rfl
/-- Every edge of `p.reverse` is the inverse of some edge of `p`. -/
theorem mem_edges_reverse {x y : X.V} (p : X.Path x y) {e : X.E} :
    e ∈ p.reverse.edges ↔ X.inv e ∈ p.edges := by
  induction p with
  | nil => simp
  | cons _ _ _ p ih =>
      simp only [reverse, edges_append, edges_cons, edges_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, ih]
      exact ⟨fun h ↦ h.elim Or.inr (fun h' ↦ Or.inl (by rw [h', X.inv_inv])),
        fun h ↦ h.elim (fun h' ↦ Or.inr (by rw [← h', X.inv_inv])) Or.inl⟩
end Path

/-! ### Connected subsets, connectedness, and induced subgraphs -/

/-- A subset `Y` of vertices is connected if any two vertices in `Y` can be joined by a path
all of whose edges have origin and target in `Y`. -/
def IsConnectedSubset (Y : Set X.V) : Prop :=
  ∀ y ∈ Y, ∀ y' ∈ Y, ∃ p : X.Path y y', ∀ e ∈ p.edges, X.o e ∈ Y ∧ X.t e ∈ Y
/-- Definitional expansion of `SymMultigraph.IsConnectedSubset`. -/
theorem isConnectedSubset_def (Y : Set X.V) :
    X.IsConnectedSubset Y ↔
      ∀ y ∈ Y, ∀ y' ∈ Y, ∃ p : X.Path y y', ∀ e ∈ p.edges, X.o e ∈ Y ∧ X.t e ∈ Y := Iff.rfl
/-- A symmetric multigraph is connected if its vertex set is nonempty and every pair of vertices
is joined by a path. -/
def IsConnected : Prop := Nonempty X.V ∧ ∀ x y : X.V, Nonempty (X.Path x y)
/-- Definitional expansion of `SymMultigraph.IsConnected`. -/
theorem isConnected_def :
    X.IsConnected ↔ Nonempty X.V ∧ ∀ x y : X.V, Nonempty (X.Path x y) := Iff.rfl
/-- A multigraph is connected iff its vertex type is nonempty and `Set.univ` is connected. -/
theorem isConnected_iff_nonempty_and_isConnectedSubset_univ :
    X.IsConnected ↔ Nonempty X.V ∧ X.IsConnectedSubset Set.univ :=
  ⟨fun ⟨hne, h⟩ ↦ ⟨hne, fun x _ y _ ↦ let ⟨p⟩ := h x y; ⟨p, fun _ _ ↦ ⟨trivial, trivial⟩⟩⟩,
   fun ⟨hne, h⟩ ↦ ⟨hne, fun x y ↦ let ⟨p, _⟩ := h x trivial y trivial; ⟨p⟩⟩⟩

/-- The induced submultigraph on a subset `Y` of vertices. -/
def inducedSubgraph (Y : Set X.V) : SymMultigraph.{u, v} where
  V := ↥Y; E := {e : X.E // X.o e ∈ Y ∧ X.t e ∈ Y}
  o e := ⟨X.o e.1, e.2.1⟩; t e := ⟨X.t e.1, e.2.2⟩
  inv e := ⟨X.inv e.1, by simp [e.2.2], by simp [e.2.1]⟩
  inv_inv e := Subtype.ext (X.inv_inv e.1)
  o_inv e := Subtype.ext (X.o_inv e.1)
  t_inv e := Subtype.ext (X.t_inv e.1)

private def liftPathToInduced {X : SymMultigraph.{u, v}} {Y : Set X.V} :
    ∀ {x y : X.V} (hx : x ∈ Y) (hy : y ∈ Y) (p : X.Path x y),
      (∀ e ∈ p.edges, X.o e ∈ Y ∧ X.t e ∈ Y) → (X.inducedSubgraph Y).Path ⟨x, hx⟩ ⟨y, hy⟩
  | _, _, _, _, .nil, _ => Path.nil
  | _, _, _, hy, .cons e ho ht p, hp =>
      have he : X.o e ∈ Y ∧ X.t e ∈ Y := hp e (by simp)
      Path.cons ⟨e, he⟩ (Subtype.ext ho) (Subtype.ext (by exact ht))
        (liftPathToInduced (ht ▸ he.2) hy p fun e' he' ↦ hp e' (by simp [he']))

private def mapPathFromInduced {X : SymMultigraph.{u, v}} {Y : Set X.V} :
    ∀ {x y : (X.inducedSubgraph Y).V}, (X.inducedSubgraph Y).Path x y →
      {p : X.Path x.1 y.1 // ∀ e ∈ p.edges, X.o e ∈ Y ∧ X.t e ∈ Y}
  | _, _, .nil => ⟨Path.nil, fun _ h ↦ by cases h⟩
  | _, _, .cons e ho ht p =>
      let ⟨q, hq⟩ := mapPathFromInduced p
      ⟨Path.cons e.1 (congrArg Subtype.val ho) (congrArg Subtype.val ht) q,
        fun e' he' ↦ (List.mem_cons.mp he').elim (fun h ↦ h ▸ e.2) (hq e')⟩

/-- For a nonempty subset `Y` of vertices, `X.inducedSubgraph Y` is connected if and only if `Y`
is a connected subset of `X`. -/
theorem isConnected_inducedSubgraph_iff {X : SymMultigraph.{u, v}} {Y : Set X.V}
    (hY : Y.Nonempty) : (X.inducedSubgraph Y).IsConnected ↔ X.IsConnectedSubset Y :=
  ⟨fun ⟨_, hc⟩ y hy y' hy' ↦ let ⟨p⟩ := hc ⟨y, hy⟩ ⟨y', hy'⟩;
     ⟨(mapPathFromInduced p).1, (mapPathFromInduced p).2⟩,
   fun hc ↦ ⟨let ⟨y, hy⟩ := hY; ⟨⟨y, hy⟩⟩, fun ⟨y, hy⟩ ⟨y', hy'⟩ ↦
     let ⟨p, hp⟩ := hc y hy y' hy'; ⟨liftPathToInduced hy hy' p hp⟩⟩⟩

/-! ### Distance, balls, and diameter -/

/-- The extended graph distance in `ℕ∞` between two vertices (infimum of path lengths). -/
noncomputable def edist (x y : X.V) : ℕ∞ := ⨅ p : X.Path x y, (p.length : ℕ∞)
/-- Definitional expansion of `SymMultigraph.edist`. -/
theorem edist_def (x y : X.V) : X.edist x y = ⨅ p : X.Path x y, (p.length : ℕ∞) := rfl
/-- The natural-number graph distance between two vertices (`0` if unreachable). -/
noncomputable def dist (x y : X.V) : ℕ := (X.edist x y).toNat
/-- Definitional expansion of `SymMultigraph.dist`. -/
theorem dist_def (x y : X.V) : X.dist x y = (X.edist x y).toNat := rfl
variable {X}

/-- Every path length bounds the extended distance between its endpoints from above. -/
theorem edist_le_length {x y : X.V} (p : X.Path x y) : X.edist x y ≤ p.length :=
  iInf_le (fun q : X.Path x y ↦ (q.length : ℕ∞)) p

/-- Whenever the extended distance is finite, it is attained by an actual path. -/
theorem exists_path_length_eq_edist {x y : X.V} (h : X.edist x y < ⊤) :
    ∃ p : X.Path x y, (p.length : ℕ∞) = X.edist x y := by
  have hne : Nonempty (X.Path x y) := by
    by_contra hne; have : IsEmpty (X.Path x y) := not_nonempty_iff.mp hne
    exact lt_irrefl ⊤ ((by rw [edist_def]; exact iInf_of_empty _ : X.edist x y = ⊤) ▸ h)
  obtain ⟨p, hp⟩ := Nat.sInf_mem (Set.range_nonempty_iff_nonempty.mpr hne :
    (Set.range (Path.length : X.Path x y → ℕ)).Nonempty)
  refine ⟨p, le_antisymm ?_ (edist_le_length p)⟩
  rw [edist_def]
  exact le_iInf fun q ↦ by exact_mod_cast (hp.symm ▸ Nat.sInf_le (Set.mem_range_self q) :
    p.length ≤ q.length)

/-- The extended distance from a vertex to itself is `0`. -/
@[simp, grind =] theorem edist_self (x : X.V) : X.edist x x = 0 :=
  le_antisymm (edist_le_length Path.nil) bot_le
/-- Extended distance is symmetric. -/
theorem edist_comm (x y : X.V) : X.edist x y = X.edist y x := by
  suffices h : ∀ a b : X.V, X.edist b a ≤ X.edist a b from le_antisymm (h y x) (h x y)
  intro a b; rw [edist_def]
  exact le_iInf fun p ↦ (Path.length_reverse p ▸ edist_le_length p.reverse)
/-- Extended distance satisfies the triangle inequality. -/
theorem edist_triangle (x y z : X.V) : X.edist x z ≤ X.edist x y + X.edist y z := by
  rcases eq_or_lt_of_le (le_top : X.edist x y ≤ ⊤) with hxy | hxy; · simp [hxy]
  rcases eq_or_lt_of_le (le_top : X.edist y z ≤ ⊤) with hyz | hyz; · simp [hyz]
  obtain ⟨p, hp⟩ := exists_path_length_eq_edist hxy
  obtain ⟨q, hq⟩ := exists_path_length_eq_edist hyz
  rw [← hp, ← hq]
  exact_mod_cast (by simpa using edist_le_length (p.append q) :
    X.edist x z ≤ ((p.length + q.length : ℕ) : ℕ∞))
/-- Extended distance vanishes if and only if the two vertices coincide. -/
@[simp, grind =] theorem edist_eq_zero_iff {x y : X.V} : X.edist x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ edist_self x⟩
  obtain ⟨p, hp⟩ := exists_path_length_eq_edist (h.symm ▸ (by simp : (0 : ℕ∞) < ⊤))
  exact p.eq_of_length_zero (by exact_mod_cast hp.trans h)
/-- Extended distance is finite if and only if a path joins the two vertices. -/
theorem edist_lt_top_iff {x y : X.V} : X.edist x y < ⊤ ↔ Nonempty (X.Path x y) :=
  ⟨fun h ↦ let ⟨p, _⟩ := exists_path_length_eq_edist h; ⟨p⟩,
   fun ⟨p⟩ ↦ lt_of_le_of_lt (edist_le_length p) (WithTop.coe_lt_top _)⟩
/-- In a connected multigraph, the extended distance between any two vertices is finite. -/
theorem edist_lt_top_of_isConnected (h : X.IsConnected) (x y : X.V) : X.edist x y < ⊤ :=
  edist_lt_top_iff.mpr (h.2 x y)
/-- Adjacent endpoints of an edge have extended distance at most `1`. -/
theorem edist_o_t_le_one (e : X.E) : X.edist (X.o e) (X.t e) ≤ 1 :=
  edist_le_length (Path.single e)
/-- The natural-number distance from a vertex to itself is `0`. -/
@[simp, grind =] theorem dist_self (x : X.V) : X.dist x x = 0 := by simp [dist_def]
/-- Natural-number distance is symmetric. -/
theorem dist_comm (x y : X.V) : X.dist x y = X.dist y x := by rw [dist_def, dist_def, edist_comm]
/-- For finite extended distance, `X.dist x y` casts back to `X.edist x y`. -/
theorem coe_dist_eq_edist {x y : X.V} (h : X.edist x y < ⊤) :
    (X.dist x y : ℕ∞) = X.edist x y := ENat.natCast_toNat h.ne
/-- Natural-number distance satisfies the triangle inequality for pairwise reachable vertices. -/
theorem dist_triangle {x y z : X.V} (hxy : X.edist x y < ⊤) (hyz : X.edist y z < ⊤) :
    X.dist x z ≤ X.dist x y + X.dist y z := by
  have hxz := lt_of_le_of_lt (edist_triangle x y z) (ENat.add_lt_top.mpr ⟨hxy, hyz⟩)
  have h := edist_triangle x y z
  rw [← coe_dist_eq_edist hxz, ← coe_dist_eq_edist hxy, ← coe_dist_eq_edist hyz] at h
  exact_mod_cast h
/-- For reachable vertices, `X.dist x y = 0` if and only if `x = y`. -/
theorem dist_eq_zero_iff {x y : X.V} (h : X.edist x y < ⊤) : X.dist x y = 0 ↔ x = y := by
  rw [← edist_eq_zero_iff (X := X), ← coe_dist_eq_edist h, Nat.cast_eq_zero]
/-- Every path length bounds `X.dist` from above. -/
theorem dist_le_length {x y : X.V} (p : X.Path x y) : X.dist x y ≤ p.length := by
  have h := edist_le_length p
  rw [← coe_dist_eq_edist (edist_lt_top_iff.mpr ⟨p⟩)] at h; exact_mod_cast h
/-- Between reachable vertices, there exists a path whose length equals `X.dist x y`. -/
theorem exists_path_length_eq_dist {x y : X.V} (h : X.edist x y < ⊤) :
    ∃ p : X.Path x y, p.length = X.dist x y := by
  obtain ⟨p, hp⟩ := exists_path_length_eq_edist h
  exact ⟨p, by rw [← coe_dist_eq_edist h] at hp; exact_mod_cast hp⟩
/-- Adjacent endpoints of an edge have distance at most `1`. -/
theorem dist_o_t_le_one (e : X.E) : X.dist (X.o e) (X.t e) ≤ 1 :=
  dist_le_length (Path.single e)

/-! ### Balls, thickened sets, diameter, and set distance -/

variable (X)
/-- The closed ball of radius `R` centered at `x`. -/
def ball (x : X.V) (R : ℕ) : Set X.V := {y | X.edist x y ≤ R}
/-- Definitional expansion of `SymMultigraph.ball`. -/
theorem ball_def (x : X.V) (R : ℕ) : X.ball x R = {y | X.edist x y ≤ R} := rfl
@[simp, grind =] theorem mem_ball {X : SymMultigraph.{u, v}} {x y : X.V} {R : ℕ} :
    y ∈ X.ball x R ↔ X.edist x y ≤ R := Iff.rfl
/-- The `R`-neighborhood of a vertex set `Λ`. -/
def setBall (Λ : Set X.V) (R : ℕ) : Set X.V := ⋃ x ∈ Λ, X.ball x R
/-- Definitional expansion of `SymMultigraph.setBall`. -/
theorem setBall_def (Λ : Set X.V) (R : ℕ) : X.setBall Λ R = ⋃ x ∈ Λ, X.ball x R := rfl
@[simp, grind =] theorem mem_setBall {X : SymMultigraph.{u, v}} {Λ : Set X.V} {R : ℕ} {y : X.V} :
    y ∈ X.setBall Λ R ↔ ∃ x ∈ Λ, X.edist x y ≤ R := by simp [setBall_def]
/-- The diameter of a vertex set `Λ` in `ℕ∞`. -/
noncomputable def diam (Λ : Set X.V) : ℕ∞ := ⨆ x ∈ Λ, ⨆ y ∈ Λ, X.edist x y
/-- Definitional expansion of `SymMultigraph.diam`. -/
theorem diam_def (Λ : Set X.V) : X.diam Λ = ⨆ x ∈ Λ, ⨆ y ∈ Λ, X.edist x y := rfl
/-- The extended distance between two sets of vertices in `ℕ∞`. -/
noncomputable def setEdist (A B : Set X.V) : ℕ∞ := ⨅ x ∈ A, ⨅ y ∈ B, X.edist x y
/-- Definitional expansion of `SymMultigraph.setEdist`. -/
theorem setEdist_def (A B : Set X.V) : X.setEdist A B = ⨅ x ∈ A, ⨅ y ∈ B, X.edist x y := rfl
variable {X}

/-- Every vertex belongs to its own ball of any radius. -/
theorem mem_ball_self (x : X.V) (R : ℕ) : x ∈ X.ball x R := by simp
/-- Closed balls are monotone in the radius. -/
theorem ball_subset_ball {x : X.V} {R₁ R₂ : ℕ} (h : R₁ ≤ R₂) : X.ball x R₁ ⊆ X.ball x R₂ :=
  fun _ hy ↦ mem_ball.mpr (le_trans (mem_ball.mp hy) (by exact_mod_cast h))
/-- Closed balls are monotone in the radius (`Monotone` form). -/
theorem ball_mono (x : X.V) : Monotone (X.ball x) := fun _ _ h ↦ ball_subset_ball h
/-- A ball of radius `0` is the singleton `{x}`. -/
@[simp] theorem ball_zero (x : X.V) : X.ball x 0 = {x} := by
  ext y; simp only [mem_ball, Nat.cast_zero, nonpos_iff_eq_zero, edist_eq_zero_iff,
    Set.mem_singleton_iff]; exact eq_comm

/-- Every vertex in `X.ball x (R + 1)` either belongs to `X.ball x R` or is the target of an edge
starting in `X.ball x R`. -/
theorem ball_succ_subset (x : X.V) (R : ℕ) :
    X.ball x (R + 1) ⊆ X.ball x R ∪ ⋃ y ∈ X.ball x R, X.t '' X.outEdges y := by
  intro z hz; have hz' : X.edist x z ≤ R + 1 := mem_ball.mp hz
  obtain ⟨p, hp⟩ := exists_path_length_eq_edist (lt_of_le_of_lt hz' (WithTop.coe_lt_top _))
  have hlen : p.length ≤ R + 1 := by rw [← hp] at hz'; exact_mod_cast hz'
  cases hrev : p.reverse with
  | nil => left; rw [p.eq_of_length_zero (by rw [← Path.length_reverse, hrev]; rfl)]; simp
  | cons e' ho' ht' r =>
      right
      have hrlen : r.length ≤ R := by
        have h := Path.length_reverse p; rw [hrev] at h; simp only [Path.length_cons] at h; omega
      refine Set.mem_iUnion₂.mpr ⟨X.t e', ?_, X.inv e', by simp, by simp [ho']⟩
      change X.edist x (X.t e') ≤ R; rw [edist_comm, ht']
      exact le_trans (edist_le_length r) (by exact_mod_cast hrlen)

/-- In a locally finite multigraph, every closed ball of finite radius is finite. -/
theorem ball_finite (hlf : X.IsLocallyFinite) (x : X.V) (R : ℕ) : (X.ball x R).Finite := by
  induction R with
  | zero => rw [ball_zero]; exact Set.finite_singleton x
  | succ R ih =>
      exact (ih.union (ih.biUnion fun y _ ↦ (hlf y).image X.t)).subset (ball_succ_subset x R)

/-- In a locally finite multigraph, the `R`-neighborhood of a finite vertex set is finite. -/
theorem setBall_finite (hlf : X.IsLocallyFinite) {Λ : Set X.V} (hΛ : Λ.Finite) (R : ℕ) :
    (X.setBall Λ R).Finite := hΛ.biUnion fun x _ ↦ ball_finite hlf x R

private lemma path_stay_in_ball {X : SymMultigraph.{u, v}} (x : X.V) (R : ℕ) :
    ∀ {a b : X.V} (q : X.Path a b), X.edist x a + q.length ≤ R →
      ∀ e ∈ q.edges, X.o e ∈ X.ball x R ∧ X.t e ∈ X.ball x R
  | _, _, .nil, _, _, h => by cases h
  | _, _, .cons e ho ht q', hb, e', he' => by
      have h1 : X.edist x (X.o e) ≤ R := by rw [ho]; exact le_trans le_self_add hb
      have htri := le_trans (edist_triangle x (X.o e) (X.t e))
        (add_le_add_right (edist_o_t_le_one e) _)
      have h2 : X.edist x (X.t e) + q'.length ≤ R := by
        rw [ho] at htri
        calc X.edist x (X.t e) + q'.length
            ≤ (X.edist x _ + 1) + q'.length := add_le_add_left htri (q'.length : ℕ∞)
          _ = X.edist x _ + ((q'.length + 1 : ℕ) : ℕ∞) := by
              push_cast; rw [add_assoc, add_comm (1 : ℕ∞)]
          _ ≤ R := hb
      exact (List.mem_cons.mp he').elim (fun h ↦ h ▸ ⟨h1, le_trans le_self_add h2⟩)
        (path_stay_in_ball x R q' (ht ▸ h2) e')

/-- Every closed ball `X.ball x R` is a connected subset of `X`. -/
theorem ball_isConnectedSubset (x : X.V) (R : ℕ) : X.IsConnectedSubset (X.ball x R) := by
  have toCenter : ∀ y ∈ X.ball x R,
      ∃ p : X.Path x y, ∀ e ∈ p.edges, X.o e ∈ X.ball x R ∧ X.t e ∈ X.ball x R := fun y hy ↦ by
    have hy' : X.edist x y ≤ R := mem_ball.mp hy
    obtain ⟨p, hp⟩ := exists_path_length_eq_edist (lt_of_le_of_lt hy' (WithTop.coe_lt_top _))
    exact ⟨p, path_stay_in_ball x R p (by simpa using (by rw [← hp] at hy'; exact_mod_cast hy' :
      p.length ≤ R))⟩
  intro y hy y' hy'
  obtain ⟨p, hp⟩ := toCenter y hy; obtain ⟨q, hq⟩ := toCenter y' hy'
  refine ⟨p.reverse.append q, fun e he ↦ ?_⟩
  rcases List.mem_append.mp (Path.edges_append p.reverse q ▸ he) with he | he
  · obtain ⟨ho, ht⟩ := hp (X.inv e) ((Path.mem_edges_reverse p).mp he)
    exact ⟨by simpa using ht, by simpa using ho⟩
  · exact hq e he

/-- In a locally finite multigraph, any vertex subset of finite diameter `≤ R` is finite. -/
theorem finite_of_diam_le (hlf : X.IsLocallyFinite) {Λ : Set X.V} {R : ℕ}
    (h : X.diam Λ ≤ R) : Λ.Finite := by
  rcases Λ.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact Set.finite_empty
  · refine (ball_finite hlf x₀ R).subset fun y hy ↦ le_trans ?_ h
    rw [diam_def]; exact le_iSup₂_of_le x₀ hx₀ (le_iSup₂_of_le y hy le_rfl)

/-! ### Loops, graphs, simple graphs, and associated graphs -/

variable (X)
/-- An edge is a loop if its origin and target coincide. -/
def IsLoop (e : X.E) : Prop := X.o e = X.t e
/-- Definitional expansion of `SymMultigraph.IsLoop`. -/
theorem isLoop_def (e : X.E) : X.IsLoop e ↔ X.o e = X.t e := Iff.rfl
/-- A multigraph is a graph if the incidence map `e ↦ (o e, t e)` is injective. -/
def IsGraph : Prop := Function.Injective fun e : X.E ↦ (X.o e, X.t e)
/-- Definitional expansion of `SymMultigraph.IsGraph`. -/
theorem isGraph_def : X.IsGraph ↔ Function.Injective fun e : X.E ↦ (X.o e, X.t e) := Iff.rfl
/-- A multigraph is a simple graph if it is a graph without loops. -/
def IsSimpleGraph : Prop := X.IsGraph ∧ ∀ e : X.E, ¬ X.IsLoop e
/-- Definitional expansion of `SymMultigraph.IsSimpleGraph`. -/
theorem isSimpleGraph_def : X.IsSimpleGraph ↔ X.IsGraph ∧ ∀ e : X.E, ¬ X.IsLoop e := Iff.rfl

/-- The graph associated to `X`, collapsing parallel edges to the image of the incidence map. -/
def assocGraph : SymMultigraph.{u, u} where
  V := X.V; E := {p : X.V × X.V // ∃ e : X.E, X.o e = p.1 ∧ X.t e = p.2}
  o p := p.1.1; t p := p.1.2
  inv p := ⟨(p.1.2, p.1.1), let ⟨e, ho, ht⟩ := p.2; ⟨X.inv e, by simp [ht], by simp [ho]⟩⟩
  inv_inv _ := Subtype.ext (Prod.ext rfl rfl); o_inv _ := rfl; t_inv _ := rfl
/-- The associated graph of any multigraph is a graph. -/
theorem isGraph_assocGraph : X.assocGraph.IsGraph := fun _ _ h ↦
  Subtype.ext (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

/-- The simple graph associated to `X`, obtained by removing loops from `X.assocGraph`. -/
def assocSimpleGraph : SymMultigraph.{u, u} where
  V := X.V; E := {p : X.V × X.V // p.1 ≠ p.2 ∧ ∃ e : X.E, X.o e = p.1 ∧ X.t e = p.2}
  o p := p.1.1; t p := p.1.2
  inv p := ⟨(p.1.2, p.1.1),
    let ⟨hne, e, ho, ht⟩ := p.2; ⟨hne.symm, X.inv e, by simp [ht], by simp [ho]⟩⟩
  inv_inv _ := Subtype.ext (Prod.ext rfl rfl); o_inv _ := rfl; t_inv _ := rfl
/-- The associated simple graph of any multigraph is a simple graph. -/
theorem isSimpleGraph_assocSimpleGraph : X.assocSimpleGraph.IsSimpleGraph :=
  ⟨fun _ _ h ↦ Subtype.ext (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)),
    fun p hloop ↦ p.2.1 hloop⟩

private def pathToAssocGraph {X : SymMultigraph.{u, v}} :
    ∀ {x y : X.V} (p : X.Path x y), {q : X.assocGraph.Path x y // q.length = p.length}
  | _, _, .nil => ⟨Path.nil, rfl⟩
  | _, _, .cons e ho ht p => let ⟨q, hq⟩ := pathToAssocGraph p
      ⟨Path.cons ⟨(X.o e, X.t e), e, rfl, rfl⟩ ho ht q, congrArg (· + 1) hq⟩
private noncomputable def pathFromAssocGraph {X : SymMultigraph.{u, v}} :
    ∀ {x y : X.V} (p : X.assocGraph.Path x y), {q : X.Path x y // q.length = p.length}
  | _, _, .nil => ⟨Path.nil, rfl⟩
  | _, _, .cons e ho ht p => let ⟨q, hq⟩ := pathFromAssocGraph p
      ⟨Path.cons e.2.choose (e.2.choose_spec.1.trans ho) (e.2.choose_spec.2.trans ht) q,
        congrArg (· + 1) hq⟩
/-- Passing to the associated graph preserves extended graph distances. -/
@[simp] theorem edist_assocGraph (x y : X.V) : X.assocGraph.edist x y = X.edist x y := by
  apply le_antisymm
  · rw [edist_def]; refine le_iInf fun p ↦ ?_
    obtain ⟨q, hq⟩ := pathToAssocGraph p; exact hq ▸ edist_le_length q
  · rw [edist_def]; refine le_iInf fun p ↦ ?_
    obtain ⟨q, hq⟩ := pathFromAssocGraph p; exact hq ▸ edist_le_length q

private noncomputable def pathToAssocSimpleGraph {X : SymMultigraph.{u, v}} :
    ∀ {x y : X.V} (p : X.Path x y), {q : X.assocSimpleGraph.Path x y // q.length ≤ p.length}
  | _, _, .nil => ⟨Path.nil, le_rfl⟩
  | _, _, .cons e ho ht p => by
      classical
      let ⟨q, hq⟩ := pathToAssocSimpleGraph p
      by_cases hloop : X.o e = X.t e
      · have hxy : _ = _ := ho.symm.trans (hloop.trans ht); subst hxy
        exact ⟨q, le_trans hq (Nat.le_succ _)⟩
      · exact ⟨Path.cons ⟨(X.o e, X.t e), hloop, e, rfl, rfl⟩ ho ht q, Nat.succ_le_succ hq⟩
private noncomputable def pathFromAssocSimpleGraph {X : SymMultigraph.{u, v}} :
    ∀ {x y : X.V} (p : X.assocSimpleGraph.Path x y), {q : X.Path x y // q.length = p.length}
  | _, _, .nil => ⟨Path.nil, rfl⟩
  | _, _, .cons e ho ht p => let ⟨q, hq⟩ := pathFromAssocSimpleGraph p
      ⟨Path.cons e.2.2.choose (e.2.2.choose_spec.1.trans ho) (e.2.2.choose_spec.2.trans ht) q,
        congrArg (· + 1) hq⟩
/-- Passing to the associated simple graph preserves extended graph distances. -/
@[simp] theorem edist_assocSimpleGraph (x y : X.V) :
    X.assocSimpleGraph.edist x y = X.edist x y := by
  apply le_antisymm
  · rw [edist_def]; refine le_iInf fun p ↦ ?_
    obtain ⟨q, hq⟩ := pathToAssocSimpleGraph p
    exact le_trans (edist_le_length q) (by exact_mod_cast hq)
  · rw [edist_def]; refine le_iInf fun p ↦ ?_
    obtain ⟨q, hq⟩ := pathFromAssocSimpleGraph p; exact hq ▸ edist_le_length q

/-! ### Locales -/

/-- A locale is a connected locally finite symmetric multigraph. -/
def IsLocale : Prop := X.IsConnected ∧ X.IsLocallyFinite
/-- Definitional expansion of `SymMultigraph.IsLocale`. -/
theorem isLocale_def : X.IsLocale ↔ X.IsConnected ∧ X.IsLocallyFinite := Iff.rfl

end SymMultigraph

end Papers.arxiv_2208_14917
