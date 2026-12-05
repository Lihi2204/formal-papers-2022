module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Manuel, R. Prabha, Sandi Klavzar,
   "Generalization of edge general position problem", arXiv:2207.07357,
   https://arxiv.org/abs/2207.07357. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GeodesicTransversal
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Prod

import Mathlib.Tactic.FinCases

/-!
# Core Definitions for Edge General Position, Covers, Partitions, Torus, and Benes Networks

This module introduces the foundational definitions and basic API used throughout the formalization
of *Generalization of edge general position problem* (`arXiv:2207.07357`):

1. **Vertex-set, edge, and walk distances**: `setEdist`, `setDist`, `edgeDist`, and `walkDist`.
2. **Edge $k$-general position sets and numbers**: `IsEdgeKGeneralPositionSet` and
   `edgeKGeneralPositionNum` ($k\text{-}\mathrm{gp}_e(G)$).
3. **Edge geodesic covers and partitions**: `IsEdgeGeodesicCover`, `edgeGeodesicCoverNum`
   ($\mathrm{gcover}_e(G)$), `IsEdgeGeodesicPartition`, and `edgeGeodesicPartitionNum`
   ($\mathrm{gpart}_e(G)$), together with finite-graph partition existence and the
   edge-count/diameter lower bound.
4. **Torus graphs and edge directions**: `torusGraph`, `IsHorizontalEdge`, `IsVerticalEdge`, and
   `IsParallelTorusEdges` on `SimpleGraph.cycleGraph n □ SimpleGraph.cycleGraph m`.
5. **Benes networks**: `benesLevelBit`, `benesGraph` ($\mathrm{BN}(r)$), decidability, adjacency,
   degree, and edge-count API.

## Main declarations

* `Papers.arxiv_2207_07357.setEdist`, `Papers.arxiv_2207_07357.setDist`,
  `Papers.arxiv_2207_07357.edgeDist`, `Papers.arxiv_2207_07357.walkDist`
* `Papers.arxiv_2207_07357.IsEdgeKGeneralPositionSet`,
  `Papers.arxiv_2207_07357.edgeKGeneralPositionNum`
* `Papers.arxiv_2207_07357.IsEdgeGeodesicCover`,
  `Papers.arxiv_2207_07357.edgeGeodesicCoverNum`,
  `Papers.arxiv_2207_07357.IsEdgeGeodesicPartition`,
  `Papers.arxiv_2207_07357.edgeGeodesicPartitionNum`
* `Papers.arxiv_2207_07357.torusGraph`, `Papers.arxiv_2207_07357.IsHorizontalEdge`,
  `Papers.arxiv_2207_07357.IsVerticalEdge`, `Papers.arxiv_2207_07357.IsParallelTorusEdges`
* `Papers.arxiv_2207_07357.benesLevelBit`, `Papers.arxiv_2207_07357.benesGraph`

## Source correspondence

Corresponds to Section 1 (Introduction), Section 3 (torus definitions), and Section 5 (Benes
network definition) of `Generalization_of_edge_general_position_problem.tex` (`arXiv:2207.07357`
in `arXiv:2207.07357`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_07357

open SimpleGraph

/-! ### 1. Distances Between Vertex Sets, Edges, and Walks -/

section Distances

variable {V : Type*} (G : SimpleGraph V)

/-- Extended shortest-path distance between two vertex subsets `X` and `Y` in `G`. -/
noncomputable def setEdist (X Y : Set V) : ℕ∞ :=
  ⨅ (x ∈ X) (y ∈ Y), G.edist x y

theorem setEdist_def (X Y : Set V) :
    setEdist G X Y = ⨅ (x ∈ X) (y ∈ Y), G.edist x y := by rfl

/-- Shortest-path distance `d_G(X, Y)` between two vertex subsets `X` and `Y` in `G`. -/
noncomputable def setDist (X Y : Set V) : ℕ :=
  (setEdist G X Y).toNat

theorem setDist_def (X Y : Set V) :
    setDist G X Y = (setEdist G X Y).toNat := by rfl

/-- Shortest-path distance `d_G(e, f)` between two edges `e, f : Sym2 V` in `G`, defined as the
minimum graph distance between an endpoint of `e` and an endpoint of `f`. -/
noncomputable def edgeDist (e f : Sym2 V) : ℕ :=
  setDist G (e : Set V) (f : Set V)

theorem edgeDist_def (e f : Sym2 V) :
    edgeDist G e f = setDist G (e : Set V) (f : Set V) := by rfl

/-- Shortest-path distance `d_G(P, Q)` between the vertex supports of two walks `P` and `Q`. -/
noncomputable def walkDist {u₁ v₁ u₂ v₂ : V} (p : G.Walk u₁ v₁) (q : G.Walk u₂ v₂) : ℕ :=
  setDist G {x | x ∈ p.support} {y | y ∈ q.support}

theorem walkDist_def {u₁ v₁ u₂ v₂ : V} (p : G.Walk u₁ v₁) (q : G.Walk u₂ v₂) :
    walkDist G p q = setDist G {x | x ∈ p.support} {y | y ∈ q.support} := by rfl

variable {G}

theorem setEdist_comm (X Y : Set V) : setEdist G X Y = setEdist G Y X := by
  simp only [setEdist_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun y hy ↦ le_iInf₂ fun x hx ↦ ?_
    exact (iInf₂_le x hx).trans (iInf₂_le y hy) |>.trans_eq G.edist_comm
  · refine le_iInf₂ fun x hx ↦ le_iInf₂ fun y hy ↦ ?_
    exact (iInf₂_le y hy).trans (iInf₂_le x hx) |>.trans_eq G.edist_comm

theorem setDist_comm (X Y : Set V) : setDist G X Y = setDist G Y X := by
  rw [setDist_def, setEdist_comm, setDist_def]

theorem edgeDist_comm (e f : Sym2 V) : edgeDist G e f = edgeDist G f e :=
  setDist_comm _ _

theorem setEdist_le_edist {X Y : Set V} {x y : V} (hx : x ∈ X) (hy : y ∈ Y) :
    setEdist G X Y ≤ G.edist x y := by
  rw [setEdist_def]
  exact (iInf₂_le x hx).trans (iInf₂_le y hy)

theorem setDist_le_dist {X Y : Set V} {x y : V} (hx : x ∈ X) (hy : y ∈ Y)
    (hr : G.Reachable x y) : setDist G X Y ≤ G.dist x y := by
  have hle : setEdist G X Y ≤ G.edist x y := setEdist_le_edist hx hy
  have hne : G.edist x y ≠ ⊤ := edist_ne_top_iff_reachable.mpr hr
  rw [setDist_def, SimpleGraph.dist]
  exact ENat.toNat_le_toNat hle hne

theorem le_setEdist_iff {X Y : Set V} {d : ℕ∞} :
    d ≤ setEdist G X Y ↔ ∀ x ∈ X, ∀ y ∈ Y, d ≤ G.edist x y := by
  simp [setEdist_def]

theorem le_setDist_of_nonempty {X Y : Set V} {d : ℕ}
    (hreach : ∃ x ∈ X, ∃ y ∈ Y, G.Reachable x y)
    (hle : ∀ x ∈ X, ∀ y ∈ Y, (d : ℕ∞) ≤ G.edist x y) :
    d ≤ setDist G X Y := by
  obtain ⟨x₀, hx₀, y₀, hy₀, hr₀⟩ := hreach
  have hne_top : setEdist G X Y ≠ ⊤ := by
    intro htop
    have htop_le : ⊤ ≤ G.edist x₀ y₀ := htop ▸ setEdist_le_edist hx₀ hy₀
    exact edist_ne_top_iff_reachable.mpr hr₀ (top_le_iff.mp htop_le)
  have hle_ed : (d : ℕ∞) ≤ setEdist G X Y := le_setEdist_iff.mpr hle
  rw [setDist_def]
  rw [← ENat.natCast_toNat hne_top] at hle_ed
  exact Nat.cast_le.mp hle_ed

theorem exists_mem_setDist_eq {X Y : Set V} (hX : X.Finite) (hY : Y.Finite)
    (hXne : X.Nonempty) (hYne : Y.Nonempty) :
    ∃ x ∈ X, ∃ y ∈ Y, setDist G X Y = G.dist x y := by
  classical
  let P : Finset (V × V) := hX.toFinset ×ˢ hY.toFinset
  have hPne : P.Nonempty := by
    obtain ⟨x, hx⟩ := hXne
    obtain ⟨y, hy⟩ := hYne
    exact ⟨(x, y), Finset.mem_product.mpr ⟨hX.mem_toFinset.mpr hx, hY.mem_toFinset.mpr hy⟩⟩
  obtain ⟨⟨x₀, y₀⟩, hmem, hmin⟩ := Finset.exists_min_image P (fun p ↦ G.edist p.1 p.2) hPne
  have hx₀ : x₀ ∈ X := hX.mem_toFinset.mp (Finset.mem_product.mp hmem).1
  have hy₀ : y₀ ∈ Y := hY.mem_toFinset.mp (Finset.mem_product.mp hmem).2
  have hed : setEdist G X Y = G.edist x₀ y₀ := by
    refine le_antisymm (setEdist_le_edist hx₀ hy₀) (le_setEdist_iff.mpr fun x hx y hy ↦ ?_)
    exact hmin (x, y) (Finset.mem_product.mpr ⟨hX.mem_toFinset.mpr hx, hY.mem_toFinset.mpr hy⟩)
  refine ⟨x₀, hx₀, y₀, hy₀, ?_⟩
  rw [setDist_def, hed, SimpleGraph.dist]

theorem walkDist_eq_setDist {u₁ v₁ u₂ v₂ : V} (p : G.Walk u₁ v₁) (q : G.Walk u₂ v₂) :
    walkDist G p q = setDist G {x | x ∈ p.support} {y | y ∈ q.support} := by rfl

theorem edgeDist_eq_walkDist {u v : V} (h : G.Adj u v) {x y : V} (h' : G.Adj x y) :
    edgeDist G s(u, v) s(x, y) = walkDist G h.toWalk h'.toWalk := by
  have hs1 : (s(u, v) : Set V) = {z | z ∈ h.toWalk.support} := by
    ext z; simp
  have hs2 : (s(x, y) : Set V) = {z | z ∈ h'.toWalk.support} := by
    ext z; simp
  rw [edgeDist_def, walkDist_def, hs1, hs2]

end Distances

/-! ### 2. Edge $k$-General Position Sets and Numbers -/

section EdgeGeneralPosition

variable {V W : Type*}

/-- A subset `S ⊆ G.edgeSet` is an **edge $k$-general position set** of `G` if every geodesic
walk of `G` contains at most `k - 1` edges from `S`. -/
def IsEdgeKGeneralPositionSet (G : SimpleGraph V) (k : ℕ) (S : Set (Sym2 V)) : Prop :=
  S ⊆ G.edgeSet ∧
    ∀ ⦃u v : V⦄ (p : G.Walk u v), p.IsGeodesic →
      ∀ T : Finset (Sym2 V), (T : Set (Sym2 V)) ⊆ S → (∀ e ∈ T, e ∈ p.edges) → T.card ≤ k - 1

theorem isEdgeKGeneralPositionSet_def (G : SimpleGraph V) (k : ℕ) (S : Set (Sym2 V)) :
    IsEdgeKGeneralPositionSet G k S ↔
      S ⊆ G.edgeSet ∧
        ∀ ⦃u v : V⦄ (p : G.Walk u v), p.IsGeodesic →
          ∀ T : Finset (Sym2 V), (T : Set (Sym2 V)) ⊆ S → (∀ e ∈ T, e ∈ p.edges) →
            T.card ≤ k - 1 := by
  exact Iff.rfl

@[simp, grind =]
theorem isEdgeKGeneralPositionSet_iff {G : SimpleGraph V} {k : ℕ} {S : Set (Sym2 V)} :
    IsEdgeKGeneralPositionSet G k S ↔
      S ⊆ G.edgeSet ∧
        ∀ ⦃u v : V⦄ (p : G.Walk u v), p.IsGeodesic →
          ∀ T : Finset (Sym2 V), (T : Set (Sym2 V)) ⊆ S → (∀ e ∈ T, e ∈ p.edges) →
            T.card ≤ k - 1 := by
  exact Iff.rfl

theorem isEdgeKGeneralPositionSet_empty (G : SimpleGraph V) (k : ℕ) :
    IsEdgeKGeneralPositionSet G k ∅ := by
  refine ⟨Set.empty_subset _, fun _ _ _ _ T hT _ ↦ ?_⟩
  have hTe : T = ∅ := Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp hT)
  simp [hTe]

theorem IsEdgeKGeneralPositionSet.subset {G : SimpleGraph V} {k : ℕ} {S₁ S₂ : Set (Sym2 V)}
    (hS₂ : IsEdgeKGeneralPositionSet G k S₂) (hsub : S₁ ⊆ S₂) :
    IsEdgeKGeneralPositionSet G k S₁ :=
  ⟨hsub.trans hS₂.1, fun _ _ p hp T hT hTp ↦ hS₂.2 p hp T (hT.trans hsub) hTp⟩

theorem IsEdgeKGeneralPositionSet.subset_edgeSet {G : SimpleGraph V} {k : ℕ} {S : Set (Sym2 V)}
    (hS : IsEdgeKGeneralPositionSet G k S) : S ⊆ G.edgeSet := hS.1

theorem isEdgeKGeneralPositionSet_finset_iff [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {S : Finset (Sym2 V)} :
    IsEdgeKGeneralPositionSet G k (S : Set (Sym2 V)) ↔
      (S : Set (Sym2 V)) ⊆ G.edgeSet ∧
        ∀ ⦃u v : V⦄ (p : G.Walk u v), p.IsGeodesic → (S.filter (· ∈ p.edges)).card ≤ k - 1 := by
  refine ⟨fun ⟨hsub, hcard⟩ ↦ ⟨hsub, fun u v p hp ↦ ?_⟩, fun ⟨hsub, hfilt⟩ ↦ ⟨hsub, ?_⟩⟩
  · exact hcard p hp (S.filter (· ∈ p.edges)) (by intro e he; simp_all)
      (fun e he ↦ (Finset.mem_filter.mp he).2)
  · intro u v p hp T hT hTp
    refine (Finset.card_le_card fun e he ↦ Finset.mem_filter.mpr ⟨hT he, hTp e he⟩).trans ?_
    exact hfilt p hp

theorem isEdgeKGeneralPositionSet_iff_ncard [Finite V] {G : SimpleGraph V} {k : ℕ}
    {S : Set (Sym2 V)} :
    IsEdgeKGeneralPositionSet G k S ↔
      S ⊆ G.edgeSet ∧
        ∀ ⦃u v : V⦄ (p : G.Walk u v), p.IsGeodesic →
          (S ∩ {e | e ∈ p.edges}).ncard ≤ k - 1 := by
  classical
  have hfinS : S.Finite := S.toFinite
  let Sf : Finset (Sym2 V) := hfinS.toFinset
  have hSf : (Sf : Set (Sym2 V)) = S := hfinS.coe_toFinset
  rw [← hSf, isEdgeKGeneralPositionSet_finset_iff]
  refine and_congr_right fun _ ↦ forall₃_congr fun u v p ↦ imp_congr_right fun _ ↦ ?_
  have heq :
      (Sf.filter (· ∈ p.edges) : Set (Sym2 V)) = (Sf : Set (Sym2 V)) ∩ {e | e ∈ p.edges} := by
    ext e; simp
  rw [← Set.ncard_coe_finset (Sf.filter (· ∈ p.edges)), heq]

/-- The **edge $k$-general position number** $k\text{-}\mathrm{gp}_e(G)$: maximum cardinality of a
finite edge $k$-general position set of `G`. -/
noncomputable def edgeKGeneralPositionNum (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sSup {n | ∃ S : Finset (Sym2 V), S.card = n ∧ IsEdgeKGeneralPositionSet G k (S : Set (Sym2 V))}

theorem edgeKGeneralPositionNum_def (G : SimpleGraph V) (k : ℕ) :
    edgeKGeneralPositionNum G k =
      sSup {n | ∃ S : Finset (Sym2 V), S.card = n ∧
        IsEdgeKGeneralPositionSet G k (S : Set (Sym2 V))} := by rfl

private lemma bddAbove_edgeKGP [Finite V] (G : SimpleGraph V) (k : ℕ) :
    BddAbove {n | ∃ S : Finset (Sym2 V),
      S.card = n ∧ IsEdgeKGeneralPositionSet G k (S : Set (Sym2 V))} := by
  classical
  have : Fintype (Sym2 V) := Fintype.ofFinite _
  exact ⟨Fintype.card (Sym2 V), fun _ ⟨S, h, _⟩ ↦ h ▸ Finset.card_le_univ S⟩

theorem IsEdgeKGeneralPositionSet.card_le_edgeKGeneralPositionNum [Finite V]
    {G : SimpleGraph V} {k : ℕ} {S : Finset (Sym2 V)}
    (hS : IsEdgeKGeneralPositionSet G k (S : Set (Sym2 V))) :
    S.card ≤ edgeKGeneralPositionNum G k :=
  le_csSup (bddAbove_edgeKGP G k) ⟨S, rfl, hS⟩

theorem IsEdgeKGeneralPositionSet.ncard_le_edgeKGeneralPositionNum [Finite V]
    {G : SimpleGraph V} {k : ℕ} {S : Set (Sym2 V)}
    (hS : IsEdgeKGeneralPositionSet G k S) :
    S.ncard ≤ edgeKGeneralPositionNum G k := by
  classical
  have hfin : S.Finite := S.toFinite
  rw [Set.ncard_eq_toFinset_card S hfin]
  exact IsEdgeKGeneralPositionSet.card_le_edgeKGeneralPositionNum (by simpa using hS)

theorem exists_finset_isEdgeKGeneralPositionSet_card_eq [Finite V]
    (G : SimpleGraph V) (k : ℕ) :
    ∃ S : Finset (Sym2 V),
      S.card = edgeKGeneralPositionNum G k ∧ IsEdgeKGeneralPositionSet G k (S : Set (Sym2 V)) := by
  have hne : {n | ∃ S : Finset (Sym2 V),
      S.card = n ∧ IsEdgeKGeneralPositionSet G k (S : Set (Sym2 V))}.Nonempty :=
    ⟨0, ∅, Finset.card_empty, by simp⟩
  exact Nat.sSup_mem hne (bddAbove_edgeKGP G k)

theorem edgeKGeneralPositionNum_le_card_edgeFinset [Finite V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (k : ℕ) :
    edgeKGeneralPositionNum G k ≤ G.edgeFinset.card := by
  obtain ⟨S, hcard, hS⟩ := exists_finset_isEdgeKGeneralPositionSet_card_eq G k
  rw [← hcard]
  exact Finset.card_le_card fun e he ↦ G.mem_edgeFinset.mpr (hS.1 he)

private lemma walk_edges_map_iso {U₁ U₂ : Type*} {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂}
    (ψ : G₁ ≃g G₂) {u v : U₁} (p : G₁.Walk u v) :
    (p.map ψ.toHom).edges = p.edges.map (Sym2.map ψ) := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [Walk.edges_cons, ih]

private lemma sym2_map_injective_of_iso {U₁ U₂ : Type*} {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂}
    (ψ : G₁ ≃g G₂) : Function.Injective (Sym2.map ψ) := by
  intro a b hab
  induction a using Sym2.ind with | _ x y =>
  induction b using Sym2.ind with | _ z w =>
  rcases Sym2.eq_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [ψ.injective h1, ψ.injective h2]
  · simp [ψ.injective h1, ψ.injective h2, Sym2.eq_swap]

theorem Iso.isEdgeKGeneralPositionSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (k : ℕ) (S : Set (Sym2 V)) :
    IsEdgeKGeneralPositionSet H k (Sym2.map φ '' S) ↔ IsEdgeKGeneralPositionSet G k S := by
  classical
  constructor
  · intro ⟨hsub, hgp⟩
    refine ⟨fun e he ↦ φ.map_mem_edgeSet_iff.mp (hsub ⟨e, he, rfl⟩), fun u v p hp T hT hTp ↦ ?_⟩
    have hTimg : (T.image (Sym2.map φ) : Set (Sym2 W)) ⊆ Sym2.map φ '' S := by
      intro x hx
      rw [Finset.coe_image, Set.mem_image] at hx
      obtain ⟨e, heT, rfl⟩ := hx
      exact ⟨e, hT heT, rfl⟩
    have hTedges : ∀ x ∈ T.image (Sym2.map φ), x ∈ (p.map φ.toHom).edges := by
      intro x hx
      obtain ⟨e, heT, rfl⟩ := Finset.mem_image.mp hx
      rw [walk_edges_map_iso]
      exact List.mem_map.mpr ⟨e, hTp e heT, rfl⟩
    have hle := hgp (p.map φ.toHom) (hp.map_iso φ) (T.image (Sym2.map φ)) hTimg hTedges
    rwa [Finset.card_image_of_injective T (sym2_map_injective_of_iso φ)] at hle
  · intro ⟨hsub, hgp⟩
    refine ⟨by rintro _ ⟨e, he, rfl⟩; exact φ.map_mem_edgeSet_iff.mpr (hsub he),
      fun u v q hq T hT hTq ↦ ?_⟩
    let T' : Finset (Sym2 V) := T.image (Sym2.map φ.symm)
    have hT'sub : (T' : Set (Sym2 V)) ⊆ S := by
      intro e he
      obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
      obtain ⟨e₀, he₀S, rfl⟩ := hT hxT
      have hid : Sym2.map φ.symm (Sym2.map φ e₀) = e₀ := by
        induction e₀ using Sym2.ind with | _ a b => simp
      simpa [hid] using he₀S
    have hT'edges : ∀ e ∈ T', e ∈ (q.map φ.symm.toHom).edges := by
      intro e he
      obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp he
      rw [walk_edges_map_iso]
      exact List.mem_map.mpr ⟨x, hTq x hxT, rfl⟩
    have hle := hgp (q.map φ.symm.toHom) (hq.map_iso φ.symm) T' hT'sub hT'edges
    simpa [T', Finset.card_image_of_injective T (sym2_map_injective_of_iso φ.symm)] using hle

end EdgeGeneralPosition

/-! ### 3. Edge Geodesic Covers and Edge Geodesic Partitions -/

section EdgeGeodesicCovers

variable {V W : Type*}

/-- A collection `C` of walks in `G` is an **edge geodesic cover** of `G` if every walk in `C`
is a geodesic and every edge of `G` belongs to at least one walk in `C`. -/
def IsEdgeGeodesicCover (G : SimpleGraph V) (C : Set (Σ u v : V, G.Walk u v)) : Prop :=
  (∀ p ∈ C, p.2.2.IsGeodesic) ∧ ∀ e ∈ G.edgeSet, ∃ p ∈ C, e ∈ p.2.2.edges

theorem isEdgeGeodesicCover_def (G : SimpleGraph V) (C : Set (Σ u v : V, G.Walk u v)) :
    IsEdgeGeodesicCover G C ↔
      (∀ p ∈ C, p.2.2.IsGeodesic) ∧ ∀ e ∈ G.edgeSet, ∃ p ∈ C, e ∈ p.2.2.edges := by
  exact Iff.rfl

@[simp, grind =]
theorem isEdgeGeodesicCover_iff {G : SimpleGraph V} {C : Set (Σ u v : V, G.Walk u v)} :
    IsEdgeGeodesicCover G C ↔
      (∀ p ∈ C, p.2.2.IsGeodesic) ∧ ∀ e ∈ G.edgeSet, ∃ p ∈ C, e ∈ p.2.2.edges := by
  exact Iff.rfl

/-- A collection `P` of walks in `G` is an **edge geodesic partition** of `G` if every walk in
`P` is a geodesic and every edge of `G` belongs to **exactly one** walk in `P`. -/
def IsEdgeGeodesicPartition (G : SimpleGraph V) (P : Set (Σ u v : V, G.Walk u v)) : Prop :=
  (∀ p ∈ P, p.2.2.IsGeodesic) ∧ ∀ e ∈ G.edgeSet, ∃! p, p ∈ P ∧ e ∈ p.2.2.edges

theorem isEdgeGeodesicPartition_def (G : SimpleGraph V) (P : Set (Σ u v : V, G.Walk u v)) :
    IsEdgeGeodesicPartition G P ↔
      (∀ p ∈ P, p.2.2.IsGeodesic) ∧ ∀ e ∈ G.edgeSet, ∃! p, p ∈ P ∧ e ∈ p.2.2.edges := by
  exact Iff.rfl

@[simp, grind =]
theorem isEdgeGeodesicPartition_iff {G : SimpleGraph V} {P : Set (Σ u v : V, G.Walk u v)} :
    IsEdgeGeodesicPartition G P ↔
      (∀ p ∈ P, p.2.2.IsGeodesic) ∧ ∀ e ∈ G.edgeSet, ∃! p, p ∈ P ∧ e ∈ p.2.2.edges := by
  exact Iff.rfl

theorem IsEdgeGeodesicPartition.isEdgeGeodesicCover {G : SimpleGraph V}
    {P : Set (Σ u v : V, G.Walk u v)} (hP : IsEdgeGeodesicPartition G P) :
    IsEdgeGeodesicCover G P :=
  ⟨hP.1, fun e he ↦ let ⟨p, hp, _⟩ := hP.2 e he; ⟨p, hp⟩⟩

/-- Construct an edge geodesic partition of a finite graph out of its individual edges. -/
theorem exists_finset_isEdgeGeodesicPartition [Finite V] (G : SimpleGraph V) :
    ∃ P : Finset (Σ u v : V, G.Walk u v), IsEdgeGeodesicPartition G (P : Set _) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hedge : ∀ e : G.edgeSet,
      ∃ p : Σ u v : V, G.Walk u v, p.2.2.IsGeodesic ∧ ∀ f : Sym2 V, f ∈ p.2.2.edges ↔ f = e.1 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeSet.mp he
    refine ⟨⟨u, v, hadj.toWalk⟩, Walk.isGeodesic_cons_nil hadj, fun f ↦ ?_⟩
    simp [Walk.edges_cons]
  choose mkWalk hgeo hmem using hedge
  let P : Finset (Σ u v : V, G.Walk u v) := Finset.univ.image mkWalk
  refine ⟨P, fun p hp ↦ ?_, fun e he ↦ ?_⟩
  · obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    exact hgeo e
  · refine ⟨mkWalk ⟨e, he⟩, ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
      (hmem ⟨e, he⟩ e).mpr rfl⟩, ?_⟩
    rintro q ⟨hqP, hqe⟩
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hqP)
    have hfe : e = f.1 := (hmem f e).mp hqe
    congr 1
    exact Subtype.ext hfe.symm

theorem exists_finset_isEdgeGeodesicCover [Finite V] (G : SimpleGraph V) :
    ∃ C : Finset (Σ u v : V, G.Walk u v), IsEdgeGeodesicCover G (C : Set _) :=
  let ⟨P, hP⟩ := exists_finset_isEdgeGeodesicPartition G
  ⟨P, hP.isEdgeGeodesicCover⟩

/-- The **edge geodesic cover number** $\mathrm{gcover}_e(G)$: minimum cardinality of a finite
edge geodesic cover of `G`. -/
noncomputable def edgeGeodesicCoverNum (G : SimpleGraph V) : ℕ :=
  sInf {n | ∃ C : Finset (Σ u v : V, G.Walk u v), C.card = n ∧ IsEdgeGeodesicCover G (C : Set _)}

theorem edgeGeodesicCoverNum_def (G : SimpleGraph V) :
    edgeGeodesicCoverNum G =
      sInf {n | ∃ C : Finset (Σ u v : V, G.Walk u v),
        C.card = n ∧ IsEdgeGeodesicCover G (C : Set _)} := by rfl

/-- The **edge geodesic partition number** $\mathrm{gpart}_e(G)$: minimum cardinality of a finite
edge geodesic partition of `G`. -/
noncomputable def edgeGeodesicPartitionNum (G : SimpleGraph V) : ℕ :=
  sInf {n | ∃ P : Finset (Σ u v : V, G.Walk u v),
    P.card = n ∧ IsEdgeGeodesicPartition G (P : Set _)}

theorem edgeGeodesicPartitionNum_def (G : SimpleGraph V) :
    edgeGeodesicPartitionNum G =
      sInf {n | ∃ P : Finset (Σ u v : V, G.Walk u v),
        P.card = n ∧ IsEdgeGeodesicPartition G (P : Set _)} := by rfl

theorem edgeGeodesicCoverNum_le_of_isEdgeGeodesicCover {G : SimpleGraph V}
    {C : Finset (Σ u v : V, G.Walk u v)} (hC : IsEdgeGeodesicCover G (C : Set _)) :
    edgeGeodesicCoverNum G ≤ C.card :=
  Nat.sInf_le ⟨C, rfl, hC⟩

theorem edgeGeodesicPartitionNum_le_of_isEdgeGeodesicPartition {G : SimpleGraph V}
    {P : Finset (Σ u v : V, G.Walk u v)} (hP : IsEdgeGeodesicPartition G (P : Set _)) :
    edgeGeodesicPartitionNum G ≤ P.card :=
  Nat.sInf_le ⟨P, rfl, hP⟩

theorem exists_finset_isEdgeGeodesicCover_card_eq [Finite V] (G : SimpleGraph V) :
    ∃ C : Finset (Σ u v : V, G.Walk u v),
      C.card = edgeGeodesicCoverNum G ∧ IsEdgeGeodesicCover G (C : Set _) := by
  obtain ⟨C, hC⟩ := exists_finset_isEdgeGeodesicCover G
  rw [edgeGeodesicCoverNum_def]
  have hne : {n | ∃ C : Finset (Σ u v : V, G.Walk u v),
      C.card = n ∧ IsEdgeGeodesicCover G (C : Set _)}.Nonempty := ⟨C.card, C, rfl, hC⟩
  exact Nat.sInf_mem hne

theorem exists_finset_isEdgeGeodesicPartition_card_eq [Finite V] (G : SimpleGraph V) :
    ∃ P : Finset (Σ u v : V, G.Walk u v),
      P.card = edgeGeodesicPartitionNum G ∧ IsEdgeGeodesicPartition G (P : Set _) := by
  obtain ⟨P, hP⟩ := exists_finset_isEdgeGeodesicPartition G
  rw [edgeGeodesicPartitionNum_def]
  have hne : {n | ∃ P : Finset (Σ u v : V, G.Walk u v),
      P.card = n ∧ IsEdgeGeodesicPartition G (P : Set _)}.Nonempty := ⟨P.card, P, rfl, hP⟩
  exact Nat.sInf_mem hne

theorem edgeGeodesicCoverNum_le_edgeGeodesicPartitionNum [Finite V] (G : SimpleGraph V) :
    edgeGeodesicCoverNum G ≤ edgeGeodesicPartitionNum G := by
  obtain ⟨P, hcard, hP⟩ := exists_finset_isEdgeGeodesicPartition_card_eq G
  exact hcard ▸ edgeGeodesicCoverNum_le_of_isEdgeGeodesicCover hP.isEdgeGeodesicCover

/-- Lower bound $\mathrm{gcover}_e(G) \ge \lceil m(G) / \mathrm{diam}(G) \rceil$ in multiplicative
form: `G.edgeFinset.card ≤ G.diam * edgeGeodesicCoverNum G` for connected finite graphs. -/
theorem card_edgeFinset_le_diam_mul_edgeGeodesicCoverNum [Finite V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hconn : G.Connected) :
    G.edgeFinset.card ≤ G.diam * edgeGeodesicCoverNum G := by
  classical
  have : Nonempty V := hconn.nonempty
  have hfin : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  obtain ⟨C, hcard, hC⟩ := exists_finset_isEdgeGeodesicCover_card_eq G
  rw [← hcard]
  have hsub : G.edgeFinset ⊆ C.biUnion (fun p ↦ p.2.2.edges.toFinset) := by
    intro e he
    obtain ⟨p, hpC, hpe⟩ := hC.2 e (G.mem_edgeFinset.mp he)
    exact Finset.mem_biUnion.mpr ⟨p, hpC, List.mem_toFinset.mpr hpe⟩
  calc
    G.edgeFinset.card ≤ (C.biUnion (fun p ↦ p.2.2.edges.toFinset)).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ p ∈ C, p.2.2.edges.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ C, G.diam := Finset.sum_le_sum fun p hp ↦ by
      have hlen : p.2.2.edges.toFinset.card ≤ p.2.2.length := by
        simpa [Walk.length_edges] using List.toFinset_card_le p.2.2.edges
      have hgeo : p.2.2.length = G.dist p.1 p.2.1 := hC.1 p hp
      exact hlen.trans (hgeo ▸ dist_le_diam hfin)
    _ = G.diam * C.card := by simp [Finset.sum_const, smul_eq_mul, mul_comm]

end EdgeGeodesicCovers

/-! ### 4. Torus Graphs and Parallel Torus Edges -/

section Torus

/-- The Cartesian product torus graph $C_n \square C_m$. -/
def torusGraph (n m : ℕ) : SimpleGraph (Fin n × Fin m) :=
  cycleGraph n □ cycleGraph m

theorem torusGraph_def (n m : ℕ) : torusGraph n m = (cycleGraph n □ cycleGraph m) := by rfl

@[simp, grind =]
theorem torusGraph_adj {n m : ℕ} {x y : Fin n × Fin m} :
    (torusGraph n m).Adj x y ↔
      (cycleGraph n).Adj x.1 y.1 ∧ x.2 = y.2 ∨ (cycleGraph m).Adj x.2 y.2 ∧ x.1 = y.1 := by
  exact Iff.rfl

instance instDecidableRelTorusGraphAdj (n m : ℕ) : DecidableRel (torusGraph n m).Adj :=
  fun _ _ ↦ decidable_of_iff' _ torusGraph_adj

/-- An edge of `G □ H` is **horizontal** if it projects to an edge of `G` with constant second
coordinate. -/
def IsHorizontalEdge {α β : Type*} (G : SimpleGraph α) (_H : SimpleGraph β)
    (e : Sym2 (α × β)) : Prop :=
  ∃ (a₁ a₂ : α) (b : β), G.Adj a₁ a₂ ∧ e = s((a₁, b), (a₂, b))

theorem isHorizontalEdge_def {α β : Type*} (G : SimpleGraph α) (H : SimpleGraph β)
    (e : Sym2 (α × β)) :
    IsHorizontalEdge G H e ↔
      ∃ (a₁ a₂ : α) (b : β), G.Adj a₁ a₂ ∧ e = s((a₁, b), (a₂, b)) := by
  exact Iff.rfl

/-- An edge of `G □ H` is **vertical** if it projects to an edge of `H` with constant first
coordinate. -/
def IsVerticalEdge {α β : Type*} (_G : SimpleGraph α) (H : SimpleGraph β)
    (e : Sym2 (α × β)) : Prop :=
  ∃ (a : α) (b₁ b₂ : β), H.Adj b₁ b₂ ∧ e = s((a, b₁), (a, b₂))

theorem isVerticalEdge_def {α β : Type*} (G : SimpleGraph α) (H : SimpleGraph β)
    (e : Sym2 (α × β)) :
    IsVerticalEdge G H e ↔
      ∃ (a : α) (b₁ b₂ : β), H.Adj b₁ b₂ ∧ e = s((a, b₁), (a, b₂)) := by
  exact Iff.rfl

theorem isHorizontalEdge_or_isVerticalEdge {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    {e : Sym2 (α × β)} (he : e ∈ (G □ H).edgeSet) :
    IsHorizontalEdge G H e ∨ IsVerticalEdge G H e := by
  induction e using Sym2.ind with | _ x y =>
  rcases (G □ H).mem_edgeSet.mp he with ⟨hG, heq⟩ | ⟨hH, heq⟩
  · left; refine ⟨x.1, y.1, x.2, hG, ?_⟩
    rw [show y = (y.1, x.2) from Prod.ext rfl heq.symm]
  · right; refine ⟨x.1, x.2, y.2, hH, ?_⟩
    rw [show y = (x.1, y.2) from Prod.ext heq.symm rfl]

/-- Two edges `e₁` and `e₂` of `G □ H` are **parallel** (sharing the same projection edge in
either the first or second factor). Note: in a bipartite/torus graph $C_{2r} \square C_{2r}$ with
edges $x_1 x_2$ and $y_1 y_2$, the paper's distance characterization
$d(x_1, y_2) = d(x_2, y_1) = d(x_1, y_1) + 1 = d(x_2, y_2) + 1$ characterizes opposite edges in
the same factor fiber (when $y_1, y_2$ are ordered consistently with $x_1, x_2$). -/
def IsParallelTorusEdges {n m : ℕ} (e₁ e₂ : Sym2 (Fin n × Fin m)) : Prop :=
  e₁ ∈ (torusGraph n m).edgeSet ∧ e₂ ∈ (torusGraph n m).edgeSet ∧
    (Sym2.map Prod.fst e₁ = Sym2.map Prod.fst e₂ ∧ ¬ (Sym2.map Prod.fst e₁).IsDiag ∨
      Sym2.map Prod.snd e₁ = Sym2.map Prod.snd e₂ ∧ ¬ (Sym2.map Prod.snd e₁).IsDiag)

theorem isParallelTorusEdges_def {n m : ℕ} (e₁ e₂ : Sym2 (Fin n × Fin m)) :
    IsParallelTorusEdges e₁ e₂ ↔
      e₁ ∈ (torusGraph n m).edgeSet ∧ e₂ ∈ (torusGraph n m).edgeSet ∧
        (Sym2.map Prod.fst e₁ = Sym2.map Prod.fst e₂ ∧ ¬ (Sym2.map Prod.fst e₁).IsDiag ∨
          Sym2.map Prod.snd e₁ = Sym2.map Prod.snd e₂ ∧ ¬ (Sym2.map Prod.snd e₁).IsDiag) := by
  exact Iff.rfl

end Torus

/-! ### 5. Benes Networks $\mathrm{BN}(r)$ -/

section Benes

/-- Coordinate bit index flipped by cross edges between levels `k` and `k + 1` in `benesGraph r`
(`0 ≤ k < 2 * r`): bit `k` on the left butterfly (`k < r`), and its reflection `2 * r - 1 - k` on
the right butterfly (`r ≤ k`). -/
def benesLevelBit (r k : ℕ) : ℕ :=
  if k < r then k else 2 * r - 1 - k

theorem benesLevelBit_def (r k : ℕ) :
    benesLevelBit r k = if k < r then k else 2 * r - 1 - k := by rfl

theorem benesLevelBit_lt {r k : ℕ} (hk : k < 2 * r) : benesLevelBit r k < r := by
  rw [benesLevelBit_def]
  split_ifs <;> omega

/-- The $r$-dimensional **Benes network** $\mathrm{BN}(r)$ on `(Fin r → Bool) × Fin (2 * r + 1)`:
vertices `(s, i)` and `(s', i')` are adjacent iff `|i - i'| = 1` and `s, s'` agree away from bit
`benesLevelBit r (min i i')`. -/
def benesGraph (r : ℕ) : SimpleGraph ((Fin r → Bool) × Fin (2 * r + 1)) where
  Adj u v :=
    (v.2.val = u.2.val + 1 ∧ u.2.val < 2 * r ∧
        ∀ j : Fin r, j.val ≠ benesLevelBit r u.2.val → u.1 j = v.1 j) ∨
      (u.2.val = v.2.val + 1 ∧ v.2.val < 2 * r ∧
        ∀ j : Fin r, j.val ≠ benesLevelBit r v.2.val → u.1 j = v.1 j)
  symm.symm u v h := by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr ⟨h1, h2, fun j hj ↦ (h3 j hj).symm⟩
    · exact Or.inl ⟨h1, h2, fun j hj ↦ (h3 j hj).symm⟩
  loopless.irrefl u h := by
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

@[simp, grind =]
theorem benesGraph_adj {r : ℕ} {u v : (Fin r → Bool) × Fin (2 * r + 1)} :
    (benesGraph r).Adj u v ↔
      (v.2.val = u.2.val + 1 ∧ u.2.val < 2 * r ∧
          ∀ j : Fin r, j.val ≠ benesLevelBit r u.2.val → u.1 j = v.1 j) ∨
        (u.2.val = v.2.val + 1 ∧ v.2.val < 2 * r ∧
          ∀ j : Fin r, j.val ≠ benesLevelBit r v.2.val → u.1 j = v.1 j) := by
  exact Iff.rfl

instance instDecidableRelBenesGraphAdj (r : ℕ) : DecidableRel (benesGraph r).Adj :=
  fun _ _ ↦ decidable_of_iff' _ benesGraph_adj

/-- Mirror reflection automorphism `(s, i) ↦ (s, 2 * r - i)` of `benesGraph r`. -/
def benesReflectIso (r : ℕ) : benesGraph r ≃g benesGraph r where
  toFun u := (u.1, ⟨2 * r - u.2.val, by omega⟩)
  invFun u := (u.1, ⟨2 * r - u.2.val, by omega⟩)
  left_inv u := by
    apply Prod.ext
    · rfl
    · apply Fin.ext; dsimp; omega
  right_inv u := by
    apply Prod.ext
    · rfl
    · apply Fin.ext; dsimp; omega
  map_rel_iff' {u v} := by
    have hbit : ∀ k : ℕ, k < 2 * r →
        benesLevelBit r (2 * r - 1 - k) = benesLevelBit r k := by
      intro k hk
      rw [benesLevelBit_def, benesLevelBit_def]
      split_ifs <;> omega
    simp only [Equiv.coe_fn_mk, benesGraph_adj]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · right
        have hlt : v.2.val < 2 * r := by omega
        have hbeq : benesLevelBit r (2 * r - u.2.val) = benesLevelBit r v.2.val := by
          rw [show 2 * r - u.2.val = 2 * r - 1 - v.2.val by omega, hbit v.2.val hlt]
        exact ⟨by omega, hlt, fun j hj ↦ h3 j (hbeq ▸ hj)⟩
      · left
        have hlt : u.2.val < 2 * r := by omega
        have hbeq : benesLevelBit r (2 * r - v.2.val) = benesLevelBit r u.2.val := by
          rw [show 2 * r - v.2.val = 2 * r - 1 - u.2.val by omega, hbit u.2.val hlt]
        exact ⟨by omega, hlt, fun j hj ↦ h3 j (hbeq ▸ hj)⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · right
        have hbeq : benesLevelBit r (2 * r - v.2.val) = benesLevelBit r u.2.val := by
          rw [show 2 * r - v.2.val = 2 * r - 1 - u.2.val by omega, hbit u.2.val h2]
        exact ⟨by omega, by omega, fun j hj ↦ h3 j (hbeq ▸ hj)⟩
      · left
        have hbeq : benesLevelBit r (2 * r - u.2.val) = benesLevelBit r v.2.val := by
          rw [show 2 * r - u.2.val = 2 * r - 1 - v.2.val by omega, hbit v.2.val h2]
        exact ⟨by omega, by omega, fun j hj ↦ h3 j (hbeq ▸ hj)⟩

@[simp, grind =]
theorem benesReflectIso_apply (r : ℕ) (u : (Fin r → Bool) × Fin (2 * r + 1)) :
    benesReflectIso r u = (u.1, ⟨2 * r - u.2.val, by omega⟩) := by rfl

@[simp, grind =]
theorem benesReflectIso_symm (r : ℕ) :
    (benesReflectIso r).symm = benesReflectIso r := by rfl

end Benes

end Papers.arxiv_2207_07357
