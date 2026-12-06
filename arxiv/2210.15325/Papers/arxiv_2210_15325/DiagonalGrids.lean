module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Manuel, Boštjan Brešar, Sandi Klavžar,
   "Geodesic packing in graphs", arXiv:2210.15325v3, https://arxiv.org/abs/2210.15325. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GeodesicTransversal
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct

import Papers.arxiv_2210_15325.Defs
import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Geodesic Packing in Graphs: Diagonal Grids

This module formalizes Section 4 (*Diagonal grids*) of *Geodesic packing in graphs*
(Manuel, Brešar, Klavžar, `arXiv:2210.15325v3`):

1. **Grid and diagonal grid carriers (`gridGraph`, `diagonalGrid`)**: $r$-dimensional grids
   $P_{d_1} \square \cdots \square P_{d_r}$ and diagonal grids
   $P_{d_1} \boxtimes \cdots \boxtimes P_{d_r}$ on `∀ i : Fin r, Fin (d i)`, spanning subgraph
   inclusion `gridGraph d ≤ diagonalGrid d`, Cartesian and diagonal edges (`IsCartesianEdge`,
   `IsDiagonalEdge`), Cartesian geodesics (`IsCartesianGeodesic`), connectedness, and the exact
   supremum metric formula (`dist_diagonalGrid`).
2. **Length of maximal geodesics (Lemma 4.1, `LLengthGeoDiaGrid`)**: for `2 ≤ r` and
   `∀ i, 2 ≤ d i`, every maximal geodesic `p` in `diagonalGrid d` satisfies
   `p.length + 1 ∈ Set.range d` (equivalently `p.support.length ∈ Set.range d`), with an attaining
   coordinate whose endpoints lie at `0` and `d i - 1`.
3. **Explicit axis walks and sharp repairs of Lemma 4.2 (`lem:explicit-path`)**: explicit
   Cartesian axis walks `diagonalGridAxisWalk`, the exact necessary and sufficient characterization
   `exists_isMaximalGeodesic_diagonalGrid_length_sub_one_iff` for opposite coordinate-`i` boundary
   vertices to admit a maximal geodesic of length `d i - 1`, and the two repaired sufficient
   criteria (`exists_isMaximalGeodesic_diagonalGrid_of_coord_eq` and
   `exists_isMaximalGeodesic_diagonalGrid_of_le`).
4. **Geodesic packing number of diagonal grids (Theorem 4.3, `TDiaGridPack`)**: exact evaluation
   `(diagonalGrid d).geodesicPackingNum = ∏ i ∈ Finset.univ.erase ⟨0, _⟩, d i` when `2 ≤ r`,
   `∀ i, 2 ≤ d i`, and `∀ i, d ⟨0, _⟩ ≤ d i`, via the shortest-maximal-geodesic upper bound and
   explicit vertex-disjoint fiber walks `diagonalGridFiberWalk`.
-/

public section

namespace Papers.arxiv_2210_15325

open SimpleGraph

/-! ### 1. Grid and Diagonal Grid Carriers, Edges, and Distance -/

section GridAndDiagonalGrid

/-- The $r$-dimensional Cartesian grid $P_{d_1} \square \cdots \square P_{d_r}$ on vertex set
`∀ i : Fin r, Fin (d i)`. -/
@[expose] def gridGraph {r : ℕ} (d : Fin r → ℕ) : SimpleGraph (∀ i, Fin (d i)) :=
  piBoxProd fun i ↦ pathGraph (d i)

/-- Definitional expansion of `gridGraph`. -/
theorem gridGraph_def {r : ℕ} (d : Fin r → ℕ) :
    gridGraph d = piBoxProd fun i ↦ pathGraph (d i) :=
  rfl

/-- Adjacency characterization for `gridGraph d`. -/
@[simp, grind =]
theorem gridGraph_adj {r : ℕ} {d : Fin r → ℕ} {u v : ∀ i, Fin (d i)} :
    (gridGraph d).Adj u v ↔
      ∃ i, (pathGraph (d i)).Adj (u i) (v i) ∧ ∀ j, j ≠ i → u j = v j := by
  rw [gridGraph_def, piBoxProd_adj]

/-- The $r$-dimensional diagonal grid $P_{d_1} \boxtimes \cdots \boxtimes P_{d_r}$ on vertex set
`∀ i : Fin r, Fin (d i)`. -/
@[expose] def diagonalGrid {r : ℕ} (d : Fin r → ℕ) : SimpleGraph (∀ i, Fin (d i)) where
  Adj u v := u ≠ v ∧ ∀ i, u i = v i ∨ (pathGraph (d i)).Adj (u i) (v i)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun i ↦ (h.2 i).imp Eq.symm (pathGraph (d i)).adj_symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `diagonalGrid`. -/
theorem diagonalGrid_def {r : ℕ} (d : Fin r → ℕ) (u v : ∀ i, Fin (d i)) :
    (diagonalGrid d).Adj u v ↔
      u ≠ v ∧ ∀ i, u i = v i ∨ (pathGraph (d i)).Adj (u i) (v i) :=
  Iff.rfl

/-- Adjacency characterization for `diagonalGrid d`. -/
@[simp, grind =]
theorem diagonalGrid_adj {r : ℕ} {d : Fin r → ℕ} {u v : ∀ i, Fin (d i)} :
    (diagonalGrid d).Adj u v ↔
      u ≠ v ∧ ∀ i, u i = v i ∨ (pathGraph (d i)).Adj (u i) (v i) :=
  Iff.rfl

/-- The $r$-dimensional grid `gridGraph d` is a spanning subgraph of the diagonal grid
`diagonalGrid d`. -/
theorem gridGraph_le_diagonalGrid {r : ℕ} (d : Fin r → ℕ) :
    gridGraph d ≤ diagonalGrid d := by
  intro u v huv
  rw [gridGraph_adj] at huv
  obtain ⟨i, hadj, heq⟩ := huv
  rw [diagonalGrid_adj]
  refine ⟨fun hequv ↦ (pathGraph (d i)).loopless.irrefl (u i) (hequv ▸ hadj), fun j ↦ ?_⟩
  by_cases hji : j = i
  · subst hji; exact Or.inr hadj
  · exact Or.inl (heq j hji)

/-- An edge `{u, v}` of `diagonalGrid d` is a **Cartesian edge** if it is already an edge of the
spanning subgraph `gridGraph d`. -/
def IsCartesianEdge {r : ℕ} (d : Fin r → ℕ) (u v : ∀ i, Fin (d i)) : Prop :=
  (gridGraph d).Adj u v

/-- Definitional characterization of `IsCartesianEdge`. -/
theorem isCartesianEdge_def {r : ℕ} (d : Fin r → ℕ) (u v : ∀ i, Fin (d i)) :
    IsCartesianEdge d u v ↔ (gridGraph d).Adj u v :=
  Iff.rfl

/-- Coordinate characterization of `IsCartesianEdge`. -/
theorem isCartesianEdge_iff {r : ℕ} {d : Fin r → ℕ} {u v : ∀ i, Fin (d i)} :
    IsCartesianEdge d u v ↔
      ∃ i, (pathGraph (d i)).Adj (u i) (v i) ∧ ∀ j, j ≠ i → u j = v j := by
  rw [isCartesianEdge_def, gridGraph_adj]

/-- Every Cartesian edge is an edge of `diagonalGrid d`. -/
theorem IsCartesianEdge.adj_diagonalGrid {r : ℕ} {d : Fin r → ℕ} {u v : ∀ i, Fin (d i)}
    (h : IsCartesianEdge d u v) : (diagonalGrid d).Adj u v :=
  gridGraph_le_diagonalGrid d h

/-- Symmetry of `IsCartesianEdge`. -/
theorem IsCartesianEdge.symm {r : ℕ} {d : Fin r → ℕ} {u v : ∀ i, Fin (d i)}
    (h : IsCartesianEdge d u v) : IsCartesianEdge d v u :=
  (gridGraph d).adj_symm h

/-- An edge `{u, v}` of `diagonalGrid d` is a **diagonal edge** if it is not a Cartesian edge.
-/
def IsDiagonalEdge {r : ℕ} (d : Fin r → ℕ) (u v : ∀ i, Fin (d i)) : Prop :=
  (diagonalGrid d).Adj u v ∧ ¬ (gridGraph d).Adj u v

/-- Definitional characterization of `IsDiagonalEdge`. -/
theorem isDiagonalEdge_def {r : ℕ} (d : Fin r → ℕ) (u v : ∀ i, Fin (d i)) :
    IsDiagonalEdge d u v ↔ (diagonalGrid d).Adj u v ∧ ¬ (gridGraph d).Adj u v :=
  Iff.rfl

/-- An edge of `diagonalGrid d` is diagonal if and only if its endpoints differ in at least two
coordinates. -/
theorem isDiagonalEdge_iff_exists_two_ne {r : ℕ} {d : Fin r → ℕ} {u v : ∀ i, Fin (d i)} :
    IsDiagonalEdge d u v ↔
      (diagonalGrid d).Adj u v ∧ ∃ i j, i ≠ j ∧ u i ≠ v i ∧ u j ≠ v j := by
  rw [isDiagonalEdge_def]
  refine ⟨fun ⟨hadj, hn⟩ ↦ ⟨hadj, ?_⟩, fun ⟨hadj, i, j, hij, hi, hj⟩ ↦ ⟨hadj, ?_⟩⟩
  · have hne : u ≠ v := (diagonalGrid_adj.mp hadj).1
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ v i := by
      by_contra h
      push Not at h
      exact hne (funext h)
    by_contra h
    push Not at h
    apply hn
    rw [gridGraph_adj]
    refine ⟨i, ?_, fun j hj ↦ ?_⟩
    · exact ((diagonalGrid_adj.mp hadj).2 i).resolve_left hi
    · by_contra hne_j
      exact hi (h j i hj hne_j)
  · intro hcart
    rw [gridGraph_adj] at hcart
    obtain ⟨k, -, heq⟩ := hcart
    by_cases hik : i = k
    · subst hik; exact hj (heq j hij.symm)
    · exact hi (heq i hik)

/-- Every edge of `diagonalGrid d` is either a Cartesian edge or a diagonal edge. -/
theorem isCartesianEdge_or_isDiagonalEdge_of_adj {r : ℕ} {d : Fin r → ℕ} {u v : ∀ i, Fin (d i)}
    (h : (diagonalGrid d).Adj u v) : IsCartesianEdge d u v ∨ IsDiagonalEdge d u v := by
  by_cases hc : (gridGraph d).Adj u v
  · exact Or.inl hc
  · exact Or.inr ⟨h, hc⟩

/-- A geodesic walk in `diagonalGrid d` is a **Cartesian geodesic** if every edge in its edge
list belongs to the spanning grid `gridGraph d`. -/
def IsCartesianGeodesic {r : ℕ} {d : Fin r → ℕ} {u v : ∀ i, Fin (d i)}
    (p : (diagonalGrid d).Walk u v) : Prop :=
  p.IsGeodesic ∧ ∀ e ∈ p.edges, e ∈ (gridGraph d).edgeSet

/-- Definitional characterization of `IsCartesianGeodesic`. -/
theorem isCartesianGeodesic_def {r : ℕ} {d : Fin r → ℕ} {u v : ∀ i, Fin (d i)}
    (p : (diagonalGrid d).Walk u v) :
    IsCartesianGeodesic p ↔ p.IsGeodesic ∧ ∀ e ∈ p.edges, e ∈ (gridGraph d).edgeSet :=
  Iff.rfl

/-- Characterization of `IsCartesianGeodesic`. -/
theorem isCartesianGeodesic_iff {r : ℕ} {d : Fin r → ℕ} {u v : ∀ i, Fin (d i)}
    (p : (diagonalGrid d).Walk u v) :
    IsCartesianGeodesic p ↔ p.IsGeodesic ∧ ∀ e ∈ p.edges, e ∈ (gridGraph d).edgeSet :=
  Iff.rfl

/-- Characterization of `IsCartesianGeodesic` in terms of `IsCartesianEdge`. -/
theorem isCartesianGeodesic_iff_forall_isCartesianEdge {r : ℕ} {d : Fin r → ℕ}
    {u v : ∀ i, Fin (d i)} (p : (diagonalGrid d).Walk u v) :
    IsCartesianGeodesic p ↔
      p.IsGeodesic ∧ ∀ a b, s(a, b) ∈ p.edges → IsCartesianEdge d a b := by
  rw [isCartesianGeodesic_def]
  refine ⟨fun ⟨hp, he⟩ ↦ ⟨hp, fun a b hab ↦ (mem_edgeSet (gridGraph d)).mp (he s(a, b) hab)⟩,
    fun ⟨hp, he⟩ ↦ ⟨hp, fun e hmem ↦ ?_⟩⟩
  induction e using Sym2.ind with
  | _ a b => exact (mem_edgeSet (gridGraph d)).mpr (he a b hmem)

/-- `gridGraph d` is connected whenever every factor has at least one vertex. -/
theorem connected_gridGraph {r : ℕ} {d : Fin r → ℕ} (hd : ∀ i, 1 ≤ d i) :
    (gridGraph d).Connected :=
  Connected.piBoxProd fun i ↦ connected_pathGraph.mpr (by have := hd i; omega)

private lemma eq_of_walk_length_eq_zero {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.length = 0) : u = v := by
  cases p with
  | nil => rfl
  | cons _ _ => simp at hp

private lemma exists_step_of_walk_length_le_succ {V : Type*} {G : SimpleGraph V}
    {u v : V} {k : ℕ} (p : G.Walk u v) (hp : p.length ≤ k + 1) :
    ∃ u' : V, ∃ p' : G.Walk u' v, (u = u' ∨ G.Adj u u') ∧ p'.length ≤ k := by
  cases p with
  | nil => exact ⟨u, .nil, Or.inl rfl, Nat.zero_le k⟩
  | cons hadj r =>
    simp only [Walk.length_cons] at hp
    exact ⟨_, r, Or.inr hadj, by omega⟩

private lemma exists_walk_diagonalGrid_of_le {r : ℕ} {d : Fin r → ℕ} :
    ∀ (k : ℕ) {x y : ∀ i, Fin (d i)} (q : ∀ i, (pathGraph (d i)).Walk (x i) (y i)),
      (∀ i, (q i).length ≤ k) → ∃ p : (diagonalGrid d).Walk x y, p.length ≤ k
  | 0, x, y, q, hk => by
    have hxy : x = y := funext fun i ↦
      eq_of_walk_length_eq_zero (q i) (Nat.eq_zero_of_le_zero (hk i))
    exact ⟨(Walk.nil : (diagonalGrid d).Walk x x).copy rfl hxy,
      by rw [Walk.length_copy, Walk.length_nil]⟩
  | k + 1, x, _, q, hk => by
    choose x' q' hstep using fun i ↦ exists_step_of_walk_length_le_succ (q i) (hk i)
    obtain ⟨p', hp'⟩ := exists_walk_diagonalGrid_of_le k q' fun i ↦ (hstep i).2
    by_cases hxx' : x = x'
    · exact ⟨p'.copy hxx'.symm rfl, by rw [Walk.length_copy]; exact hp'.trans (Nat.le_succ k)⟩
    · exact ⟨Walk.cons (diagonalGrid_adj.mpr ⟨hxx', fun i ↦ (hstep i).1⟩) p',
        by simp only [Walk.length_cons]; omega⟩

private lemma exists_coord_walk_of_diagonalGrid {r : ℕ} {d : Fin r → ℕ}
    {x y : ∀ i, Fin (d i)} (p : (diagonalGrid d).Walk x y) (i : Fin r) :
    ∃ q : (pathGraph (d i)).Walk (x i) (y i), q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨.nil, le_rfl⟩
  | cons huv _ ih =>
    obtain ⟨q', hq'⟩ := ih
    rcases (diagonalGrid_adj.mp huv).2 i with heq | hadj
    · exact ⟨q'.copy heq.symm rfl, by simp only [Walk.length_copy, Walk.length_cons]; omega⟩
    · exact ⟨Walk.cons hadj q', by simp only [Walk.length_cons]; omega⟩

/-- `diagonalGrid d` is connected whenever every factor has at least one vertex. -/
theorem connected_diagonalGrid {r : ℕ} {d : Fin r → ℕ} (hd : ∀ i, 1 ≤ d i) :
    (diagonalGrid d).Connected := by
  have hconn := connected_gridGraph hd
  have _ : Nonempty (∀ i, Fin (d i)) := hconn.nonempty
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨p⟩ := hconn u v
  exact ⟨p.map ({ toFun := id, map_rel' := fun h ↦ gridGraph_le_diagonalGrid d h } :
    gridGraph d →g diagonalGrid d)⟩

/-- Exact distance formula in `diagonalGrid d`: the distance equals the supremum of factor
distances. -/
theorem dist_diagonalGrid {r : ℕ} {d : Fin r → ℕ} (hd : ∀ i, 1 ≤ d i)
    (x y : ∀ i, Fin (d i)) :
    (diagonalGrid d).dist x y = ⨆ i, (pathGraph (d i)).dist (x i) (y i) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hxy : x = y := funext fun i ↦ Fin.elim0 i
    subst hxy
    simp
  · have _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    refine le_antisymm ?_ ?_
    · choose q hq using fun i ↦
        (connected_pathGraph.mpr (by have := hd i; omega) (x i) (y i)).exists_walk_length_eq_dist
      obtain ⟨p, hp⟩ := exists_walk_diagonalGrid_of_le
        (⨆ i, (pathGraph (d i)).dist (x i) (y i)) q fun i ↦
        (hq i).symm ▸ le_ciSup
          (Finite.bddAbove_range (fun j ↦ (pathGraph (d j)).dist (x j) (y j))) i
      exact (dist_le p).trans hp
    · refine ciSup_le fun i ↦ ?_
      obtain ⟨p, hp⟩ := (connected_diagonalGrid hd x y).exists_walk_length_eq_dist
      obtain ⟨q, hq⟩ := exists_coord_walk_of_diagonalGrid p i
      exact (dist_le q).trans (hq.trans hp.le)

/-- Exact distance formula in `diagonalGrid d` as a supremum of coordinate differences. -/
theorem dist_diagonalGrid_eq_iSup_natAbs {r : ℕ} {d : Fin r → ℕ} (hd : ∀ i, 1 ≤ d i)
    (x y : ∀ i, Fin (d i)) :
    (diagonalGrid d).dist x y = ⨆ i, Int.natAbs ((x i : ℤ) - (y i : ℤ)) := by
  rw [dist_diagonalGrid hd]
  simp_rw [dist_pathGraph]

/-- Each coordinate path distance bounds `(diagonalGrid d).dist x y` from below. -/
theorem dist_pathGraph_le_diagonalGrid_dist {r : ℕ} {d : Fin r → ℕ} (hd : ∀ i, 1 ≤ d i)
    (x y : ∀ i, Fin (d i)) (i : Fin r) :
    (pathGraph (d i)).dist (x i) (y i) ≤ (diagonalGrid d).dist x y := by
  rw [dist_diagonalGrid hd]
  exact le_ciSup (Finite.bddAbove_range (fun j ↦ (pathGraph (d j)).dist (x j) (y j))) i

/-- For nonempty `Fin r`, `(diagonalGrid d).dist x y ≤ k` iff every coordinate distance is at
most `k`. -/
theorem dist_diagonalGrid_le_iff {r : ℕ} (hr : 1 ≤ r) {d : Fin r → ℕ} (hd : ∀ i, 1 ≤ d i)
    {x y : ∀ i, Fin (d i)} {k : ℕ} :
    (diagonalGrid d).dist x y ≤ k ↔ ∀ i, (pathGraph (d i)).dist (x i) (y i) ≤ k := by
  have _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  rw [dist_diagonalGrid hd]
  exact ciSup_le_iff (Finite.bddAbove_range (fun j ↦ (pathGraph (d j)).dist (x j) (y j)))

/-- For nonempty `Fin r`, some coordinate realizes `(diagonalGrid d).dist x y`. -/
theorem exists_coord_dist_diagonalGrid_eq {r : ℕ} (hr : 1 ≤ r) {d : Fin r → ℕ}
    (hd : ∀ i, 1 ≤ d i) (x y : ∀ i, Fin (d i)) :
    ∃ i : Fin r, (diagonalGrid d).dist x y = (pathGraph (d i)).dist (x i) (y i) := by
  have _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ (pathGraph (d i)).dist (x i) (y i))
  exact ⟨i, by rw [dist_diagonalGrid hd, hi]⟩

end GridAndDiagonalGrid

/-! ### 2. Length of Maximal Geodesics (`LLengthGeoDiaGrid`) -/

section MaximalGeodesicLength

private lemma adj_diagonalGrid_update_left {r : ℕ} {d : Fin r → ℕ} (x : ∀ i, Fin (d i))
    (i : Fin r) {a : Fin (d i)} (hadj : (pathGraph (d i)).Adj a (x i)) :
    (diagonalGrid d).Adj (Function.update x i a) x := by
  rw [diagonalGrid_adj]
  refine ⟨fun heq ↦ ?_, fun j ↦ ?_⟩
  · have hxi : Function.update x i a i = x i := congrFun heq i
    rw [Function.update_self] at hxi
    exact (pathGraph (d i)).loopless.irrefl (x i) (hxi ▸ hadj)
  · by_cases hji : j = i
    · subst hji; right; simpa using hadj
    · left; simp [hji]

private lemma left_endpoint_zero_of_isMaximalGeodesic_le {r : ℕ} {d : Fin r → ℕ}
    (hd : ∀ i, 1 ≤ d i) {x y : ∀ i, Fin (d i)} {p : (diagonalGrid d).Walk x y}
    (hp : p.IsMaximalGeodesic) (i : Fin r)
    (hdist : (diagonalGrid d).dist x y = (pathGraph (d i)).dist (x i) (y i))
    (hle : (x i).val ≤ (y i).val) :
    (x i).val = 0 := by
  by_contra hx0
  have hfa := (Walk.isMaximalGeodesic_iff_forall_adj p).mp hp
  let a : Fin (d i) := ⟨(x i).val - 1, by have := (x i).isLt; omega⟩
  have hadj :=
    adj_diagonalGrid_update_left x i (a := a) (by rw [pathGraph_adj]; left; dsimp [a]; omega)
  have hle' := (dist_pathGraph_le_diagonalGrid_dist hd _ y i).trans (hfa.2.1 _ hadj)
  rw [hdist, dist_pathGraph, dist_pathGraph] at hle'
  simp only [Function.update_self, a] at hle'
  omega

private lemma right_endpoint_sub_one_of_isMaximalGeodesic_le {r : ℕ} {d : Fin r → ℕ}
    (hd : ∀ i, 1 ≤ d i) {x y : ∀ i, Fin (d i)} {p : (diagonalGrid d).Walk x y}
    (hp : p.IsMaximalGeodesic) (i : Fin r)
    (hdist : (diagonalGrid d).dist x y = (pathGraph (d i)).dist (x i) (y i))
    (hle : (x i).val ≤ (y i).val) :
    (y i).val = d i - 1 := by
  by_contra hy_ne
  have hlt : (y i).val + 1 < d i := by have := (y i).isLt; omega
  have hfa := (Walk.isMaximalGeodesic_iff_forall_adj p).mp hp
  let b : Fin (d i) := ⟨(y i).val + 1, hlt⟩
  have hadj :=
    (adj_diagonalGrid_update_left y i (a := b) (by rw [pathGraph_adj]; right; rfl)).symm
  have hle' := (dist_pathGraph_le_diagonalGrid_dist hd x _ i).trans (hfa.2.2 _ hadj)
  rw [hdist, dist_pathGraph, dist_pathGraph] at hle'
  simp only [Function.update_self, b] at hle'
  omega

private lemma endpoints_of_isMaximalGeodesic_of_coord_dist_eq {r : ℕ} {d : Fin r → ℕ}
    (hd : ∀ j, 1 ≤ d j) {x y : ∀ j, Fin (d j)} {p : (diagonalGrid d).Walk x y}
    (hp : p.IsMaximalGeodesic) {i : Fin r}
    (hdist : (diagonalGrid d).dist x y = (pathGraph (d i)).dist (x i) (y i)) :
    ((x i).val = 0 ∧ (y i).val = d i - 1) ∨ ((x i).val = d i - 1 ∧ (y i).val = 0) := by
  rcases le_total (x i).val (y i).val with hxy | hyx
  · exact Or.inl ⟨left_endpoint_zero_of_isMaximalGeodesic_le hd hp i hdist hxy,
      right_endpoint_sub_one_of_isMaximalGeodesic_le hd hp i hdist hxy⟩
  · have hdist_rev : (diagonalGrid d).dist y x = (pathGraph (d i)).dist (y i) (x i) := by
      rw [SimpleGraph.dist_comm, hdist, SimpleGraph.dist_comm]
    exact Or.inr ⟨right_endpoint_sub_one_of_isMaximalGeodesic_le hd hp.reverse i hdist_rev hyx,
      left_endpoint_zero_of_isMaximalGeodesic_le hd hp.reverse i hdist_rev hyx⟩

/-- Every maximal geodesic `p` in `diagonalGrid d` (with `1 ≤ r` and `∀ i, 2 ≤ d i`) realizes
the full length of some factor path `pathGraph (d i)` and has its endpoints at opposite boundary
coordinates `0` and `d i - 1` along `i`. -/
theorem exists_coord_of_isMaximalGeodesic_diagonalGrid {r : ℕ} (hr : 1 ≤ r) {d : Fin r → ℕ}
    (hd : ∀ i, 2 ≤ d i) {x y : ∀ i, Fin (d i)} {p : (diagonalGrid d).Walk x y}
    (hp : p.IsMaximalGeodesic) :
    ∃ i : Fin r, p.length + 1 = d i ∧
      (((x i).val = 0 ∧ (y i).val = d i - 1) ∨ ((x i).val = d i - 1 ∧ (y i).val = 0)) := by
  have hd1 : ∀ i, 1 ≤ d i := fun i ↦ le_trans (by omega) (hd i)
  obtain ⟨i, hdist⟩ := exists_coord_dist_diagonalGrid_eq hr hd1 x y
  have hlen : p.length = (diagonalGrid d).dist x y := Walk.isGeodesic_iff.mp hp.isGeodesic
  have hdi : 2 ≤ d i := hd i
  have hend := endpoints_of_isMaximalGeodesic_of_coord_dist_eq hd1 hp hdist
  have hpd : p.length = d i - 1 := by
    rw [hlen, hdist, dist_pathGraph]
    rcases hend with ⟨hx0, hyd⟩ | ⟨hxd, hy0⟩ <;> [rw [hx0, hyd]; rw [hxd, hy0]] <;> omega
  exact ⟨i, by omega, hend⟩

/-- **Lemma `LLengthGeoDiaGrid` (`main.tex:439–442`)**: in an $r$-dimensional diagonal grid
(`2 ≤ r`, `∀ i, 2 ≤ d i`), the vertex order `p.length + 1` of every maximal geodesic `p` belongs
to `{d i | i : Fin r}`. -/
theorem diagonalGrid_maxGeodesic_length_add_one_mem_range {r : ℕ} (hr : 2 ≤ r) {d : Fin r → ℕ}
    (hd : ∀ i, 2 ≤ d i) {x y : ∀ i, Fin (d i)} {p : (diagonalGrid d).Walk x y}
    (hp : p.IsMaximalGeodesic) :
    p.length + 1 ∈ Set.range d := by
  obtain ⟨i, hi, -⟩ := exists_coord_of_isMaximalGeodesic_diagonalGrid (by omega) hd hp
  exact ⟨i, hi.symm⟩

/-- Support-length formulation of Lemma `LLengthGeoDiaGrid`: `p.support.length ∈ Set.range d`. -/
theorem diagonalGrid_maxGeodesic_support_length_mem_range {r : ℕ} (hr : 2 ≤ r)
    {d : Fin r → ℕ} (hd : ∀ i, 2 ≤ d i) {x y : ∀ i, Fin (d i)} {p : (diagonalGrid d).Walk x y}
    (hp : p.IsMaximalGeodesic) :
    p.support.length ∈ Set.range d := by
  rw [Walk.length_support]
  exact diagonalGrid_maxGeodesic_length_add_one_mem_range hr hd hp

/-- If `i₀` minimizes `d`, then every maximal geodesic in `diagonalGrid d` has length at least
`d i₀ - 1`. -/
theorem length_ge_sub_one_of_isMaximalGeodesic_diagonalGrid {r : ℕ} {d : Fin r → ℕ}
    (hd : ∀ i, 2 ≤ d i) (i₀ : Fin r) (hmin : ∀ i, d i₀ ≤ d i)
    {x y : ∀ i, Fin (d i)} {p : (diagonalGrid d).Walk x y} (hp : p.IsMaximalGeodesic) :
    d i₀ - 1 ≤ p.length := by
  have hr : 1 ≤ r := Fin.pos_iff_nonempty.mpr ⟨i₀⟩
  obtain ⟨i, hi, -⟩ := exists_coord_of_isMaximalGeodesic_diagonalGrid hr hd hp
  have hle := hmin i
  omega

end MaximalGeodesicLength

/-! ### 3. Explicit Axis Walks and Sharp Boundary Geodesic Characterizations -/

section ExplicitAxisWalks

/-- Coordinate-`i` step sequence across `pathGraph (d i)` starting from base tuple `v`, moving
coordinate `i` from `0` to `d i - 1` while fixing all coordinates `j ≠ i`. -/
def diagonalGridAxisSeq {r : ℕ} (d : Fin r → ℕ) (hd : ∀ j, 1 ≤ d j)
    (v : ∀ j, Fin (d j)) (i : Fin r) (k : Fin (d i - 1 + 1)) (j : Fin r) : Fin (d j) :=
  Function.update v i ⟨k.val, by have := k.isLt; have := hd i; omega⟩ j

/-- Definitional expansion of `diagonalGridAxisSeq`. -/
theorem diagonalGridAxisSeq_def {r : ℕ} (d : Fin r → ℕ) (hd : ∀ j, 1 ≤ d j)
    (v : ∀ j, Fin (d j)) (i : Fin r) (k : Fin (d i - 1 + 1)) (j : Fin r) :
    diagonalGridAxisSeq d hd v i k j =
      Function.update v i ⟨k.val, by have := k.isLt; have := hd i; omega⟩ j := by
  rfl

/-- At coordinate `i`, `diagonalGridAxisSeq` has value `k.val`. -/
@[simp]
theorem diagonalGridAxisSeq_apply_self {r : ℕ} (d : Fin r → ℕ) (hd : ∀ j, 1 ≤ d j)
    (v : ∀ j, Fin (d j)) (i : Fin r) (k : Fin (d i - 1 + 1)) :
    (diagonalGridAxisSeq d hd v i k i).val = k.val := by
  simp [diagonalGridAxisSeq_def]

/-- At any coordinate `j ≠ i`, `diagonalGridAxisSeq` agrees with `v j`. -/
@[simp]
theorem diagonalGridAxisSeq_apply_ne {r : ℕ} (d : Fin r → ℕ) (hd : ∀ j, 1 ≤ d j)
    (v : ∀ j, Fin (d j)) (i : Fin r) (k : Fin (d i - 1 + 1)) {j : Fin r} (hj : j ≠ i) :
    diagonalGridAxisSeq d hd v i k j = v j := by
  simp [diagonalGridAxisSeq_def, hj]

/-- At step `0`, `diagonalGridAxisSeq` sets coordinate `i` to `0` and leaves all other
coordinates equal to `v`. -/
@[simp]
theorem diagonalGridAxisSeq_zero {r : ℕ} (d : Fin r → ℕ) (hd : ∀ j, 1 ≤ d j)
    (v : ∀ j, Fin (d j)) (i : Fin r) :
    diagonalGridAxisSeq d hd v i 0 =
      Function.update v i ⟨0, Nat.pos_of_ne_zero (by have := hd i; omega)⟩ := by
  funext j
  by_cases hji : j = i
  · subst hji; simp [diagonalGridAxisSeq_def]
  · simp [hji]

/-- At step `d i - 1`, `diagonalGridAxisSeq` sets coordinate `i` to `d i - 1`. -/
@[simp]
theorem diagonalGridAxisSeq_last {r : ℕ} (d : Fin r → ℕ) (hd : ∀ j, 1 ≤ d j)
    (v : ∀ j, Fin (d j)) (i : Fin r) :
    diagonalGridAxisSeq d hd v i (Fin.last (d i - 1)) =
      Function.update v i
        ⟨d i - 1, Nat.sub_lt (Nat.pos_of_ne_zero (by have := hd i; omega)) zero_lt_one⟩ := by
  funext j
  by_cases hji : j = i
  · subst hji; simp [diagonalGridAxisSeq_def]
  · simp [hji]

/-- Consecutive vertices of `diagonalGridAxisSeq` are adjacent in `gridGraph d`. -/
theorem adj_gridGraph_diagonalGridAxisSeq_succ {r : ℕ} (d : Fin r → ℕ) (hd : ∀ j, 1 ≤ d j)
    (v : ∀ j, Fin (d j)) (i : Fin r) (k : Fin (d i - 1)) :
    (gridGraph d).Adj (diagonalGridAxisSeq d hd v i k.castSucc)
      (diagonalGridAxisSeq d hd v i k.succ) := by
  rw [gridGraph_adj]
  refine ⟨i, ?_, fun j hj ↦ ?_⟩
  · rw [pathGraph_adj]; left
    simp [diagonalGridAxisSeq_def]
  · simp [hj]

/-- Consecutive vertices of `diagonalGridAxisSeq` are adjacent in `diagonalGrid d`. -/
theorem adj_diagonalGrid_diagonalGridAxisSeq_succ {r : ℕ} (d : Fin r → ℕ) (hd : ∀ j, 1 ≤ d j)
    (v : ∀ j, Fin (d j)) (i : Fin r) (k : Fin (d i - 1)) :
    (diagonalGrid d).Adj (diagonalGridAxisSeq d hd v i k.castSucc)
      (diagonalGridAxisSeq d hd v i k.succ) :=
  gridGraph_le_diagonalGrid d (adj_gridGraph_diagonalGridAxisSeq_succ d hd v i k)

private lemma update_eq_of_coord_eq {r : ℕ} {d : Fin r → ℕ} {x y : ∀ j, Fin (d j)}
    (i : Fin r) {a : Fin (d i)} (ha : a = y i) (heq : ∀ j, j ≠ i → x j = y j) :
    Function.update x i a = y := by
  funext j
  by_cases hji : j = i
  · subst hji; simp [ha]
  · simp [hji, heq j hji]

/-- Explicit coordinate-`i` Cartesian walk in `diagonalGrid d` from `x` to `y` when
`(x i).val = 0`, `(y i).val = d i - 1`, and `∀ j ≠ i, x j = y j`. -/
def diagonalGridAxisWalk {r : ℕ} {d : Fin r → ℕ} (hd : ∀ j, 1 ≤ d j)
    {x y : ∀ j, Fin (d j)} (i : Fin r) (hx : (x i).val = 0) (hy : (y i).val = d i - 1)
    (heq : ∀ j, j ≠ i → x j = y j) : (diagonalGrid d).Walk x y :=
  (walkOfStepSeq (diagonalGridAxisSeq d hd x i)
    (adj_diagonalGrid_diagonalGridAxisSeq_succ d hd x i)).copy
    (by
      rw [diagonalGridAxisSeq_zero]
      exact update_eq_of_coord_eq i (Fin.ext hx.symm) fun _ _ ↦ rfl)
    (by
      rw [diagonalGridAxisSeq_last]
      exact update_eq_of_coord_eq i (Fin.ext hy.symm) heq)

/-- `diagonalGridAxisWalk` has exact length `d i - 1`. -/
@[simp]
theorem length_diagonalGridAxisWalk {r : ℕ} {d : Fin r → ℕ} (hd : ∀ j, 1 ≤ d j)
    {x y : ∀ j, Fin (d j)} (i : Fin r) (hx : (x i).val = 0) (hy : (y i).val = d i - 1)
    (heq : ∀ j, j ≠ i → x j = y j) :
    (diagonalGridAxisWalk hd i hx hy heq).length = d i - 1 := by
  simp [diagonalGridAxisWalk]

/-- The `k`-th vertex along `diagonalGridAxisWalk` (for `k ≤ d i - 1`) agrees with
`diagonalGridAxisSeq d hd x i ⟨k, _⟩`. -/
theorem getVert_diagonalGridAxisWalk {r : ℕ} {d : Fin r → ℕ} (hd : ∀ j, 1 ≤ d j)
    {x y : ∀ j, Fin (d j)} (i : Fin r) (hx : (x i).val = 0) (hy : (y i).val = d i - 1)
    (heq : ∀ j, j ≠ i → x j = y j) {k : ℕ} (hk : k ≤ d i - 1) :
    (diagonalGridAxisWalk hd i hx hy heq).getVert k =
      diagonalGridAxisSeq d hd x i ⟨k, Nat.lt_succ_of_le hk⟩ := by
  simp [diagonalGridAxisWalk, getVert_walkOfStepSeq _ _ k hk]

/-- Every vertex in the support of `diagonalGridAxisWalk` agrees with `x` on all coordinates
`j ≠ i`. -/
theorem mem_support_diagonalGridAxisWalk_eq {r : ℕ} {d : Fin r → ℕ} (hd : ∀ j, 1 ≤ d j)
    {x y : ∀ j, Fin (d j)} (i : Fin r) (hx : (x i).val = 0) (hy : (y i).val = d i - 1)
    (heq : ∀ j, j ≠ i → x j = y j) {w : ∀ j, Fin (d j)}
    (hw : w ∈ (diagonalGridAxisWalk hd i hx hy heq).support) {j : Fin r} (hj : j ≠ i) :
    w j = x j := by
  rw [Walk.mem_support_iff_exists_getVert] at hw
  obtain ⟨k, hwk, hk⟩ := hw
  rw [length_diagonalGridAxisWalk] at hk
  rw [← hwk, getVert_diagonalGridAxisWalk hd i hx hy heq hk]
  exact diagonalGridAxisSeq_apply_ne d hd x i _ hj

private lemma walkOfStepSeq_edges_mem_gridGraph {r : ℕ} {d : Fin r → ℕ} :
    ∀ {m : ℕ} (f : Fin (m + 1) → (∀ j, Fin (d j)))
      (hf : ∀ k : Fin m, (gridGraph d).Adj (f k.castSucc) (f k.succ)),
      ∀ e ∈ (walkOfStepSeq f (fun k ↦ gridGraph_le_diagonalGrid d (hf k))).edges,
        e ∈ (gridGraph d).edgeSet
  | 0, _, _, _, he => by simp [walkOfStepSeq] at he
  | _ + 1, f, hf, e, he => by
    simp only [walkOfStepSeq, Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact (mem_edgeSet (gridGraph d)).mpr (Fin.castSucc_zero (n := _ + 1) ▸ hf 0)
    · exact walkOfStepSeq_edges_mem_gridGraph (fun k ↦ f k.succ) (fun k ↦ hf k.succ) e he

/-- `diagonalGridAxisWalk` is a Cartesian geodesic in `diagonalGrid d`. -/
theorem isCartesianGeodesic_diagonalGridAxisWalk {r : ℕ} {d : Fin r → ℕ} (hd : ∀ j, 1 ≤ d j)
    {x y : ∀ j, Fin (d j)} (i : Fin r) (hx : (x i).val = 0) (hy : (y i).val = d i - 1)
    (heq : ∀ j, j ≠ i → x j = y j) :
    IsCartesianGeodesic (diagonalGridAxisWalk hd i hx hy heq) := by
  rw [isCartesianGeodesic_def]
  refine ⟨?_, ?_⟩
  · rw [Walk.isGeodesic_iff]
    have hdist_eq : (diagonalGrid d).dist x y = d i - 1 := by
      have hr : 1 ≤ r := Fin.pos_iff_nonempty.mpr ⟨i⟩
      refine le_antisymm ?_ ?_
      · rw [dist_diagonalGrid_le_iff hr hd]
        intro j
        by_cases hji : j = i
        · subst hji; rw [dist_pathGraph, hx, hy]; omega
        · rw [heq j hji, SimpleGraph.dist_self]; omega
      · have hle := dist_pathGraph_le_diagonalGrid_dist hd x y i
        rw [dist_pathGraph, hx, hy] at hle
        omega
    rw [length_diagonalGridAxisWalk, hdist_eq]
  · intro e he
    have he' :
        e ∈ (walkOfStepSeq (diagonalGridAxisSeq d hd x i)
          (adj_diagonalGrid_diagonalGridAxisSeq_succ d hd x i)).edges := by
      simpa [diagonalGridAxisWalk, Walk.edges_copy] using he
    exact walkOfStepSeq_edges_mem_gridGraph (diagonalGridAxisSeq d hd x i)
      (adj_gridGraph_diagonalGridAxisSeq_succ d hd x i) e he'

private lemma dist_pathGraph_adj_le_of_boundary_cond {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    {a a' b : Fin n} (hadj : a' = a ∨ (pathGraph n).Adj a' a)
    (hcond : (pathGraph n).dist a b < m - 1 ∨
      ((pathGraph n).dist a b = m - 1 ∧
        ((a.val = 0 ∧ b.val = n - 1) ∨ (a.val = n - 1 ∧ b.val = 0)))) :
    (pathGraph n).dist a' b ≤ m - 1 := by
  rcases hadj with rfl | hadj
  · rcases hcond with hlt | ⟨heq, -⟩ <;> omega
  · rw [pathGraph_adj] at hadj
    rw [dist_pathGraph] at hcond ⊢
    rcases hcond with hlt | ⟨heq, ⟨ha0, hbn⟩ | ⟨han, hb0⟩⟩
    · omega
    · have ha' : a'.val = 1 := by omega
      rw [ha', hbn]
      omega
    · have ha' : a'.val = n - 2 := by have := a'.isLt; omega
      rw [ha', hb0]
      omega

/-- **Sharp characterization of maximal geodesics of length `d i - 1` between opposite boundary
slices (`lem:explicit-path` iff repair)**: given `∀ j, 2 ≤ d j`, `(x i).val = 0`, and
`(y i).val = d i - 1`, a maximal `x, y`-geodesic of length `d i - 1` exists in `diagonalGrid d`
if and only if every coordinate `j` satisfies either `(pathGraph (d j)).dist (x j) (y j) < d i - 1`
or `(pathGraph (d j)).dist (x j) (y j) = d i - 1` with `x j` and `y j` at opposite endpoints `0`
and `d j - 1`. -/
theorem exists_isMaximalGeodesic_diagonalGrid_length_sub_one_iff
    {r : ℕ} {d : Fin r → ℕ} (hd : ∀ j, 2 ≤ d j) {x y : ∀ j, Fin (d j)}
    (i : Fin r) (hx : (x i).val = 0) (hy : (y i).val = d i - 1) :
    (∃ p : (diagonalGrid d).Walk x y, p.IsMaximalGeodesic ∧ p.length = d i - 1) ↔
      ∀ j : Fin r,
        (pathGraph (d j)).dist (x j) (y j) < d i - 1 ∨
          ((pathGraph (d j)).dist (x j) (y j) = d i - 1 ∧
            (((x j).val = 0 ∧ (y j).val = d j - 1) ∨
              ((x j).val = d j - 1 ∧ (y j).val = 0))) := by
  have hd1 : ∀ j, 1 ≤ d j := fun j ↦ le_trans (by omega) (hd j)
  have hr : 1 ≤ r := Fin.pos_iff_nonempty.mpr ⟨i⟩
  refine ⟨fun ⟨p, hp, hplen⟩ j ↦ ?_, fun hcond ↦ ?_⟩
  · have hdist_xy : (diagonalGrid d).dist x y = d i - 1 := by
      rw [← Walk.isGeodesic_iff.mp hp.isGeodesic, hplen]
    have hle_j : (pathGraph (d j)).dist (x j) (y j) ≤ d i - 1 :=
      hdist_xy ▸ dist_pathGraph_le_diagonalGrid_dist hd1 x y j
    rcases lt_or_eq_of_le hle_j with hlt | heq_j
    · exact Or.inl hlt
    · exact Or.inr ⟨heq_j, endpoints_of_isMaximalGeodesic_of_coord_dist_eq hd1 hp
        (hdist_xy.trans heq_j.symm)⟩
  · have hle_all : ∀ j, (pathGraph (d j)).dist (x j) (y j) ≤ d i - 1 := fun j ↦ by
      rcases hcond j with hlt | ⟨heq, -⟩ <;> omega
    have hdist_i : (pathGraph (d i)).dist (x i) (y i) = d i - 1 := by
      rw [dist_pathGraph, hx, hy]; omega
    have hdist_xy : (diagonalGrid d).dist x y = d i - 1 := by
      refine le_antisymm ((dist_diagonalGrid_le_iff hr hd1).mpr hle_all) ?_
      exact hdist_i ▸ dist_pathGraph_le_diagonalGrid_dist hd1 x y i
    choose q hq_len using fun j ↦
      (connected_pathGraph.mpr (by have := hd1 j; omega) (x j) (y j)).exists_walk_length_eq_dist
    obtain ⟨p', hp_len⟩ := exists_walk_diagonalGrid_of_le (d i - 1) q fun j ↦
      (hq_len j).symm ▸ hle_all j
    have hp_ge : d i - 1 ≤ p'.length := hdist_xy ▸ dist_le p'
    have hp_eq : p'.length = d i - 1 := le_antisymm hp_len hp_ge
    refine ⟨p', ?_, hp_eq⟩
    rw [Walk.isMaximalGeodesic_iff_forall_adj]
    refine ⟨Walk.isGeodesic_iff.mpr (hp_eq.trans hdist_xy.symm), fun x' hx' ↦ ?_, fun y' hy' ↦ ?_⟩
    · rw [hdist_xy, dist_diagonalGrid_le_iff hr hd1]
      intro j
      exact dist_pathGraph_adj_le_of_boundary_cond (hd j) (hd i)
        ((diagonalGrid_adj.mp hx').2 j) (hcond j)
    · rw [hdist_xy, dist_diagonalGrid_le_iff hr hd1]
      intro j
      have hsym : y' j = y j ∨ (pathGraph (d j)).Adj (y' j) (y j) :=
        ((diagonalGrid_adj.mp hy').2 j).imp Eq.symm (pathGraph (d j)).adj_symm
      have hcond_sym : (pathGraph (d j)).dist (y j) (x j) < d i - 1 ∨
          ((pathGraph (d j)).dist (y j) (x j) = d i - 1 ∧
            (((y j).val = 0 ∧ (x j).val = d j - 1) ∨
              ((y j).val = d j - 1 ∧ (x j).val = 0))) := by
        rw [SimpleGraph.dist_comm]
        rcases hcond j with hlt | ⟨heq, h1 | h2⟩
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, Or.inr ⟨h1.2, h1.1⟩⟩
        · exact Or.inr ⟨heq, Or.inl ⟨h2.2, h2.1⟩⟩
      rw [SimpleGraph.dist_comm]
      exact dist_pathGraph_adj_le_of_boundary_cond (hd j) (hd i) hsym hcond_sym

/-- `diagonalGridAxisWalk` is a maximal geodesic in `diagonalGrid d` whenever `∀ j, 2 ≤ d j`. -/
theorem isMaximalGeodesic_diagonalGridAxisWalk {r : ℕ} {d : Fin r → ℕ} (hd : ∀ j, 2 ≤ d j)
    {x y : ∀ j, Fin (d j)} (i : Fin r) (hx : (x i).val = 0) (hy : (y i).val = d i - 1)
    (heq : ∀ j, j ≠ i → x j = y j) :
    (diagonalGridAxisWalk (fun j ↦ le_trans (by omega) (hd j)) i hx hy heq).IsMaximalGeodesic := by
  have hd1 : ∀ j, 1 ≤ d j := fun j ↦ le_trans (by omega) (hd j)
  have hr : 1 ≤ r := Fin.pos_iff_nonempty.mpr ⟨i⟩
  have hcart := isCartesianGeodesic_diagonalGridAxisWalk hd1 i hx hy heq
  rw [Walk.isMaximalGeodesic_iff_forall_adj]
  have hdist_xy : (diagonalGrid d).dist x y = d i - 1 := by
    rw [← Walk.isGeodesic_iff.mp hcart.1, length_diagonalGridAxisWalk]
  refine ⟨hcart.1, fun x' hx' ↦ ?_, fun y' hy' ↦ ?_⟩
  · rw [hdist_xy, dist_diagonalGrid_le_iff hr hd1]
    intro j
    by_cases hji : j = i
    · subst hji
      exact dist_pathGraph_adj_le_of_boundary_cond (hd j) (hd j) ((diagonalGrid_adj.mp hx').2 j)
        (Or.inr ⟨by rw [dist_pathGraph, hx, hy]; omega, Or.inl ⟨hx, hy⟩⟩)
    · have hdi : 2 ≤ d i := hd i
      exact dist_pathGraph_adj_le_of_boundary_cond (hd j) (hd i) ((diagonalGrid_adj.mp hx').2 j)
        (Or.inl (by rw [heq j hji, SimpleGraph.dist_self]; omega))
  · rw [hdist_xy, dist_diagonalGrid_le_iff hr hd1]
    intro j
    have hsym : y' j = y j ∨ (pathGraph (d j)).Adj (y' j) (y j) :=
      ((diagonalGrid_adj.mp hy').2 j).imp Eq.symm (pathGraph (d j)).adj_symm
    rw [SimpleGraph.dist_comm]
    by_cases hji : j = i
    · subst hji
      exact dist_pathGraph_adj_le_of_boundary_cond (hd j) (hd j) hsym
        (Or.inr ⟨by rw [dist_pathGraph, hx, hy]; omega, Or.inr ⟨hy, hx⟩⟩)
    · have hdi : 2 ≤ d i := hd i
      exact dist_pathGraph_adj_le_of_boundary_cond (hd j) (hd i) hsym
        (Or.inl (by rw [heq j hji, SimpleGraph.dist_self]; omega))

/-- **Repair 1 of `lem:explicit-path`**: if `(x i).val = 0`, `(y i).val = d i - 1`, and
`∀ j ≠ i, x j = y j`, then there exists a maximal `x, y`-geodesic of length `d i - 1`. -/
theorem exists_isMaximalGeodesic_diagonalGrid_of_coord_eq {r : ℕ} {d : Fin r → ℕ}
    (hd : ∀ j, 2 ≤ d j) {x y : ∀ j, Fin (d j)} (i : Fin r) (hx : (x i).val = 0)
    (hy : (y i).val = d i - 1) (heq : ∀ j, j ≠ i → x j = y j) :
    ∃ p : (diagonalGrid d).Walk x y, p.IsMaximalGeodesic ∧ p.length = d i - 1 :=
  ⟨diagonalGridAxisWalk (fun j ↦ le_trans (by omega) (hd j)) i hx hy heq,
    isMaximalGeodesic_diagonalGridAxisWalk hd i hx hy heq,
    length_diagonalGridAxisWalk _ i hx hy heq⟩

/-- **Repair 2 of `lem:explicit-path`**: if `(x i).val = 0`, `(y i).val = d i - 1`, and
`∀ j, d j ≤ d i` (so `d i` is a longest factor), then there exists a maximal `x, y`-geodesic of
length `d i - 1`. -/
theorem exists_isMaximalGeodesic_diagonalGrid_of_le {r : ℕ} {d : Fin r → ℕ}
    (hd : ∀ j, 2 ≤ d j) {x y : ∀ j, Fin (d j)} (i : Fin r) (hx : (x i).val = 0)
    (hy : (y i).val = d i - 1) (hmax : ∀ j, d j ≤ d i) :
    ∃ p : (diagonalGrid d).Walk x y, p.IsMaximalGeodesic ∧ p.length = d i - 1 := by
  rw [exists_isMaximalGeodesic_diagonalGrid_length_sub_one_iff hd i hx hy]
  intro j
  have hdj : 2 ≤ d j := hd j
  have hdi : 2 ≤ d i := hd i
  have hle_j : d j ≤ d i := hmax j
  have hxj := (x j).isLt
  have hyj := (y j).isLt
  have hdist_le : (pathGraph (d j)).dist (x j) (y j) ≤ d i - 1 := by
    rw [dist_pathGraph]; omega
  rcases lt_or_eq_of_le hdist_le with hlt | heq
  · exact Or.inl hlt
  · right
    refine ⟨heq, ?_⟩
    rw [dist_pathGraph] at heq
    omega

end ExplicitAxisWalks

/-! ### 4. Geodesic Packing Number of Diagonal Grids (`TDiaGridPack`) -/

section DiagonalGridPacking

/-- Canonical fiber walk along coordinate `i₀` starting at `v` with `(v.1 i₀).val = 0` and
ending at `Function.update v.1 i₀ ⟨d i₀ - 1, _⟩`. -/
def diagonalGridFiberWalk {r : ℕ} (d : Fin r → ℕ) (hd : ∀ i, 1 ≤ d i) (i₀ : Fin r)
    (v : {f : ∀ i, Fin (d i) // (f i₀).val = 0}) :
    (diagonalGrid d).Walk v.1
      (Function.update v.1 i₀
        ⟨d i₀ - 1, Nat.sub_lt (Nat.pos_of_ne_zero (by have := hd i₀; omega)) zero_lt_one⟩) :=
  diagonalGridAxisWalk hd i₀ v.2 (by simp) fun j hj ↦ (Function.update_of_ne hj _ _).symm

/-- `diagonalGridFiberWalk` has exact length `d i₀ - 1`. -/
@[simp]
theorem length_diagonalGridFiberWalk {r : ℕ} (d : Fin r → ℕ) (hd : ∀ i, 1 ≤ d i) (i₀ : Fin r)
    (v : {f : ∀ i, Fin (d i) // (f i₀).val = 0}) :
    (diagonalGridFiberWalk d hd i₀ v).length = d i₀ - 1 :=
  length_diagonalGridAxisWalk hd i₀ v.2 (by simp) _

/-- Every `diagonalGridFiberWalk` is a maximal geodesic when `∀ i, 2 ≤ d i`. -/
theorem isMaximalGeodesic_diagonalGridFiberWalk {r : ℕ} (d : Fin r → ℕ) (hd : ∀ i, 2 ≤ d i)
    (i₀ : Fin r) (v : {f : ∀ i, Fin (d i) // (f i₀).val = 0}) :
    (diagonalGridFiberWalk d (fun i ↦ le_trans (by omega) (hd i)) i₀ v).IsMaximalGeodesic :=
  isMaximalGeodesic_diagonalGridAxisWalk hd i₀ v.2 (by simp) _

/-- Every vertex in the support of `diagonalGridFiberWalk` agrees with `v.1` on all coordinates
`j ≠ i₀`. -/
theorem mem_support_diagonalGridFiberWalk_eq {r : ℕ} (d : Fin r → ℕ) (hd : ∀ i, 1 ≤ d i)
    (i₀ : Fin r) (v : {f : ∀ i, Fin (d i) // (f i₀).val = 0}) {w : ∀ i, Fin (d i)}
    (hw : w ∈ (diagonalGridFiberWalk d hd i₀ v).support) {j : Fin r} (hj : j ≠ i₀) :
    w j = v.1 j :=
  mem_support_diagonalGridAxisWalk_eq hd i₀ v.2 (by simp) _ hw hj

/-- Distinct fiber walks are vertex-disjoint. -/
theorem disjoint_support_diagonalGridFiberWalk {r : ℕ} (d : Fin r → ℕ) (hd : ∀ i, 1 ≤ d i)
    (i₀ : Fin r) {v₁ v₂ : {f : ∀ i, Fin (d i) // (f i₀).val = 0}} (hne : v₁ ≠ v₂)
    {w : ∀ i, Fin (d i)} (hw₁ : w ∈ (diagonalGridFiberWalk d hd i₀ v₁).support)
    (hw₂ : w ∈ (diagonalGridFiberWalk d hd i₀ v₂).support) : False := by
  have hne_fun : v₁.1 ≠ v₂.1 := fun h ↦ hne (Subtype.ext h)
  obtain ⟨j, hj⟩ : ∃ j, v₁.1 j ≠ v₂.1 j := by
    by_contra h
    push Not at h
    exact hne_fun (funext h)
  have hji : j ≠ i₀ := fun h ↦ by
    subst h
    exact hj (Fin.ext (v₁.2.trans v₂.2.symm))
  exact hj ((mem_support_diagonalGridFiberWalk_eq d hd i₀ v₁ hw₁ hji).symm.trans
    (mem_support_diagonalGridFiberWalk_eq d hd i₀ v₂ hw₂ hji))

private def fiberEquiv {r : ℕ} (d : Fin r → ℕ) (hd : ∀ i, 1 ≤ d i) (i₀ : Fin r) :
    {f : ∀ i : Fin r, Fin (d i) // (f i₀).val = 0} ≃
      (∀ j : {j : Fin r // j ≠ i₀}, Fin (d j.1)) where
  toFun f j := f.1 j.1
  invFun g :=
    ⟨fun i ↦ if h : i = i₀ then ⟨0, Nat.pos_of_ne_zero (by have := hd i; omega)⟩ else g ⟨i, h⟩,
      by simp⟩
  left_inv f := Subtype.ext <| funext fun i ↦ by
    by_cases h : i = i₀
    · subst h; simp only [dite_true]; exact Fin.ext f.2.symm
    · simp [h]
  right_inv g := funext fun ⟨j, hj⟩ ↦ by simp [hj]

private lemma card_fiber_eq_prod_erase {r : ℕ} (d : Fin r → ℕ) (hd : ∀ i, 1 ≤ d i) (i₀ : Fin r) :
    Fintype.card {f : ∀ i : Fin r, Fin (d i) // (f i₀).val = 0} =
      ∏ i ∈ Finset.univ.erase i₀, d i := by
  rw [Fintype.card_congr (fiberEquiv d hd i₀), Fintype.card_pi]
  simp_rw [Fintype.card_fin]
  exact (Finset.prod_subtype (Finset.univ.erase i₀) (fun _ ↦ by simp) d).symm

/-- Coordinate-general form of Theorem `TDiaGridPack`: if `i₀` minimizes `d` and `∀ i, 2 ≤ d i`,
then `(diagonalGrid d).geodesicPackingNum = ∏ i ∈ Finset.univ.erase i₀, d i`. -/
theorem geodesicPackingNum_diagonalGrid_of_min {r : ℕ} (d : Fin r → ℕ) (hd : ∀ i, 2 ≤ d i)
    (i₀ : Fin r) (hmin : ∀ i, d i₀ ≤ d i) :
    (diagonalGrid d).geodesicPackingNum = ∏ i ∈ Finset.univ.erase i₀, d i := by
  classical
  have hd1 : ∀ i, 1 ≤ d i := fun i ↦ le_trans (by omega) (hd i)
  refine le_antisymm ?_ ?_
  · have hle := geodesicPackingNum_le_card_div_of_forall_length (G := diagonalGrid d)
      (d := d i₀ - 1) fun _ _ p hp ↦
      length_ge_sub_one_of_isMaximalGeodesic_diagonalGrid hd i₀ hmin hp
    have hdi0 : 2 ≤ d i₀ := hd i₀
    have hcard : Fintype.card (∀ i, Fin (d i)) = d i₀ * ∏ i ∈ Finset.univ.erase i₀, d i := by
      rw [Fintype.card_pi]
      simp_rw [Fintype.card_fin]
      exact (Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i₀)).symm
    have hsub : d i₀ - 1 + 1 = d i₀ := by omega
    rw [hcard, hsub, Nat.mul_div_right _ (by omega)] at hle
    exact hle
  · let endPt :=
      fun v : {f : ∀ i, Fin (d i) // (f i₀).val = 0} ↦
        Function.update v.1 i₀
          ⟨d i₀ - 1, Nat.sub_lt (Nat.pos_of_ne_zero (by have := hd1 i₀; omega)) zero_lt_one⟩
    let walkFn :
        {f : ∀ i, Fin (d i) // (f i₀).val = 0} →
          Σ u w : ∀ i, Fin (d i), (diagonalGrid d).Walk u w :=
      fun v ↦ ⟨v.1, endPt v, diagonalGridFiberWalk d hd1 i₀ v⟩
    have hinj : Function.Injective walkFn := fun v₁ v₂ h ↦
      Subtype.ext (congrArg Sigma.fst h)
    let ℱ := Finset.univ.image walkFn
    have hpack : (diagonalGrid d).IsGeodesicPacking (ℱ : Set _) := by
      refine ⟨?_, ?_⟩
      · intro p hp
        simp only [ℱ, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hp
        obtain ⟨v, rfl⟩ := hp
        exact isMaximalGeodesic_diagonalGridFiberWalk d hd i₀ v
      · intro p hp q hq hpq w hwp hwq
        simp only [ℱ, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hp hq
        obtain ⟨v₁, rfl⟩ := hp
        obtain ⟨v₂, rfl⟩ := hq
        exact disjoint_support_diagonalGridFiberWalk d hd1 i₀
          (fun h ↦ hpq (congrArg walkFn h)) hwp hwq
    have hcard : ℱ.card = ∏ i ∈ Finset.univ.erase i₀, d i := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
        card_fiber_eq_prod_erase d hd1 i₀]
    exact hcard ▸ (diagonalGrid d).card_le_geodesicPackingNum hpack

/-- **Theorem `TDiaGridPack` (`main.tex:464–468`)**: for `2 ≤ r`, `∀ i, 2 ≤ d i`, and
`∀ i, d ⟨0, _⟩ ≤ d i`, the geodesic packing number of `diagonalGrid d` equals
`∏ i ∈ Finset.univ.erase ⟨0, _⟩, d i`. -/
theorem geodesicPackingNum_diagonalGrid {r : ℕ} (hr : 2 ≤ r) (d : Fin r → ℕ)
    (hd : ∀ i, 2 ≤ d i) (hmin : ∀ i, d ⟨0, by omega⟩ ≤ d i) :
    (diagonalGrid d).geodesicPackingNum =
      ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin r), d i :=
  geodesicPackingNum_diagonalGrid_of_min d hd ⟨0, by omega⟩ hmin

/-- Successor-indexed form of Theorem `TDiaGridPack` for `d : Fin (r + 1) → ℕ` (`1 ≤ r`):
`(diagonalGrid d).geodesicPackingNum = ∏ i : Fin r, d i.succ`. -/
theorem geodesicPackingNum_diagonalGrid_succ {r : ℕ} (hr : 1 ≤ r) (d : Fin (r + 1) → ℕ)
    (hd : ∀ i, 2 ≤ d i) (hmin : ∀ i, d 0 ≤ d i) :
    (diagonalGrid d).geodesicPackingNum = ∏ i : Fin r, d i.succ := by
  have h := geodesicPackingNum_diagonalGrid (by omega : 2 ≤ r + 1) d hd hmin
  have hprod : ∏ i ∈ Finset.univ.erase (0 : Fin (r + 1)), d i = ∏ i : Fin r, d i.succ := by
    have hmul : d 0 * ∏ i ∈ Finset.univ.erase (0 : Fin (r + 1)), d i =
        d 0 * ∏ i : Fin r, d i.succ := by
      rw [Finset.mul_prod_erase Finset.univ d (Finset.mem_univ (0 : Fin (r + 1))),
        Fin.prod_univ_succ]
    exact Nat.mul_left_cancel (by have := hd 0; omega) hmul
  simpa [hprod] using h

/-- Non-degenerate sanity witness on $P_5 \boxtimes P_7$ (cf. Fig. `fig:GridDiagonalGrid` for
$P_6 \boxtimes P_5$) and $P_2 \boxtimes P_5$: verifies distinct Cartesian/diagonal edges and
exact packing numbers `7` and `5`. -/
theorem diagonalGrid_witness :
    (∃ u v w : ∀ i : Fin 2, Fin (![5, 7] i),
        IsCartesianEdge ![5, 7] u v ∧ IsDiagonalEdge ![5, 7] u w) ∧
      (diagonalGrid ![5, 7]).geodesicPackingNum = 7 ∧
      (diagonalGrid ![2, 5]).geodesicPackingNum = 5 := by
  refine ⟨?_, ?_, ?_⟩
  · let u : ∀ i : Fin 2, Fin (![5, 7] i) | 0 => (0 : Fin 5) | 1 => (0 : Fin 7)
    let v : ∀ i : Fin 2, Fin (![5, 7] i) | 0 => (1 : Fin 5) | 1 => (0 : Fin 7)
    let w : ∀ i : Fin 2, Fin (![5, 7] i) | 0 => (1 : Fin 5) | 1 => (1 : Fin 7)
    refine ⟨u, v, w, ?_, ?_⟩
    · rw [isCartesianEdge_iff]
      refine ⟨0, ?_, ?_⟩
      · rw [pathGraph_adj]; left; rfl
      · intro j hj
        fin_cases j
        · exact absurd rfl hj
        · rfl
    · rw [isDiagonalEdge_iff_exists_two_ne]
      refine ⟨?_, 0, 1, by decide, by decide, by decide⟩
      rw [diagonalGrid_adj]
      refine ⟨?_, fun i ↦ ?_⟩
      · intro heq
        have h0 : u 0 = w 0 := congrFun heq 0
        revert h0; decide
      · fin_cases i
        · right; rw [pathGraph_adj]; left; rfl
        · right; rw [pathGraph_adj]; left; rfl
  · have h := geodesicPackingNum_diagonalGrid_succ (r := 1) le_rfl ![5, 7]
      (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
    simpa using h
  · have h := geodesicPackingNum_diagonalGrid_succ (r := 1) le_rfl ![2, 5]
      (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
    simpa using h

end DiagonalGridPacking

end Papers.arxiv_2210_15325
