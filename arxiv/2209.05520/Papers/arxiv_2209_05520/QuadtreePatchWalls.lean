module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Claire Mathieu, Hang
   Zhou, "Unsplittable Euclidean Capacitated Vehicle Routing: A $(2+\epsilon)$-Approximation
   Algorithm", arXiv:2209.05520, https://arxiv.org/abs/2209.05520. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05520.QuadtreeWitness
public import Papers.arxiv_2209_05520.KarpPatching
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grid-Cell Eulerian Multigraph, Straight-Segment Subdivision, and 1D Wall Patching

Provides the graph-theoretic core of Arora's 2D shifted dissection patching lemma
(`QuadtreePatch.lean`):

- `GVert`, `GVert.cell`, `GVert.pos`, `IsVBridgeAt`, `IsHBridgeAt`, `IsValidGridEdge`: leaf-owned
  vertices and explicit zero-length bridge edges across vertical and horizontal grid lines,
  directly compatible with `Cslib.Algorithms.Lean.Euler`.
- `vSideVerts`, `hSideVerts`: exact-length vertical/horizontal wall-following paths crossing
  orthogonal grid lines only at grid corners.
- `patch_vBridges`, `patch_hBridges`: universal 1D patching lemma replacing `c ≥ 3` bridges in an
  interval `[yLo, yHi]` by `1` or `2` bridges at one existing crossing, preserving even degrees
  and connectivity at cost at most `4 * (yMax - yMin)` (and cost `0` with zero orthogonal bridges
  when `yMax = yMin`, i.e., single-point parity reduction).
- `snap_vBridge`, `snap_hBridge`: moves a single bridge edge along a grid line at cost
  `2 * |coord' - coord|`, preserving even degrees and connectivity.
- `subdivideTour`: subdivides any grid tour into an exact-length Eulerian grid multigraph whose
  bridge counts satisfy `∑ t_V + ∑ t_H ≤ √2 * tourCost`.
-/

public section

namespace Papers.arxiv_2209_05520

open Cslib.Algorithms.Lean.Euler

/-! ### Grid-Cell Vertices and Explicit Bridge Edges -/

/-- A vertex in the leaf-subdivided grid multigraph: either the center of leaf cell `(cx, cy)` or
a boundary point on side `s ∈ {0 (bottom), 1 (right), 2 (top), 3 (left)}` of leaf `(cx, cy)`. -/
inductive GVert where
  | leaf (cx cy : ℕ) : GVert
  | port (cx cy : ℕ) (s : Fin 4) (coord : ℝ) : GVert

/-- The unique `1 × 1` leaf cell `(cx, cy)` owning vertex `v`. -/
@[expose] def GVert.cell : GVert → ℕ × ℕ
  | leaf cx cy => (cx, cy)
  | port cx cy _ _ => (cx, cy)

@[simp] theorem GVert.cell_leaf (cx cy : ℕ) : (GVert.leaf cx cy).cell = (cx, cy) := rfl

@[simp] theorem GVert.cell_port (cx cy : ℕ) (s : Fin 4) (c : ℝ) :
    (GVert.port cx cy s c).cell = (cx, cy) := rfl

/-- Real Euclidean coordinates in unit grid space `[0, 2L]²` of vertex `v`. -/
@[expose] noncomputable def GVert.pos : GVert → Plane
  | leaf cx cy => mkPlane ((cx : ℝ) + 1 / 2) ((cy : ℝ) + 1 / 2)
  | port cx cy s c =>
    match s.1 with
    | 0 => mkPlane c (cy : ℝ)
    | 1 => mkPlane ((cx : ℝ) + 1) c
    | 2 => mkPlane c ((cy : ℝ) + 1)
    | _ => mkPlane (cx : ℝ) c

@[simp] theorem GVert.pos_leaf (cx cy : ℕ) :
    (GVert.leaf cx cy).pos = mkPlane ((cx : ℝ) + 1 / 2) ((cy : ℝ) + 1 / 2) := rfl

theorem GVert.pos_port (cx cy : ℕ) (s : Fin 4) (c : ℝ) :
    (GVert.port cx cy s c).pos =
      match s.1 with
      | 0 => mkPlane c (cy : ℝ)
      | 1 => mkPlane ((cx : ℝ) + 1) c
      | 2 => mkPlane c ((cy : ℝ) + 1)
      | _ => mkPlane (cx : ℝ) c := rfl

@[simp] theorem GVert.pos_port_zero (cx cy : ℕ) (c : ℝ) :
    (GVert.port cx cy (0 : Fin 4) c).pos = mkPlane c (cy : ℝ) := rfl

@[simp] theorem GVert.pos_port_one (cx cy : ℕ) (c : ℝ) :
    (GVert.port cx cy (1 : Fin 4) c).pos = mkPlane ((cx : ℝ) + 1) c := rfl

@[simp] theorem GVert.pos_port_two (cx cy : ℕ) (c : ℝ) :
    (GVert.port cx cy (2 : Fin 4) c).pos = mkPlane c ((cy : ℝ) + 1) := rfl

@[simp] theorem GVert.pos_port_three (cx cy : ℕ) (c : ℝ) :
    (GVert.port cx cy (3 : Fin 4) c).pos = mkPlane (cx : ℝ) c := rfl

/-- In-bounds predicate for a vertex inside `[0, 2L]²` with boundary coordinate on its side. -/
@[expose] def GVert.inGrid (L : ℕ) : GVert → Prop
  | leaf cx cy => cx < 2 * L ∧ cy < 2 * L
  | port cx cy s c =>
    cx < 2 * L ∧ cy < 2 * L ∧
      if s.1 = 0 ∨ s.1 = 2 then (cx : ℝ) ≤ c ∧ c ≤ (cx : ℝ) + 1
      else (cy : ℝ) ≤ c ∧ c ≤ (cy : ℝ) + 1

theorem GVert.inGrid_leaf (L cx cy : ℕ) :
    (GVert.leaf cx cy).inGrid L ↔ cx < 2 * L ∧ cy < 2 * L := Iff.rfl

theorem GVert.inGrid_port (L cx cy : ℕ) (s : Fin 4) (c : ℝ) :
    (GVert.port cx cy s c).inGrid L ↔
      cx < 2 * L ∧ cy < 2 * L ∧
        if s.1 = 0 ∨ s.1 = 2 then (cx : ℝ) ≤ c ∧ c ≤ (cx : ℝ) + 1
        else (cy : ℝ) ≤ c ∧ c ≤ (cy : ℝ) + 1 := Iff.rfl

/-- Vertical bridge edge crossing `x = u` at leaf row `cy` and coordinate `y`. -/
@[expose] def mkVBridge (u cy : ℕ) (y : ℝ) : GVert × GVert :=
  (GVert.port (u - 1) cy ⟨1, by omega⟩ y, GVert.port u cy ⟨3, by omega⟩ y)

theorem mkVBridge_eq (u cy : ℕ) (y : ℝ) :
    mkVBridge u cy y =
      (GVert.port (u - 1) cy ⟨1, by omega⟩ y, GVert.port u cy ⟨3, by omega⟩ y) := rfl

/-- Horizontal bridge edge crossing `y = v` at leaf column `cx` and coordinate `x`. -/
@[expose] def mkHBridge (cx v : ℕ) (x : ℝ) : GVert × GVert :=
  (GVert.port cx (v - 1) ⟨2, by omega⟩ x, GVert.port cx v ⟨0, by omega⟩ x)

theorem mkHBridge_eq (cx v : ℕ) (x : ℝ) :
    mkHBridge cx v x =
      (GVert.port cx (v - 1) ⟨2, by omega⟩ x, GVert.port cx v ⟨0, by omega⟩ x) := rfl

/-- Undirected predicate for a vertical bridge crossing `x = u` at leaf row `cy` and `y`. -/
@[expose] def IsVBridgeAt (u cy : ℕ) (y : ℝ) (e : GVert × GVert) : Prop :=
  1 ≤ u ∧ (e = mkVBridge u cy y ∨ e = (mkVBridge u cy y).swap)

/-- Undirected predicate for a horizontal bridge crossing `y = v` at leaf column `cx` and `x`. -/
@[expose] def IsHBridgeAt (cx v : ℕ) (x : ℝ) (e : GVert × GVert) : Prop :=
  1 ≤ v ∧ (e = mkHBridge cx v x ∨ e = (mkHBridge cx v x).swap)

/-- A valid edge in the grid multigraph is either an internal edge within one leaf cell or a
zero-length vertical/horizontal bridge between adjacent leaf cells. -/
@[expose] def IsValidGridEdge (L : ℕ) (e : GVert × GVert) : Prop :=
  e.1.inGrid L ∧ e.2.inGrid L ∧
    (e.1.cell = e.2.cell ∨
      (∃ u cy y, IsVBridgeAt u cy y e) ∨
      (∃ cx v x, IsHBridgeAt cx v x e))

/-- Euclidean edge weight in unit grid coordinates. -/
@[expose] noncomputable def gEdgeCost (e : GVert × GVert) : ℝ :=
  dist e.1.pos e.2.pos

theorem gEdgeCost_eq (e : GVert × GVert) : gEdgeCost e = dist e.1.pos e.2.pos := rfl

theorem gEdgeCost_nonneg (e : GVert × GVert) : 0 ≤ gEdgeCost e :=
  dist_nonneg

theorem gEdgeCost_swap (e : GVert × GVert) : gEdgeCost e.swap = gEdgeCost e :=
  dist_comm _ _

theorem gEdgeCost_vBridge {u cy : ℕ} (hu : 1 ≤ u) (y : ℝ) :
    gEdgeCost (mkVBridge u cy y) = 0 := by
  unfold gEdgeCost mkVBridge GVert.pos
  have hcast : ((u - 1 : ℕ) : ℝ) + 1 = (u : ℝ) := by
    rw [Nat.cast_sub hu]; simp
  simp [hcast]

theorem gEdgeCost_hBridge {cx v : ℕ} (hv : 1 ≤ v) (x : ℝ) :
    gEdgeCost (mkHBridge cx v x) = 0 := by
  unfold gEdgeCost mkHBridge GVert.pos
  have hcast : ((v - 1 : ℕ) : ℝ) + 1 = (v : ℝ) := by
    rw [Nat.cast_sub hv]; simp
  simp [hcast]

theorem dist_mkPlane_vertical (x y₁ y₂ : ℝ) :
    dist (mkPlane x y₁) (mkPlane x y₂) = |y₁ - y₂| := by
  rw [dist_eq_sqrt_plane]
  simp only [mkPlane_zero, mkPlane_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add]
  exact Real.sqrt_sq_eq_abs _

theorem dist_mkPlane_horizontal (x₁ x₂ y : ℝ) :
    dist (mkPlane x₁ y) (mkPlane x₂ y) = |x₁ - x₂| := by
  rw [dist_eq_sqrt_plane]
  simp only [mkPlane_zero, mkPlane_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero]
  exact Real.sqrt_sq_eq_abs _

/-! ### Exact-Length Wall-Following Paths (`vSideVerts` and `hSideVerts`) -/

/-- Auxiliary upward walk starting at bottom corner `(cx, cy)` on `x = xCoord` and ending at side
`s ∈ {1, 3}` of `(cx, cy + d)` at height `y₂`. -/
@[expose] def vSideVertsStep (cx : ℕ) (s : Fin 4) (xCoord : ℝ) : ℕ → ℕ → ℝ → List GVert
  | cy, 0, y₂ => [GVert.port cx cy ⟨0, by omega⟩ xCoord, GVert.port cx cy s y₂]
  | cy, d + 1, y₂ =>
    GVert.port cx cy ⟨0, by omega⟩ xCoord ::
    GVert.port cx cy ⟨2, by omega⟩ xCoord ::
    vSideVertsStep cx s xCoord (cy + 1) d y₂

/-- Upward vertical wall-following walk inside column `cx` along `x = xCoord`, from
`port cx cy₁ s y₁` to `port cx (cy₁ + d) s y₂` (for `s = 1` with `xCoord = cx + 1`, or `s = 3` with
`xCoord = cx`). -/
@[expose] def vSideVerts (cx : ℕ) (s : Fin 4) (xCoord : ℝ) (cy₁ : ℕ) (y₁ : ℝ) :
    ℕ → ℝ → List GVert
  | 0, y₂ => [GVert.port cx cy₁ s y₁, GVert.port cx cy₁ s y₂]
  | d + 1, y₂ =>
    GVert.port cx cy₁ s y₁ ::
    GVert.port cx cy₁ ⟨2, by omega⟩ xCoord ::
    vSideVertsStep cx s xCoord (cy₁ + 1) d y₂

theorem vSideVertsStep_head_last (cx : ℕ) (s : Fin 4) (xCoord : ℝ) (cy d : ℕ) (y₂ : ℝ) :
    (vSideVertsStep cx s xCoord cy d y₂).head? = some (GVert.port cx cy ⟨0, by omega⟩ xCoord) ∧
    (vSideVertsStep cx s xCoord cy d y₂).getLast? = some (GVert.port cx (cy + d) s y₂) := by
  induction d generalizing cy with
  | zero => simp [vSideVertsStep]
  | succ d ih =>
    obtain ⟨_, hlast⟩ := ih (cy + 1)
    have hne : vSideVertsStep cx s xCoord (cy + 1) d y₂ ≠ [] := by
      cases d <;> simp [vSideVertsStep]
    refine ⟨rfl, ?_⟩
    unfold vSideVertsStep
    rw [List.getLast?_cons_cons, List.getLast?_cons_of_ne_nil hne, hlast]
    congr 2; omega

theorem vSideVerts_head_last (cx : ℕ) (s : Fin 4) (xCoord : ℝ) (cy₁ d : ℕ) (y₁ y₂ : ℝ) :
    (vSideVerts cx s xCoord cy₁ y₁ d y₂).head? = some (GVert.port cx cy₁ s y₁) ∧
    (vSideVerts cx s xCoord cy₁ y₁ d y₂).getLast? = some (GVert.port cx (cy₁ + d) s y₂) := by
  cases d with
  | zero => simp [vSideVerts]
  | succ d =>
    obtain ⟨_, hlast⟩ := vSideVertsStep_head_last cx s xCoord (cy₁ + 1) d y₂
    have hne : vSideVertsStep cx s xCoord (cy₁ + 1) d y₂ ≠ [] := by
      cases d <;> simp [vSideVertsStep]
    refine ⟨rfl, ?_⟩
    unfold vSideVerts
    rw [List.getLast?_cons_cons, List.getLast?_cons_of_ne_nil hne, hlast]
    congr 2; omega

private theorem vSideVertsStep_spec {L cx : ℕ} {s : Fin 4} {xCoord : ℝ}
    (hcx : cx < 2 * L)
    (hsx : (s.1 = 1 ∧ xCoord = (cx : ℝ) + 1) ∨ (s.1 = 3 ∧ xCoord = (cx : ℝ))) :
    ∀ (cy d : ℕ) (y₂ : ℝ), cy + d < 2 * L →
      ((cy + d : ℕ) : ℝ) ≤ y₂ → y₂ ≤ ((cy + d : ℕ) : ℝ) + 1 →
      ((vSideVertsStep cx s xCoord cy d y₂).consecutivePairs.map gEdgeCost).sum =
        y₂ - (cy : ℝ) ∧
      (∀ e ∈ (vSideVertsStep cx s xCoord cy d y₂).consecutivePairs,
        IsValidGridEdge L e ∧
        (∀ u cy' y', ¬ IsVBridgeAt u cy' y' e) ∧
        (e.1.cell = e.2.cell ∨
          ∃ v, cy < v ∧ v ≤ cy + d ∧ IsHBridgeAt cx v xCoord e)) := by
  have hx_bounds : (cx : ℝ) ≤ xCoord ∧ xCoord ≤ (cx : ℝ) + 1 := by
    rcases hsx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> constructor <;> linarith
  have hpos_s : ∀ (r : ℕ) (y : ℝ), (GVert.port cx r s y).pos = mkPlane xCoord y := by
    intro r y
    rcases hsx with ⟨hs1, rfl⟩ | ⟨hs3, rfl⟩
    · simp [GVert.pos, hs1]
    · simp [GVert.pos, hs3]
  have hs_ne02 : ¬ (s.1 = 0 ∨ s.1 = 2) := by
    rcases hsx with ⟨hs1, _⟩ | ⟨hs3, _⟩ <;> omega
  intro cy d
  induction d generalizing cy with
  | zero =>
    intro y₂ hlt hy1 hy2
    simp only [Nat.add_zero] at hlt hy1 hy2
    have hcp : (vSideVertsStep cx s xCoord cy 0 y₂).consecutivePairs =
        [(GVert.port cx cy ⟨0, by omega⟩ xCoord, GVert.port cx cy s y₂)] := rfl
    rw [hcp]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.mem_singleton]
    refine ⟨?_, ?_⟩
    · rw [gEdgeCost, hpos_s]; simp only [GVert.pos, dist_mkPlane_vertical]
      rw [abs_of_nonpos (by linarith)]; ring
    · rintro e rfl
      refine ⟨⟨⟨hcx, hlt, by simp [hx_bounds]⟩,
          ⟨hcx, hlt, by simp only [hs_ne02, ↓reduceIte, hy1, hy2, and_self]⟩,
          Or.inl rfl⟩, ?_, Or.inl rfl⟩
      intro u cy' y' ⟨hu, hvb⟩
      rcases hvb with h | h <;> simp [mkVBridge, Prod.swap] at h
  | succ d ih =>
    intro y₂ hlt hy1 hy2
    obtain ⟨hcost_tail, hval_tail⟩ := ih (cy + 1) y₂ (by omega)
      (by exact hy1.trans_eq' (by push_cast; ring))
      (by exact hy2.trans (by push_cast; linarith))
    have hhead : (vSideVertsStep cx s xCoord (cy + 1) d y₂).head? =
        some (GVert.port cx (cy + 1) ⟨0, by omega⟩ xCoord) :=
      (vSideVertsStep_head_last cx s xCoord (cy + 1) d y₂).1
    cases htail : vSideVertsStep cx s xCoord (cy + 1) d y₂ with
    | nil => rw [htail] at hhead; simp at hhead
    | cons v0 vs =>
      rw [htail] at hhead hcost_tail hval_tail
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hcp : (vSideVertsStep cx s xCoord cy (d + 1) y₂).consecutivePairs =
          (GVert.port cx cy ⟨0, by omega⟩ xCoord, GVert.port cx cy ⟨2, by omega⟩ xCoord) ::
          (GVert.port cx cy ⟨2, by omega⟩ xCoord, GVert.port cx (cy + 1) ⟨0, by omega⟩ xCoord) ::
          (GVert.port cx (cy + 1) ⟨0, by omega⟩ xCoord :: vs).consecutivePairs := by
        simp [vSideVertsStep, htail, List.consecutivePairs]
      rw [hcp]
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, hcost_tail]
        have hc1 : gEdgeCost (GVert.port cx cy ⟨0, by omega⟩ xCoord,
            GVert.port cx cy ⟨2, by omega⟩ xCoord) = 1 := by
          simp only [gEdgeCost, GVert.pos, dist_mkPlane_vertical]
          rw [abs_of_nonpos (by linarith)]; ring
        have hc2 : gEdgeCost (GVert.port cx cy ⟨2, by omega⟩ xCoord,
            GVert.port cx (cy + 1) ⟨0, by omega⟩ xCoord) = 0 := by
          have := gEdgeCost_hBridge (cx := cx) (v := cy + 1) (by omega) xCoord
          simpa [mkHBridge] using this
        rw [hc1, hc2]; push_cast; ring
      · intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | rfl | he'
        · refine ⟨⟨⟨hcx, by omega, by simp [hx_bounds]⟩, ⟨hcx, by omega, by simp [hx_bounds]⟩,
              Or.inl rfl⟩, ?_, Or.inl rfl⟩
          intro u cy' y' ⟨_, hvb⟩; rcases hvb with h | h <;> simp [mkVBridge, Prod.swap] at h
        · have hhb : IsHBridgeAt cx (cy + 1) xCoord
              (GVert.port cx cy ⟨2, by omega⟩ xCoord,
                GVert.port cx (cy + 1) ⟨0, by omega⟩ xCoord) :=
            ⟨by omega, Or.inl (by simp [mkHBridge])⟩
          refine ⟨⟨⟨hcx, by omega, by simp [hx_bounds]⟩, ⟨hcx, by omega, by simp [hx_bounds]⟩,
              Or.inr (Or.inr ⟨cx, cy + 1, xCoord, hhb⟩)⟩, ?_,
              Or.inr ⟨cy + 1, by omega, by omega, hhb⟩⟩
          intro u cy' y' ⟨_, hvb⟩; rcases hvb with h | h <;> simp [mkVBridge, Prod.swap] at h
        · obtain ⟨hv, hnv, hcell⟩ := hval_tail e he'
          refine ⟨hv, hnv, ?_⟩
          rcases hcell with hc | ⟨v, hv1, hv2, hhb⟩
          · exact Or.inl hc
          · exact Or.inr ⟨v, by omega, by omega, hhb⟩

theorem vSideVerts_spec {L cx : ℕ} {s : Fin 4} {xCoord : ℝ}
    (hcx : cx < 2 * L)
    (hsx : (s.1 = 1 ∧ xCoord = (cx : ℝ) + 1) ∨ (s.1 = 3 ∧ xCoord = (cx : ℝ)))
    {cy₁ d : ℕ} {y₁ y₂ : ℝ} (hlt : cy₁ + d < 2 * L)
    (hy1_lo : (cy₁ : ℝ) ≤ y₁) (hy1_hi : y₁ ≤ (cy₁ : ℝ) + 1)
    (hy2_lo : ((cy₁ + d : ℕ) : ℝ) ≤ y₂) (hy2_hi : y₂ ≤ ((cy₁ + d : ℕ) : ℝ) + 1)
    (hle : y₁ ≤ y₂) :
    ((vSideVerts cx s xCoord cy₁ y₁ d y₂).consecutivePairs.map gEdgeCost).sum = y₂ - y₁ ∧
    (∀ e ∈ (vSideVerts cx s xCoord cy₁ y₁ d y₂).consecutivePairs,
      IsValidGridEdge L e ∧
      (∀ u cy' y', ¬ IsVBridgeAt u cy' y' e) ∧
      (e.1.cell = e.2.cell ∨
        ∃ v, cy₁ < v ∧ v ≤ cy₁ + d ∧ IsHBridgeAt cx v xCoord e)) := by
  have hx_bounds : (cx : ℝ) ≤ xCoord ∧ xCoord ≤ (cx : ℝ) + 1 := by
    rcases hsx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> constructor <;> linarith
  have hpos_s : ∀ (r : ℕ) (y : ℝ), (GVert.port cx r s y).pos = mkPlane xCoord y := by
    intro r y
    rcases hsx with ⟨hs1, rfl⟩ | ⟨hs3, rfl⟩
    · simp [GVert.pos, hs1]
    · simp [GVert.pos, hs3]
  have hs_ne02 : ¬ (s.1 = 0 ∨ s.1 = 2) := by
    rcases hsx with ⟨hs1, _⟩ | ⟨hs3, _⟩ <;> omega
  cases d with
  | zero =>
    simp only [Nat.add_zero] at hlt hy2_lo hy2_hi
    have hcp : (vSideVerts cx s xCoord cy₁ y₁ 0 y₂).consecutivePairs =
        [(GVert.port cx cy₁ s y₁, GVert.port cx cy₁ s y₂)] := rfl
    rw [hcp]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.mem_singleton]
    refine ⟨?_, ?_⟩
    · rw [gEdgeCost, hpos_s, hpos_s, dist_mkPlane_vertical]
      rw [abs_of_nonpos (by linarith)]; ring
    · rintro e rfl
      refine ⟨⟨⟨hcx, hlt, by
            simp only [hs_ne02, ↓reduceIte, hy1_lo, hy1_hi, and_self]⟩,
          ⟨hcx, hlt, by
            simp only [hs_ne02, ↓reduceIte, hy2_lo, hy2_hi, and_self]⟩,
          Or.inl rfl⟩, ?_, Or.inl rfl⟩
      intro u cy' y' ⟨_, hvb⟩
      rcases hvb with h | h <;>
        (simp only [mkVBridge, Prod.swap, Prod.mk.injEq, GVert.port.injEq] at h
         omega)
  | succ d =>
    obtain ⟨hcost_tail, hval_tail⟩ := vSideVertsStep_spec hcx hsx (cy₁ + 1) d y₂ (by omega)
      (by exact hy2_lo.trans_eq' (by push_cast; ring))
      (by exact hy2_hi.trans (by push_cast; linarith))
    have hhead := (vSideVertsStep_head_last cx s xCoord (cy₁ + 1) d y₂).1
    cases htail : vSideVertsStep cx s xCoord (cy₁ + 1) d y₂ with
    | nil => rw [htail] at hhead; simp at hhead
    | cons v0 vs =>
      rw [htail] at hhead hcost_tail hval_tail
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hcp : (vSideVerts cx s xCoord cy₁ y₁ (d + 1) y₂).consecutivePairs =
          (GVert.port cx cy₁ s y₁, GVert.port cx cy₁ ⟨2, by omega⟩ xCoord) ::
          (GVert.port cx cy₁ ⟨2, by omega⟩ xCoord,
            GVert.port cx (cy₁ + 1) ⟨0, by omega⟩ xCoord) ::
          (GVert.port cx (cy₁ + 1) ⟨0, by omega⟩ xCoord :: vs).consecutivePairs := by
        simp [vSideVerts, htail, List.consecutivePairs]
      rw [hcp]
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, hcost_tail]
        have hc1 : gEdgeCost (GVert.port cx cy₁ s y₁,
            GVert.port cx cy₁ ⟨2, by omega⟩ xCoord) = (cy₁ : ℝ) + 1 - y₁ := by
          rw [gEdgeCost, hpos_s]; simp only [GVert.pos, dist_mkPlane_vertical]
          rw [abs_of_nonpos (by linarith)]; ring
        have hc2 : gEdgeCost (GVert.port cx cy₁ ⟨2, by omega⟩ xCoord,
            GVert.port cx (cy₁ + 1) ⟨0, by omega⟩ xCoord) = 0 := by
          have := gEdgeCost_hBridge (cx := cx) (v := cy₁ + 1) (by omega) xCoord
          simpa [mkHBridge] using this
        rw [hc1, hc2]; push_cast; ring
      · intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | rfl | he'
        · refine ⟨⟨⟨hcx, by omega, by
                simp only [hs_ne02, ↓reduceIte, hy1_lo, hy1_hi, and_self]⟩,
              ⟨hcx, by omega, by simp [hx_bounds]⟩, Or.inl rfl⟩, ?_, Or.inl rfl⟩
          intro u cy' y' ⟨_, hvb⟩; rcases hvb with h | h <;> simp [mkVBridge, Prod.swap] at h
        · have hhb : IsHBridgeAt cx (cy₁ + 1) xCoord
              (GVert.port cx cy₁ ⟨2, by omega⟩ xCoord,
                GVert.port cx (cy₁ + 1) ⟨0, by omega⟩ xCoord) :=
            ⟨by omega, Or.inl (by simp [mkHBridge])⟩
          refine ⟨⟨⟨hcx, by omega, by simp [hx_bounds]⟩, ⟨hcx, by omega, by simp [hx_bounds]⟩,
              Or.inr (Or.inr ⟨cx, cy₁ + 1, xCoord, hhb⟩)⟩, ?_,
              Or.inr ⟨cy₁ + 1, by omega, by omega, hhb⟩⟩
          intro u cy' y' ⟨_, hvb⟩; rcases hvb with h | h <;> simp [mkVBridge, Prod.swap] at h
        · obtain ⟨hv, hnv, hcell⟩ := hval_tail e he'
          refine ⟨hv, hnv, ?_⟩
          rcases hcell with hc | ⟨v, hv1, hv2, hhb⟩
          · exact Or.inl hc
          · exact Or.inr ⟨v, by omega, by omega, hhb⟩

/-- Auxiliary rightward walk starting at left corner `(cx, cy)` on `y = yCoord` and ending at side
`s ∈ {0, 2}` of `(cx + d, cy)` at coordinate `x₂`. -/
@[expose] def hSideVertsStep (cy : ℕ) (s : Fin 4) (yCoord : ℝ) : ℕ → ℕ → ℝ → List GVert
  | cx, 0, x₂ => [GVert.port cx cy ⟨3, by omega⟩ yCoord, GVert.port cx cy s x₂]
  | cx, d + 1, x₂ =>
    GVert.port cx cy ⟨3, by omega⟩ yCoord ::
    GVert.port cx cy ⟨1, by omega⟩ yCoord ::
    hSideVertsStep cy s yCoord (cx + 1) d x₂

/-- Rightward horizontal wall-following walk inside row `cy` along `y = yCoord`, from
`port cx₁ cy s x₁` to `port (cx₁ + d) cy s x₂`. -/
@[expose] def hSideVerts (cy : ℕ) (s : Fin 4) (yCoord : ℝ) (cx₁ : ℕ) (x₁ : ℝ) :
    ℕ → ℝ → List GVert
  | 0, x₂ => [GVert.port cx₁ cy s x₁, GVert.port cx₁ cy s x₂]
  | d + 1, x₂ =>
    GVert.port cx₁ cy s x₁ ::
    GVert.port cx₁ cy ⟨1, by omega⟩ yCoord ::
    hSideVertsStep cy s yCoord (cx₁ + 1) d x₂

theorem hSideVertsStep_head_last (cy : ℕ) (s : Fin 4) (yCoord : ℝ) (cx d : ℕ) (x₂ : ℝ) :
    (hSideVertsStep cy s yCoord cx d x₂).head? = some (GVert.port cx cy ⟨3, by omega⟩ yCoord) ∧
    (hSideVertsStep cy s yCoord cx d x₂).getLast? = some (GVert.port (cx + d) cy s x₂) := by
  induction d generalizing cx with
  | zero => simp [hSideVertsStep]
  | succ d ih =>
    obtain ⟨_, hlast⟩ := ih (cx + 1)
    have hne : hSideVertsStep cy s yCoord (cx + 1) d x₂ ≠ [] := by
      cases d <;> simp [hSideVertsStep]
    refine ⟨rfl, ?_⟩
    unfold hSideVertsStep
    rw [List.getLast?_cons_cons, List.getLast?_cons_of_ne_nil hne, hlast]
    congr 2; omega

theorem hSideVerts_head_last (cy : ℕ) (s : Fin 4) (yCoord : ℝ) (cx₁ d : ℕ) (x₁ x₂ : ℝ) :
    (hSideVerts cy s yCoord cx₁ x₁ d x₂).head? = some (GVert.port cx₁ cy s x₁) ∧
    (hSideVerts cy s yCoord cx₁ x₁ d x₂).getLast? = some (GVert.port (cx₁ + d) cy s x₂) := by
  cases d with
  | zero => simp [hSideVerts]
  | succ d =>
    obtain ⟨_, hlast⟩ := hSideVertsStep_head_last cy s yCoord (cx₁ + 1) d x₂
    have hne : hSideVertsStep cy s yCoord (cx₁ + 1) d x₂ ≠ [] := by
      cases d <;> simp [hSideVertsStep]
    refine ⟨rfl, ?_⟩
    unfold hSideVerts
    rw [List.getLast?_cons_cons, List.getLast?_cons_of_ne_nil hne, hlast]
    congr 2; omega

private theorem hSideVertsStep_spec {L cy : ℕ} {s : Fin 4} {yCoord : ℝ}
    (hcy : cy < 2 * L)
    (hsy : (s.1 = 2 ∧ yCoord = (cy : ℝ) + 1) ∨ (s.1 = 0 ∧ yCoord = (cy : ℝ))) :
    ∀ (cx d : ℕ) (x₂ : ℝ), cx + d < 2 * L →
      ((cx + d : ℕ) : ℝ) ≤ x₂ → x₂ ≤ ((cx + d : ℕ) : ℝ) + 1 →
      ((hSideVertsStep cy s yCoord cx d x₂).consecutivePairs.map gEdgeCost).sum =
        x₂ - (cx : ℝ) ∧
      (∀ e ∈ (hSideVertsStep cy s yCoord cx d x₂).consecutivePairs,
        IsValidGridEdge L e ∧
        (∀ cx' v' x', ¬ IsHBridgeAt cx' v' x' e) ∧
        (e.1.cell = e.2.cell ∨
          ∃ u, cx < u ∧ u ≤ cx + d ∧ IsVBridgeAt u cy yCoord e)) := by
  have hy_bounds : (cy : ℝ) ≤ yCoord ∧ yCoord ≤ (cy : ℝ) + 1 := by
    rcases hsy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> constructor <;> linarith
  have hpos_s : ∀ (c : ℕ) (x : ℝ), (GVert.port c cy s x).pos = mkPlane x yCoord := by
    intro c x
    rcases hsy with ⟨hs2, rfl⟩ | ⟨hs0, rfl⟩
    · simp [GVert.pos, hs2]
    · simp [GVert.pos, hs0]
  have hs_02 : s.1 = 0 ∨ s.1 = 2 := by
    rcases hsy with ⟨hs2, _⟩ | ⟨hs0, _⟩ <;> omega
  intro cx d
  induction d generalizing cx with
  | zero =>
    intro x₂ hlt hx1 hx2
    simp only [Nat.add_zero] at hlt hx1 hx2
    have hcp : (hSideVertsStep cy s yCoord cx 0 x₂).consecutivePairs =
        [(GVert.port cx cy ⟨3, by omega⟩ yCoord, GVert.port cx cy s x₂)] := rfl
    rw [hcp]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.mem_singleton]
    refine ⟨?_, ?_⟩
    · rw [gEdgeCost, hpos_s]; simp only [GVert.pos, dist_mkPlane_horizontal]
      rw [abs_of_nonpos (by linarith)]; ring
    · rintro e rfl
      refine ⟨⟨⟨hlt, hcy, by simp [hy_bounds]⟩,
          ⟨hlt, hcy, by simp only [hs_02, ↓reduceIte, hx1, hx2, and_self]⟩,
          Or.inl rfl⟩, ?_, Or.inl rfl⟩
      intro cx' v' x' ⟨_, hhb⟩
      rcases hhb with h | h <;> simp [mkHBridge, Prod.swap] at h
  | succ d ih =>
    intro x₂ hlt hx1 hx2
    obtain ⟨hcost_tail, hval_tail⟩ := ih (cx + 1) x₂ (by omega)
      (by exact hx1.trans_eq' (by push_cast; ring))
      (by exact hx2.trans (by push_cast; linarith))
    have hhead := (hSideVertsStep_head_last cy s yCoord (cx + 1) d x₂).1
    cases htail : hSideVertsStep cy s yCoord (cx + 1) d x₂ with
    | nil => rw [htail] at hhead; simp at hhead
    | cons v0 vs =>
      rw [htail] at hhead hcost_tail hval_tail
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hcp : (hSideVertsStep cy s yCoord cx (d + 1) x₂).consecutivePairs =
          (GVert.port cx cy ⟨3, by omega⟩ yCoord, GVert.port cx cy ⟨1, by omega⟩ yCoord) ::
          (GVert.port cx cy ⟨1, by omega⟩ yCoord, GVert.port (cx + 1) cy ⟨3, by omega⟩ yCoord) ::
          (GVert.port (cx + 1) cy ⟨3, by omega⟩ yCoord :: vs).consecutivePairs := by
        simp [hSideVertsStep, htail, List.consecutivePairs]
      rw [hcp]
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, hcost_tail]
        have hc1 : gEdgeCost (GVert.port cx cy ⟨3, by omega⟩ yCoord,
            GVert.port cx cy ⟨1, by omega⟩ yCoord) = 1 := by
          simp only [gEdgeCost, GVert.pos, dist_mkPlane_horizontal]
          rw [abs_of_nonpos (by linarith)]; ring
        have hc2 : gEdgeCost (GVert.port cx cy ⟨1, by omega⟩ yCoord,
            GVert.port (cx + 1) cy ⟨3, by omega⟩ yCoord) = 0 := by
          have := gEdgeCost_vBridge (u := cx + 1) (cy := cy) (by omega) yCoord
          simpa [mkVBridge] using this
        rw [hc1, hc2]; push_cast; ring
      · intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | rfl | he'
        · refine ⟨⟨⟨by omega, hcy, by simp [hy_bounds]⟩, ⟨by omega, hcy, by simp [hy_bounds]⟩,
              Or.inl rfl⟩, ?_, Or.inl rfl⟩
          intro cx' v' x' ⟨_, hhb⟩; rcases hhb with h | h <;> simp [mkHBridge, Prod.swap] at h
        · have hvb : IsVBridgeAt (cx + 1) cy yCoord
              (GVert.port cx cy ⟨1, by omega⟩ yCoord,
                GVert.port (cx + 1) cy ⟨3, by omega⟩ yCoord) :=
            ⟨by omega, Or.inl (by simp [mkVBridge])⟩
          refine ⟨⟨⟨by omega, hcy, by simp [hy_bounds]⟩, ⟨by omega, hcy, by simp [hy_bounds]⟩,
              Or.inr (Or.inl ⟨cx + 1, cy, yCoord, hvb⟩)⟩, ?_,
              Or.inr ⟨cx + 1, by omega, by omega, hvb⟩⟩
          intro cx' v' x' ⟨_, hhb⟩; rcases hhb with h | h <;> simp [mkHBridge, Prod.swap] at h
        · obtain ⟨hv, hnh, hcell⟩ := hval_tail e he'
          refine ⟨hv, hnh, ?_⟩
          rcases hcell with hc | ⟨u, hu1, hu2, hvb⟩
          · exact Or.inl hc
          · exact Or.inr ⟨u, by omega, by omega, hvb⟩

theorem hSideVerts_spec {L cy : ℕ} {s : Fin 4} {yCoord : ℝ}
    (hcy : cy < 2 * L)
    (hsy : (s.1 = 2 ∧ yCoord = (cy : ℝ) + 1) ∨ (s.1 = 0 ∧ yCoord = (cy : ℝ)))
    {cx₁ d : ℕ} {x₁ x₂ : ℝ} (hlt : cx₁ + d < 2 * L)
    (hx1_lo : (cx₁ : ℝ) ≤ x₁) (hx1_hi : x₁ ≤ (cx₁ : ℝ) + 1)
    (hx2_lo : ((cx₁ + d : ℕ) : ℝ) ≤ x₂) (hx2_hi : x₂ ≤ ((cx₁ + d : ℕ) : ℝ) + 1)
    (hle : x₁ ≤ x₂) :
    ((hSideVerts cy s yCoord cx₁ x₁ d x₂).consecutivePairs.map gEdgeCost).sum = x₂ - x₁ ∧
    (∀ e ∈ (hSideVerts cy s yCoord cx₁ x₁ d x₂).consecutivePairs,
      IsValidGridEdge L e ∧
      (∀ cx' v' x', ¬ IsHBridgeAt cx' v' x' e) ∧
      (e.1.cell = e.2.cell ∨
        ∃ u, cx₁ < u ∧ u ≤ cx₁ + d ∧ IsVBridgeAt u cy yCoord e)) := by
  have hy_bounds : (cy : ℝ) ≤ yCoord ∧ yCoord ≤ (cy : ℝ) + 1 := by
    rcases hsy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> constructor <;> linarith
  have hpos_s : ∀ (c : ℕ) (x : ℝ), (GVert.port c cy s x).pos = mkPlane x yCoord := by
    intro c x
    rcases hsy with ⟨hs2, rfl⟩ | ⟨hs0, rfl⟩
    · simp [GVert.pos, hs2]
    · simp [GVert.pos, hs0]
  have hs_02 : s.1 = 0 ∨ s.1 = 2 := by
    rcases hsy with ⟨hs2, _⟩ | ⟨hs0, _⟩ <;> omega
  cases d with
  | zero =>
    simp only [Nat.add_zero] at hlt hx2_lo hx2_hi
    have hcp : (hSideVerts cy s yCoord cx₁ x₁ 0 x₂).consecutivePairs =
        [(GVert.port cx₁ cy s x₁, GVert.port cx₁ cy s x₂)] := rfl
    rw [hcp]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.mem_singleton]
    refine ⟨?_, ?_⟩
    · rw [gEdgeCost, hpos_s, hpos_s, dist_mkPlane_horizontal]
      rw [abs_of_nonpos (by linarith)]; ring
    · rintro e rfl
      refine ⟨⟨⟨hlt, hcy, by simp only [hs_02, ↓reduceIte, hx1_lo, hx1_hi, and_self]⟩,
          ⟨hlt, hcy, by simp only [hs_02, ↓reduceIte, hx2_lo, hx2_hi, and_self]⟩,
          Or.inl rfl⟩, ?_, Or.inl rfl⟩
      intro cx' v' x' ⟨_, hhb⟩
      rcases hhb with h | h <;>
        (simp only [mkHBridge, Prod.swap, Prod.mk.injEq, GVert.port.injEq] at h
         omega)
  | succ d =>
    obtain ⟨hcost_tail, hval_tail⟩ := hSideVertsStep_spec hcy hsy (cx₁ + 1) d x₂ (by omega)
      (by exact hx2_lo.trans_eq' (by push_cast; ring))
      (by exact hx2_hi.trans (by push_cast; linarith))
    have hhead := (hSideVertsStep_head_last cy s yCoord (cx₁ + 1) d x₂).1
    cases htail : hSideVertsStep cy s yCoord (cx₁ + 1) d x₂ with
    | nil => rw [htail] at hhead; simp at hhead
    | cons v0 vs =>
      rw [htail] at hhead hcost_tail hval_tail
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hcp : (hSideVerts cy s yCoord cx₁ x₁ (d + 1) x₂).consecutivePairs =
          (GVert.port cx₁ cy s x₁, GVert.port cx₁ cy ⟨1, by omega⟩ yCoord) ::
          (GVert.port cx₁ cy ⟨1, by omega⟩ yCoord,
            GVert.port (cx₁ + 1) cy ⟨3, by omega⟩ yCoord) ::
          (GVert.port (cx₁ + 1) cy ⟨3, by omega⟩ yCoord :: vs).consecutivePairs := by
        simp [hSideVerts, htail, List.consecutivePairs]
      rw [hcp]
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, hcost_tail]
        have hc1 : gEdgeCost (GVert.port cx₁ cy s x₁,
            GVert.port cx₁ cy ⟨1, by omega⟩ yCoord) = (cx₁ : ℝ) + 1 - x₁ := by
          rw [gEdgeCost, hpos_s]; simp only [GVert.pos, dist_mkPlane_horizontal]
          rw [abs_of_nonpos (by linarith)]; ring
        have hc2 : gEdgeCost (GVert.port cx₁ cy ⟨1, by omega⟩ yCoord,
            GVert.port (cx₁ + 1) cy ⟨3, by omega⟩ yCoord) = 0 := by
          have := gEdgeCost_vBridge (u := cx₁ + 1) (cy := cy) (by omega) yCoord
          simpa [mkVBridge] using this
        rw [hc1, hc2]; push_cast; ring
      · intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | rfl | he'
        · refine ⟨⟨⟨by omega, hcy, by
                simp only [hs_02, ↓reduceIte, hx1_lo, hx1_hi, and_self]⟩,
              ⟨by omega, hcy, by simp [hy_bounds]⟩, Or.inl rfl⟩, ?_, Or.inl rfl⟩
          intro cx' v' x' ⟨_, hhb⟩; rcases hhb with h | h <;> simp [mkHBridge, Prod.swap] at h
        · have hvb : IsVBridgeAt (cx₁ + 1) cy yCoord
              (GVert.port cx₁ cy ⟨1, by omega⟩ yCoord,
                GVert.port (cx₁ + 1) cy ⟨3, by omega⟩ yCoord) :=
            ⟨by omega, Or.inl (by simp [mkVBridge])⟩
          refine ⟨⟨⟨by omega, hcy, by simp [hy_bounds]⟩, ⟨by omega, hcy, by simp [hy_bounds]⟩,
              Or.inr (Or.inl ⟨cx₁ + 1, cy, yCoord, hvb⟩)⟩, ?_,
              Or.inr ⟨cx₁ + 1, by omega, by omega, hvb⟩⟩
          intro cx' v' x' ⟨_, hhb⟩; rcases hhb with h | h <;> simp [mkHBridge, Prod.swap] at h
        · obtain ⟨hv, hnh, hcell⟩ := hval_tail e he'
          refine ⟨hv, hnh, ?_⟩
          rcases hcell with hc | ⟨u, hu1, hu2, hvb⟩
          · exact Or.inl hc
          · exact Or.inr ⟨u, by omega, by omega, hvb⟩

/-! ### Degree, Parity, and Connectivity Helpers for Multigraph Surgery -/

theorem degree_consecutivePairs_parity {α : Type*} [DecidableEq α]
    {w : List α} {a b : α} (ha : w.head? = some a) (hb : w.getLast? = some b) (x : α) :
    Even (degree w.consecutivePairs x +
      (if x = a then 1 else 0) + (if x = b then 1 else 0)) := by
  cases w with
  | nil => simp at ha
  | cons v vs =>
    simp only [List.head?_cons, Option.some.injEq] at ha; subst ha
    have hlast : (v :: vs).getLast (List.cons_ne_nil v vs) = b := by
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil v vs), Option.some.injEq] at hb
      exact hb
    have hd := degree_consecutivePairs_cons v vs x
    rw [hlast] at hd
    rw [hd]
    exact ⟨List.count x (v :: vs), by omega⟩

theorem eqvGen_mono {α : Type*} {H₁ H₂ : List (α × α)}
    (h : ∀ p q, (p, q) ∈ H₁ → Relation.EqvGen (fun a b => (a, b) ∈ H₂) p q)
    {x y : α} (hxy : Relation.EqvGen (fun a b => (a, b) ∈ H₁) x y) :
    Relation.EqvGen (fun a b => (a, b) ∈ H₂) x y := by
  induction hxy with
  | rel p q hpq => exact h p q hpq
  | refl p => exact Relation.EqvGen.refl p
  | symm p q _ ih => exact Relation.EqvGen.symm p q ih
  | trans p q r _ _ ih1 ih2 => exact Relation.EqvGen.trans p q r ih1 ih2

theorem eqvGen_consecutivePairs_mem {α : Type*} {w : List α} {a : α}
    (ha : w.head? = some a) {x : α} (hx : x ∈ w) :
    Relation.EqvGen (fun u v => (u, v) ∈ w.consecutivePairs) x a := by
  induction w generalizing a with
  | nil => simp at ha
  | cons u us ih =>
    simp only [List.head?_cons, Option.some.injEq] at ha; subst ha
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Relation.EqvGen.refl _
    · cases us with
      | nil => simp at hmem
      | cons v vs =>
        have hstep : Relation.EqvGen
            (fun p q => (p, q) ∈ (u :: v :: vs).consecutivePairs) v u :=
          Relation.EqvGen.symm _ _ (Relation.EqvGen.rel u v (by simp [List.consecutivePairs]))
        have hsub : Relation.EqvGen
            (fun p q => (p, q) ∈ (v :: vs).consecutivePairs) x v := ih rfl hmem
        have hmono : Relation.EqvGen
            (fun p q => (p, q) ∈ (u :: v :: vs).consecutivePairs) x v :=
          eqvGen_mono (fun p q hpq => Relation.EqvGen.rel p q
            (List.mem_cons_of_mem (u, v) hpq)) hsub
        exact Relation.EqvGen.trans x v u hmono hstep

theorem degree_perm {α : Type*} [DecidableEq α] {H₁ H₂ : List (α × α)}
    (hp : H₁.Perm H₂) (x : α) : degree H₁ x = degree H₂ x := by
  induction hp with
  | nil => rfl
  | cons e _ ih => simp [degree_cons, ih]
  | swap e₁ e₂ l => simp [degree_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem even_add_iff_same_parity {a b : ℕ} (h : Even (a + b)) :
    Even a ↔ Even b := by
  obtain ⟨k, hk⟩ := h
  constructor
  · rintro ⟨m, hm⟩; exact ⟨k - m, by omega⟩
  · rintro ⟨m, hm⟩; exact ⟨k - m, by omega⟩

private theorem degree_single_edge {α : Type*} [DecidableEq α] (a b x : α) :
    degree [(a, b)] x = (if x = a then 1 else 0) + (if x = b then 1 else 0) := by
  simp [degree_cons, degree_nil, ends, eq_comm]

/-! ### Grid Translation (`shiftGVert`, `shiftEdge`) -/

/-- Translates a grid vertex by `(a, b) ∈ ℕ²`. -/
@[expose] def shiftGVert (a b : ℕ) : GVert → GVert
  | GVert.leaf cx cy => GVert.leaf (cx + a) (cy + b)
  | GVert.port cx cy s c =>
    GVert.port (cx + a) (cy + b) s (if s.1 = 0 ∨ s.1 = 2 then c + (a : ℝ) else c + (b : ℝ))

@[simp] theorem shiftGVert_leaf (a b cx cy : ℕ) :
    shiftGVert a b (GVert.leaf cx cy) = GVert.leaf (cx + a) (cy + b) := rfl

@[simp] theorem shiftGVert_port (a b cx cy : ℕ) (s : Fin 4) (c : ℝ) :
    shiftGVert a b (GVert.port cx cy s c) =
      GVert.port (cx + a) (cy + b) s (if s.1 = 0 ∨ s.1 = 2 then c + (a : ℝ) else c + (b : ℝ)) :=
  rfl

/-- Translates an edge of the grid multigraph by `(a, b) ∈ ℕ²`. -/
@[expose] def shiftEdge (a b : ℕ) (e : GVert × GVert) : GVert × GVert :=
  (shiftGVert a b e.1, shiftGVert a b e.2)

theorem shiftEdge_eq (a b : ℕ) (e : GVert × GVert) :
    shiftEdge a b e = (shiftGVert a b e.1, shiftGVert a b e.2) := rfl

theorem shiftGVert_injective (a b : ℕ) : Function.Injective (shiftGVert a b) := by
  intro v₁ v₂ h
  cases v₁ <;> cases v₂ <;>
    simp only [shiftGVert, GVert.leaf.injEq, GVert.port.injEq, reduceCtorEq] at h
  · exact congrArg₂ GVert.leaf (by omega) (by omega)
  · rcases h with ⟨h1, h2, rfl, h4⟩
    split_ifs at h4 <;> (congr 1 <;> first | omega | linarith)

theorem gEdgeCost_shiftEdge (a b : ℕ) (e : GVert × GVert) :
    gEdgeCost (shiftEdge a b e) = gEdgeCost e := by
  have hpos : ∀ v : GVert, (shiftGVert a b v).pos =
      mkPlane (v.pos 0 + (a : ℝ)) (v.pos 1 + (b : ℝ)) := by
    intro v
    cases v with
    | leaf cx cy =>
      simp only [shiftGVert, GVert.pos, mkPlane_zero, mkPlane_one]; congr 1 <;> push_cast <;> ring
    | port cx cy s c =>
      rcases s with ⟨sv, hsv⟩
      have hcases : sv = 0 ∨ sv = 1 ∨ sv = 2 ∨ sv = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · simp [shiftGVert, GVert.pos, mkPlane_zero, mkPlane_one]
      · simp only [shiftGVert, GVert.pos, mkPlane_zero, mkPlane_one, OfNat.one_ne_ofNat]
        congr 1; push_cast; ring
      · simp only [shiftGVert, GVert.pos, mkPlane_zero, mkPlane_one, or_true, ↓reduceIte]
        congr 1; push_cast; ring
      · simp [shiftGVert, GVert.pos, mkPlane_zero, mkPlane_one]
  unfold gEdgeCost shiftEdge
  rw [hpos, hpos, dist_eq_sqrt_plane, dist_eq_sqrt_plane]
  simp only [mkPlane_zero, mkPlane_one]
  congr 1; ring

theorem shiftEdge_vBridge {a b u cy : ℕ} (hu : 1 ≤ u) (y : ℝ) :
    shiftEdge a b (mkVBridge u cy y) = mkVBridge (u + a) (cy + b) (y + (b : ℝ)) := by
  simp [shiftEdge, mkVBridge, shiftGVert, show u - 1 + a = u + a - 1 by omega]

theorem shiftEdge_isVBridgeAt {a b u cy : ℕ} {y : ℝ} {e : GVert × GVert}
    (hv : IsVBridgeAt u cy y e) :
    IsVBridgeAt (u + a) (cy + b) (y + (b : ℝ)) (shiftEdge a b e) := by
  rcases hv with ⟨hu, heq | hsw⟩
  · refine ⟨by omega, Or.inl ?_⟩
    rw [heq]; simp [shiftEdge, mkVBridge, shiftGVert, show u - 1 + a = u + a - 1 by omega]
  · refine ⟨by omega, Or.inr ?_⟩
    rw [hsw]; simp [shiftEdge, mkVBridge, Prod.swap, shiftGVert,
      show u - 1 + a = u + a - 1 by omega]

theorem shiftEdge_isHBridgeAt {a b cx v : ℕ} {x : ℝ} {e : GVert × GVert}
    (hh : IsHBridgeAt cx v x e) :
    IsHBridgeAt (cx + a) (v + b) (x + (a : ℝ)) (shiftEdge a b e) := by
  rcases hh with ⟨hv, heq | hsw⟩
  · refine ⟨by omega, Or.inl ?_⟩
    rw [heq]; simp [shiftEdge, mkHBridge, shiftGVert, show v - 1 + b = v + b - 1 by omega]
  · refine ⟨by omega, Or.inr ?_⟩
    rw [hsw]; simp [shiftEdge, mkHBridge, Prod.swap, shiftGVert,
      show v - 1 + b = v + b - 1 by omega]

theorem shiftEdge_inGrid {L a b : ℕ} (ha : a < L) (hb : b < L) {v : GVert}
    (hv : v.inGrid L) :
    (∀ cx cy, v.cell = (cx, cy) → cx < L ∧ cy < L) → (shiftGVert a b v).inGrid L := by
  intro hlt
  cases v with
  | leaf cx cy =>
    have hc := hlt cx cy rfl
    exact ⟨by omega, by omega⟩
  | port cx cy s c =>
    have hc := hlt cx cy rfl
    rcases hv with ⟨_, _, hcoord⟩
    refine ⟨by omega, by omega, ?_⟩
    split_ifs at hcoord ⊢ with hs
    · constructor <;> (push_cast; linarith)
    · constructor <;> (push_cast; linarith)

theorem shiftEdge_valid {L a b : ℕ} (ha : a < L) (hb : b < L) {e : GVert × GVert}
    (hv : IsValidGridEdge L e)
    (hc1 : e.1.cell.1 < L ∧ e.1.cell.2 < L) (hc2 : e.2.cell.1 < L ∧ e.2.cell.2 < L) :
    IsValidGridEdge L (shiftEdge a b e) := by
  refine ⟨shiftEdge_inGrid ha hb hv.1 (fun cx cy h => by simpa [h] using hc1),
    shiftEdge_inGrid ha hb hv.2.1 (fun cx cy h => by simpa [h] using hc2), ?_⟩
  rcases hv.2.2 with hcell | ⟨u, cy, y, hvb⟩ | ⟨cx, v, x, hhb⟩
  · left
    cases h1 : e.1 <;> cases h2 : e.2 <;>
      (simp only [h1, h2, GVert.cell, Prod.mk.injEq] at hcell;
       simp [shiftEdge, h1, h2, shiftGVert, GVert.cell, hcell])
  · exact Or.inr (Or.inl ⟨u + a, cy + b, y + (b : ℝ), shiftEdge_isVBridgeAt hvb⟩)
  · exact Or.inr (Or.inr ⟨cx + a, v + b, x + (a : ℝ), shiftEdge_isHBridgeAt hhb⟩)

private theorem degree_map_shiftEdge_of_eq [DecidableEq GVert] {a b : ℕ}
    (H : List (GVert × GVert)) {x y : GVert} (hy : shiftGVert a b y = x) :
    degree (H.map (shiftEdge a b)) x = degree H y := by
  induction H with
  | nil => simp [degree_nil]
  | cons e es ih =>
    simp only [List.map_cons, degree_cons, ih]
    have he1 : (x = shiftGVert a b e.1) ↔ (y = e.1) :=
      ⟨fun h' => shiftGVert_injective a b (hy.trans h'), fun h' => h' ▸ hy.symm⟩
    have he2 : (x = shiftGVert a b e.2) ↔ (y = e.2) :=
      ⟨fun h' => shiftGVert_injective a b (hy.trans h'), fun h' => h' ▸ hy.symm⟩
    simp only [shiftEdge, ends, he1, he2]

private theorem degree_map_shiftEdge_of_not_mem [DecidableEq GVert] {a b : ℕ}
    (H : List (GVert × GVert)) {x : GVert} (hx : ∀ y, shiftGVert a b y ≠ x) :
    degree (H.map (shiftEdge a b)) x = 0 := by
  induction H with
  | nil => simp [degree_nil]
  | cons e es ih =>
    simp only [List.map_cons, degree_cons, ih, shiftEdge, ends]
    have h1 : x ≠ shiftGVert a b e.1 := Ne.symm (hx e.1)
    have h2 : x ≠ shiftGVert a b e.2 := Ne.symm (hx e.2)
    simp [h1, h2]

theorem even_degree_shiftEdge (a b : ℕ) [DecidableEq GVert] {H : List (GVert × GVert)}
    (he : ∀ x, Even (degree H x)) (x : GVert) : Even (degree (H.map (shiftEdge a b)) x) := by
  by_cases h : ∃ y, shiftGVert a b y = x
  · obtain ⟨y, hy⟩ := h
    rw [degree_map_shiftEdge_of_eq H hy]
    exact he y
  · push Not at h
    rw [degree_map_shiftEdge_of_not_mem H h]
    exact ⟨0, rfl⟩

theorem eqvGen_shiftEdge {a b : ℕ} {H : List (GVert × GVert)} {u v : GVert}
    (h : Relation.EqvGen (fun x y => (x, y) ∈ H) u v) :
    Relation.EqvGen (fun x y => (x, y) ∈ H.map (shiftEdge a b))
      (shiftGVert a b u) (shiftGVert a b v) := by
  induction h with
  | rel p q hpq =>
    exact Relation.EqvGen.rel _ _ (List.mem_map.mpr ⟨(p, q), hpq, rfl⟩)
  | refl p => exact Relation.EqvGen.refl _
  | symm p q _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans p q r _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

end Papers.arxiv_2209_05520
