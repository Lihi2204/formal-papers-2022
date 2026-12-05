module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Miller Hillberg, Erik Krohn, Alex
   Pahlow, "On the Complexity of Half-Guarding Monotone Polygons", arXiv:2204.13143,
   https://arxiv.org/abs/2204.13143. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import TauCeti.Geometry.Polygon.Simple
public import TauCeti.Topology.FilledHull
import Mathlib.Basic.Real.Basic

/-!
# Definitions for Half-Guarding Monotone Polygons (`arXiv:2204.13143`)

Core geometric definitions for Section 1.2 of Hannah Miller Hillberg, Erik Krohn, and Alex Pahlow,
*On the Complexity of Half-Guarding Monotone Polygons* (`arXiv:2204.13143`):

* Simple polygons in `EuclideanSpace ℝ (Fin 2)` via `TauCeti.SimplePolygon`.
* The closed polygonal region `polygonRegion P` (interior union boundary) via `TauCeti.filledHull`.
* `$x$-monotonicity` (`IsXMonotone`): every vertical line meets `∂P` in at most two points.
* Half-guard visibility (`HalfSees`) and half-guard covers (`IsHalfGuardCover`).
* The piecewise-linear floor/ceiling chain representation `XMonotoneChains` and its realization as
  an `$x$-monotone` `TauCeti.SimplePolygon` with `polygonRegion = XMonotoneChains.region`.

## Main definitions

* `Papers.arxiv_2204_13143.polygonRegion`: closed region `TauCeti.filledHull (∂P)`.
* `Papers.arxiv_2204_13143.IsXMonotone`: vertical lines meet the boundary in at most 2 points.
* `Papers.arxiv_2204_13143.HalfSees`: right-directed line-of-sight visibility inside `P`.
* `Papers.arxiv_2204_13143.IsHalfGuardCover`: finite point guard cover for `P`.
* `Papers.arxiv_2204_13143.XMonotoneChains`: strictly `$x$-increasing` floor and ceiling chains.
* `Papers.arxiv_2204_13143.evalPLField`, `Papers.arxiv_2204_13143.evalPL`: piecewise-linear
  interpolation along an `$x$-sorted` chain.

## Main results

* `Papers.arxiv_2204_13143.mem_segment_iff_lineHeight`: characterizes non-vertical closed segments
  via linear interpolation `lineHeight`.
* `Papers.arxiv_2204_13143.continuous_evalPL`: global continuity of piecewise-linear chain
  evaluation on `ℝ`.
-/

public section

namespace Papers.arxiv_2204_13143

open Set Function Topology

/-! ### Plane Coordinates and Vertical Reflection -/

/-- Construct a point `(x, y)` in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def mkPlane (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

@[simp]
theorem mkPlane_zero (x y : ℝ) : mkPlane x y 0 = x := rfl

@[simp]
theorem mkPlane_one (x y : ℝ) : mkPlane x y 1 = y := rfl

@[simp]
theorem mkPlane_eta (p : EuclideanSpace ℝ (Fin 2)) : mkPlane (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> rfl

theorem mkPlane_injective : Function.Injective (fun p : ℝ × ℝ ↦ mkPlane p.1 p.2) := by
  intro a b h
  ext
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h

/-- Vertical reflection `(x, y) ↦ (x, -y)` on the Euclidean plane as a linear isometry. -/
noncomputable def reflectY : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := mkPlane (p 0) (-p 1)
  invFun p := mkPlane (p 0) (-p 1)
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  map_add' p q := by
    ext i
    fin_cases i
    · simp
    · simp only [PiLp.add_apply, mkPlane_one, Fin.mk_one, Fin.isValue]; ring
  map_smul' r p := by ext i; fin_cases i <;> simp
  norm_map' p := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]

@[simp]
theorem reflectY_zero (p : EuclideanSpace ℝ (Fin 2)) : reflectY p 0 = p 0 := by
  change (mkPlane (p 0) (-p 1)) 0 = p 0; rfl

@[simp]
theorem reflectY_one (p : EuclideanSpace ℝ (Fin 2)) : reflectY p 1 = -p 1 := by
  change (mkPlane (p 0) (-p 1)) 1 = -p 1; rfl

@[simp]
theorem reflectY_mkPlane (x y : ℝ) : reflectY (mkPlane x y) = mkPlane x (-y) := by
  ext i; fin_cases i <;> simp

@[simp]
theorem reflectY_reflectY (p : EuclideanSpace ℝ (Fin 2)) : reflectY (reflectY p) = p :=
  reflectY.left_inv p

/-- Horizontal reflection `(x, y) ↦ (-x, y)` on the Euclidean plane as a linear isometry. -/
noncomputable def reflectX : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := mkPlane (-p 0) (p 1)
  invFun p := mkPlane (-p 0) (p 1)
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  map_add' p q := by
    ext i
    fin_cases i
    · change -((p + q) 0) = (-p 0) + (-q 0)
      simp only [PiLp.add_apply]
      ring
    · simp
  map_smul' r p := by ext i; fin_cases i <;> simp
  norm_map' p := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]

@[simp]
theorem reflectX_zero (p : EuclideanSpace ℝ (Fin 2)) : reflectX p 0 = -p 0 := by
  change (mkPlane (-p 0) (p 1)) 0 = -p 0; rfl

@[simp]
theorem reflectX_one (p : EuclideanSpace ℝ (Fin 2)) : reflectX p 1 = p 1 := by
  change (mkPlane (-p 0) (p 1)) 1 = p 1; rfl

@[simp]
theorem reflectX_mkPlane (x y : ℝ) : reflectX (mkPlane x y) = mkPlane (-x) y := by
  ext i; fin_cases i <;> simp

@[simp]
theorem reflectX_reflectX (p : EuclideanSpace ℝ (Fin 2)) : reflectX (reflectX p) = p :=
  reflectX.left_inv p

/-! ### Simple Polygons, `$x$-Monotonicity`, and Half-Guard Visibility -/

/-- The closed planar region (interior union boundary) bounded by a simple polygon `P` in
`EuclideanSpace ℝ (Fin 2)`, defined directly as `TauCeti.filledHull (P.toPolygon.boundary ℝ)`. -/
noncomputable def polygonRegion (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.filledHull (P.toPolygon.boundary ℝ)

theorem polygonRegion_eq_filledHull (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))) :
    polygonRegion P = TauCeti.filledHull (P.toPolygon.boundary ℝ) := by rfl

theorem mem_polygonRegion_iff (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)))
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ polygonRegion P ↔ p ∈ TauCeti.filledHull (P.toPolygon.boundary ℝ) := by rfl

/-- A simple polygon `P` is **`$x$-monotone`** (Section 1.2) if every vertical line intersects the
boundary of `P` in at most two points. -/
def IsXMonotone (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ x : ℝ, {p ∈ P.toPolygon.boundary ℝ | p 0 = x}.encard ≤ 2

theorem isXMonotone_iff (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsXMonotone P ↔ ∀ x : ℝ, {p ∈ P.toPolygon.boundary ℝ | p 0 = x}.encard ≤ 2 := by rfl

/-- Half-guard visibility (Section 1.2): a point `p` **sees** a point `q` in `P` if both lie in
`polygonRegion P`, `p 0 ≤ q 0`, and the closed line segment `segment ℝ p q` stays inside
`polygonRegion P`. -/
def HalfSees (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)))
    (p q : EuclideanSpace ℝ (Fin 2)) : Prop :=
  p ∈ polygonRegion P ∧ q ∈ polygonRegion P ∧ p 0 ≤ q 0 ∧ segment ℝ p q ⊆ polygonRegion P

theorem halfSees_iff (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)))
    (p q : EuclideanSpace ℝ (Fin 2)) :
    HalfSees P p q ↔
      p ∈ polygonRegion P ∧ q ∈ polygonRegion P ∧ p 0 ≤ q 0 ∧ segment ℝ p q ⊆ polygonRegion P := by
  rfl

/-- A finite set `G` of points is a **half-guard cover** of `P` if every guard lies in `P` and
every point of `P` is seen by some guard in `G`. -/
def IsHalfGuardCover (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)))
    (G : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∀ g ∈ G, g ∈ polygonRegion P) ∧ ∀ q ∈ polygonRegion P, ∃ g ∈ G, HalfSees P g q

theorem isHalfGuardCover_iff (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)))
    (G : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsHalfGuardCover P G ↔
      (∀ g ∈ G, g ∈ polygonRegion P) ∧ ∀ q ∈ polygonRegion P, ∃ g ∈ G, HalfSees P g q := by
  rfl

/-- The height at `x`-coordinate `t` of the line through `p` and `q` (when `p 0 ≠ q 0`). -/
@[expose] noncomputable def lineHeight (p q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  p 1 + (q 1 - p 1) * ((t - p 0) / (q 0 - p 0))

theorem lineHeight_eq (p q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    lineHeight p q t = p 1 + (q 1 - p 1) * ((t - p 0) / (q 0 - p 0)) := rfl

theorem lineHeight_left (p q : EuclideanSpace ℝ (Fin 2)) :
    lineHeight p q (p 0) = p 1 := by
  simp [lineHeight, sub_self, zero_div]

theorem lineHeight_right {p q : EuclideanSpace ℝ (Fin 2)} (h : p 0 ≠ q 0) :
    lineHeight p q (q 0) = q 1 := by
  have hne : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr h.symm
  simp [lineHeight, div_self hne]

theorem lineHeight_eq_convex (p q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    let lam := (t - p 0) / (q 0 - p 0)
    lineHeight p q t = (1 - lam) * p 1 + lam * q 1 := by
  dsimp only [lineHeight]
  ring

theorem mem_segment_iff_lineHeight {p q r : EuclideanSpace ℝ (Fin 2)} (h : p 0 < q 0) :
    r ∈ segment ℝ p q ↔ r 0 ∈ Icc (p 0) (q 0) ∧ r 1 = lineHeight p q (r 0) := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    have hdx : 0 < q 0 - p 0 := sub_pos.mpr h
    have hx : (a • p + b • q) 0 = p 0 + b * (q 0 - p 0) := by
      have ha' : a = 1 - b := by linarith
      simp [ha']; ring
    have hy : (a • p + b • q) 1 = p 1 + b * (q 1 - p 1) := by
      have ha' : a = 1 - b := by linarith
      simp [ha']; ring
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hx]; nlinarith
    · rw [hx]; nlinarith
    · rw [hy, lineHeight, hx]
      have : (p 0 + b * (q 0 - p 0) - p 0) / (q 0 - p 0) = b := by
        rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hdx.ne']
      rw [this]; ring
  · rintro ⟨⟨hx1, hx2⟩, hy⟩
    have hdx : 0 < q 0 - p 0 := sub_pos.mpr h
    set b := (r 0 - p 0) / (q 0 - p 0)
    refine ⟨1 - b, b, ?_, ?_, by ring, ?_⟩
    · rw [sub_nonneg, div_le_one hdx]; linarith
    · exact div_nonneg (sub_nonneg.mpr hx1) hdx.le
    · ext i
      fin_cases i
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue]
        have hb : b * (q 0 - p 0) = r 0 - p 0 := div_mul_cancel₀ _ hdx.ne'
        linarith
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
        rw [hy, lineHeight]
        ring

/-! ### Piecewise-Linear `$x$-Monotone` Chains -/

/-- Piecewise-linear evaluation of a chain `pts : List (K × K)` over an ordered field `K`. -/
@[expose] def evalPLField {K : Type*} [Field K] [LinearOrder K] : List (K × K) → K → K
  | [], _ => 0
  | [p], _ => p.2
  | p :: q :: rest, x =>
    if x ≤ q.1 then
      p.2 + (q.2 - p.2) * ((x - p.1) / (q.1 - p.1))
    else
      evalPLField (q :: rest) x

/-- Piecewise-linear evaluation of a real chain `pts : List (ℝ × ℝ)`. -/
noncomputable abbrev evalPL : List (ℝ × ℝ) → ℝ → ℝ := evalPLField

theorem evalPL_eq_evalPLField (pts : List (ℝ × ℝ)) (x : ℝ) :
    evalPL pts x = evalPLField pts x := rfl

theorem evalPLField_nil {K : Type*} [Field K] [LinearOrder K] (x : K) :
    evalPLField ([] : List (K × K)) x = 0 := rfl

theorem evalPLField_singleton {K : Type*} [Field K] [LinearOrder K] (p : K × K) (x : K) :
    evalPLField [p] x = p.2 := rfl

theorem evalPLField_cons_cons {K : Type*} [Field K] [LinearOrder K]
    (p q : K × K) (rest : List (K × K)) (x : K) :
    evalPLField (p :: q :: rest) x =
      if x ≤ q.1 then p.2 + (q.2 - p.2) * ((x - p.1) / (q.1 - p.1))
      else evalPLField (q :: rest) x := rfl

theorem evalPLField_cons_cons_le {K : Type*} [Field K] [LinearOrder K]
    (p q : K × K) (rest : List (K × K)) {x : K} (hx : x ≤ q.1) :
    evalPLField (p :: q :: rest) x = p.2 + (q.2 - p.2) * ((x - p.1) / (q.1 - p.1)) := by
  simp [evalPLField, hx]

theorem evalPLField_cons_cons_gt {K : Type*} [Field K] [LinearOrder K]
    (p q : K × K) (rest : List (K × K)) {x : K} (hx : q.1 < x) :
    evalPLField (p :: q :: rest) x = evalPLField (q :: rest) x := by
  simp [evalPLField, not_le.mpr hx]

theorem evalPLField_head {K : Type*} [Field K] [LinearOrder K]
    {pts : List (K × K)} (h2 : 2 ≤ pts.length) (hs : pts.Pairwise (fun a b ↦ a.1 < b.1)) :
    evalPLField pts (pts.head (List.ne_nil_of_length_pos (by omega))).1 =
      (pts.head (List.ne_nil_of_length_pos (by omega))).2 := by
  match pts with
  | p :: q :: rest =>
    have hpq : p.1 < q.1 := (List.pairwise_cons.mp hs).1 q (by simp)
    simp only [List.head_cons]
    rw [evalPLField_cons_cons_le _ _ _ hpq.le]
    simp

theorem evalPLField_getLast {K : Type*} [Field K] [LinearOrder K]
    {pts : List (K × K)} (h2 : 2 ≤ pts.length) (hs : pts.Pairwise (fun a b ↦ a.1 < b.1)) :
    evalPLField pts (pts.getLast (List.ne_nil_of_length_pos (by omega))).1 =
      (pts.getLast (List.ne_nil_of_length_pos (by omega))).2 := by
  induction pts with
  | nil => simp at h2
  | cons p tl ih =>
    match tl with
    | [] => simp at h2
    | [q] =>
      have hpq : p.1 < q.1 := (List.pairwise_cons.mp hs).1 q (by simp)
      have hne : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr hpq.ne'
      simp [evalPLField, div_self hne]
    | q :: r :: rest =>
      have hs' := (List.pairwise_cons.mp hs).2
      have hqlast : q.1 < ((q :: r :: rest).getLast (by simp)).1 := by
        have hmem : (q :: r :: rest).getLast (by simp) ∈ r :: rest := by
          change (r :: rest).getLast (by simp) ∈ r :: rest
          exact List.getLast_mem (by simp)
        exact (List.pairwise_cons.mp hs').1 _ hmem
      have hlast_eq : (p :: q :: r :: rest).getLast (by simp) =
          (q :: r :: rest).getLast (by simp) := rfl
      rw [hlast_eq, evalPLField_cons_cons_gt _ _ _ hqlast]
      exact ih (by simp) hs'

theorem evalPLField_mem {K : Type*} [Field K] [LinearOrder K]
    {pts : List (K × K)} (hs : pts.Pairwise (fun a b ↦ a.1 < b.1))
    {v : K × K} (hv : v ∈ pts) :
    evalPLField pts v.1 = v.2 := by
  induction pts with
  | nil => simp at hv
  | cons p tl ih =>
    match tl with
    | [] =>
      simp only [List.mem_singleton] at hv
      subst hv
      simp [evalPLField]
    | q :: rest =>
      have hp_lt := (List.pairwise_cons.mp hs).1
      have hs' := (List.pairwise_cons.mp hs).2
      rcases List.mem_cons.mp hv with hvp | hv'
      · subst hvp
        have hpq : v.1 < q.1 := hp_lt q (by simp)
        rw [evalPLField_cons_cons_le _ _ _ hpq.le]
        simp
      · rcases List.mem_cons.mp hv' with hvq | hv''
        · subst hvq
          have hpq : p.1 < v.1 := hp_lt v (by simp)
          have hne : v.1 - p.1 ≠ 0 := sub_ne_zero.mpr hpq.ne'
          rw [evalPLField_cons_cons_le _ _ _ le_rfl]
          simp [div_self hne]
        · have hqv : q.1 < v.1 := (List.pairwise_cons.mp hs').1 v hv''
          rw [evalPLField_cons_cons_gt _ _ _ hqv]
          exact ih hs' (List.mem_cons_of_mem q hv'')

theorem evalPLField_on_edge {K : Type*} [Field K] [LinearOrder K]
    {pts : List (K × K)} (hs : pts.Pairwise (fun a b ↦ a.1 < b.1))
    {i : ℕ} (hi : i + 1 < pts.length) {x : K}
    (hx1 : pts[i].1 ≤ x) (hx2 : x ≤ pts[i + 1].1) :
    evalPLField pts x =
      pts[i].2 + (pts[i + 1].2 - pts[i].2) * ((x - pts[i].1) / (pts[i + 1].1 - pts[i].1)) := by
  induction pts generalizing i with
  | nil => simp at hi
  | cons p tl ih =>
    match tl with
    | [] => simp at hi
    | q :: rest =>
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hx1 hx2 ⊢
        exact evalPLField_cons_cons_le p q rest hx2
      | succ j =>
        have hs' := (List.pairwise_cons.mp hs).2
        have hjlt : j + 1 < (q :: rest).length := by simpa using hi
        have hjlen : j < (q :: rest).length := by omega
        simp only [List.getElem_cons_succ] at hx1 hx2 ⊢
        by_cases hxq : x ≤ q.1
        · have hqle : q.1 ≤ (q :: rest)[j].1 := by
            cases j with
            | zero => simp
            | succ k =>
              have hklen : k < rest.length := by simpa using hjlen
              have hmem : rest[k] ∈ rest := List.getElem_mem hklen
              exact ((List.pairwise_cons.mp hs').1 _ hmem).le
          have hxeq : x = q.1 := le_antisymm hxq (hqle.trans hx1)
          have hjeq : (q :: rest)[j].1 = q.1 := le_antisymm (hx1.trans hxq) hqle
          have hj0 : j = 0 := by
            cases j with
            | zero => rfl
            | succ k =>
              have hklen : k < rest.length := by simpa using hjlen
              have hlt : q.1 < rest[k].1 := (List.pairwise_cons.mp hs').1 _ (List.getElem_mem hklen)
              exact absurd hjeq hlt.ne'
          subst hj0
          have hpq : p.1 < q.1 := (List.pairwise_cons.mp hs).1 q (by simp)
          have hne : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr hpq.ne'
          rw [hxeq, evalPLField_cons_cons_le _ _ _ le_rfl]
          simp [div_self hne]
        · rw [evalPLField_cons_cons_gt p q rest (lt_of_not_ge hxq)]
          exact ih hs' hjlt hx1 hx2

@[fun_prop]
theorem continuous_evalPL {pts : List (ℝ × ℝ)}
    (hs : pts.Pairwise (fun a b ↦ a.1 < b.1)) :
    Continuous (evalPL pts) := by
  induction pts with
  | nil => exact continuous_const
  | cons p tl ih =>
    match tl with
    | [] => exact continuous_const
    | q :: rest =>
      have hpq : p.1 < q.1 := (List.pairwise_cons.mp hs).1 q (by simp)
      have hs' := (List.pairwise_cons.mp hs).2
      have h1 : ContinuousOn (evalPL (p :: q :: rest)) (Iic q.1) := by
        have hlin : ContinuousOn (fun x ↦ p.2 + (q.2 - p.2) * ((x - p.1) / (q.1 - p.1)))
            (Iic q.1) := by fun_prop
        exact hlin.congr fun x hx ↦ evalPLField_cons_cons_le p q rest hx
      have h2 : ContinuousOn (evalPL (p :: q :: rest)) (Ici q.1) := by
        refine (ih hs').continuousOn.congr fun x hx ↦ ?_
        rcases eq_or_lt_of_le hx with rfl | hlt
        · have hne : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr hpq.ne'
          change evalPLField (p :: q :: rest) q.1 = evalPLField (q :: rest) q.1
          rw [evalPLField_cons_cons_le _ _ _ le_rfl, evalPLField_mem hs' (by simp)]
          simp [div_self hne]
        · exact evalPLField_cons_cons_gt p q rest hlt
      rw [← continuousOn_univ, ← Iic_union_Ici (a := q.1)]
      exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Ici

theorem continuousOn_evalPL {pts : List (ℝ × ℝ)}
    (hs : pts.Pairwise (fun a b ↦ a.1 < b.1)) :
    ContinuousOn (evalPL pts) (Icc (pts.headD (0, 0)).1 (pts.getLastD (0, 0)).1) :=
  (continuous_evalPL hs).continuousOn

/-- A pair of strictly `$x$-increasing` piecewise-linear chains (`floor` and `ceil`) sharing their
leftmost endpoint `l` and rightmost endpoint `r`, with `floor < ceil` strictly on `(l.1, r.1)`. -/
@[ext]
structure XMonotoneChains where
  /-- Floor vertices, strictly increasing in `x`-coordinate. -/
  floor : List (ℝ × ℝ)
  /-- Ceiling vertices, strictly increasing in `x`-coordinate. -/
  ceil : List (ℝ × ℝ)
  /-- The floor chain has at least two vertices. -/
  floor_two_le : 2 ≤ floor.length
  /-- The ceiling chain has at least two vertices. -/
  ceil_two_le : 2 ≤ ceil.length
  /-- Floor vertices have strictly increasing `x`-coordinates. -/
  floor_sorted : floor.Pairwise (fun a b ↦ a.1 < b.1)
  /-- Ceiling vertices have strictly increasing `x`-coordinates. -/
  ceil_sorted : ceil.Pairwise (fun a b ↦ a.1 < b.1)
  /-- Both chains start at the same leftmost point. -/
  left_eq : floor.head (List.ne_nil_of_length_pos (by omega)) =
    ceil.head (List.ne_nil_of_length_pos (by omega))
  /-- Both chains end at the same rightmost point. -/
  right_eq : floor.getLast (List.ne_nil_of_length_pos (by omega)) =
    ceil.getLast (List.ne_nil_of_length_pos (by omega))
  /-- Strictly between `l.x` and `r.x`, the floor lies strictly below the ceiling. -/
  floor_lt_ceil : ∀ x,
    (floor.head (List.ne_nil_of_length_pos (by omega))).1 < x →
    x < (floor.getLast (List.ne_nil_of_length_pos (by omega))).1 →
    evalPL floor x < evalPL ceil x

namespace XMonotoneChains

variable (C : XMonotoneChains)

/-- The floor list is nonempty. -/
theorem floor_ne_nil : C.floor ≠ [] :=
  List.ne_nil_of_length_pos (by have := C.floor_two_le; omega)

/-- The ceiling list is nonempty. -/
theorem ceil_ne_nil : C.ceil ≠ [] :=
  List.ne_nil_of_length_pos (by have := C.ceil_two_le; omega)

/-- The leftmost endpoint `(xL, yL)` of `C`. -/
def leftPt : ℝ × ℝ := C.floor.head C.floor_ne_nil

/-- The rightmost endpoint `(xR, yR)` of `C`. -/
def rightPt : ℝ × ℝ := C.floor.getLast C.floor_ne_nil

/-- Leftmost `x`-coordinate of `C`. -/
abbrev xL : ℝ := C.leftPt.1

/-- Rightmost `x`-coordinate of `C`. -/
abbrev xR : ℝ := C.rightPt.1

/-- Floor height function of `C`. -/
noncomputable abbrev floorFun (x : ℝ) : ℝ := evalPL C.floor x

/-- Ceiling height function of `C`. -/
noncomputable abbrev ceilFun (x : ℝ) : ℝ := evalPL C.ceil x

theorem xL_eq : C.xL = C.leftPt.1 := rfl

theorem xR_eq : C.xR = C.rightPt.1 := rfl

theorem floorFun_eq (x : ℝ) : C.floorFun x = evalPL C.floor x := rfl

theorem ceilFun_eq (x : ℝ) : C.ceilFun x = evalPL C.ceil x := rfl

theorem leftPt_eq_floor_head : C.leftPt = C.floor.head C.floor_ne_nil := by rfl

theorem rightPt_eq_floor_getLast : C.rightPt = C.floor.getLast C.floor_ne_nil := by rfl

theorem leftPt_eq_ceil_head : C.leftPt = C.ceil.head C.ceil_ne_nil :=
  C.left_eq

theorem rightPt_eq_ceil_getLast : C.rightPt = C.ceil.getLast C.ceil_ne_nil :=
  C.right_eq

theorem floor_getElem_zero_eq_leftPt :
    C.floor[0]'(by have := C.floor_two_le; omega) = C.leftPt := by
  rw [C.leftPt_eq_floor_head, List.head_eq_getElem]

theorem floor_getElem_last_eq_rightPt :
    C.floor[C.floor.length - 1]'(by have := C.floor_two_le; omega) = C.rightPt := by
  rw [C.rightPt_eq_floor_getLast, List.getLast_eq_getElem]

theorem ceil_getElem_zero_eq_leftPt :
    C.ceil[0]'(by have := C.ceil_two_le; omega) = C.leftPt := by
  rw [C.leftPt_eq_ceil_head, List.head_eq_getElem]

theorem ceil_getElem_last_eq_rightPt :
    C.ceil[C.ceil.length - 1]'(by have := C.ceil_two_le; omega) = C.rightPt := by
  rw [C.rightPt_eq_ceil_getLast, List.getLast_eq_getElem]

theorem floorFun_mem {v : ℝ × ℝ} (hv : v ∈ C.floor) : C.floorFun v.1 = v.2 :=
  evalPLField_mem C.floor_sorted hv

theorem ceilFun_mem {v : ℝ × ℝ} (hv : v ∈ C.ceil) : C.ceilFun v.1 = v.2 :=
  evalPLField_mem C.ceil_sorted hv

theorem floorFun_on_edge {i : ℕ} (hi : i + 1 < C.floor.length) {x : ℝ}
    (hx1 : C.floor[i].1 ≤ x) (hx2 : x ≤ C.floor[i + 1].1) :
    C.floorFun x = C.floor[i].2 +
      (C.floor[i + 1].2 - C.floor[i].2) *
        ((x - C.floor[i].1) / (C.floor[i + 1].1 - C.floor[i].1)) :=
  evalPLField_on_edge C.floor_sorted hi hx1 hx2

theorem ceilFun_on_edge {i : ℕ} (hi : i + 1 < C.ceil.length) {x : ℝ}
    (hx1 : C.ceil[i].1 ≤ x) (hx2 : x ≤ C.ceil[i + 1].1) :
    C.ceilFun x = C.ceil[i].2 +
      (C.ceil[i + 1].2 - C.ceil[i].2) *
        ((x - C.ceil[i].1) / (C.ceil[i + 1].1 - C.ceil[i].1)) :=
  evalPLField_on_edge C.ceil_sorted hi hx1 hx2

@[fun_prop]
theorem continuous_floorFun : Continuous C.floorFun :=
  continuous_evalPL C.floor_sorted

@[fun_prop]
theorem continuous_ceilFun : Continuous C.ceilFun :=
  continuous_evalPL C.ceil_sorted

theorem xL_lt_xR : C.xL < C.xR := by
  match h : C.floor with
  | [] => exact absurd h C.floor_ne_nil
  | [_] => have := C.floor_two_le; simp [h] at this
  | a :: b :: rest =>
    have hs := C.floor_sorted
    rw [h] at hs
    have hmem : (b :: rest).getLast (by simp) ∈ b :: rest := List.getLast_mem (by simp)
    have hlt := (List.pairwise_cons.mp hs).1 _ hmem
    simpa [xL, xR, leftPt, rightPt, h] using hlt

theorem floorFun_xL : C.floorFun C.xL = C.leftPt.2 :=
  evalPLField_head C.floor_two_le C.floor_sorted

theorem ceilFun_xL : C.ceilFun C.xL = C.leftPt.2 := by
  have h := evalPLField_head C.ceil_two_le C.ceil_sorted
  rw [← C.left_eq] at h
  exact h

theorem floorFun_xR : C.floorFun C.xR = C.rightPt.2 :=
  evalPLField_getLast C.floor_two_le C.floor_sorted

theorem ceilFun_xR : C.ceilFun C.xR = C.rightPt.2 := by
  have h := evalPLField_getLast C.ceil_two_le C.ceil_sorted
  rw [← C.right_eq] at h
  exact h

theorem floorFun_le_ceilFun {x : ℝ} (hxL : C.xL ≤ x) (hxR : x ≤ C.xR) :
    C.floorFun x ≤ C.ceilFun x := by
  rcases eq_or_lt_of_le hxL with rfl | h1
  · rw [C.floorFun_xL, C.ceilFun_xL]
  · rcases eq_or_lt_of_le hxR with rfl | h2
    · rw [C.floorFun_xR, C.ceilFun_xR]
    · exact (C.floor_lt_ceil x h1 h2).le

theorem continuousOn_floorFun : ContinuousOn C.floorFun (Icc C.xL C.xR) :=
  C.continuous_floorFun.continuousOn

theorem continuousOn_ceilFun : ContinuousOn C.ceilFun (Icc C.xL C.xR) :=
  C.continuous_ceilFun.continuousOn

/-- The analytic closed region `{p | xL ≤ p 0 ≤ xR ∧ floorFun (p 0) ≤ p 1 ≤ ceilFun (p 0)}`. -/
def region : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | C.xL ≤ p 0 ∧ p 0 ≤ C.xR ∧ C.floorFun (p 0) ≤ p 1 ∧ p 1 ≤ C.ceilFun (p 0)}

theorem mem_region_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ C.region ↔
      C.xL ≤ p 0 ∧ p 0 ≤ C.xR ∧ C.floorFun (p 0) ≤ p 1 ∧ p 1 ≤ C.ceilFun (p 0) := by rfl

private theorem evalPL_negY (pts : List (ℝ × ℝ)) (t : ℝ) :
    evalPL (pts.map fun p ↦ (p.1, -p.2)) t = -evalPL pts t := by
  induction pts with
  | nil => simp [evalPL, evalPLField]
  | cons a tl ih =>
    match tl with
    | [] => simp [evalPL, evalPLField]
    | b :: rest =>
      simp only [List.map_cons, evalPL, evalPLField]
      split_ifs
      · ring
      · simpa [evalPL] using ih

/-- Vertical reflection of `XMonotoneChains` (negating `y` and swapping floor and ceiling). -/
def reflect : XMonotoneChains where
  floor := C.ceil.map fun p ↦ (p.1, -p.2)
  ceil := C.floor.map fun p ↦ (p.1, -p.2)
  floor_two_le := by simpa using C.ceil_two_le
  ceil_two_le := by simpa using C.floor_two_le
  floor_sorted := by
    rw [List.pairwise_map]
    exact C.ceil_sorted
  ceil_sorted := by
    rw [List.pairwise_map]
    exact C.floor_sorted
  left_eq := by
    simp only [List.head_map]
    exact congrArg (fun p : ℝ × ℝ ↦ (p.1, -p.2)) C.left_eq.symm
  right_eq := by
    simp only [List.getLast_map]
    exact congrArg (fun p : ℝ × ℝ ↦ (p.1, -p.2)) C.right_eq.symm
  floor_lt_ceil := by
    intro x h1 h2
    rw [evalPL_negY, evalPL_negY, neg_lt_neg_iff]
    simp only [List.head_map, List.getLast_map] at h1 h2
    rw [← C.left_eq] at h1
    rw [← C.right_eq] at h2
    exact C.floor_lt_ceil x h1 h2

theorem reflect_xL : C.reflect.xL = C.xL := by
  simp only [xL, leftPt, reflect, List.head_map]
  rw [← C.left_eq]

theorem reflect_xR : C.reflect.xR = C.xR := by
  simp only [xR, rightPt, reflect, List.getLast_map]
  rw [← C.right_eq]

theorem reflect_floor : C.reflect.floor = C.ceil.map fun p ↦ (p.1, -p.2) := by rfl

theorem reflect_ceil : C.reflect.ceil = C.floor.map fun p ↦ (p.1, -p.2) := by rfl

theorem reflect_floor_length : C.reflect.floor.length = C.ceil.length := by
  simp [reflect_floor]

theorem reflect_ceil_length : C.reflect.ceil.length = C.floor.length := by
  simp [reflect_ceil]

theorem reflect_floorFun (x : ℝ) : C.reflect.floorFun x = -C.ceilFun x :=
  evalPL_negY C.ceil x

theorem reflect_ceilFun (x : ℝ) : C.reflect.ceilFun x = -C.floorFun x :=
  evalPL_negY C.floor x

theorem mem_reflect_region_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ C.reflect.region ↔ reflectY p ∈ C.region := by
  simp only [mem_region_iff, reflect_xL, reflect_xR, reflect_floorFun, reflect_ceilFun,
    reflectY_zero, reflectY_one]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, by linarith, by linarith⟩

end XMonotoneChains

end Papers.arxiv_2204_13143
