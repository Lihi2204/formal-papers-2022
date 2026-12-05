module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Reflections in an
   octagonal mirror maze", arXiv:2206.11413, https://arxiv.org/abs/2206.11413. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Projection
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Data.Int.GCD
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Octagonal Reflection Geometry (Lemmas 3, 4, and Observation 5)

This module formalizes Section 4 (Lemmas 3–4 and Observation 5) of David Eppstein's
*Reflections in an octagonal mirror maze* (`arXiv:2206.11413`) on Mathlib's Euclidean plane
`E2 := EuclideanSpace ℝ (Fin 2)` using `Submodule.reflection` and `EuclideanGeometry.reflection`.

## Main definitions

* `Papers.arxiv_2206_11413.E2`: the Euclidean plane `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2206_11413.toE2`, `intGrid`: embedding of the integer grid `ℤ × ℤ` in `E2`.
* `Papers.arxiv_2206_11413.MirrorKind`, `OctMirror`: horizontal, vertical, and `±45°` diagonal
  mirror orientations and integer-offset mirror lines `OctMirror.line : AffineSubspace ℝ E2`.
* `Papers.arxiv_2206_11413.D4`: the 8-element dihedral symmetry group tracking both ray direction
  and left-right orientation across octagonal reflections.
* `Papers.arxiv_2206_11413.raySet`, `gridLines`: Euclidean rays and parallel integer-grid line
  families.

## Main results

* `Papers.arxiv_2206_11413.MirrorKind.reflectVecE2_eq_submodule_reflection` and
  `OctMirror.reflectPointE2_eq_euclidean_reflection`: exact equivalence with Mathlib's
  `Submodule.reflection` and `EuclideanGeometry.reflection`.
* `Papers.arxiv_2206_11413.reflected_direction_mem_eight`: **Lemma 3** (`lem:8reflex`).
* `Papers.arxiv_2206_11413.reflected_ray_infinitely_many_grid_points`: **Lemma 4**
  (`lem:reflex-integer`).
* `Papers.arxiv_2206_11413.gridLines_subdiv_vertical`, `gridLines_subdiv_horizontal`,
  `gridLines_subdiv_diagPos`, `gridLines_subdiv_diagNeg`, and `gridLines_subdiv_octSegment`:
  **Observation 5** (`obs:grid-subdiv`).
-/

namespace Papers.arxiv_2206_11413

public section

/-! ### Euclidean Plane and Integer Grid -/

/-- The Euclidean plane `ℝ²` equipped with its standard inner product and metric. -/
public abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct a point/vector in `E2` from its two real coordinates. -/
@[expose] def mkE2 (x y : ℝ) : E2 :=
  WithLp.toLp 2 ![x, y]

/-- Embed an integer grid point `p : ℤ × ℤ` into `E2`. -/
@[expose] def toE2 (p : ℤ × ℤ) : E2 :=
  mkE2 (p.1 : ℝ) (p.2 : ℝ)

/-- The integer grid `ℤ²` inside the Euclidean plane `E2`. -/
def intGrid : Set E2 :=
  Set.range toE2

@[simp]
theorem mkE2_zero (x y : ℝ) : mkE2 x y 0 = x := rfl

@[simp]
theorem mkE2_one (x y : ℝ) : mkE2 x y 1 = y := rfl

@[simp]
theorem toE2_zero (p : ℤ × ℤ) : toE2 p 0 = (p.1 : ℝ) := rfl

@[simp]
theorem toE2_one (p : ℤ × ℤ) : toE2 p 1 = (p.2 : ℝ) := rfl

theorem e2_ext {u v : E2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

theorem toE2_injective : Function.Injective toE2 := by
  intro p q h
  have h0 : (p.1 : ℝ) = (q.1 : ℝ) := congrArg (fun u : E2 => u 0) h
  have h1 : (p.2 : ℝ) = (q.2 : ℝ) := congrArg (fun u : E2 => u 1) h
  exact Prod.ext (Int.cast_injective h0) (Int.cast_injective h1)

theorem toE2_add (p q : ℤ × ℤ) : toE2 (p.1 + q.1, p.2 + q.2) = toE2 p + toE2 q := by
  apply e2_ext <;> simp

theorem toE2_sub (p q : ℤ × ℤ) : toE2 (p.1 - q.1, p.2 - q.2) = toE2 p - toE2 q := by
  apply e2_ext <;> simp

theorem toE2_smul (k : ℤ) (p : ℤ × ℤ) : toE2 (k * p.1, k * p.2) = (k : ℝ) • toE2 p := by
  apply e2_ext <;> simp

theorem inner_e2 (u v : E2) : @inner ℝ E2 _ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem dist_mkE2 (x₁ y₁ x₂ y₂ : ℝ) :
    dist (mkE2 x₁ y₁) (mkE2 x₂ y₂) = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [mkE2_zero, mkE2_one, Real.dist_eq, sq_abs]

theorem mem_intGrid_iff (q : E2) : q ∈ intGrid ↔ ∃ p : ℤ × ℤ, toE2 p = q := Iff.rfl

/-! ### Octagonal Mirror Orientations and Lines -/

/-- The four octagonal mirror orientations: horizontal, vertical, slope `+1`, and slope `-1`. -/
inductive MirrorKind
  | horizontal
  | vertical
  | diagPos
  | diagNeg
  deriving DecidableEq, Repr

/-- Unit integer direction vector along a mirror of orientation `k`. -/
@[expose] def MirrorKind.dirVec : MirrorKind → ℤ × ℤ
  | .horizontal => (1, 0)
  | .vertical => (0, 1)
  | .diagPos => (1, 1)
  | .diagNeg => (1, -1)

theorem MirrorKind.dirVec_horizontal : MirrorKind.horizontal.dirVec = (1, 0) := rfl
theorem MirrorKind.dirVec_vertical : MirrorKind.vertical.dirVec = (0, 1) := rfl
theorem MirrorKind.dirVec_diagPos : MirrorKind.diagPos.dirVec = (1, 1) := rfl
theorem MirrorKind.dirVec_diagNeg : MirrorKind.diagNeg.dirVec = (1, -1) := rfl

/-- Primitive integer normal vector to a mirror of orientation `k`. -/
@[expose] def MirrorKind.normalVec : MirrorKind → ℤ × ℤ
  | .horizontal => (0, 1)
  | .vertical => (1, 0)
  | .diagPos => (-1, 1)
  | .diagNeg => (1, 1)

theorem MirrorKind.normalVec_horizontal : MirrorKind.horizontal.normalVec = (0, 1) := rfl
theorem MirrorKind.normalVec_vertical : MirrorKind.vertical.normalVec = (1, 0) := rfl
theorem MirrorKind.normalVec_diagPos : MirrorKind.diagPos.normalVec = (-1, 1) := rfl
theorem MirrorKind.normalVec_diagNeg : MirrorKind.diagNeg.normalVec = (1, 1) := rfl

/-- Linear reflection of an integer vector across a mirror of orientation `k`. -/
@[expose] def MirrorKind.reflectVec : MirrorKind → ℤ × ℤ → ℤ × ℤ
  | .horizontal, (x, y) => (x, -y)
  | .vertical, (x, y) => (-x, y)
  | .diagPos, (x, y) => (y, x)
  | .diagNeg, (x, y) => (-y, -x)

theorem MirrorKind.reflectVec_horizontal (v : ℤ × ℤ) :
    MirrorKind.horizontal.reflectVec v = (v.1, -v.2) := rfl
theorem MirrorKind.reflectVec_vertical (v : ℤ × ℤ) :
    MirrorKind.vertical.reflectVec v = (-v.1, v.2) := rfl
theorem MirrorKind.reflectVec_diagPos (v : ℤ × ℤ) :
    MirrorKind.diagPos.reflectVec v = (v.2, v.1) := rfl
theorem MirrorKind.reflectVec_diagNeg (v : ℤ × ℤ) :
    MirrorKind.diagNeg.reflectVec v = (-v.2, -v.1) := rfl

/-- Linear reflection of a real Euclidean vector across a mirror of orientation `k`. -/
@[expose] def MirrorKind.reflectVecE2 (k : MirrorKind) (v : E2) : E2 :=
  match k with
  | .horizontal => mkE2 (v 0) (-(v 1))
  | .vertical => mkE2 (-(v 0)) (v 1)
  | .diagPos => mkE2 (v 1) (v 0)
  | .diagNeg => mkE2 (-(v 1)) (-(v 0))

/-- Direction 1D subspace `ℝ ∙ dirVec` of a mirror of orientation `k` inside `E2`. -/
def MirrorKind.directionSubmodule (k : MirrorKind) : Submodule ℝ E2 :=
  ℝ ∙ toE2 k.dirVec

theorem MirrorKind.reflectVecE2_toE2 (k : MirrorKind) (v : ℤ × ℤ) :
    k.reflectVecE2 (toE2 v) = toE2 (k.reflectVec v) := by
  cases k <;> apply e2_ext <;> simp [reflectVecE2, reflectVec]

theorem MirrorKind.reflectVecE2_involutive (k : MirrorKind) :
    Function.Involutive k.reflectVecE2 := by
  intro v; cases k <;> apply e2_ext <;> simp [reflectVecE2]

theorem MirrorKind.reflectVec_involutive (k : MirrorKind) :
    Function.Involutive k.reflectVec := by
  rintro ⟨x, y⟩; cases k <;> simp [reflectVec]

/-- Linear reflection formula matches Mathlib's orthogonal `Submodule.reflection`. -/
theorem MirrorKind.reflectVecE2_eq_submodule_reflection (k : MirrorKind) (v : E2) :
    k.reflectVecE2 v = Submodule.reflection k.directionSubmodule v := by
  have hmem_dir : toE2 k.dirVec ∈ k.directionSubmodule :=
    Submodule.mem_span_singleton_self _
  have hmem_norm : toE2 k.normalVec ∈ k.directionSubmoduleᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [MirrorKind.directionSubmodule, Submodule.mem_span_singleton] at hu
    rcases hu with ⟨c, rfl⟩
    rw [inner_smul_left]
    have hdot : @inner ℝ E2 _ (toE2 k.dirVec) (toE2 k.normalVec) = 0 := by
      cases k <;> simp [inner_e2, dirVec, normalVec]
    simp [hdot]
  have hfix : Submodule.reflection k.directionSubmodule (toE2 k.dirVec) = toE2 k.dirVec :=
    Submodule.reflection_mem_subspace_eq_self hmem_dir
  have hneg : Submodule.reflection k.directionSubmodule (toE2 k.normalVec) = -toE2 k.normalVec :=
    Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hmem_norm
  have hdecomp : ∃ a b : ℝ,
      v = a • toE2 k.dirVec + b • toE2 k.normalVec ∧
      k.reflectVecE2 v = a • toE2 k.dirVec - b • toE2 k.normalVec := by
    cases k with
    | horizontal =>
      refine ⟨v 0, v 1, ?_, ?_⟩
      · apply e2_ext <;> simp [dirVec, normalVec]
      · apply e2_ext <;> simp [reflectVecE2, dirVec, normalVec]
    | vertical =>
      refine ⟨v 1, v 0, ?_, ?_⟩
      · apply e2_ext <;> simp [dirVec, normalVec]
      · apply e2_ext <;> simp [reflectVecE2, dirVec, normalVec]
    | diagPos =>
      refine ⟨(v 0 + v 1) / 2, (v 1 - v 0) / 2, ?_, ?_⟩
      · apply e2_ext <;> simp [dirVec, normalVec] <;> ring
      · apply e2_ext <;> simp [reflectVecE2, dirVec, normalVec] <;> ring
    | diagNeg =>
      refine ⟨(v 0 - v 1) / 2, (v 0 + v 1) / 2, ?_, ?_⟩
      · apply e2_ext <;> simp [dirVec, normalVec] <;> ring
      · apply e2_ext <;> simp [reflectVecE2, dirVec, normalVec] <;> ring
  rcases hdecomp with ⟨a, b, hv, href⟩
  conv_rhs => rw [hv]
  rw [map_add, map_smul, map_smul, hfix, hneg, smul_neg, ← sub_eq_add_neg, ← href]

/-- An octagonal mirror line passing through integer grid points, specified by orientation `kind`
and integer `offset`: `y = offset` (`horizontal`), `x = offset` (`vertical`),
`y - x = offset` (`diagPos`), or `x + y = offset` (`diagNeg`). -/
@[ext]
structure OctMirror where
  /-- Orientation of the octagonal mirror line. -/
  kind : MirrorKind
  /-- Integer affine offset determining the mirror line equation. -/
  offset : ℤ
  deriving DecidableEq, Repr

/-- Construct the octagonal mirror line of orientation `k` passing through integer point `p`. -/
@[expose] def OctMirror.ofKindPoint (k : MirrorKind) (p : ℤ × ℤ) : OctMirror :=
  ⟨k, match k with
    | .horizontal => p.2
    | .vertical => p.1
    | .diagPos => p.2 - p.1
    | .diagNeg => p.1 + p.2⟩

theorem OctMirror.ofKindPoint_kind (k : MirrorKind) (p : ℤ × ℤ) :
    (OctMirror.ofKindPoint k p).kind = k := rfl

theorem OctMirror.ofKindPoint_horizontal (p : ℤ × ℤ) :
    OctMirror.ofKindPoint .horizontal p = ⟨.horizontal, p.2⟩ := rfl
theorem OctMirror.ofKindPoint_vertical (p : ℤ × ℤ) :
    OctMirror.ofKindPoint .vertical p = ⟨.vertical, p.1⟩ := rfl
theorem OctMirror.ofKindPoint_diagPos (p : ℤ × ℤ) :
    OctMirror.ofKindPoint .diagPos p = ⟨.diagPos, p.2 - p.1⟩ := rfl
theorem OctMirror.ofKindPoint_diagNeg (p : ℤ × ℤ) :
    OctMirror.ofKindPoint .diagNeg p = ⟨.diagNeg, p.1 + p.2⟩ := rfl

/-- A canonical integer grid base point lying on the mirror line `m`. -/
@[expose] def OctMirror.basePoint (m : OctMirror) : ℤ × ℤ :=
  match m.kind with
  | .horizontal => (0, m.offset)
  | .vertical => (m.offset, 0)
  | .diagPos => (0, m.offset)
  | .diagNeg => (0, m.offset)

/-- The affine line in `E2` defined by an octagonal mirror `m`. -/
noncomputable def OctMirror.line (m : OctMirror) : AffineSubspace ℝ E2 :=
  AffineSubspace.mk' (toE2 m.basePoint) m.kind.directionSubmodule

theorem OctMirror.basePoint_mem_line (m : OctMirror) : toE2 m.basePoint ∈ m.line :=
  AffineSubspace.self_mem_mk' _ _

instance OctMirror.line_nonempty (m : OctMirror) : Nonempty m.line :=
  ⟨⟨toE2 m.basePoint, m.basePoint_mem_line⟩⟩

theorem OctMirror.line_direction (m : OctMirror) :
    m.line.direction = m.kind.directionSubmodule :=
  AffineSubspace.direction_mk' _ _

theorem OctMirror.mem_line_iff (m : OctMirror) (p : E2) :
    p ∈ m.line ↔
      match m.kind with
      | .horizontal => p 1 = (m.offset : ℝ)
      | .vertical => p 0 = (m.offset : ℝ)
      | .diagPos => p 1 - p 0 = (m.offset : ℝ)
      | .diagNeg => p 0 + p 1 = (m.offset : ℝ) := by
  rw [line, AffineSubspace.mem_mk', MirrorKind.directionSubmodule, Submodule.mem_span_singleton]
  rcases m with ⟨k, c⟩
  cases k with
  | horizontal =>
    constructor
    · rintro ⟨t, ht⟩
      have h1 := congrArg (fun u : E2 => u 1) ht
      simp [basePoint, MirrorKind.dirVec] at h1
      linarith
    · intro h
      refine ⟨p 0, e2_ext ?_ ?_⟩
      · simp [basePoint, MirrorKind.dirVec]
      · simp [basePoint, MirrorKind.dirVec]; linarith
  | vertical =>
    constructor
    · rintro ⟨t, ht⟩
      have h0 := congrArg (fun u : E2 => u 0) ht
      simp [basePoint, MirrorKind.dirVec] at h0
      linarith
    · intro h
      refine ⟨p 1, e2_ext ?_ ?_⟩
      · simp [basePoint, MirrorKind.dirVec]; linarith
      · simp [basePoint, MirrorKind.dirVec]
  | diagPos =>
    constructor
    · rintro ⟨t, ht⟩
      have h0 := congrArg (fun u : E2 => u 0) ht
      have h1 := congrArg (fun u : E2 => u 1) ht
      simp [basePoint, MirrorKind.dirVec] at h0 h1
      linarith
    · intro h
      refine ⟨p 0, e2_ext ?_ ?_⟩
      · simp [basePoint, MirrorKind.dirVec]
      · simp [basePoint, MirrorKind.dirVec]; linarith
  | diagNeg =>
    constructor
    · rintro ⟨t, ht⟩
      have h0 := congrArg (fun u : E2 => u 0) ht
      have h1 := congrArg (fun u : E2 => u 1) ht
      simp [basePoint, MirrorKind.dirVec] at h0 h1
      linarith
    · intro h
      refine ⟨p 0, e2_ext ?_ ?_⟩
      · simp [basePoint, MirrorKind.dirVec]
      · simp [basePoint, MirrorKind.dirVec]; linarith

theorem OctMirror.ofKindPoint_mem_line (k : MirrorKind) (p : ℤ × ℤ) :
    toE2 p ∈ (OctMirror.ofKindPoint k p).line := by
  rw [mem_line_iff]
  cases k <;> simp [ofKindPoint]

/-- Reflection of an integer grid point across an octagonal mirror line `m`. -/
@[expose] def OctMirror.reflectInt (m : OctMirror) (p : ℤ × ℤ) : ℤ × ℤ :=
  match m.kind with
  | .horizontal => (p.1, 2 * m.offset - p.2)
  | .vertical => (2 * m.offset - p.1, p.2)
  | .diagPos => (p.2 - m.offset, p.1 + m.offset)
  | .diagNeg => (m.offset - p.2, m.offset - p.1)

/-- Reflection of a real point in `E2` across an octagonal mirror line `m`. -/
@[expose] def OctMirror.reflectPointE2 (m : OctMirror) (p : E2) : E2 :=
  match m.kind with
  | .horizontal => mkE2 (p 0) (2 * (m.offset : ℝ) - p 1)
  | .vertical => mkE2 (2 * (m.offset : ℝ) - p 0) (p 1)
  | .diagPos => mkE2 (p 1 - (m.offset : ℝ)) (p 0 + (m.offset : ℝ))
  | .diagNeg => mkE2 ((m.offset : ℝ) - p 1) ((m.offset : ℝ) - p 0)

theorem OctMirror.reflectInt_involutive (m : OctMirror) : Function.Involutive m.reflectInt := by
  rintro ⟨x, y⟩
  rcases m with ⟨k, c⟩
  cases k <;> simp [reflectInt]

theorem OctMirror.reflectPointE2_toE2 (m : OctMirror) (p : ℤ × ℤ) :
    m.reflectPointE2 (toE2 p) = toE2 (m.reflectInt p) := by
  rcases m with ⟨k, c⟩
  cases k <;> apply e2_ext <;> simp [reflectPointE2, reflectInt]

/-- Affine reflection formula matches Mathlib's `EuclideanGeometry.reflection`. -/
theorem OctMirror.reflectPointE2_eq_euclidean_reflection (m : OctMirror) (p : E2) :
    m.reflectPointE2 p = EuclideanGeometry.reflection m.line p := by
  rw [EuclideanGeometry.reflection_apply_of_mem m.line p m.basePoint_mem_line]
  have hdir : m.line.direction = m.kind.directionSubmodule := m.line_direction
  have hlin : Submodule.reflection m.line.direction (p -ᵥ toE2 m.basePoint) =
      m.kind.reflectVecE2 (p - toE2 m.basePoint) := by
    rw [hdir, ← MirrorKind.reflectVecE2_eq_submodule_reflection]; rfl
  rw [hlin]
  rcases m with ⟨k, c⟩
  cases k <;> apply e2_ext <;> simp [reflectPointE2, MirrorKind.reflectVecE2, basePoint] <;> ring

/-- Reflecting the Euclidean plane across any octagonal mirror with integer offset maps the
integer grid bijectively onto itself. -/
theorem OctMirror.reflection_image_intGrid (m : OctMirror) :
    EuclideanGeometry.reflection m.line '' intGrid = intGrid := by
  ext q
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    rw [← m.reflectPointE2_eq_euclidean_reflection, m.reflectPointE2_toE2]
    exact ⟨m.reflectInt p, rfl⟩
  · rintro ⟨p, rfl⟩
    refine ⟨toE2 (m.reflectInt p), ⟨m.reflectInt p, rfl⟩, ?_⟩
    rw [← m.reflectPointE2_eq_euclidean_reflection, m.reflectPointE2_toE2,
      m.reflectInt_involutive p]

/-! ### The Dihedral Symmetry Group `D4` (Direction and Left-Right Orientation) -/

/-- The 8-element dihedral group `D4` generated by horizontal, vertical, and `±45°` reflections,
simultaneously tracking a ray's direction `g.act v₀` and its left-right orientation `g.det`. -/
@[ext]
structure D4 where
  /-- Whether the two coordinates are swapped. -/
  swap : Bool
  /-- Whether the first output coordinate is negated. -/
  negX : Bool
  /-- Whether the second output coordinate is negated. -/
  negY : Bool
  deriving DecidableEq, Repr

/-- Identity element of `D4`. -/
@[expose] def D4.id : D4 := ⟨false, false, false⟩

/-- All 8 elements of `D4` in a canonical list. -/
@[expose] def D4.all : List D4 :=
  [ ⟨false, false, false⟩, ⟨false, false, true⟩,
    ⟨false, true, false⟩,  ⟨false, true, true⟩,
    ⟨true, false, false⟩,  ⟨true, false, true⟩,
    ⟨true, true, false⟩,   ⟨true, true, true⟩ ]

/-- Action of `g ∈ D4` on an integer vector `(x, y)`. -/
@[expose] def D4.act (g : D4) (v : ℤ × ℤ) : ℤ × ℤ :=
  let a := if g.swap then v.2 else v.1
  let b := if g.swap then v.1 else v.2
  (if g.negX then -a else a, if g.negY then -b else b)

theorem D4.act_mk (s nx ny : Bool) (v : ℤ × ℤ) :
    (D4.mk s nx ny).act v =
      (if nx then -(if s then v.2 else v.1) else (if s then v.2 else v.1),
       if ny then -(if s then v.1 else v.2) else (if s then v.1 else v.2)) := rfl

/-- Action of `g ∈ D4` on a real Euclidean vector `v : E2`. -/
@[expose] def D4.actE2 (g : D4) (v : E2) : E2 :=
  let a := if g.swap then v 1 else v 0
  let b := if g.swap then v 0 else v 1
  mkE2 (if g.negX then -a else a) (if g.negY then -b else b)

/-- Determinant (`+1` if orientation-preserving, `-1` if orientation-reversing) of `g ∈ D4`. -/
@[expose] def D4.det (g : D4) : ℤ :=
  if xor g.swap (xor g.negX g.negY) then -1 else 1

/-- Composition `g₁ * g₂` in `D4` satisfying `(g₁ * g₂).act v = g₁.act (g₂.act v)`. -/
@[expose] def D4.mul (g₁ g₂ : D4) : D4 :=
  if g₁.swap then
    ⟨!g₂.swap, xor g₁.negX g₂.negY, xor g₁.negY g₂.negX⟩
  else
    ⟨g₂.swap, xor g₁.negX g₂.negX, xor g₁.negY g₂.negY⟩

/-- Inverse `g⁻¹` in `D4`. -/
@[expose] def D4.inv (g : D4) : D4 :=
  if g.swap then ⟨true, g.negY, g.negX⟩ else ⟨false, g.negX, g.negY⟩

/-- The `D4` reflection element corresponding to a mirror orientation `k`. -/
@[expose] def MirrorKind.toD4 : MirrorKind → D4
  | .horizontal => ⟨false, false, true⟩
  | .vertical => ⟨false, true, false⟩
  | .diagPos => ⟨true, false, false⟩
  | .diagNeg => ⟨true, true, true⟩

theorem D4.mem_all (g : D4) : g ∈ D4.all := by
  rcases g with ⟨s, x, y⟩
  cases s <;> cases x <;> cases y <;> simp [D4.all]

theorem D4.all_nodup : D4.all.Nodup := by decide

theorem D4.all_length : D4.all.length = 8 := rfl

theorem D4.actE2_toE2 (g : D4) (v : ℤ × ℤ) : g.actE2 (toE2 v) = toE2 (g.act v) := by
  rcases g with ⟨s, nx, ny⟩
  cases s <;> cases nx <;> cases ny <;> apply e2_ext <;> simp [actE2, act]

theorem D4.id_act (v : ℤ × ℤ) : D4.id.act v = v := rfl

theorem D4.mul_act (g₁ g₂ : D4) (v : ℤ × ℤ) : (g₁.mul g₂).act v = g₁.act (g₂.act v) := by
  rcases g₁ with ⟨s1, x1, y1⟩
  rcases g₂ with ⟨s2, x2, y2⟩
  rcases v with ⟨vx, vy⟩
  cases s1 <;> cases x1 <;> cases y1 <;> cases s2 <;> cases x2 <;> cases y2 <;>
    simp [mul, act]

theorem D4.mul_actE2 (g₁ g₂ : D4) (v : E2) : (g₁.mul g₂).actE2 v = g₁.actE2 (g₂.actE2 v) := by
  rcases g₁ with ⟨s1, x1, y1⟩
  rcases g₂ with ⟨s2, x2, y2⟩
  cases s1 <;> cases x1 <;> cases y1 <;> cases s2 <;> cases x2 <;> cases y2 <;>
    apply e2_ext <;> simp [mul, actE2]

theorem D4.inv_mul (g : D4) : g.inv.mul g = D4.id := by
  rcases g with ⟨s, x, y⟩
  cases s <;> cases x <;> cases y <;> rfl

theorem D4.mul_inv (g : D4) : g.mul g.inv = D4.id := by
  rcases g with ⟨s, x, y⟩
  cases s <;> cases x <;> cases y <;> rfl

theorem D4.mul_det (g₁ g₂ : D4) : (g₁.mul g₂).det = g₁.det * g₂.det := by
  rcases g₁ with ⟨s1, x1, y1⟩
  rcases g₂ with ⟨s2, x2, y2⟩
  cases s1 <;> cases x1 <;> cases y1 <;> cases s2 <;> cases x2 <;> cases y2 <;> rfl

theorem D4.det_sq (g : D4) : g.det * g.det = 1 := by
  rcases g with ⟨s, x, y⟩
  cases s <;> cases x <;> cases y <;> rfl

theorem D4.det_ne_zero (g : D4) : g.det ≠ 0 := by
  rcases g with ⟨s, x, y⟩
  cases s <;> cases x <;> cases y <;> decide

theorem MirrorKind.toD4_act (k : MirrorKind) (v : ℤ × ℤ) :
    k.toD4.act v = k.reflectVec v := by
  rcases v with ⟨x, y⟩
  cases k <;> rfl

theorem MirrorKind.toD4_actE2 (k : MirrorKind) (v : E2) :
    k.toD4.actE2 v = k.reflectVecE2 v := by
  cases k <;> apply e2_ext <;> simp [toD4, D4.actE2, reflectVecE2]

theorem MirrorKind.toD4_det (k : MirrorKind) : k.toD4.det = -1 := by
  cases k <;> rfl

theorem MirrorKind.toD4_mul_self (k : MirrorKind) : k.toD4.mul k.toD4 = D4.id := by
  cases k <;> rfl

/-- The 2D cross product transforms by `g.det` under `D4`. -/
theorem D4.cross_act (g : D4) (u v : ℤ × ℤ) :
    (g.act u).1 * (g.act v).2 - (g.act u).2 * (g.act v).1 =
      g.det * (u.1 * v.2 - u.2 * v.1) := by
  rcases g with ⟨s, x, y⟩
  cases s <;> cases x <;> cases y <;> simp [act, det] <;> ring

/-- For every nonzero vector `v₀`, the map `g ↦ (g.act v₀, g.det)` is injective on `D4`:
the 8 elements of `D4` bijectively parameterize all reachable `(direction, orientation)` states. -/
theorem D4.act_det_injective {v₀ : ℤ × ℤ} (hv : v₀ ≠ (0, 0)) {g₁ g₂ : D4}
    (hact : g₁.act v₀ = g₂.act v₀) (hdet : g₁.det = g₂.det) : g₁ = g₂ := by
  rcases v₀ with ⟨vx, vy⟩
  have hv' : vx ≠ 0 ∨ vy ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (Prod.ext h.1 h.2)
  rcases g₁ with ⟨s1, x1, y1⟩
  rcases g₂ with ⟨s2, x2, y2⟩
  cases s1 <;> cases x1 <;> cases y1 <;> cases s2 <;> cases x2 <;> cases y2 <;>
    simp [act, det] at hact hdet <;> try rfl
  all_goals omega

/-- `D4` preserves coprimality of integer direction vectors. -/
theorem D4.coprime_act (g : D4) {v : ℤ × ℤ} (h : Nat.Coprime v.1.natAbs v.2.natAbs) :
    Nat.Coprime (g.act v).1.natAbs (g.act v).2.natAbs := by
  rcases g with ⟨s, x, y⟩
  cases s <;> cases x <;> cases y <;>
    simp only [act, Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg]
  · exact h
  · exact h
  · exact h
  · exact h
  · exact h.symm
  · exact h.symm
  · exact h.symm
  · exact h.symm

/-! ### Lemma 3 (`lem:8reflex`): At Most Eight Reflected Directions -/

/-- The set of at most eight vectors `(±x, ±y)` and `(±y, ±x)` generated from `v = (x, y)`. -/
def eightDirections (v : E2) : Set E2 :=
  { w | ∃ g : D4, w = g.actE2 v }

theorem mem_eightDirections_iff (v w : E2) :
    w ∈ eightDirections v ↔
      w = mkE2 (v 0) (v 1) ∨ w = mkE2 (v 0) (-(v 1)) ∨
      w = mkE2 (-(v 0)) (v 1) ∨ w = mkE2 (-(v 0)) (-(v 1)) ∨
      w = mkE2 (v 1) (v 0) ∨ w = mkE2 (v 1) (-(v 0)) ∨
      w = mkE2 (-(v 1)) (v 0) ∨ w = mkE2 (-(v 1)) (-(v 0)) := by
  constructor
  · rintro ⟨⟨s, x, y⟩, rfl⟩
    cases s <;> cases x <;> cases y <;> simp [D4.actE2]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨⟨false, false, false⟩, rfl⟩
    · exact ⟨⟨false, false, true⟩, rfl⟩
    · exact ⟨⟨false, true, false⟩, rfl⟩
    · exact ⟨⟨false, true, true⟩, rfl⟩
    · exact ⟨⟨true, false, false⟩, rfl⟩
    · exact ⟨⟨true, false, true⟩, rfl⟩
    · exact ⟨⟨true, true, false⟩, rfl⟩
    · exact ⟨⟨true, true, true⟩, rfl⟩

/-- **Lemma 3 (`lem:8reflex`)**: Reflecting any ray direction `v = (x, y)` through any sequence of
horizontal, vertical, and `±45°` diagonal mirrors yields one of the eight vectors `(±x, ±y)` or
`(±y, ±x)`. -/
theorem reflected_direction_mem_eight (ks : List MirrorKind) (v : E2) :
    ks.foldl (fun w k => Submodule.reflection k.directionSubmodule w) v ∈ eightDirections v := by
  suffices h : ∀ g : D4,
      ∃ g' : D4,
        ks.foldl (fun w k => Submodule.reflection k.directionSubmodule w) (g.actE2 v) =
          g'.actE2 v by
    obtain ⟨g', hg'⟩ := h D4.id
    have hid : D4.id.actE2 v = v := by apply e2_ext <;> simp [D4.id, D4.actE2]
    rw [hid] at hg'
    exact ⟨g', hg'⟩
  induction ks with
  | nil => intro g; exact ⟨g, rfl⟩
  | cons k rest ih =>
    intro g
    simp only [List.foldl_cons]
    rw [← MirrorKind.reflectVecE2_eq_submodule_reflection, ← MirrorKind.toD4_actE2,
      ← D4.mul_actE2]
    exact ih (k.toD4.mul g)

/-- The set of possible reflected directions `eightDirections v` has cardinality at most `8`. -/
theorem eightDirections_ncard_le (v : E2) : (eightDirections v).ncard ≤ 8 := by
  have hsub : eightDirections v ⊆ (D4.all.map fun g => g.actE2 v).toFinset := by
    rintro w ⟨g, rfl⟩
    simp only [List.coe_toFinset, List.mem_map]
    exact ⟨g, D4.mem_all g, rfl⟩
  calc (eightDirections v).ncard
      ≤ ((D4.all.map fun g => g.actE2 v).toFinset : Set E2).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (D4.all.map fun g => g.actE2 v).toFinset.card := Set.ncard_coe_finset _
    _ ≤ (D4.all.map fun g => g.actE2 v).length := List.toFinset_card_le _
    _ = 8 := by simp [D4.all_length]

/-! ### Lemma 4 (`lem:reflex-integer`): Preservation of Infinitely Many Grid Points -/

/-- Closed Euclidean ray `{ origin + t • dir | t ≥ 0 }` in `E2`. -/
def raySet (origin dir : E2) : Set E2 :=
  { q | ∃ t : ℝ, 0 ≤ t ∧ q = origin + t • dir }

/-- Open Euclidean ray `{ origin + t • dir | t > 0 }` in `E2`. -/
def openRaySet (origin dir : E2) : Set E2 :=
  { q | ∃ t : ℝ, 0 < t ∧ q = origin + t • dir }

/-- A single geometric reflection step from `(origin, dir)` at a hit point `hit` lying on both
`raySet origin dir` and the octagonal mirror line `m.line`, producing the reflected ray
`(hit, Submodule.reflection m.kind.directionSubmodule dir)`. -/
def RayReflectStep (m : OctMirror) (origin dir origin' dir' : E2) : Prop :=
  origin' ∈ raySet origin dir ∧
  origin' ∈ m.line ∧
  dir' = Submodule.reflection m.kind.directionSubmodule dir

/-- Multi-step geometric reflection along a sequence of octagonal mirrors. -/
inductive RayReflectSeq : List OctMirror → E2 → E2 → E2 → E2 → Prop
  | nil (origin dir : E2) : RayReflectSeq [] origin dir origin dir
  | cons {m : OctMirror} {ms : List OctMirror} {o₁ d₁ o₂ d₂ o₃ d₃ : E2} :
      RayReflectStep m o₁ d₁ o₂ d₂ →
      RayReflectSeq ms o₂ d₂ o₃ d₃ →
      RayReflectSeq (m :: ms) o₁ d₁ o₃ d₃

/-- Every bounded closed segment in `E2` contains only finitely many integer grid points. -/
private theorem segment_inter_intGrid_finite (a b : E2) :
    (segment ℝ a b ∩ intGrid).Finite := by
  let B : ℤ := ⌈max (max |a 0| |b 0|) (max |a 1| |b 1|)⌉
  let box : Finset (ℤ × ℤ) := Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B
  have hsub : segment ℝ a b ∩ intGrid ⊆ toE2 '' (box : Set (ℤ × ℤ)) := by
    rintro q ⟨hq_seg, ⟨p, rfl⟩⟩
    rw [segment_eq_image] at hq_seg
    rcases hq_seg with ⟨θ, ⟨hθ0, hθ1⟩, hq⟩
    have h0 : (p.1 : ℝ) = (1 - θ) * a 0 + θ * b 0 := by
      have := congrArg (fun u : E2 => u 0) hq
      simpa using this.symm
    have h1 : (p.2 : ℝ) = (1 - θ) * a 1 + θ * b 1 := by
      have := congrArg (fun u : E2 => u 1) hq
      simpa using this.symm
    have hB : max (max |a 0| |b 0|) (max |a 1| |b 1|) ≤ (B : ℝ) := Int.le_ceil _
    have hp0 : |(p.1 : ℝ)| ≤ (B : ℝ) := by
      calc |(p.1 : ℝ)| = |(1 - θ) * a 0 + θ * b 0| := by rw [h0]
        _ ≤ |(1 - θ) * a 0| + |θ * b 0| := abs_add_le _ _
        _ = (1 - θ) * |a 0| + θ * |b 0| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hθ0]
        _ ≤ (1 - θ) * max |a 0| |b 0| + θ * max |a 0| |b 0| := by
            nlinarith [le_max_left |a 0| |b 0|, le_max_right |a 0| |b 0|]
        _ = max |a 0| |b 0| := by ring
        _ ≤ (B : ℝ) := le_trans (le_max_left _ _) hB
    have hp1 : |(p.2 : ℝ)| ≤ (B : ℝ) := by
      calc |(p.2 : ℝ)| = |(1 - θ) * a 1 + θ * b 1| := by rw [h1]
        _ ≤ |(1 - θ) * a 1| + |θ * b 1| := abs_add_le _ _
        _ = (1 - θ) * |a 1| + θ * |b 1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hθ0]
        _ ≤ (1 - θ) * max |a 1| |b 1| + θ * max |a 1| |b 1| := by
            nlinarith [le_max_left |a 1| |b 1|, le_max_right |a 1| |b 1|]
        _ = max |a 1| |b 1| := by ring
        _ ≤ (B : ℝ) := le_trans (le_max_right _ _) hB
    rw [abs_le] at hp0 hp1
    have hle0 : -B ≤ p.1 ∧ p.1 ≤ B := by
      exact ⟨by exact_mod_cast hp0.1, by exact_mod_cast hp0.2⟩
    have hle1 : -B ≤ p.2 ∧ p.2 ≤ B := by
      exact ⟨by exact_mod_cast hp1.1, by exact_mod_cast hp1.2⟩
    exact ⟨p, Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr hle0, Finset.mem_Icc.mpr hle1⟩), rfl⟩
  exact ((Finset.finite_toSet box).image toE2).subset hsub

/-- **Lemma 4 (`lem:reflex-integer`) — Single Reflection Step**:
reflecting a ray containing infinitely many integer grid points across an octagonal mirror line
through integer points produces a reflected ray containing infinitely many integer grid points. -/
theorem reflected_ray_step_infinitely_many_grid_points {m : OctMirror} {o d o' d' : E2}
    (hstep : RayReflectStep m o d o' d')
    (hinf : (raySet o d ∩ intGrid).Infinite) :
    (raySet o' d' ∩ intGrid).Infinite := by
  rcases hstep with ⟨⟨t₀, ht₀, ho'⟩, ho'_mem, rfl⟩
  have hcov : raySet o d ⊆ segment ℝ o o' ∪ raySet o' d := by
    intro q ⟨t, ht, hq⟩
    by_cases hle : t ≤ t₀
    · left
      by_cases ht₀0 : t₀ = 0
      · have ht0 : t = 0 := by linarith
        rw [hq, ht0, zero_smul, add_zero]
        exact left_mem_segment ℝ o o'
      · have ht₀pos : 0 < t₀ := lt_of_le_of_ne ht₀ (Ne.symm ht₀0)
        rw [segment_eq_image']
        refine ⟨t / t₀, ⟨div_nonneg ht ht₀, (div_le_one ht₀pos).mpr hle⟩, ?_⟩
        dsimp only
        rw [ho', add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ ht₀0, hq]
    · right
      refine ⟨t - t₀, by linarith, ?_⟩
      rw [ho', hq, add_assoc, ← add_smul]
      congr 2; ring
  have htail_inf : (raySet o' d ∩ intGrid).Infinite := by
    intro hfin
    have hunion : ((segment ℝ o o' ∩ intGrid) ∪ (raySet o' d ∩ intGrid)).Finite :=
      (segment_inter_intGrid_finite o o').union hfin
    have hsub : raySet o d ∩ intGrid ⊆ (segment ℝ o o' ∩ intGrid) ∪ (raySet o' d ∩ intGrid) := by
      intro q ⟨hq1, hq2⟩
      rcases hcov hq1 with h | h
      · exact Or.inl ⟨h, hq2⟩
      · exact Or.inr ⟨h, hq2⟩
    exact hinf (hunion.subset hsub)
  have hmap : EuclideanGeometry.reflection m.line '' (raySet o' d ∩ intGrid) ⊆
      raySet o' (Submodule.reflection m.kind.directionSubmodule d) ∩ intGrid := by
    rintro _ ⟨q, ⟨⟨s, hs, rfl⟩, hqg⟩, rfl⟩
    refine ⟨⟨s, hs, ?_⟩, ?_⟩
    · rw [EuclideanGeometry.reflection_apply_of_mem m.line _ ho'_mem]
      have hvsub : (o' + s • d) -ᵥ o' = s • d := by simp [vsub_eq_sub]
      rw [hvsub, m.line_direction, map_smul, vadd_eq_add, add_comm]
    · rw [← m.reflection_image_intGrid]
      exact ⟨o' + s • d, hqg, rfl⟩
  exact (htail_inf.image (EuclideanGeometry.reflection m.line).injective.injOn).mono hmap

/-- **Lemma 4 (`lem:reflex-integer`)**:
If a ray that passes through infinitely many points of the integer grid is reflected by any
sequence of horizontal, vertical, or `±45°` diagonal mirrors through integer points, then the
reflected ray again passes through infinitely many points of the integer grid. -/
theorem reflected_ray_infinitely_many_grid_points {ms : List OctMirror} {o d o' d' : E2}
    (hseq : RayReflectSeq ms o d o' d')
    (hinf : (raySet o d ∩ intGrid).Infinite) :
    (raySet o' d' ∩ intGrid).Infinite := by
  induction hseq with
  | nil => exact hinf
  | cons hstep _ ih =>
    exact ih (reflected_ray_step_infinitely_many_grid_points hstep hinf)

/-- Every ray starting at an integer grid point in a nonzero integer direction passes through
infinitely many integer grid points. -/
theorem raySet_toE2_infinitely_many_grid_points (p v : ℤ × ℤ) (hv : v ≠ (0, 0)) :
    (raySet (toE2 p) (toE2 v) ∩ intGrid).Infinite := by
  let f : ℕ → E2 := fun n => toE2 (p.1 + (n : ℤ) * v.1, p.2 + (n : ℤ) * v.2)
  have hfinj : Function.Injective f := by
    intro m n hmn
    have hpair := toE2_injective hmn
    have hv' : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
      by_contra h; push Not at h; exact hv (Prod.ext h.1 h.2)
    rcases hv' with hx | hy
    · have h1 : (m : ℤ) * v.1 = (n : ℤ) * v.1 := by
        have := congrArg Prod.fst hpair; dsimp only at this; omega
      exact Int.ofNat.inj (mul_right_cancel₀ hx h1)
    · have h2 : (m : ℤ) * v.2 = (n : ℤ) * v.2 := by
        have := congrArg Prod.snd hpair; dsimp only at this; omega
      exact Int.ofNat.inj (mul_right_cancel₀ hy h2)
  have hsub : Set.range f ⊆ raySet (toE2 p) (toE2 v) ∩ intGrid := by
    rintro _ ⟨n, rfl⟩
    refine ⟨⟨(n : ℝ), Nat.cast_nonneg n, ?_⟩, ⟨(p.1 + (n : ℤ) * v.1, p.2 + (n : ℤ) * v.2), rfl⟩⟩
    apply e2_ext <;> simp [f]
  exact (Set.infinite_range_of_injective hfinj).mono hsub

/-! ### Observation 5 (`obs:grid-subdiv`): Subdivision of Grid Segments by Parallel Grid Lines -/

/-- The family `ℒ(v)` of all lines in `E2` passing through integer grid points in direction `v`. -/
def gridLines (v : ℤ × ℤ) : Set E2 :=
  { q : E2 | ∃ p : ℤ × ℤ, ∃ t : ℝ, q = toE2 p + t • toE2 v }

/-- **Bézout characterization of `gridLines v`**: when `gcd(|x|, |y|) = 1`, a point `q ∈ E2` lies
on a line of `gridLines (x, y)` if and only if `q 0 * y - q 1 * x` is an integer. -/
theorem mem_gridLines_iff {v : ℤ × ℤ} (hcop : Nat.Coprime v.1.natAbs v.2.natAbs) (q : E2) :
    q ∈ gridLines v ↔ ∃ k : ℤ, q 0 * (v.2 : ℝ) - q 1 * (v.1 : ℝ) = (k : ℝ) := by
  constructor
  · rintro ⟨p, t, rfl⟩
    refine ⟨p.1 * v.2 - p.2 * v.1, ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toE2_zero, toE2_one,
      Int.cast_sub, Int.cast_mul]
    ring
  · rintro ⟨k, hk⟩
    have hgcd : (Int.gcd v.1 v.2 : ℤ) = 1 := by
      have : Int.gcd v.1 v.2 = 1 := hcop
      exact_mod_cast this
    have hbez : (1 : ℤ) = v.1 * Int.gcdA v.1 v.2 + v.2 * Int.gcdB v.1 v.2 := by
      rw [← hgcd]; exact Int.gcd_eq_gcd_ab v.1 v.2
    let p : ℤ × ℤ := (k * Int.gcdB v.1 v.2, -(k * Int.gcdA v.1 v.2))
    have hp : p.1 * v.2 - p.2 * v.1 = k := by
      dsimp only [p]
      calc k * Int.gcdB v.1 v.2 * v.2 - -(k * Int.gcdA v.1 v.2) * v.1
          = k * (v.1 * Int.gcdA v.1 v.2 + v.2 * Int.gcdB v.1 v.2) := by ring
        _ = k * 1 := by rw [← hbez]
        _ = k := mul_one k
    have hv_ne : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
      by_contra h
      push Not at h
      rw [h.1, h.2] at hcop
      simp at hcop
    have hdiff : (q 0 - (p.1 : ℝ)) * (v.2 : ℝ) = (q 1 - (p.2 : ℝ)) * (v.1 : ℝ) := by
      have hpR : (p.1 : ℝ) * (v.2 : ℝ) - (p.2 : ℝ) * (v.1 : ℝ) = (k : ℝ) := by exact_mod_cast hp
      linarith
    rcases hv_ne with hx | hy
    · have hxR : (v.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hx
      refine ⟨p, (q 0 - (p.1 : ℝ)) / (v.1 : ℝ), e2_ext ?_ ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toE2_zero]
        field_simp; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toE2_one]
        field_simp; linarith
    · have hyR : (v.2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hy
      refine ⟨p, (q 1 - (p.2 : ℝ)) / (v.2 : ℝ), e2_ext ?_ ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toE2_zero]
        field_simp; linarith
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toE2_one]
        field_simp; ring

/-- Master subdivision theorem for any integer segment from `a` to `a + τ`:
for coprime `v = (x, y)` with `N := |τ.1 * y - τ.2 * x| > 0`, the intersections of
`segment ℝ (toE2 a) (toE2 (a + τ))` with `gridLines v` are precisely the `N + 1` equally spaced
points `toE2 a + (j / N) • toE2 τ` for `0 ≤ j ≤ N`, dividing the segment into `N` equal pieces. -/
theorem gridLines_subdiv_segment {v : ℤ × ℤ} (hcop : Nat.Coprime v.1.natAbs v.2.natAbs)
    (a τ : ℤ × ℤ) (hN : 0 < (τ.1 * v.2 - τ.2 * v.1).natAbs) :
    let N : ℕ := (τ.1 * v.2 - τ.2 * v.1).natAbs
    segment ℝ (toE2 a) (toE2 (a.1 + τ.1, a.2 + τ.2)) ∩ gridLines v =
      (fun j : ℕ => toE2 a + ((j : ℝ) / (N : ℝ)) • toE2 τ) '' { j : ℕ | j ≤ N } := by
  intro N
  set d : ℤ := τ.1 * v.2 - τ.2 * v.1
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hd_cases : (d : ℝ) = (N : ℝ) ∨ (d : ℝ) = -(N : ℝ) := by
    have h1 : d = (N : ℤ) ∨ d = -(N : ℤ) := Int.natAbs_eq d
    rcases h1 with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  have hsub_eq : toE2 (a.1 + τ.1, a.2 + τ.2) - toE2 a = toE2 τ := by
    apply e2_ext <;> simp
  ext q
  constructor
  · rintro ⟨hq_seg, hq_grid⟩
    rw [segment_eq_image', hsub_eq] at hq_seg
    rcases hq_seg with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    rw [mem_gridLines_iff hcop] at hq_grid
    rcases hq_grid with ⟨k, hk⟩
    have hcalc : (toE2 a + θ • toE2 τ) 0 * (v.2 : ℝ) - (toE2 a + θ • toE2 τ) 1 * (v.1 : ℝ) =
        ((a.1 * v.2 - a.2 * v.1 : ℤ) : ℝ) + θ * (d : ℝ) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toE2_zero, toE2_one,
        Int.cast_sub, Int.cast_mul, d]
      ring
    rw [hcalc] at hk
    let m : ℤ := k - (a.1 * v.2 - a.2 * v.1)
    have hm : θ * (d : ℝ) = (m : ℝ) := by
      have : (m : ℝ) = (k : ℝ) - ((a.1 * v.2 - a.2 * v.1 : ℤ) : ℝ) := by
        simp [m]
      linarith
    rcases hd_cases with hd_pos | hd_neg
    · rw [hd_pos] at hm
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := by nlinarith
      have hmN : (m : ℝ) ≤ (N : ℝ) := by nlinarith
      have hm_nonneg : 0 ≤ m := by exact_mod_cast hm0
      have hm_le : m ≤ (N : ℤ) := by exact_mod_cast hmN
      refine ⟨m.toNat, Int.toNat_le.mpr hm_le, ?_⟩
      have hcast : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
        have : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm_nonneg
        exact_mod_cast this
      dsimp only
      rw [hcast, ← hm, mul_div_cancel_right₀ _ (ne_of_gt hNR)]
    · rw [hd_neg] at hm
      have hm_le0 : (m : ℝ) ≤ 0 := by nlinarith
      have hm_geN : -(N : ℝ) ≤ (m : ℝ) := by nlinarith
      have hm_nonneg : 0 ≤ -m := by
        have : (0 : ℝ) ≤ ((-m : ℤ) : ℝ) := by rw [Int.cast_neg]; linarith
        exact_mod_cast this
      have hm_le : -m ≤ (N : ℤ) := by
        have : ((-m : ℤ) : ℝ) ≤ (N : ℝ) := by rw [Int.cast_neg]; linarith
        exact_mod_cast this
      refine ⟨(-m).toNat, Int.toNat_le.mpr hm_le, ?_⟩
      have hcast : (((-m).toNat : ℕ) : ℝ) = ((-m : ℤ) : ℝ) := by
        have : ((-m).toNat : ℤ) = -m := Int.toNat_of_nonneg hm_nonneg
        exact_mod_cast this
      have hθN : θ * (N : ℝ) = ((-m : ℤ) : ℝ) := by rw [Int.cast_neg]; linarith
      dsimp only
      rw [hcast, ← hθN, mul_div_cancel_right₀ _ (ne_of_gt hNR)]
  · rintro ⟨j, hj, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [segment_eq_image', hsub_eq]
      refine ⟨(j : ℝ) / (N : ℝ), ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hNR),
        (div_le_one hNR).mpr (Nat.cast_le.mpr hj)⟩, rfl⟩
    · rw [mem_gridLines_iff hcop]
      rcases hd_cases with hd_pos | hd_neg
      · refine ⟨a.1 * v.2 - a.2 * v.1 + (j : ℤ), ?_⟩
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toE2_zero, toE2_one,
          Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
        have hstep : ((j : ℝ) / (N : ℝ)) * (d : ℝ) = (j : ℝ) := by
          rw [hd_pos, div_mul_cancel₀ _ (ne_of_gt hNR)]
        have : ((a.1 : ℝ) + (j : ℝ) / (N : ℝ) * (τ.1 : ℝ)) * (v.2 : ℝ) -
            ((a.2 : ℝ) + (j : ℝ) / (N : ℝ) * (τ.2 : ℝ)) * (v.1 : ℝ) =
            ((a.1 : ℝ) * (v.2 : ℝ) - (a.2 : ℝ) * (v.1 : ℝ)) + ((j : ℝ) / (N : ℝ)) * (d : ℝ) := by
          simp only [d, Int.cast_sub, Int.cast_mul]; ring
        linarith
      · refine ⟨a.1 * v.2 - a.2 * v.1 - (j : ℤ), ?_⟩
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toE2_zero, toE2_one,
          Int.cast_sub, Int.cast_mul, Int.cast_natCast]
        have hstep : ((j : ℝ) / (N : ℝ)) * (d : ℝ) = -(j : ℝ) := by
          rw [hd_neg, mul_neg, div_mul_cancel₀ _ (ne_of_gt hNR)]
        have : ((a.1 : ℝ) + (j : ℝ) / (N : ℝ) * (τ.1 : ℝ)) * (v.2 : ℝ) -
            ((a.2 : ℝ) + (j : ℝ) / (N : ℝ) * (τ.2 : ℝ)) * (v.1 : ℝ) =
            ((a.1 : ℝ) * (v.2 : ℝ) - (a.2 : ℝ) * (v.1 : ℝ)) + ((j : ℝ) / (N : ℝ)) * (d : ℝ) := by
          simp only [d, Int.cast_sub, Int.cast_mul]; ring
        linarith

/-- Consecutive subdivision points along `segment ℝ (toE2 a) (toE2 (a + τ))` are equally spaced
at Euclidean distance `‖toE2 τ‖ / N`. -/
theorem subdiv_step_dist (a τ : ℤ × ℤ) {N : ℕ} (hN : 0 < N) (j : ℕ) :
    dist (toE2 a + (((j : ℝ) / (N : ℝ)) • toE2 τ))
         (toE2 a + ((((j + 1 : ℕ) : ℝ) / (N : ℝ)) • toE2 τ)) =
      ‖toE2 τ‖ / (N : ℝ) := by
  rw [dist_eq_norm]
  have hsub : (toE2 a + (((j : ℝ) / (N : ℝ)) • toE2 τ)) -
      (toE2 a + ((((j + 1 : ℕ) : ℝ) / (N : ℝ)) • toE2 τ)) =
      (-(1 / (N : ℝ))) • toE2 τ := by
    rw [add_sub_add_left_eq_sub, ← sub_smul]
    congr 1
    push_cast
    field_simp
    ring
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (one_div_pos.mpr (Nat.cast_pos.mpr hN)), one_div, inv_mul_eq_div]

/-- **Observation 5 (`obs:grid-subdiv`) — Vertical Unit Segments**:
the lines of `gridLines (x, y)` subdivide every vertical unit grid segment (length `1`) into
`|x|` equal subintervals of length `1 / |x|`. -/
theorem gridLines_subdiv_vertical {x y : ℤ} (hcop : Nat.Coprime x.natAbs y.natAbs)
    (hx : x ≠ 0) (a : ℤ × ℤ) :
    dist (toE2 a) (toE2 (a.1, a.2 + 1)) = 1 ∧
    segment ℝ (toE2 a) (toE2 (a.1, a.2 + 1)) ∩ gridLines (x, y) =
      (fun j : ℕ => toE2 a + ((j : ℝ) / (x.natAbs : ℝ)) • toE2 (0, 1)) ''
        { j : ℕ | j ≤ x.natAbs } ∧
    ∀ j : ℕ,
      dist (toE2 a + ((j : ℝ) / (x.natAbs : ℝ)) • toE2 (0, 1))
           (toE2 a + (((j + 1 : ℕ) : ℝ) / (x.natAbs : ℝ)) • toE2 (0, 1)) =
        1 / (x.natAbs : ℝ) := by
  have hN : ((0 : ℤ) * y - 1 * x).natAbs = x.natAbs := by simp
  have hpos : 0 < x.natAbs := Int.natAbs_pos.mpr hx
  have hnorm : ‖toE2 (0, 1)‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [show toE2 (a.1, a.2 + 1) = toE2 a + toE2 (0, 1) by apply e2_ext <;> simp]
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, hnorm]
  · have h := gridLines_subdiv_segment (v := (x, y)) hcop a (0, 1) (by rw [hN]; exact hpos)
    simpa [hN] using h
  · intro j
    rw [subdiv_step_dist a (0, 1) hpos j, hnorm]

/-- **Observation 5 (`obs:grid-subdiv`) — Horizontal Unit Segments**:
the lines of `gridLines (x, y)` subdivide every horizontal unit grid segment (length `1`) into
`|y|` equal subintervals of length `1 / |y|`. -/
theorem gridLines_subdiv_horizontal {x y : ℤ} (hcop : Nat.Coprime x.natAbs y.natAbs)
    (hy : y ≠ 0) (a : ℤ × ℤ) :
    dist (toE2 a) (toE2 (a.1 + 1, a.2)) = 1 ∧
    segment ℝ (toE2 a) (toE2 (a.1 + 1, a.2)) ∩ gridLines (x, y) =
      (fun j : ℕ => toE2 a + ((j : ℝ) / (y.natAbs : ℝ)) • toE2 (1, 0)) ''
        { j : ℕ | j ≤ y.natAbs } ∧
    ∀ j : ℕ,
      dist (toE2 a + ((j : ℝ) / (y.natAbs : ℝ)) • toE2 (1, 0))
           (toE2 a + (((j + 1 : ℕ) : ℝ) / (y.natAbs : ℝ)) • toE2 (1, 0)) =
        1 / (y.natAbs : ℝ) := by
  have hN : ((1 : ℤ) * y - 0 * x).natAbs = y.natAbs := by simp
  have hpos : 0 < y.natAbs := Int.natAbs_pos.mpr hy
  have hnorm : ‖toE2 (1, 0)‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [show toE2 (a.1 + 1, a.2) = toE2 a + toE2 (1, 0) by apply e2_ext <;> simp]
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, hnorm]
  · have h := gridLines_subdiv_segment (v := (x, y)) hcop a (1, 0) (by rw [hN]; exact hpos)
    simpa [hN] using h
  · intro j
    rw [subdiv_step_dist a (1, 0) hpos j, hnorm]

/-- **Observation 5 (`obs:grid-subdiv`) — Slope `+1` Unit Diagonal Segments**:
the lines of `gridLines (x, y)` subdivide every slope `+1` unit grid diagonal (length `√2`) into
`|x - y|` equal subintervals of length `√2 / |x - y|`. -/
theorem gridLines_subdiv_diagPos {x y : ℤ} (hcop : Nat.Coprime x.natAbs y.natAbs)
    (hne : x ≠ y) (a : ℤ × ℤ) :
    dist (toE2 a) (toE2 (a.1 + 1, a.2 + 1)) = Real.sqrt 2 ∧
    segment ℝ (toE2 a) (toE2 (a.1 + 1, a.2 + 1)) ∩ gridLines (x, y) =
      (fun j : ℕ => toE2 a + ((j : ℝ) / ((x - y).natAbs : ℝ)) • toE2 (1, 1)) ''
        { j : ℕ | j ≤ (x - y).natAbs } ∧
    ∀ j : ℕ,
      dist (toE2 a + ((j : ℝ) / ((x - y).natAbs : ℝ)) • toE2 (1, 1))
           (toE2 a + (((j + 1 : ℕ) : ℝ) / ((x - y).natAbs : ℝ)) • toE2 (1, 1)) =
        Real.sqrt 2 / ((x - y).natAbs : ℝ) := by
  have hN : ((1 : ℤ) * y - 1 * x).natAbs = (x - y).natAbs := by
    rw [one_mul, one_mul, ← Int.natAbs_neg]; ring_nf
  have hpos : 0 < (x - y).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
  have hnorm : ‖toE2 (1, 1)‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [toE2, mkE2]
  refine ⟨?_, ?_, ?_⟩
  · rw [show toE2 (a.1 + 1, a.2 + 1) = toE2 a + toE2 (1, 1) by apply e2_ext <;> simp]
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, hnorm]
  · have h := gridLines_subdiv_segment (v := (x, y)) hcop a (1, 1) (by rw [hN]; exact hpos)
    dsimp only at h
    rw [hN] at h
    exact h
  · intro j
    rw [subdiv_step_dist a (1, 1) hpos j, hnorm]

/-- **Observation 5 (`obs:grid-subdiv`) — Slope `-1` Unit Diagonal Segments**:
the lines of `gridLines (x, y)` subdivide every slope `-1` unit grid diagonal (length `√2`) into
`|x + y|` equal subintervals of length `√2 / |x + y|`. -/
theorem gridLines_subdiv_diagNeg {x y : ℤ} (hcop : Nat.Coprime x.natAbs y.natAbs)
    (hne : x + y ≠ 0) (a : ℤ × ℤ) :
    dist (toE2 a) (toE2 (a.1 + 1, a.2 - 1)) = Real.sqrt 2 ∧
    segment ℝ (toE2 a) (toE2 (a.1 + 1, a.2 - 1)) ∩ gridLines (x, y) =
      (fun j : ℕ => toE2 a + ((j : ℝ) / ((x + y).natAbs : ℝ)) • toE2 (1, -1)) ''
        { j : ℕ | j ≤ (x + y).natAbs } ∧
    ∀ j : ℕ,
      dist (toE2 a + ((j : ℝ) / ((x + y).natAbs : ℝ)) • toE2 (1, -1))
           (toE2 a + (((j + 1 : ℕ) : ℝ) / ((x + y).natAbs : ℝ)) • toE2 (1, -1)) =
        Real.sqrt 2 / ((x + y).natAbs : ℝ) := by
  have hN : ((1 : ℤ) * y - (-1) * x).natAbs = (x + y).natAbs := by
    have : (1 : ℤ) * y - (-1) * x = x + y := by ring
    rw [this]
  have hpos : 0 < (x + y).natAbs := Int.natAbs_pos.mpr hne
  have hnorm : ‖toE2 (1, -1)‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [toE2, mkE2]
  refine ⟨?_, ?_, ?_⟩
  · rw [show toE2 (a.1 + 1, a.2 - 1) = toE2 a + toE2 (1, -1) by
      apply e2_ext <;> simp [sub_eq_add_neg]]
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, hnorm]
  · have h := gridLines_subdiv_segment (v := (x, y)) hcop a (1, -1) (by rw [hN]; exact hpos)
    dsimp only at h
    rw [hN] at h
    simpa only [← sub_eq_add_neg] using h
  · intro j
    rw [subdiv_step_dist a (1, -1) hpos j, hnorm]

/-- Open-segment version of **Observation 5** for an arbitrary octagonal segment of grid length `L`:
the strictly interior intersections with `gridLines v` are indexed by `1 ≤ j < L * N`. -/
theorem gridLines_subdiv_openOctSegment {v : ℤ × ℤ} (hcop : Nat.Coprime v.1.natAbs v.2.natAbs)
    (a : ℤ × ℤ) (k : MirrorKind) {L : ℕ} (hL : 0 < L)
    (hcross : 0 < (k.dirVec.1 * v.2 - k.dirVec.2 * v.1).natAbs) :
    let N : ℕ := L * (k.dirVec.1 * v.2 - k.dirVec.2 * v.1).natAbs
    openSegment ℝ (toE2 a) (toE2 (a.1 + (L : ℤ) * k.dirVec.1, a.2 + (L : ℤ) * k.dirVec.2)) ∩
        gridLines v =
      (fun j : ℕ => toE2 a + ((j : ℝ) / (N : ℝ)) •
        toE2 ((L : ℤ) * k.dirVec.1, (L : ℤ) * k.dirVec.2)) '' { j : ℕ | 0 < j ∧ j < N } := by
  intro N
  set τ : ℤ × ℤ := ((L : ℤ) * k.dirVec.1, (L : ℤ) * k.dirVec.2)
  have hN_eq : (τ.1 * v.2 - τ.2 * v.1).natAbs = N := by
    have h1 : τ.1 * v.2 - τ.2 * v.1 = (L : ℤ) * (k.dirVec.1 * v.2 - k.dirVec.2 * v.1) := by
      dsimp only [τ]; ring
    rw [h1, Int.natAbs_mul, Int.natAbs_natCast]
  have hN_pos : 0 < N := Nat.mul_pos hL hcross
  have hclosed := gridLines_subdiv_segment hcop a τ (by rw [hN_eq]; exact hN_pos)
  dsimp only at hclosed
  rw [hN_eq] at hclosed
  have hτ_ne : toE2 τ ≠ 0 := by
    intro h0
    have h0' : τ = (0, 0) := toE2_injective (by simpa [toE2, mkE2] using h0)
    have : τ.1 * v.2 - τ.2 * v.1 = 0 := by rw [h0']; simp
    rw [this] at hN_eq
    omega
  have hsub_eq : toE2 (a.1 + τ.1, a.2 + τ.2) - toE2 a = toE2 τ := by
    apply e2_ext <;> simp
  ext q
  constructor
  · rintro ⟨hq_open, hq_grid⟩
    have hq_cl : q ∈ segment ℝ (toE2 a) (toE2 (a.1 + τ.1, a.2 + τ.2)) ∩ gridLines v :=
      ⟨openSegment_subset_segment ℝ _ _ hq_open, hq_grid⟩
    rw [hclosed] at hq_cl
    rcases hq_cl with ⟨j, hj, rfl⟩
    rw [openSegment_eq_image', hsub_eq] at hq_open
    rcases hq_open with ⟨θ, ⟨hθ0, hθ1⟩, hθeq⟩
    have hsmul : θ • toE2 τ = ((j : ℝ) / (N : ℝ)) • toE2 τ := add_left_cancel hθeq
    have hθ_eq : θ = (j : ℝ) / (N : ℝ) := smul_left_injective ℝ hτ_ne hsmul
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hj0 : 0 < j := by
      by_contra h0; push Not at h0
      have hjz : j = 0 := by omega
      rw [hjz] at hθ_eq; simp at hθ_eq; linarith
    have hjlt : j < N := by
      by_contra hge; push Not at hge
      have hjeq : j = N := le_antisymm hj hge
      rw [hjeq, div_self (ne_of_gt hNR)] at hθ_eq; linarith
    exact ⟨j, ⟨hj0, hjlt⟩, rfl⟩
  · rintro ⟨j, ⟨hj0, hjlt⟩, rfl⟩
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    refine ⟨?_, ?_⟩
    · rw [openSegment_eq_image', hsub_eq]
      exact ⟨(j : ℝ) / (N : ℝ), ⟨div_pos (Nat.cast_pos.mpr hj0) hNR,
        (div_lt_one hNR).mpr (Nat.cast_lt.mpr hjlt)⟩, rfl⟩
    · have hmem : toE2 a + ((j : ℝ) / (N : ℝ)) • toE2 τ ∈
          segment ℝ (toE2 a) (toE2 (a.1 + τ.1, a.2 + τ.2)) ∩ gridLines v := by
        rw [hclosed]
        exact ⟨j, le_of_lt hjlt, rfl⟩
      exact hmem.2

end

end Papers.arxiv_2206_11413
