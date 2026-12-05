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

public import Papers.arxiv_2206_11413.ReflectionGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Octagonal Mirror Maze Definitions and Exact Ray-Shooting Semantics

This module defines the Euclidean octagonal mirror maze model, genuine ray-tracing semantics on
`E2 := EuclideanSpace ℝ (Fin 2)`, exact integer-coordinate ray-segment intersection arithmetic,
and the `D4`-oriented transverse coordinate `kappaE2` that converts octagonal mirror reflections
into slope-`+1` integer translations.

## Main definitions

* `Papers.arxiv_2206_11413.RatPt`: exact rational point `(numX / den, numY / den)` in `E2`.
* `Papers.arxiv_2206_11413.OctSegment`: an octagonal mirror/absorber segment with integer
  endpoints and independent reflectivity flags on each side (`reflectPos`, `reflectNeg`).
* `Papers.arxiv_2206_11413.PairwiseNonCrossing`, `MirrorMaze`: non-crossing octagonal mirror
  environment with integer start position and nonzero integer initial ray direction.
* `Papers.arxiv_2206_11413.RayStep`, `RaySteps`, `RayFate`, `HasEventualFate`: genuine Euclidean
  ray-tracing semantics in `E2`.
* `Papers.arxiv_2206_11413.kappaInt`, `kappaE2`, `kappaReflectShift`: the orientation-tracked
  transverse grid-line coordinate.

## Main results

* `Papers.arxiv_2206_11413.kappaE2_reflect_eq`: reflection across any octagonal mirror shifts
  `kappaE2` by the exact integer constant `kappaReflectShift` (slope `+1`).
* `Papers.arxiv_2206_11413.segPtOfKappa_spec`: exact interior grid-line point parameterization.
-/

namespace Papers.arxiv_2206_11413

public section

/-! ### Exact Rational Points and Primitive Direction Vectors -/

/-- Exact rational point `(numX / den, numY / den)` with positive denominator `den > 0`. -/
@[ext]
structure RatPt where
  /-- Integer `x`-coordinate numerator. -/
  numX : ℤ
  /-- Integer `y`-coordinate numerator. -/
  numY : ℤ
  /-- Common positive denominator. -/
  den : ℕ
  /-- Positivity of the denominator. -/
  den_pos : 0 < den
  deriving DecidableEq, Repr

/-- Embed a `RatPt` into the Euclidean plane `E2`. -/
@[expose] noncomputable def RatPt.toE2 (p : RatPt) : E2 :=
  mkE2 ((p.numX : ℝ) / (p.den : ℝ)) ((p.numY : ℝ) / (p.den : ℝ))

/-- Embed an integer grid point into `RatPt` with denominator `1`. -/
@[expose] def RatPt.ofInt (p : ℤ × ℤ) : RatPt :=
  ⟨p.1, p.2, 1, Nat.one_pos⟩

theorem ratPt_toE2_ofInt (p : ℤ × ℤ) : (RatPt.ofInt p).toE2 = toE2 p := by
  apply e2_ext <;> simp [RatPt.toE2, RatPt.ofInt]

theorem RatPt.toE2_zero (p : RatPt) : p.toE2 0 = (p.numX : ℝ) / (p.den : ℝ) := rfl

theorem RatPt.toE2_one (p : RatPt) : p.toE2 1 = (p.numY : ℝ) / (p.den : ℝ) := rfl

/-- Reduce a nonzero integer direction vector `(dx, dy)` to primitive (coprime) form with the same
ray direction. -/
@[expose] def primitiveDir (v : ℤ × ℤ) : ℤ × ℤ :=
  let g := Int.gcd v.1 v.2
  if g = 0 then (0, 0) else (v.1 / (g : ℤ), v.2 / (g : ℤ))

theorem primitiveDir_spec {v : ℤ × ℤ} (hv : v ≠ (0, 0)) :
    let g := Int.gcd v.1 v.2
    let u := primitiveDir v
    0 < g ∧
    Nat.Coprime u.1.natAbs u.2.natAbs ∧
    u ≠ (0, 0) ∧
    v.1 = (g : ℤ) * u.1 ∧ v.2 = (g : ℤ) * u.2 := by
  intro g u
  have hg_pos : 0 < g := by
    by_contra h
    have hg0 : g = 0 := by omega
    have h1 : v.1 = 0 ∧ v.2 = 0 := Int.gcd_eq_zero_iff.mp hg0
    exact hv (Prod.ext h1.1 h1.2)
  have hg_ne : g ≠ 0 := Nat.ne_of_gt hg_pos
  have hu_eq : u = (v.1 / (g : ℤ), v.2 / (g : ℤ)) := by
    dsimp only [u, primitiveDir]
    change (if g = 0 then (0, 0) else (v.1 / (g : ℤ), v.2 / (g : ℤ))) = _
    simp [hg_ne]
  have hdvd1 : (g : ℤ) ∣ v.1 := Int.gcd_dvd_left v.1 v.2
  have hdvd2 : (g : ℤ) ∣ v.2 := Int.gcd_dvd_right v.1 v.2
  have hm1 : (g : ℤ) * u.1 = v.1 := by rw [hu_eq]; exact Int.mul_ediv_cancel' hdvd1
  have hm2 : (g : ℤ) * u.2 = v.2 := by rw [hu_eq]; exact Int.mul_ediv_cancel' hdvd2
  have hcop : Nat.Coprime u.1.natAbs u.2.natAbs := by
    have hnat1 : g * u.1.natAbs = v.1.natAbs := by
      have := congrArg Int.natAbs hm1; simpa [Int.natAbs_mul] using this
    have hnat2 : g * u.2.natAbs = v.2.natAbs := by
      have := congrArg Int.natAbs hm2; simpa [Int.natAbs_mul] using this
    have hg_nat : Nat.gcd v.1.natAbs v.2.natAbs = g := rfl
    rw [← hnat1, ← hnat2, Nat.gcd_mul_left] at hg_nat
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hg_nat)
  have hu_ne : u ≠ (0, 0) := by
    intro h0
    rw [h0] at hm1 hm2
    simp at hm1 hm2
    exact hv (Prod.ext hm1.symm hm2.symm)
  exact ⟨hg_pos, hcop, hu_ne, hm1.symm, hm2.symm⟩

theorem primitiveDir_coprime {v : ℤ × ℤ} (hv : v ≠ (0, 0)) :
    Nat.Coprime (primitiveDir v).1.natAbs (primitiveDir v).2.natAbs :=
  (primitiveDir_spec hv).2.1

theorem primitiveDir_ne_zero {v : ℤ × ℤ} (hv : v ≠ (0, 0)) : primitiveDir v ≠ (0, 0) :=
  (primitiveDir_spec hv).2.2.1

theorem primitiveDir_natAbs_le {v : ℤ × ℤ} (hv : v ≠ (0, 0)) :
    (primitiveDir v).1.natAbs ≤ v.1.natAbs ∧ (primitiveDir v).2.natAbs ≤ v.2.natAbs := by
  obtain ⟨hg, _, _, h1, h2⟩ := primitiveDir_spec hv
  have ha1 : Int.gcd v.1 v.2 * (primitiveDir v).1.natAbs = v.1.natAbs := by
    have := congrArg Int.natAbs h1; simpa [Int.natAbs_mul] using this.symm
  have ha2 : Int.gcd v.1 v.2 * (primitiveDir v).2.natAbs = v.2.natAbs := by
    have := congrArg Int.natAbs h2; simpa [Int.natAbs_mul] using this.symm
  exact ⟨by rw [← ha1]; exact Nat.le_mul_of_pos_left _ hg,
         by rw [← ha2]; exact Nat.le_mul_of_pos_left _ hg⟩

/-- Two Euclidean vectors point in the same open ray direction (positive real scalar multiples). -/
def SameRayDir (d₁ d₂ : E2) : Prop :=
  ∃ c : ℝ, 0 < c ∧ d₁ = c • d₂

theorem sameRayDir_refl (d : E2) : SameRayDir d d :=
  ⟨1, one_pos, (one_smul ℝ d).symm⟩

theorem sameRayDir_symm {d₁ d₂ : E2} (h : SameRayDir d₁ d₂) : SameRayDir d₂ d₁ := by
  rcases h with ⟨c, hc, rfl⟩
  exact ⟨c⁻¹, inv_pos.mpr hc, by rw [inv_smul_smul₀ (ne_of_gt hc)]⟩

theorem sameRayDir_trans {d₁ d₂ d₃ : E2} (h₁ : SameRayDir d₁ d₂) (h₂ : SameRayDir d₂ d₃) :
    SameRayDir d₁ d₃ := by
  rcases h₁ with ⟨c₁, hc₁, rfl⟩
  rcases h₂ with ⟨c₂, hc₂, rfl⟩
  exact ⟨c₁ * c₂, mul_pos hc₁ hc₂, by rw [mul_smul]⟩

theorem sameRayDir_primitiveDir {v : ℤ × ℤ} (hv : v ≠ (0, 0)) :
    SameRayDir (toE2 (primitiveDir v)) (toE2 v) := by
  obtain ⟨hg, _, _, h1, h2⟩ := primitiveDir_spec hv
  have hgR : (0 : ℝ) < (Int.gcd v.1 v.2 : ℝ) := Nat.cast_pos.mpr hg
  refine ⟨(Int.gcd v.1 v.2 : ℝ)⁻¹, inv_pos.mpr hgR, e2_ext ?_ ?_⟩
  · simp only [PiLp.smul_apply, smul_eq_mul, toE2_zero]
    have h1R : (v.1 : ℝ) = (Int.gcd v.1 v.2 : ℝ) * ((primitiveDir v).1 : ℝ) := by
      exact_mod_cast h1
    rw [h1R, inv_mul_cancel_left₀ (ne_of_gt hgR)]
  · simp only [PiLp.smul_apply, smul_eq_mul, toE2_one]
    have h2R : (v.2 : ℝ) = (Int.gcd v.1 v.2 : ℝ) * ((primitiveDir v).2 : ℝ) := by
      exact_mod_cast h2
    rw [h2R, inv_mul_cancel_left₀ (ne_of_gt hgR)]

/-- Two coprime integer vectors have the same ray direction if and only if they are equal. -/
theorem sameRayDir_toE2_iff_eq {u v : ℤ × ℤ}
    (hu : Nat.Coprime u.1.natAbs u.2.natAbs) (hv : Nat.Coprime v.1.natAbs v.2.natAbs) :
    SameRayDir (toE2 u) (toE2 v) ↔ u = v := by
  constructor
  · rintro ⟨c, hc, heq⟩
    have h0 : (u.1 : ℝ) = c * (v.1 : ℝ) := by
      simpa using congrArg (fun w : E2 => w 0) heq
    have h1 : (u.2 : ℝ) = c * (v.2 : ℝ) := by
      simpa using congrArg (fun w : E2 => w 1) heq
    have hcrossR : (u.1 : ℝ) * (v.2 : ℝ) = (u.2 : ℝ) * (v.1 : ℝ) := by
      rw [h0, h1]; ring
    have hcross : u.1 * v.2 = u.2 * v.1 := by exact_mod_cast hcrossR
    have ha : u.1.natAbs * v.2.natAbs = u.2.natAbs * v.1.natAbs := by
      have := congrArg Int.natAbs hcross; simpa [Int.natAbs_mul] using this
    have hdvd1 : u.1.natAbs ∣ v.1.natAbs :=
      hu.dvd_of_dvd_mul_left ⟨v.2.natAbs, by rw [mul_comm, ha, mul_comm]⟩
    have hdvd2 : v.1.natAbs ∣ u.1.natAbs :=
      hv.dvd_of_dvd_mul_left ⟨u.2.natAbs, by
        rw [mul_comm v.2.natAbs u.1.natAbs, ha, mul_comm]⟩
    have habs1 : u.1.natAbs = v.1.natAbs := Nat.dvd_antisymm hdvd1 hdvd2
    have hdvd3 : u.2.natAbs ∣ v.2.natAbs :=
      hu.symm.dvd_of_dvd_mul_left ⟨v.1.natAbs, by rw [mul_comm, ← ha, mul_comm]⟩
    have hdvd4 : v.2.natAbs ∣ u.2.natAbs :=
      hv.symm.dvd_of_dvd_mul_left ⟨u.1.natAbs, by
        rw [mul_comm v.1.natAbs u.2.natAbs, ← ha, mul_comm]⟩
    have habs2 : u.2.natAbs = v.2.natAbs := Nat.dvd_antisymm hdvd3 hdvd4
    have hv_ne : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
      by_contra h; push Not at h; rw [h.1, h.2] at hv; simp at hv
    have hc1 : c = 1 := by
      rcases hv_ne with hx | hy
      · have habsR : |(u.1 : ℝ)| = |(v.1 : ℝ)| := by
          have : (u.1.natAbs : ℝ) = (v.1.natAbs : ℝ) := by exact_mod_cast habs1
          simpa [Int.cast_abs] using this
        rw [h0, abs_mul, abs_of_pos hc] at habsR
        have hvp : 0 < |(v.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hx)
        nlinarith
      · have habsR : |(u.2 : ℝ)| = |(v.2 : ℝ)| := by
          have : (u.2.natAbs : ℝ) = (v.2.natAbs : ℝ) := by exact_mod_cast habs2
          simpa [Int.cast_abs] using this
        rw [h1, abs_mul, abs_of_pos hc] at habsR
        have hvp : 0 < |(v.2 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hy)
        nlinarith
    rw [hc1, one_mul] at h0 h1
    exact Prod.ext (Int.cast_injective h0) (Int.cast_injective h1)
  · rintro rfl; exact sameRayDir_refl _

/-! ### Octagonal Segments and Mirror Maze Environments -/

/-- A non-degenerate octagonal line segment with integer endpoints `startPt` and
`endPt = startPt + gridLen • kind.dirVec`, where each side (`+` normal side `reflectPos`,
`-` normal side `reflectNeg`) is independently marked as reflective or absorbing. -/
@[ext]
structure OctSegment where
  /-- Integer starting endpoint of the segment. -/
  startPt : ℤ × ℤ
  /-- Octagonal orientation of the segment. -/
  kind : MirrorKind
  /-- Positive integer grid length along `kind.dirVec`. -/
  gridLen : ℕ
  /-- Positivity of `gridLen`. -/
  gridLen_pos : 0 < gridLen
  /-- Whether the positive-normal side of the segment is reflective. -/
  reflectPos : Bool
  /-- Whether the negative-normal side of the segment is reflective. -/
  reflectNeg : Bool
  deriving DecidableEq, Repr

/-- Second integer endpoint `startPt + gridLen • kind.dirVec` of an octagonal segment. -/
@[expose] def OctSegment.endPt (s : OctSegment) : ℤ × ℤ :=
  (s.startPt.1 + (s.gridLen : ℤ) * s.kind.dirVec.1,
   s.startPt.2 + (s.gridLen : ℤ) * s.kind.dirVec.2)

theorem OctSegment.endPt_eq (s : OctSegment) :
    s.endPt = (s.startPt.1 + (s.gridLen : ℤ) * s.kind.dirVec.1,
      s.startPt.2 + (s.gridLen : ℤ) * s.kind.dirVec.2) := rfl

/-- Supporting octagonal mirror line of segment `s`. -/
@[expose] def OctSegment.mirror (s : OctSegment) : OctMirror :=
  OctMirror.ofKindPoint s.kind s.startPt

/-- Closed Euclidean line segment in `E2`. -/
def OctSegment.segmentSet (s : OctSegment) : Set E2 :=
  segment ℝ (toE2 s.startPt) (toE2 s.endPt)

/-- Open interior Euclidean line segment in `E2` (excluding both endpoints). -/
def OctSegment.openSegmentSet (s : OctSegment) : Set E2 :=
  openSegment ℝ (toE2 s.startPt) (toE2 s.endPt)

/-- Whether segment `s` reflects an incoming ray with direction `v` (`v · normal < 0` strikes
the `+` side `reflectPos`; `v · normal > 0` strikes the `-` side `reflectNeg`). -/
@[expose] def OctSegment.isReflectiveFor (s : OctSegment) (v : ℤ × ℤ) : Bool :=
  if v.1 * s.kind.normalVec.1 + v.2 * s.kind.normalVec.2 < 0 then s.reflectPos else s.reflectNeg

/-- Euclidean side reflectivity test matching `OctSegment.isReflectiveFor`. -/
def OctSegment.isReflectiveForE2 (s : OctSegment) (d : E2) : Prop :=
  (@inner ℝ E2 _ d (toE2 s.kind.normalVec) < 0 ∧ s.reflectPos = true) ∨
  (0 < @inner ℝ E2 _ d (toE2 s.kind.normalVec) ∧ s.reflectNeg = true)

theorem OctSegment.isReflectiveForE2_toE2 (s : OctSegment) {v : ℤ × ℤ}
    (htrans : v.1 * s.kind.normalVec.1 + v.2 * s.kind.normalVec.2 ≠ 0) :
    s.isReflectiveForE2 (toE2 v) ↔ s.isReflectiveFor v = true := by
  have hdot : @inner ℝ E2 _ (toE2 v) (toE2 s.kind.normalVec) =
      ((v.1 * s.kind.normalVec.1 + v.2 * s.kind.normalVec.2 : ℤ) : ℝ) := by
    simp [inner_e2]
  rw [isReflectiveForE2, isReflectiveFor, hdot]
  by_cases hlt : v.1 * s.kind.normalVec.1 + v.2 * s.kind.normalVec.2 < 0
  · have hltR : ((v.1 * s.kind.normalVec.1 + v.2 * s.kind.normalVec.2 : ℤ) : ℝ) < 0 := by
      exact_mod_cast hlt
    simp only [hlt, ↓reduceIte, hltR, true_and]
    constructor
    · rintro (h | ⟨hpos, _⟩)
      · exact h
      · linarith
    · exact Or.inl
  · have hpos : 0 < v.1 * s.kind.normalVec.1 + v.2 * s.kind.normalVec.2 := by omega
    have hposR : (0 : ℝ) < ((v.1 * s.kind.normalVec.1 + v.2 * s.kind.normalVec.2 : ℤ) : ℝ) := by
      exact_mod_cast hpos
    simp only [hlt, ↓reduceIte, hposR, true_and]
    constructor
    · rintro (⟨hneg, _⟩ | h)
      · linarith
      · exact h
    · exact Or.inr

theorem OctSegment.startPt_ne_endPt (s : OctSegment) : s.startPt ≠ s.endPt := by
  intro h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [endPt] at h1 h2
  have hpos := s.gridLen_pos
  cases hk : s.kind <;> rw [hk] at h1 h2 <;>
    simp [MirrorKind.dirVec_horizontal, MirrorKind.dirVec_vertical,
      MirrorKind.dirVec_diagPos, MirrorKind.dirVec_diagNeg] at h1 h2 <;> omega

theorem OctSegment.endPt_mem_mirror_line (s : OctSegment) :
    toE2 s.endPt ∈ s.mirror.line := by
  rw [OctMirror.mem_line_iff]
  simp only [mirror, endPt, toE2_zero, toE2_one]
  cases s.kind <;>
    simp [OctMirror.ofKindPoint_horizontal, OctMirror.ofKindPoint_vertical,
      OctMirror.ofKindPoint_diagPos, OctMirror.ofKindPoint_diagNeg,
      MirrorKind.dirVec_horizontal, MirrorKind.dirVec_vertical,
      MirrorKind.dirVec_diagPos, MirrorKind.dirVec_diagNeg]
  ring

theorem OctSegment.segmentSet_subset_mirror_line (s : OctSegment) :
    s.segmentSet ⊆ (s.mirror.line : Set E2) := by
  intro q hq
  rw [segmentSet, segment_eq_image] at hq
  rcases hq with ⟨θ, _, rfl⟩
  have h1 : toE2 s.startPt ∈ s.mirror.line := OctMirror.ofKindPoint_mem_line s.kind s.startPt
  have h2 : toE2 s.endPt ∈ s.mirror.line := s.endPt_mem_mirror_line
  change (1 - θ) • toE2 s.startPt + θ • toE2 s.endPt ∈ s.mirror.line
  rw [OctMirror.mem_line_iff] at h1 h2 ⊢
  simp only [OctSegment.mirror] at h1 h2 ⊢
  cases hk : s.kind <;> rw [hk] at h1 h2 <;>
    simp only [OctMirror.ofKindPoint_horizontal, OctMirror.ofKindPoint_vertical,
      OctMirror.ofKindPoint_diagPos, OctMirror.ofKindPoint_diagNeg,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2 ⊢
  · rw [h1, h2]; ring
  · rw [h1, h2]; ring
  · calc _ = (1 - θ) * ((toE2 s.startPt) 1 - (toE2 s.startPt) 0) +
          θ * ((toE2 s.endPt) 1 - (toE2 s.endPt) 0) := by ring
      _ = _ := by rw [h1, h2]; ring
  · calc _ = (1 - θ) * ((toE2 s.startPt) 0 + (toE2 s.startPt) 1) +
          θ * ((toE2 s.endPt) 0 + (toE2 s.endPt) 1) := by ring
      _ = _ := by rw [h1, h2]; ring

theorem OctSegment.dot_normal_eq_offset_of_mem_line (s : OctSegment) {q : E2}
    (hq : q ∈ s.mirror.line) :
    q 0 * (s.kind.normalVec.1 : ℝ) + q 1 * (s.kind.normalVec.2 : ℝ) = (s.mirror.offset : ℝ) := by
  rw [OctMirror.mem_line_iff] at hq
  simp only [OctSegment.mirror] at hq ⊢
  cases hk : s.kind <;> rw [hk] at hq <;>
    simp only [OctMirror.ofKindPoint_horizontal, OctMirror.ofKindPoint_vertical,
      OctMirror.ofKindPoint_diagPos, OctMirror.ofKindPoint_diagNeg,
      MirrorKind.normalVec_horizontal, MirrorKind.normalVec_vertical,
      MirrorKind.normalVec_diagPos, MirrorKind.normalVec_diagNeg,
      Int.cast_zero, Int.cast_one, Int.cast_neg] at * <;> linarith

theorem OctSegment.mem_line_iff_dot_normal (s : OctSegment) (q : E2) :
    q ∈ s.mirror.line ↔
      q 0 * (s.kind.normalVec.1 : ℝ) + q 1 * (s.kind.normalVec.2 : ℝ) = (s.mirror.offset : ℝ) := by
  rw [OctMirror.mem_line_iff]
  simp only [OctSegment.mirror]
  cases s.kind <;>
    simp only [OctMirror.ofKindPoint_horizontal, OctMirror.ofKindPoint_vertical,
      OctMirror.ofKindPoint_diagPos, OctMirror.ofKindPoint_diagNeg,
      MirrorKind.normalVec_horizontal, MirrorKind.normalVec_vertical,
      MirrorKind.normalVec_diagPos, MirrorKind.normalVec_diagNeg,
      Int.cast_zero, Int.cast_one, Int.cast_neg]
    <;> constructor <;> intro h <;> linarith

theorem OctSegment.openSegmentSet_nonempty (s : OctSegment) : s.openSegmentSet.Nonempty := by
  refine ⟨(1 / 2 : ℝ) • toE2 s.startPt + (1 / 2 : ℝ) • toE2 s.endPt, ?_⟩
  rw [openSegmentSet, openSegment_eq_image]
  exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num⟩

theorem OctSegment.segmentSet_eq_open_union_endpoints (s : OctSegment) :
    s.segmentSet = s.openSegmentSet ∪ {toE2 s.startPt, toE2 s.endPt} := by
  ext q
  simp only [segmentSet, openSegmentSet, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [segment_eq_image, openSegment_eq_image]
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    by_cases hθ0 : θ = 0
    · right; left; simp [hθ0]
    · by_cases hθ1 : θ = 1
      · right; right; simp [hθ1]
      · left; exact ⟨θ, ⟨lt_of_le_of_ne h0 (Ne.symm hθ0), lt_of_le_of_ne h1 hθ1⟩, rfl⟩
  · rintro (⟨θ, ⟨h0, h1⟩, rfl⟩ | rfl | rfl)
    · exact ⟨θ, ⟨le_of_lt h0, le_of_lt h1⟩, rfl⟩
    · exact ⟨0, ⟨le_refl _, zero_le_one⟩, by simp⟩
    · exact ⟨1, ⟨zero_le_one, le_refl _⟩, by simp⟩

/-- A collection of octagonal segments is pairwise non-crossing: distinct segments have disjoint
open interiors and no endpoint of one segment lies in the open interior of another. -/
@[expose] def PairwiseNonCrossing (segs : List OctSegment) : Prop :=
  ∀ (i j : Fin segs.length), i ≠ j →
    Disjoint segs[i].openSegmentSet segs[j].openSegmentSet ∧
    toE2 segs[i].startPt ∉ segs[j].openSegmentSet ∧
    toE2 segs[i].endPt ∉ segs[j].openSegmentSet

/-- An octagonal mirror maze environment: pairwise non-crossing octagonal segments with integer
endpoints, an integer start position not lying on any segment, and a nonzero integer initial
direction vector. -/
structure MirrorMaze where
  /-- List of octagonal segments in the maze. -/
  segments : List OctSegment
  /-- Pairwise non-crossing invariant of the segments. -/
  nonCrossing : PairwiseNonCrossing segments
  /-- Integer starting position of the light ray. -/
  startPt : ℤ × ℤ
  /-- Nonzero integer initial direction vector of the light ray. -/
  startDir : ℤ × ℤ
  /-- Proof that the initial ray direction is nonzero. -/
  startDir_ne_zero : startDir ≠ (0, 0)
  /-- Proof that the starting position does not lie on any segment. -/
  start_not_on_segment : ∀ s ∈ segments, toE2 startPt ∉ s.segmentSet

/-- All input integer coordinates (segment endpoints, `startPt`, `startDir`) lie in `[-N, N]`. -/
@[expose] def MirrorMaze.CoordsBoundedBy (maze : MirrorMaze) (N : ℕ) : Prop :=
  maze.startPt.1.natAbs ≤ N ∧ maze.startPt.2.natAbs ≤ N ∧
  maze.startDir.1.natAbs ≤ N ∧ maze.startDir.2.natAbs ≤ N ∧
  ∀ s ∈ maze.segments,
    s.startPt.1.natAbs ≤ N ∧ s.startPt.2.natAbs ≤ N ∧
    s.endPt.1.natAbs ≤ N ∧ s.endPt.2.natAbs ≤ N

/-! ### Genuine Euclidean Ray-Tracing Semantics in `E2` -/

/-- Set of strictly positive travel parameters `t > 0` at which the ray `(origin, dir)` hits either
a maze segment or returns to `(maze.startPt, maze.startDir)`. -/
def hitTimes (maze : MirrorMaze) (origin dir : E2) : Set ℝ :=
  { t : ℝ | 0 < t ∧
    ((∃ s ∈ maze.segments, origin + t • dir ∈ s.segmentSet) ∨
     (origin + t • dir = toE2 maze.startPt ∧ SameRayDir dir (toE2 maze.startDir))) }

/-- `t*` is the unique smallest strictly positive hit time of the ray `(origin, dir)`. -/
def IsFirstHit (maze : MirrorMaze) (origin dir : E2) (tStar : ℝ) : Prop :=
  tStar ∈ hitTimes maze origin dir ∧ ∀ t ∈ hitTimes maze origin dir, tStar ≤ t

theorem isFirstHit_unique {maze : MirrorMaze} {o d : E2} {t₁ t₂ : ℝ}
    (h₁ : IsFirstHit maze o d t₁) (h₂ : IsFirstHit maze o d t₂) : t₁ = t₂ :=
  le_antisymm (h₁.2 t₂ h₂.1) (h₂.2 t₁ h₁.1)

/-- Single Euclidean reflection step: the ray `(o₁, d₁)` first hits the open interior of some
segment `s ∈ maze.segments` on a reflective side and reflects via `Submodule.reflection`. -/
def RayStep (maze : MirrorMaze) (o₁ d₁ o₂ d₂ : E2) : Prop :=
  ∃ (tStar : ℝ) (s : OctSegment),
    s ∈ maze.segments ∧
    IsFirstHit maze o₁ d₁ tStar ∧
    o₂ = o₁ + tStar • d₁ ∧
    o₂ ∈ s.openSegmentSet ∧
    s.isReflectiveForE2 d₁ ∧
    d₂ = Submodule.reflection s.kind.directionSubmodule d₁

/-- Multi-step Euclidean reflection trace of exactly `k` bounces. -/
inductive RaySteps (maze : MirrorMaze) : ℕ → E2 → E2 → E2 → E2 → Prop
  | zero (o d : E2) : RaySteps maze 0 o d o d
  | succ {k : ℕ} {o₁ d₁ o₂ d₂ o₃ d₃ : E2} :
      RayStep maze o₁ d₁ o₂ d₂ →
      RaySteps maze k o₂ d₂ o₃ d₃ →
      RaySteps maze (k + 1) o₁ d₁ o₃ d₃

/-- Eventual fate of a light ray in an octagonal mirror maze, recording exact stopping location,
incoming/escape direction, and bounce count as in Theorem 7 (`main.tex:170`). -/
inductive RayFate
  | absorbedAtSegment (segIdx : ℕ) (hitPt : RatPt) (inDir : ℤ × ℤ) (bounces : ℕ)
  | absorbedAtEndpoint (hitPt : ℤ × ℤ) (inDir : ℤ × ℤ) (bounces : ℕ)
  | returnedToStart (bounces : ℕ)
  | escaped (lastOrigin : RatPt) (escapeDir : ℤ × ℤ) (bounces : ℕ)
  deriving DecidableEq, Repr

/-- Exact Euclidean semantics of `RayFate` for a maze starting from
`(toE2 maze.startPt, toE2 (primitiveDir maze.startDir))`. -/
def HasEventualFate (maze : MirrorMaze) (fate : RayFate) : Prop :=
  let o₀ := toE2 maze.startPt
  let d₀ := toE2 (primitiveDir maze.startDir)
  match fate with
  | .absorbedAtSegment idx pt inDir k =>
      ∃ (o d : E2) (tStar : ℝ) (hidx : idx < maze.segments.length),
        RaySteps maze k o₀ d₀ o d ∧
        d = toE2 inDir ∧
        IsFirstHit maze o d tStar ∧
        pt.toE2 = o + tStar • d ∧
        pt.toE2 ∈ maze.segments[idx].openSegmentSet ∧
        ¬ maze.segments[idx].isReflectiveForE2 d
  | .absorbedAtEndpoint pt inDir k =>
      ∃ (o d : E2) (tStar : ℝ) (s : OctSegment),
        RaySteps maze k o₀ d₀ o d ∧
        d = toE2 inDir ∧
        IsFirstHit maze o d tStar ∧
        toE2 pt = o + tStar • d ∧
        s ∈ maze.segments ∧ (pt = s.startPt ∨ pt = s.endPt)
  | .returnedToStart k =>
      ∃ (o d : E2) (tStar : ℝ),
        RaySteps maze k o₀ d₀ o d ∧
        IsFirstHit maze o d tStar ∧
        toE2 maze.startPt = o + tStar • d ∧
        SameRayDir d (toE2 maze.startDir)
  | .escaped orig escDir k =>
      RaySteps maze k o₀ d₀ orig.toE2 (toE2 escDir) ∧
      hitTimes maze orig.toE2 (toE2 escDir) = ∅

/-! ### Orientation-Tracked Transverse Coordinate `kappa` -/

/-- Integer transverse coordinate `g.det * (p.1 * v.2 - p.2 * v.1)` for `v = g.act v₀`. -/
@[expose] def kappaInt (v₀ : ℤ × ℤ) (g : D4) (p : ℤ × ℤ) : ℤ :=
  let v := g.act v₀
  g.det * (p.1 * v.2 - p.2 * v.1)

theorem kappaInt_eq (v₀ : ℤ × ℤ) (g : D4) (p : ℤ × ℤ) :
    kappaInt v₀ g p = g.det * (p.1 * (g.act v₀).2 - p.2 * (g.act v₀).1) := rfl

/-- Real transverse coordinate `g.det * (q 0 * v.2 - q 1 * v.1)` in `E2` for `v = g.act v₀`. -/
@[expose] def kappaE2 (v₀ : ℤ × ℤ) (g : D4) (q : E2) : ℝ :=
  let v := g.act v₀
  (g.det : ℝ) * (q 0 * (v.2 : ℝ) - q 1 * (v.1 : ℝ))

theorem kappaE2_eq (v₀ : ℤ × ℤ) (g : D4) (q : E2) :
    kappaE2 v₀ g q = (g.det : ℝ) * (q 0 * ((g.act v₀).2 : ℝ) - q 1 * ((g.act v₀).1 : ℝ)) := rfl

/-- Exact constant integer shift of `kappa` upon reflection across octagonal mirror `m`. -/
@[expose] def kappaReflectShift (v₀ : ℤ × ℤ) (m : OctMirror) (g : D4) : ℤ :=
  let v := g.act v₀
  let c := m.offset
  g.det * match m.kind with
    | .horizontal => 2 * c * v.1
    | .vertical => -(2 * c * v.2)
    | .diagPos => c * (v.1 + v.2)
    | .diagNeg => c * (v.1 - v.2)

theorem kappaE2_toE2 (v₀ : ℤ × ℤ) (g : D4) (p : ℤ × ℤ) :
    kappaE2 v₀ g (toE2 p) = (kappaInt v₀ g p : ℝ) := by
  simp [kappaE2, kappaInt]

theorem kappaE2_ray_const (v₀ : ℤ × ℤ) (g : D4) (q : E2) (t : ℝ) :
    kappaE2 v₀ g (q + t • toE2 (g.act v₀)) = kappaE2 v₀ g q := by
  simp only [kappaE2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toE2_zero, toE2_one]
  ring

/-- **Key Translation Law**: Reflecting a ray `(q, g)` at any point `q ∈ m.line` across any
octagonal mirror `m` shifts `kappaE2` by the exact integer constant `kappaReflectShift v₀ m g`
with slope `+1`. -/
theorem kappaE2_reflect_eq (v₀ : ℤ × ℤ) (m : OctMirror) (g : D4) {q : E2} (hq : q ∈ m.line) :
    kappaE2 v₀ (m.kind.toD4.mul g) q = kappaE2 v₀ g q + (kappaReflectShift v₀ m g : ℝ) := by
  rw [OctMirror.mem_line_iff] at hq
  simp only [kappaE2, kappaReflectShift, D4.mul_act, MirrorKind.toD4_act, D4.mul_det,
    MirrorKind.toD4_det]
  set v := g.act v₀
  rcases m with ⟨k, c⟩
  cases k with
  | horizontal =>
    simp only [MirrorKind.reflectVec_horizontal, Int.cast_mul, Int.cast_neg, Int.cast_one,
      Int.cast_ofNat] at hq ⊢
    rw [hq]; ring
  | vertical =>
    simp only [MirrorKind.reflectVec_vertical, Int.cast_mul, Int.cast_neg, Int.cast_one,
      Int.cast_ofNat] at hq ⊢
    rw [hq]; ring
  | diagPos =>
    simp only [MirrorKind.reflectVec_diagPos, Int.cast_mul, Int.cast_neg, Int.cast_one,
      Int.cast_add] at hq ⊢
    have hq' : q 1 = q 0 + (c : ℝ) := by linarith
    rw [hq']; ring
  | diagNeg =>
    simp only [MirrorKind.reflectVec_diagNeg, Int.cast_mul, Int.cast_neg, Int.cast_one,
      Int.cast_sub] at hq ⊢
    have hq' : q 1 = (c : ℝ) - q 0 := by linarith
    rw [hq']; ring

/-- Grid-line subdivision density per unit length along segment `s` for orientation `g`. -/
@[expose] def segStep (v₀ : ℤ × ℤ) (s : OctSegment) (g : D4) : ℕ :=
  let v := g.act v₀
  (s.kind.dirVec.1 * v.2 - s.kind.dirVec.2 * v.1).natAbs

theorem segStep_eq (v₀ : ℤ × ℤ) (s : OctSegment) (g : D4) :
    segStep v₀ s g = (s.kind.dirVec.1 * (g.act v₀).2 - s.kind.dirVec.2 * (g.act v₀).1).natAbs :=
  rfl

/-- Number of strictly interior grid-line intersection points on segment `s` for orientation `g`. -/
@[expose] def segCount (v₀ : ℤ × ℤ) (s : OctSegment) (g : D4) : ℕ :=
  let st := segStep v₀ s g
  if st = 0 then 0 else s.gridLen * st - 1

theorem segCount_eq_ite (v₀ : ℤ × ℤ) (s : OctSegment) (g : D4) :
    segCount v₀ s g = if segStep v₀ s g = 0 then 0 else s.gridLen * segStep v₀ s g - 1 := rfl

/-- Lower endpoint value of `kappaInt` on segment `s` for orientation `g`. -/
@[expose] def segKappaLo (v₀ : ℤ × ℤ) (s : OctSegment) (g : D4) : ℤ :=
  min (kappaInt v₀ g s.startPt) (kappaInt v₀ g s.endPt)

theorem segKappaLo_eq (v₀ : ℤ × ℤ) (s : OctSegment) (g : D4) :
    segKappaLo v₀ s g = min (kappaInt v₀ g s.startPt) (kappaInt v₀ g s.endPt) := rfl

/-- Upper endpoint value of `kappaInt` on segment `s` for orientation `g`. -/
@[expose] def segKappaHi (v₀ : ℤ × ℤ) (s : OctSegment) (g : D4) : ℤ :=
  max (kappaInt v₀ g s.startPt) (kappaInt v₀ g s.endPt)

theorem segKappaHi_eq (v₀ : ℤ × ℤ) (s : OctSegment) (g : D4) :
    segKappaHi v₀ s g = max (kappaInt v₀ g s.startPt) (kappaInt v₀ g s.endPt) := rfl

theorem segKappa_diff (v₀ : ℤ × ℤ) (s : OctSegment) (g : D4) :
    segKappaHi v₀ s g - segKappaLo v₀ s g = ((s.gridLen * segStep v₀ s g : ℕ) : ℤ) := by
  set v := g.act v₀
  have hdiff : kappaInt v₀ g s.endPt - kappaInt v₀ g s.startPt =
      g.det * ((s.gridLen : ℤ) * (s.kind.dirVec.1 * v.2 - s.kind.dirVec.2 * v.1)) := by
    simp only [kappaInt, OctSegment.endPt, v]; ring
  have habs : (kappaInt v₀ g s.endPt - kappaInt v₀ g s.startPt).natAbs =
      s.gridLen * segStep v₀ s g := by
    rw [hdiff, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
    have hdet : g.det.natAbs = 1 := by
      rcases g with ⟨sw, nx, ny⟩; cases sw <;> cases nx <;> cases ny <;> rfl
    rw [hdet, one_mul]; rfl
  simp only [segKappaHi, segKappaLo]
  omega

theorem segStep_eq_zero_iff_dot_normal (v₀ : ℤ × ℤ) (s : OctSegment) (g : D4) :
    segStep v₀ s g = 0 ↔
      (g.act v₀).1 * s.kind.normalVec.1 + (g.act v₀).2 * s.kind.normalVec.2 = 0 := by
  simp only [segStep, Int.natAbs_eq_zero]
  cases s.kind <;>
    simp [MirrorKind.dirVec_horizontal, MirrorKind.dirVec_vertical,
      MirrorKind.dirVec_diagPos, MirrorKind.dirVec_diagNeg,
      MirrorKind.normalVec_horizontal, MirrorKind.normalVec_vertical,
      MirrorKind.normalVec_diagPos, MirrorKind.normalVec_diagNeg] <;> omega

theorem segCount_eq (v₀ : ℤ × ℤ) (s : OctSegment) (g : D4) (hpos : 0 < segStep v₀ s g) :
    (segCount v₀ s g : ℤ) = segKappaHi v₀ s g - segKappaLo v₀ s g - 1 := by
  have hne : segStep v₀ s g ≠ 0 := Nat.ne_of_gt hpos
  have hmul : 1 ≤ s.gridLen * segStep v₀ s g := Nat.mul_pos s.gridLen_pos hpos
  have hdiff := segKappa_diff v₀ s g
  simp only [segCount, hne, ↓reduceIte]
  omega

/-- Exact rational point on `s.openSegmentSet` with transverse coordinate `κ`
(valid when `segKappaLo v₀ s g < κ < segKappaHi v₀ s g`). -/
@[expose] def segPtOfKappa (v₀ : ℤ × ℤ) (s : OctSegment) (g : D4) (κ : ℤ) : RatPt :=
  let ka := kappaInt v₀ g s.startPt
  let kb := kappaInt v₀ g s.endPt
  let den := (kb - ka).natAbs
  if hden : 0 < den then
    let num := if ka < kb then κ - ka else ka - κ
    let dx := s.endPt.1 - s.startPt.1
    let dy := s.endPt.2 - s.startPt.2
    ⟨s.startPt.1 * (den : ℤ) + num * dx, s.startPt.2 * (den : ℤ) + num * dy, den, hden⟩
  else
    RatPt.ofInt s.startPt

theorem segPtOfKappa_eq (v₀ : ℤ × ℤ) (s : OctSegment) (g : D4) (κ : ℤ) :
    segPtOfKappa v₀ s g κ =
      let ka := kappaInt v₀ g s.startPt
      let kb := kappaInt v₀ g s.endPt
      let den := (kb - ka).natAbs
      if hden : 0 < den then
        let num := if ka < kb then κ - ka else ka - κ
        let dx := s.endPt.1 - s.startPt.1
        let dy := s.endPt.2 - s.startPt.2
        ⟨s.startPt.1 * (den : ℤ) + num * dx, s.startPt.2 * (den : ℤ) + num * dy, den, hden⟩
      else
        RatPt.ofInt s.startPt := rfl

/-- Exact geometric characterization of `segPtOfKappa`: for every `κ ∈ (segKappaLo, segKappaHi)`,
`(segPtOfKappa v₀ s g κ).toE2` is the unique point in `s.openSegmentSet` with `kappaE2 = κ`,
and it belongs to `gridLines (g.act v₀)`. -/
theorem segPtOfKappa_spec {v₀ : ℤ × ℤ} (hcop : Nat.Coprime v₀.1.natAbs v₀.2.natAbs)
    (s : OctSegment) (g : D4) {κ : ℤ}
    (hlo : segKappaLo v₀ s g < κ) (hhi : κ < segKappaHi v₀ s g) :
    let q := (segPtOfKappa v₀ s g κ).toE2
    q ∈ s.openSegmentSet ∧
    kappaE2 v₀ g q = (κ : ℝ) ∧
    q ∈ gridLines (g.act v₀) := by
  intro q
  set ka := kappaInt v₀ g s.startPt
  set kb := kappaInt v₀ g s.endPt
  set den := (kb - ka).natAbs
  have hne : ka ≠ kb := by simp only [segKappaLo, segKappaHi] at hlo hhi; omega
  have hden : 0 < den := Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  set num : ℤ := if ka < kb then κ - ka else ka - κ
  have hnum_pos : 0 < num := by
    simp only [num, segKappaLo, segKappaHi] at hlo hhi ⊢; split_ifs <;> omega
  have hnum_lt : num < (den : ℤ) := by
    simp only [num, den, segKappaLo, segKappaHi] at hlo hhi ⊢; split_ifs <;> omega
  have hq_eq : q = toE2 s.startPt + ((num : ℝ) / (den : ℝ)) • (toE2 s.endPt - toE2 s.startPt) := by
    have hpt : segPtOfKappa v₀ s g κ =
        ⟨s.startPt.1 * (den : ℤ) + num * (s.endPt.1 - s.startPt.1),
         s.startPt.2 * (den : ℤ) + num * (s.endPt.2 - s.startPt.2), den, hden⟩ := by
      unfold segPtOfKappa
      change (if h : 0 < den then _ else _) = _
      simp only [hden, ↓reduceDIte]
      rfl
    apply e2_ext
    · simp only [q, hpt, RatPt.toE2_zero, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul, toE2_zero, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
      field_simp
    · simp only [q, hpt, RatPt.toE2_one, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul, toE2_one, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
      field_simp
  have hmem_open : q ∈ s.openSegmentSet := by
    rw [OctSegment.openSegmentSet, openSegment_eq_image']
    refine ⟨(num : ℝ) / (den : ℝ), ⟨div_pos (Int.cast_pos.mpr hnum_pos) hdenR,
      (div_lt_one hdenR).mpr (by exact_mod_cast hnum_lt)⟩, hq_eq.symm⟩
  have hkap : kappaE2 v₀ g q = (κ : ℝ) := by
    rw [hq_eq]
    have hlin : kappaE2 v₀ g (toE2 s.startPt + ((num : ℝ) / (den : ℝ)) •
        (toE2 s.endPt - toE2 s.startPt)) =
        (ka : ℝ) + ((num : ℝ) / (den : ℝ)) * ((kb : ℝ) - (ka : ℝ)) := by
      simp only [kappaE2, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        toE2_zero, toE2_one, ka, kb, kappaInt, Int.cast_mul, Int.cast_sub]
      ring
    rw [hlin]
    by_cases hlt : ka < kb
    · have hden_eq : (den : ℝ) = (kb : ℝ) - (ka : ℝ) := by
        have : (den : ℤ) = kb - ka := by dsimp only [den]; omega
        exact_mod_cast this
      have hnum_eq : (num : ℝ) = (κ : ℝ) - (ka : ℝ) := by
        simp only [num, hlt, ↓reduceIte, Int.cast_sub]
      rw [hnum_eq, ← hden_eq, div_mul_cancel₀ _ (ne_of_gt hdenR)]; ring
    · have hden_eq : (den : ℝ) = (ka : ℝ) - (kb : ℝ) := by
        have : (den : ℤ) = ka - kb := by dsimp only [den]; omega
        exact_mod_cast this
      have hnum_eq : (num : ℝ) = (ka : ℝ) - (κ : ℝ) := by
        simp only [num, hlt, ↓reduceIte, Int.cast_sub]
      have hneg : (kb : ℝ) - (ka : ℝ) = -(den : ℝ) := by linarith
      rw [hnum_eq, hneg, mul_neg, div_mul_cancel₀ _ (ne_of_gt hdenR)]; ring
  have hgrid : q ∈ gridLines (g.act v₀) := by
    rw [mem_gridLines_iff (g.coprime_act hcop)]
    refine ⟨g.det * κ, ?_⟩
    have hsq : (g.det : ℝ) * (g.det : ℝ) = 1 := by exact_mod_cast g.det_sq
    have h1 : (g.det : ℝ) * kappaE2 v₀ g q = (g.det : ℝ) * (κ : ℝ) := congrArg _ hkap
    simp only [kappaE2] at h1
    have h2 : (g.det : ℝ) * ((g.det : ℝ) * (q 0 * ((g.act v₀).2 : ℝ) -
        q 1 * ((g.act v₀).1 : ℝ))) =
        q 0 * ((g.act v₀).2 : ℝ) - q 1 * ((g.act v₀).1 : ℝ) := by
      rw [← mul_assoc, hsq, one_mul]
    rw [h2] at h1
    simpa [Int.cast_mul] using h1
  exact ⟨hmem_open, hkap, hgrid⟩

/-- Uniqueness of the point on a non-parallel segment with a given `kappaE2` value. -/
theorem segPtOfKappa_unique (v₀ : ℤ × ℤ) (s : OctSegment) (g : D4) {q₁ q₂ : E2}
    (hq₁ : q₁ ∈ s.segmentSet) (hq₂ : q₂ ∈ s.segmentSet)
    (hstep : 0 < segStep v₀ s g)
    (hkap : kappaE2 v₀ g q₁ = kappaE2 v₀ g q₂) : q₁ = q₂ := by
  rw [OctSegment.segmentSet, segment_eq_image'] at hq₁ hq₂
  rcases hq₁ with ⟨θ₁, _, rfl⟩
  rcases hq₂ with ⟨θ₂, _, rfl⟩
  have hdiff_ne : (kappaInt v₀ g s.endPt : ℝ) - (kappaInt v₀ g s.startPt : ℝ) ≠ 0 := by
    have h := segKappa_diff v₀ s g
    have hpos : 0 < s.gridLen * segStep v₀ s g := Nat.mul_pos s.gridLen_pos hstep
    have hne : kappaInt v₀ g s.endPt ≠ kappaInt v₀ g s.startPt := by
      simp only [segKappaHi, segKappaLo] at h; omega
    exact sub_ne_zero.mpr (fun heq => hne (Int.cast_injective heq))
  have hlin : ∀ θ : ℝ, kappaE2 v₀ g (toE2 s.startPt + θ • (toE2 s.endPt - toE2 s.startPt)) =
      (kappaInt v₀ g s.startPt : ℝ) +
        θ * ((kappaInt v₀ g s.endPt : ℝ) - (kappaInt v₀ g s.startPt : ℝ)) := by
    intro θ
    simp only [kappaE2, kappaInt, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      toE2_zero, toE2_one, Int.cast_mul, Int.cast_sub]
    ring
  rw [hlin θ₁, hlin θ₂] at hkap
  have hθ : θ₁ = θ₂ := mul_right_cancel₀ hdiff_ne (by linarith)
  rw [hθ]

/-! ### Public Semantic API Lemmas -/

theorem OctSegment.segmentSet_eq (s : OctSegment) :
    s.segmentSet = segment ℝ (toE2 s.startPt) (toE2 s.endPt) := by
  unfold OctSegment.segmentSet; rfl

theorem OctSegment.openSegmentSet_eq (s : OctSegment) :
    s.openSegmentSet = openSegment ℝ (toE2 s.startPt) (toE2 s.endPt) := by
  unfold OctSegment.openSegmentSet; rfl

theorem OctSegment.startPt_mem_segmentSet (s : OctSegment) :
    toE2 s.startPt ∈ s.segmentSet := by
  rw [s.segmentSet_eq]; exact left_mem_segment ℝ _ _

theorem OctSegment.endPt_mem_segmentSet (s : OctSegment) :
    toE2 s.endPt ∈ s.segmentSet := by
  rw [s.segmentSet_eq]; exact right_mem_segment ℝ _ _

theorem OctSegment.mem_line_param (s : OctSegment) {p : E2} (hp : p ∈ s.mirror.line) :
    ∃ c : ℝ, p = toE2 s.startPt + c • toE2 s.kind.dirVec := by
  rw [OctMirror.mem_line_iff] at hp
  simp only [OctSegment.mirror] at hp
  cases hk : s.kind with
  | horizontal =>
    rw [hk, OctMirror.ofKindPoint_horizontal] at hp; dsimp only at hp
    refine ⟨p 0 - (s.startPt.1 : ℝ), e2_ext ?_ ?_⟩
    · simp [MirrorKind.dirVec_horizontal]
    · simp [MirrorKind.dirVec_horizontal]; linarith
  | vertical =>
    rw [hk, OctMirror.ofKindPoint_vertical] at hp; dsimp only at hp
    refine ⟨p 1 - (s.startPt.2 : ℝ), e2_ext ?_ ?_⟩
    · simp [MirrorKind.dirVec_vertical]; linarith
    · simp [MirrorKind.dirVec_vertical]
  | diagPos =>
    rw [hk, OctMirror.ofKindPoint_diagPos] at hp; dsimp only at hp; push_cast at hp
    refine ⟨p 0 - (s.startPt.1 : ℝ), e2_ext ?_ ?_⟩
    · simp [MirrorKind.dirVec_diagPos]
    · simp [MirrorKind.dirVec_diagPos]; linarith
  | diagNeg =>
    rw [hk, OctMirror.ofKindPoint_diagNeg] at hp; dsimp only at hp; push_cast at hp
    refine ⟨p 0 - (s.startPt.1 : ℝ), e2_ext ?_ ?_⟩
    · simp [MirrorKind.dirVec_diagNeg]
    · simp [MirrorKind.dirVec_diagNeg]; linarith

theorem mem_hitTimes_iff (maze : MirrorMaze) (origin dir : E2) (t : ℝ) :
    t ∈ hitTimes maze origin dir ↔
      0 < t ∧
      ((∃ s ∈ maze.segments, origin + t • dir ∈ s.segmentSet) ∨
       (origin + t • dir = toE2 maze.startPt ∧ SameRayDir dir (toE2 maze.startDir))) := by
  rfl

theorem isFirstHit_iff (maze : MirrorMaze) (origin dir : E2) (tStar : ℝ) :
    IsFirstHit maze origin dir tStar ↔
      tStar ∈ hitTimes maze origin dir ∧ ∀ t ∈ hitTimes maze origin dir, tStar ≤ t := by
  rfl

theorem rayStep_iff (maze : MirrorMaze) (o₁ d₁ o₂ d₂ : E2) :
    RayStep maze o₁ d₁ o₂ d₂ ↔
      ∃ (tStar : ℝ) (s : OctSegment),
        s ∈ maze.segments ∧
        IsFirstHit maze o₁ d₁ tStar ∧
        o₂ = o₁ + tStar • d₁ ∧
        o₂ ∈ s.openSegmentSet ∧
        s.isReflectiveForE2 d₁ ∧
        d₂ = Submodule.reflection s.kind.directionSubmodule d₁ := by
  rfl

theorem isReflectiveForE2_iff (s : OctSegment) (d : E2) :
    s.isReflectiveForE2 d ↔
      (@inner ℝ E2 _ d (toE2 s.kind.normalVec) < 0 ∧ s.reflectPos = true) ∨
      (0 < @inner ℝ E2 _ d (toE2 s.kind.normalVec) ∧ s.reflectNeg = true) := by
  rfl

theorem hasEventualFate_escaped_iff (maze : MirrorMaze) (orig : RatPt) (escDir : ℤ × ℤ) (k : ℕ) :
    HasEventualFate maze (.escaped orig escDir k) ↔
      RaySteps maze k (toE2 maze.startPt) (toE2 (primitiveDir maze.startDir))
        orig.toE2 (toE2 escDir) ∧
      hitTimes maze orig.toE2 (toE2 escDir) = ∅ := by
  rfl

theorem hasEventualFate_absorbedAtSegment_iff (maze : MirrorMaze) (idx : ℕ) (pt : RatPt)
    (inDir : ℤ × ℤ) (k : ℕ) :
    HasEventualFate maze (.absorbedAtSegment idx pt inDir k) ↔
      ∃ (o d : E2) (tStar : ℝ) (hidx : idx < maze.segments.length),
        RaySteps maze k (toE2 maze.startPt) (toE2 (primitiveDir maze.startDir)) o d ∧
        d = toE2 inDir ∧
        IsFirstHit maze o d tStar ∧
        pt.toE2 = o + tStar • d ∧
        pt.toE2 ∈ maze.segments[idx].openSegmentSet ∧
        ¬ maze.segments[idx].isReflectiveForE2 d := by
  rfl

theorem hasEventualFate_absorbedAtEndpoint_iff (maze : MirrorMaze) (pt inDir : ℤ × ℤ) (k : ℕ) :
    HasEventualFate maze (.absorbedAtEndpoint pt inDir k) ↔
      ∃ (o d : E2) (tStar : ℝ) (s : OctSegment),
        RaySteps maze k (toE2 maze.startPt) (toE2 (primitiveDir maze.startDir)) o d ∧
        d = toE2 inDir ∧
        IsFirstHit maze o d tStar ∧
        toE2 pt = o + tStar • d ∧
        s ∈ maze.segments ∧ (pt = s.startPt ∨ pt = s.endPt) := by
  rfl

theorem hasEventualFate_returnedToStart_iff (maze : MirrorMaze) (k : ℕ) :
    HasEventualFate maze (.returnedToStart k) ↔
      ∃ (o d : E2) (tStar : ℝ),
        RaySteps maze k (toE2 maze.startPt) (toE2 (primitiveDir maze.startDir)) o d ∧
        IsFirstHit maze o d tStar ∧
        toE2 maze.startPt = o + tStar • d ∧
        SameRayDir d (toE2 maze.startDir) := by
  rfl

end

end Papers.arxiv_2206_11413
