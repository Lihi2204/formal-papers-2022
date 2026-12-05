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

public import Papers.arxiv_2206_11413.MirrorMazeDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exact Integer-Arithmetic First-Hit Ray Shooter

This module provides exact integer-coordinate ray-segment intersection tests (`rayHitGridPt`,
`rayHitSegment`, `shootRaySegs`, `shootRayExact`) and proves their 1:1 soundness and completeness
with respect to Euclidean `IsFirstHit` on `E2 := EuclideanSpace ℝ (Fin 2)`.

## Main definitions

* `Papers.arxiv_2206_11413.HitKind`, `HitCandidate`: exact first-hit ray intersection outcomes.
* `Papers.arxiv_2206_11413.shootRayExact`: exact integer-arithmetic first-hit ray shooter.

## Main results

* `Papers.arxiv_2206_11413.rayHitSegment_spec`: exact soundness and completeness for one segment.
* `Papers.arxiv_2206_11413.shootRayExact_spec`: exact equivalence with Euclidean `IsFirstHit`.
-/

namespace Papers.arxiv_2206_11413

public section

/-! ### Exact Integer-Arithmetic First-Hit Ray Shooter -/

/-- Classification of the first obstacle hit by a ray. -/
inductive HitKind
  | segInterior (segIdx : ℕ)
  | endpoint (pt : ℤ × ℤ)
  | startPt
  deriving DecidableEq, Repr

/-- Candidate hit with positive rational travel time `tNum / tDen` (`0 < tNum`, `0 < tDen`). -/
@[ext]
structure HitCandidate where
  /-- Positive integer numerator of the rational travel time `tNum / tDen`. -/
  tNum : ℤ
  /-- Positive natural denominator of the rational travel time `tNum / tDen`. -/
  tDen : ℕ
  /-- Classification of the target hit by the ray. -/
  kind : HitKind
  deriving DecidableEq, Repr

/-- Exact integer test for hitting a grid point `e` along the open ray `(o, v)` (`v ≠ 0`). -/
@[expose] def rayHitGridPt (o : RatPt) (v : ℤ × ℤ) (e : ℤ × ℤ) (k : HitKind) :
    Option HitCandidate :=
  let dx := e.1 * (o.den : ℤ) - o.numX
  let dy := e.2 * (o.den : ℤ) - o.numY
  if dx * v.2 = dy * v.1 then
    let num := dx * v.1 + dy * v.2
    let den := o.den * (v.1 * v.1 + v.2 * v.2).toNat
    if 0 < num then some ⟨num, den, k⟩ else none
  else none

/-- Keep the strictly closer of two hit candidates (breaking exact ties arbitrarily by preferring
non-interior hits, though ties between interior and anything else cannot occur on valid mazes). -/
@[expose] def pickCloserHit (a b : Option HitCandidate) : Option HitCandidate :=
  match a, b with
  | none, x => x
  | x, none => x
  | some h₁, some h₂ =>
      let lhs := h₁.tNum * (h₂.tDen : ℤ)
      let rhs := h₂.tNum * (h₁.tDen : ℤ)
      if lhs < rhs then some h₁
      else if rhs < lhs then some h₂
      else match h₁.kind with
        | .segInterior _ => some h₂
        | _ => some h₁

theorem pickCloserHit_none_left (b : Option HitCandidate) : pickCloserHit none b = b := rfl

theorem pickCloserHit_none_right (a : Option HitCandidate) : pickCloserHit a none = a := by
  cases a <;> rfl

theorem pickCloserHit_some (h₁ h₂ : HitCandidate) :
    pickCloserHit (some h₁) (some h₂) =
      let lhs := h₁.tNum * (h₂.tDen : ℤ)
      let rhs := h₂.tNum * (h₁.tDen : ℤ)
      if lhs < rhs then some h₁
      else if rhs < lhs then some h₂
      else match h₁.kind with
        | .segInterior _ => some h₂
        | _ => some h₁ := rfl

/-- Exact integer test for the first hit of open ray `(o, v)` against octagonal segment `s`
(at index `idx`), distinguishing interior hits from endpoint hits. -/
@[expose] def rayHitSegment (o : RatPt) (v : ℤ × ℤ) (idx : ℕ) (s : OctSegment) :
    Option HitCandidate :=
  let n := s.kind.normalVec
  let vn := v.1 * n.1 + v.2 * n.2
  if vn = 0 then
    pickCloserHit
      (rayHitGridPt o v s.startPt (.endpoint s.startPt))
      (rayHitGridPt o v s.endPt (.endpoint s.endPt))
  else
    let distN := s.mirror.offset * (o.den : ℤ) - (o.numX * n.1 + o.numY * n.2)
    let tNum := if 0 < vn then distN else -distN
    let tDen := o.den * vn.natAbs
    if 0 < tNum then
      let oCross := o.numX * v.2 - o.numY * v.1
      let aCross := (s.startPt.1 * v.2 - s.startPt.2 * v.1) * (o.den : ℤ)
      let bCross := (s.endPt.1 * v.2 - s.endPt.2 * v.1) * (o.den : ℤ)
      if oCross = aCross then some ⟨tNum, tDen, .endpoint s.startPt⟩
      else if oCross = bCross then some ⟨tNum, tDen, .endpoint s.endPt⟩
      else if min aCross bCross < oCross ∧ oCross < max aCross bCross then
        some ⟨tNum, tDen, .segInterior idx⟩
      else none
    else none

theorem rayHitSegment_eq (o : RatPt) (v : ℤ × ℤ) (idx : ℕ) (s : OctSegment) :
    rayHitSegment o v idx s =
      let n := s.kind.normalVec
      let vn := v.1 * n.1 + v.2 * n.2
      if vn = 0 then
        pickCloserHit
          (rayHitGridPt o v s.startPt (.endpoint s.startPt))
          (rayHitGridPt o v s.endPt (.endpoint s.endPt))
      else
        let distN := s.mirror.offset * (o.den : ℤ) - (o.numX * n.1 + o.numY * n.2)
        let tNum := if 0 < vn then distN else -distN
        let tDen := o.den * vn.natAbs
        if 0 < tNum then
          let oCross := o.numX * v.2 - o.numY * v.1
          let aCross := (s.startPt.1 * v.2 - s.startPt.2 * v.1) * (o.den : ℤ)
          let bCross := (s.endPt.1 * v.2 - s.endPt.2 * v.1) * (o.den : ℤ)
          if oCross = aCross then some ⟨tNum, tDen, .endpoint s.startPt⟩
          else if oCross = bCross then some ⟨tNum, tDen, .endpoint s.endPt⟩
          else if min aCross bCross < oCross ∧ oCross < max aCross bCross then
            some ⟨tNum, tDen, .segInterior idx⟩
          else none
        else none := rfl

/-- Scan a list of segments starting from index `idx`, returning the closest hit candidate. -/
@[expose] def shootRaySegs (o : RatPt) (v : ℤ × ℤ) :
    ℕ → List OctSegment → Option HitCandidate
  | _, [] => none
  | idx, s :: rest =>
      pickCloserHit (rayHitSegment o v idx s) (shootRaySegs o v (idx + 1) rest)

theorem shootRaySegs_nil (o : RatPt) (v : ℤ × ℤ) (idx : ℕ) :
    shootRaySegs o v idx [] = none := rfl

theorem shootRaySegs_cons (o : RatPt) (v : ℤ × ℤ) (idx : ℕ) (s : OctSegment)
    (rest : List OctSegment) :
    shootRaySegs o v idx (s :: rest) =
      pickCloserHit (rayHitSegment o v idx s) (shootRaySegs o v (idx + 1) rest) := rfl

/-- Exact integer first-hit ray shooter for a maze, given origin `o`, direction `v` (`v ≠ 0`),
and boolean `checkStart` (whether `(maze.startPt, v)` acts as a stopping detector). -/
@[expose] def shootRayExact (segs : List OctSegment) (startPt : ℤ × ℤ)
    (checkStart : Bool) (o : RatPt) (v : ℤ × ℤ) : Option HitCandidate :=
  let segHit := shootRaySegs o v 0 segs
  if checkStart then
    pickCloserHit (rayHitGridPt o v startPt .startPt) segHit
  else segHit

theorem shootRayExact_eq (segs : List OctSegment) (startPt : ℤ × ℤ)
    (checkStart : Bool) (o : RatPt) (v : ℤ × ℤ) :
    shootRayExact segs startPt checkStart o v =
      let segHit := shootRaySegs o v 0 segs
      if checkStart then
        pickCloserHit (rayHitGridPt o v startPt .startPt) segHit
      else segHit := rfl

/-! ### Soundness and Completeness of `shootRayExact` on `E2` -/

theorem rayHitGridPt_spec (o : RatPt) {v : ℤ × ℤ} (hv : v ≠ (0, 0)) (e : ℤ × ℤ) (k : HitKind) :
    (∀ hc, rayHitGridPt o v e k = some hc →
      0 < hc.tNum ∧ 0 < hc.tDen ∧ hc.kind = k ∧
      o.toE2 + ((hc.tNum : ℝ) / (hc.tDen : ℝ)) • toE2 v = toE2 e) ∧
    (∀ t : ℝ, 0 < t → o.toE2 + t • toE2 v = toE2 e →
      ∃ hc, rayHitGridPt o v e k = some hc ∧ t = (hc.tNum : ℝ) / (hc.tDen : ℝ)) := by
  have hv2_pos : 0 < v.1 * v.1 + v.2 * v.2 := by
    have hv' : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
      by_contra h; push Not at h; exact hv (Prod.ext h.1 h.2)
    have h1 : 0 ≤ v.1 * v.1 := mul_self_nonneg v.1
    have h2 : 0 ≤ v.2 * v.2 := mul_self_nonneg v.2
    rcases hv' with hx | hy
    · have : 0 < v.1 * v.1 := mul_self_pos.mpr hx; omega
    · have : 0 < v.2 * v.2 := mul_self_pos.mpr hy; omega
  have hv2_toNat : ((v.1 * v.1 + v.2 * v.2).toNat : ℤ) = v.1 * v.1 + v.2 * v.2 :=
    Int.toNat_of_nonneg (le_of_lt hv2_pos)
  have hv2_nat_pos : 0 < (v.1 * v.1 + v.2 * v.2).toNat := by omega
  have hden_pos : 0 < o.den * (v.1 * v.1 + v.2 * v.2).toNat := Nat.mul_pos o.den_pos hv2_nat_pos
  have hodR : (o.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt o.den_pos)
  have hv2R : ((v.1 : ℝ) * (v.1 : ℝ) + (v.2 : ℝ) * (v.2 : ℝ)) ≠ 0 := by
    have : (0 : ℝ) < (v.1 : ℝ) * (v.1 : ℝ) + (v.2 : ℝ) * (v.2 : ℝ) := by exact_mod_cast hv2_pos
    exact ne_of_gt this
  set dx := e.1 * (o.den : ℤ) - o.numX
  set dy := e.2 * (o.den : ℤ) - o.numY
  constructor
  · intro hc hEq
    simp only [rayHitGridPt] at hEq
    split_ifs at hEq with hcol hpos
    · cases hEq
      refine ⟨hpos, hden_pos, rfl, ?_⟩
      have hdenR : ((o.den * (v.1 * v.1 + v.2 * v.2).toNat : ℕ) : ℝ) =
          (o.den : ℝ) * ((v.1 : ℝ) * (v.1 : ℝ) + (v.2 : ℝ) * (v.2 : ℝ)) := by
        rw [Nat.cast_mul]
        have : ((v.1 * v.1 + v.2 * v.2).toNat : ℝ) =
            (v.1 : ℝ) * (v.1 : ℝ) + (v.2 : ℝ) * (v.2 : ℝ) := by exact_mod_cast hv2_toNat
        rw [this]
      have hcolR : ((e.1 : ℝ) * (o.den : ℝ) - (o.numX : ℝ)) * (v.2 : ℝ) =
          ((e.2 : ℝ) * (o.den : ℝ) - (o.numY : ℝ)) * (v.1 : ℝ) := by exact_mod_cast hcol
      have hv2sq : (v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2 ≠ 0 := by simpa [sq] using hv2R
      apply e2_ext
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, RatPt.toE2_zero, toE2_zero,
          hdenR, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
        field_simp [hodR, hv2sq]
        calc (o.numX : ℝ) * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) +
              (v.1 : ℝ) * (((o.den : ℝ) * (e.1 : ℝ) - (o.numX : ℝ)) * (v.1 : ℝ) +
                ((o.den : ℝ) * (e.2 : ℝ) - (o.numY : ℝ)) * (v.2 : ℝ))
            = (o.numX : ℝ) * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) +
              ((o.den : ℝ) * (e.1 : ℝ) - (o.numX : ℝ)) * (v.1 : ℝ) ^ 2 +
              (((e.2 : ℝ) * (o.den : ℝ) - (o.numY : ℝ)) * (v.1 : ℝ)) * (v.2 : ℝ) := by ring
          _ = (o.numX : ℝ) * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) +
              ((o.den : ℝ) * (e.1 : ℝ) - (o.numX : ℝ)) * (v.1 : ℝ) ^ 2 +
              (((e.1 : ℝ) * (o.den : ℝ) - (o.numX : ℝ)) * (v.2 : ℝ)) * (v.2 : ℝ) := by rw [← hcolR]
          _ = (o.den : ℝ) * (e.1 : ℝ) * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) := by ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, RatPt.toE2_one, toE2_one,
          hdenR, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
        field_simp [hodR, hv2sq]
        calc (o.numY : ℝ) * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) +
              (v.2 : ℝ) * (((o.den : ℝ) * (e.1 : ℝ) - (o.numX : ℝ)) * (v.1 : ℝ) +
                ((o.den : ℝ) * (e.2 : ℝ) - (o.numY : ℝ)) * (v.2 : ℝ))
            = (o.numY : ℝ) * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) +
              (((e.1 : ℝ) * (o.den : ℝ) - (o.numX : ℝ)) * (v.2 : ℝ)) * (v.1 : ℝ) +
              ((o.den : ℝ) * (e.2 : ℝ) - (o.numY : ℝ)) * (v.2 : ℝ) ^ 2 := by ring
          _ = (o.numY : ℝ) * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) +
              (((e.2 : ℝ) * (o.den : ℝ) - (o.numY : ℝ)) * (v.1 : ℝ)) * (v.1 : ℝ) +
              ((o.den : ℝ) * (e.2 : ℝ) - (o.numY : ℝ)) * (v.2 : ℝ) ^ 2 := by rw [hcolR]
          _ = (o.den : ℝ) * (e.2 : ℝ) * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) := by ring
  · intro t ht hhit
    have h0 : (o.numX : ℝ) / (o.den : ℝ) + t * (v.1 : ℝ) = (e.1 : ℝ) := by
      simpa [RatPt.toE2_zero] using congrArg (fun u : E2 => u 0) hhit
    have h1 : (o.numY : ℝ) / (o.den : ℝ) + t * (v.2 : ℝ) = (e.2 : ℝ) := by
      simpa [RatPt.toE2_one] using congrArg (fun u : E2 => u 1) hhit
    have hdx : (dx : ℝ) = t * (o.den : ℝ) * (v.1 : ℝ) := by
      simp only [dx, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      have := congrArg (· * (o.den : ℝ)) h0
      field_simp at this
      linarith
    have hdy : (dy : ℝ) = t * (o.den : ℝ) * (v.2 : ℝ) := by
      simp only [dy, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      have := congrArg (· * (o.den : ℝ)) h1
      field_simp at this
      linarith
    have hcol : dx * v.2 = dy * v.1 := by
      have : (dx : ℝ) * (v.2 : ℝ) = (dy : ℝ) * (v.1 : ℝ) := by rw [hdx, hdy]; ring
      exact_mod_cast this
    have hnumR : ((dx * v.1 + dy * v.2 : ℤ) : ℝ) =
        t * ((o.den : ℝ) * ((v.1 : ℝ) * (v.1 : ℝ) + (v.2 : ℝ) * (v.2 : ℝ))) := by
      simp only [Int.cast_add, Int.cast_mul, hdx, hdy]; ring
    have hnum_pos : 0 < dx * v.1 + dy * v.2 := by
      have : (0 : ℝ) < ((dx * v.1 + dy * v.2 : ℤ) : ℝ) := by
        rw [hnumR]
        have h1' : (0 : ℝ) < (o.den : ℝ) := Nat.cast_pos.mpr o.den_pos
        have h2' : (0 : ℝ) < (v.1 : ℝ) * (v.1 : ℝ) + (v.2 : ℝ) * (v.2 : ℝ) := by
          exact_mod_cast hv2_pos
        positivity
      exact_mod_cast this
    refine ⟨⟨dx * v.1 + dy * v.2, o.den * (v.1 * v.1 + v.2 * v.2).toNat, k⟩, ?_, ?_⟩
    · simp only [rayHitGridPt]
      change (if dx * v.2 = dy * v.1 then
        if 0 < dx * v.1 + dy * v.2 then some _ else none else none) = some _
      simp only [hcol, hnum_pos, ↓reduceIte]; rfl
    · have hdenR : ((o.den * (v.1 * v.1 + v.2 * v.2).toNat : ℕ) : ℝ) =
          (o.den : ℝ) * ((v.1 : ℝ) * (v.1 : ℝ) + (v.2 : ℝ) * (v.2 : ℝ)) := by
        rw [Nat.cast_mul]
        have : ((v.1 * v.1 + v.2 * v.2).toNat : ℝ) =
            (v.1 : ℝ) * (v.1 : ℝ) + (v.2 : ℝ) * (v.2 : ℝ) := by exact_mod_cast hv2_toNat
        rw [this]
      rw [hdenR, hnumR, mul_div_cancel_right₀ _ (mul_ne_zero hodR hv2R)]

/-- Helper: `pickCloserHit` picks the candidate with smaller positive rational ratio `tNum / tDen`,
preferring non-interior hits on an exact tie. -/
theorem pickCloserHit_spec (a b : Option HitCandidate)
    (ha : ∀ h, a = some h → 0 < h.tDen) (hb : ∀ h, b = some h → 0 < h.tDen) :
    (∀ h, pickCloserHit a b = some h →
      (a = some h ∨ b = some h) ∧
      (∀ h₁, a = some h₁ → (h.tNum : ℝ) / (h.tDen : ℝ) ≤ (h₁.tNum : ℝ) / (h₁.tDen : ℝ)) ∧
      (∀ h₂, b = some h₂ → (h.tNum : ℝ) / (h.tDen : ℝ) ≤ (h₂.tNum : ℝ) / (h₂.tDen : ℝ))) ∧
    (a.isSome ∨ b.isSome → (pickCloserHit a b).isSome) := by
  cases a with
  | none =>
    cases b with
    | none => simp [pickCloserHit]
    | some h₂ =>
      simp only [pickCloserHit, Option.some.injEq, forall_eq', or_true, true_and,
        Option.isSome_some, implies_true, and_true, reduceCtorEq, false_implies]
      exact le_refl _
  | some h₁ =>
    cases b with
    | none =>
      simp only [pickCloserHit, Option.some.injEq, forall_eq', true_or, true_and,
        Option.isSome_some, implies_true, and_true, reduceCtorEq, false_implies]
      exact le_refl _
    | some h₂ =>
      have hd₁ : (0 : ℝ) < (h₁.tDen : ℝ) := Nat.cast_pos.mpr (ha h₁ rfl)
      have hd₂ : (0 : ℝ) < (h₂.tDen : ℝ) := Nat.cast_pos.mpr (hb h₂ rfl)
      have hcmp : ∀ (x y : HitCandidate), (0 : ℝ) < (x.tDen : ℝ) → (0 : ℝ) < (y.tDen : ℝ) →
          x.tNum * (y.tDen : ℤ) ≤ y.tNum * (x.tDen : ℤ) →
          (x.tNum : ℝ) / (x.tDen : ℝ) ≤ (y.tNum : ℝ) / (y.tDen : ℝ) := by
        intro x y hdx hdy hle
        rw [div_le_div_iff₀ hdx hdy]
        exact_mod_cast hle
      simp only [pickCloserHit]
      by_cases h1 : h₁.tNum * (h₂.tDen : ℤ) < h₂.tNum * (h₁.tDen : ℤ)
      · simp only [h1, ↓reduceIte, Option.some.injEq, forall_eq', true_or, le_refl, true_and,
          Option.isSome_some, implies_true, and_true]
        exact hcmp h₁ h₂ hd₁ hd₂ (le_of_lt h1)
      · by_cases h2 : h₂.tNum * (h₁.tDen : ℤ) < h₁.tNum * (h₂.tDen : ℤ)
        · simp only [h1, h2, ↓reduceIte, Option.some.injEq, forall_eq', or_true, le_refl,
            true_and, Option.isSome_some, implies_true, and_true]
          exact hcmp h₂ h₁ hd₂ hd₁ (le_of_lt h2)
        · have heq : h₁.tNum * (h₂.tDen : ℤ) = h₂.tNum * (h₁.tDen : ℤ) := by omega
          simp only [h1, h2, ↓reduceIte]
          cases hk : h₁.kind <;>
            simp only [Option.some.injEq, forall_eq', true_or, or_true, le_refl, true_and,
              Option.isSome_some, implies_true, and_true]
          · exact hcmp h₂ h₁ hd₂ hd₁ (le_of_eq heq.symm)
          · exact hcmp h₁ h₂ hd₁ hd₂ (le_of_eq heq)
          · exact hcmp h₁ h₂ hd₁ hd₂ (le_of_eq heq)

/-- Exact soundness and completeness of `rayHitSegment` whenever either `o.toE2 ∉ s.segmentSet` or
`v` is transverse to `s` (`v · normal ≠ 0`). -/
theorem rayHitSegment_spec (o : RatPt) {v : ℤ × ℤ} (hv : v ≠ (0, 0)) (idx : ℕ) (s : OctSegment)
    (hvalid : o.toE2 ∉ s.segmentSet ∨ v.1 * s.kind.normalVec.1 + v.2 * s.kind.normalVec.2 ≠ 0) :
    (∀ hc, rayHitSegment o v idx s = some hc →
      0 < hc.tNum ∧ 0 < hc.tDen ∧
      let q := o.toE2 + ((hc.tNum : ℝ) / (hc.tDen : ℝ)) • toE2 v
      q ∈ s.segmentSet ∧
      (∀ t : ℝ, 0 < t → o.toE2 + t • toE2 v ∈ s.segmentSet →
        (hc.tNum : ℝ) / (hc.tDen : ℝ) ≤ t) ∧
      (match hc.kind with
       | .segInterior j => j = idx ∧ q ∈ s.openSegmentSet
       | .endpoint e => q = toE2 e ∧ (e = s.startPt ∨ e = s.endPt)
       | .startPt => False)) ∧
    (∀ t : ℝ, 0 < t → o.toE2 + t • toE2 v ∈ s.segmentSet →
      ∃ hc, rayHitSegment o v idx s = some hc ∧ (hc.tNum : ℝ) / (hc.tDen : ℝ) ≤ t) := by
  set n := s.kind.normalVec
  set vn := v.1 * n.1 + v.2 * n.2
  have hodR : (0 : ℝ) < (o.den : ℝ) := Nat.cast_pos.mpr o.den_pos
  by_cases hvn : vn = 0
  · have ho_not_seg : o.toE2 ∉ s.segmentSet := by
      rcases hvalid with h | h
      · exact h
      · exact (h hvn).elim
    have hseg_eq : rayHitSegment o v idx s =
        pickCloserHit (rayHitGridPt o v s.startPt (.endpoint s.startPt))
          (rayHitGridPt o v s.endPt (.endpoint s.endPt)) := by
      simp only [rayHitSegment]; change (if vn = 0 then _ else _) = _; simp [hvn]
    have hpar_ep : ∀ t : ℝ, 0 < t → o.toE2 + t • toE2 v ∈ s.segmentSet →
        ∃ t' : ℝ, 0 < t' ∧ t' ≤ t ∧
          (o.toE2 + t' • toE2 v = toE2 s.startPt ∨ o.toE2 + t' • toE2 v = toE2 s.endPt) := by
      intro t ht hmem
      have hq_line : o.toE2 + t • toE2 v ∈ s.mirror.line := s.segmentSet_subset_mirror_line hmem
      have hvnR : (v.1 : ℝ) * (n.1 : ℝ) + (v.2 : ℝ) * (n.2 : ℝ) = 0 := by exact_mod_cast hvn
      have ho_line : o.toE2 ∈ s.mirror.line := by
        rw [s.mem_line_iff_dot_normal] at hq_line ⊢
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toE2_zero, toE2_one] at hq_line
        dsimp only [n] at hvnR
        nlinarith
      obtain ⟨α, hα⟩ := s.mem_line_param ho_line
      have hv_dir : ∃ β : ℝ, β ≠ 0 ∧ toE2 v = β • toE2 s.kind.dirVec := by
        have hv' : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
          by_contra h; push Not at h; exact hv (Prod.ext h.1 h.2)
        have hvn' : v.1 * s.kind.normalVec.1 + v.2 * s.kind.normalVec.2 = 0 := hvn
        cases hk : s.kind with
        | horizontal =>
          rw [hk] at hvn'; simp [MirrorKind.normalVec_horizontal] at hvn'
          refine ⟨(v.1 : ℝ), Int.cast_ne_zero.mpr (by omega), e2_ext ?_ ?_⟩ <;>
            simp [MirrorKind.dirVec_horizontal, hvn']
        | vertical =>
          rw [hk] at hvn'; simp [MirrorKind.normalVec_vertical] at hvn'
          refine ⟨(v.2 : ℝ), Int.cast_ne_zero.mpr (by omega), e2_ext ?_ ?_⟩ <;>
            simp [MirrorKind.dirVec_vertical, hvn']
        | diagPos =>
          rw [hk] at hvn'; simp [MirrorKind.normalVec_diagPos] at hvn'
          refine ⟨(v.1 : ℝ), Int.cast_ne_zero.mpr (by omega), e2_ext ?_ ?_⟩
          · simp [MirrorKind.dirVec_diagPos]
          · simp only [MirrorKind.dirVec_diagPos, toE2_one, PiLp.smul_apply, smul_eq_mul,
              Int.cast_one, mul_one]
            exact_mod_cast (by omega : v.2 = v.1)
        | diagNeg =>
          rw [hk] at hvn'; simp [MirrorKind.normalVec_diagNeg] at hvn'
          refine ⟨(v.1 : ℝ), Int.cast_ne_zero.mpr (by omega), e2_ext ?_ ?_⟩
          · simp [MirrorKind.dirVec_diagNeg]
          · simp only [MirrorKind.dirVec_diagNeg, toE2_one, PiLp.smul_apply, smul_eq_mul,
              Int.cast_neg, Int.cast_one, mul_neg, mul_one]
            exact_mod_cast (by omega : v.2 = -v.1)
      obtain ⟨β, hβ, hvβ⟩ := hv_dir
      have hdir_ne : toE2 s.kind.dirVec ≠ 0 := by
        intro h0
        have hdz : s.kind.dirVec = (0, 0) :=
          toE2_injective (h0.trans (e2_ext (by simp) (by simp)))
        cases hk : s.kind <;> rw [hk] at hdz <;>
          simp [MirrorKind.dirVec_horizontal, MirrorKind.dirVec_vertical,
            MirrorKind.dirVec_diagPos, MirrorKind.dirVec_diagNeg] at hdz
      have hL_pos : (0 : ℝ) < (s.gridLen : ℝ) := Nat.cast_pos.mpr s.gridLen_pos
      have hend : toE2 s.endPt - toE2 s.startPt = (s.gridLen : ℝ) • toE2 s.kind.dirVec := by
        apply e2_ext <;> simp [OctSegment.endPt_eq]
      have hα_out : α < 0 ∨ (s.gridLen : ℝ) < α := by
        by_contra hmid; push Not at hmid
        apply ho_not_seg
        rw [OctSegment.segmentSet_eq, segment_eq_image', hend]
        refine ⟨α / (s.gridLen : ℝ),
          ⟨div_nonneg hmid.1 (le_of_lt hL_pos), (div_le_one hL_pos).mpr hmid.2⟩, ?_⟩
        dsimp only
        rw [smul_smul, div_mul_cancel₀ _ (ne_of_gt hL_pos), ← hα]
      rw [OctSegment.segmentSet_eq, segment_eq_image', hend] at hmem
      rcases hmem with ⟨θ, ⟨hθ0, hθ1⟩, hθeq⟩
      have hcoord : α + t * β = θ * (s.gridLen : ℝ) := by
        have h1 : (α + t * β) • toE2 s.kind.dirVec =
          (θ * (s.gridLen : ℝ)) • toE2 s.kind.dirVec := by
          apply add_left_cancel (a := toE2 s.startPt)
          rw [add_smul, ← add_assoc, ← hα, mul_smul, ← hvβ, ← hθeq, mul_smul]
        exact smul_left_injective ℝ hdir_ne h1
      rcases hα_out with hlt0 | hgtL
      · have hβ_pos : 0 < β := by nlinarith
        refine ⟨-α / β, div_pos (neg_pos.mpr hlt0) hβ_pos, ?_, Or.inl ?_⟩
        · rw [div_le_iff₀ hβ_pos]; nlinarith
        · rw [hα, hvβ, smul_smul, div_mul_cancel₀ _ (ne_of_gt hβ_pos), add_assoc, ← add_smul]
          simp
      · have hβ_neg : β < 0 := by nlinarith
        refine ⟨((s.gridLen : ℝ) - α) / β, div_pos_of_neg_of_neg (by linarith) hβ_neg,
          ?_, Or.inr ?_⟩
        · rw [div_le_iff_of_neg hβ_neg]; nlinarith
        · rw [hα, hvβ, smul_smul, div_mul_cancel₀ _ hβ, add_assoc, ← add_smul]
          have : α + ((s.gridLen : ℝ) - α) = (s.gridLen : ℝ) := by ring
          rw [this, ← hend]; abel
    have ha_spec := rayHitGridPt_spec o hv s.startPt (.endpoint s.startPt)
    have hb_spec := rayHitGridPt_spec o hv s.endPt (.endpoint s.endPt)
    have hpick := pickCloserHit_spec
      (rayHitGridPt o v s.startPt (.endpoint s.startPt))
      (rayHitGridPt o v s.endPt (.endpoint s.endPt))
      (fun h hh => (ha_spec.1 h hh).2.1)
      (fun h hh => (hb_spec.1 h hh).2.1)
    rw [hseg_eq]
    constructor
    · intro hc hEq
      obtain ⟨hmem_ab, hle_a, hle_b⟩ := hpick.1 hc hEq
      have hmin : ∀ t : ℝ, 0 < t → o.toE2 + t • toE2 v ∈ s.segmentSet →
          (hc.tNum : ℝ) / (hc.tDen : ℝ) ≤ t := by
        intro t ht hmem
        obtain ⟨t', ht', ht'le, hhit'⟩ := hpar_ep t ht hmem
        rcases hhit' with hst | hen
        · obtain ⟨h₁, hh₁, ht₁⟩ := ha_spec.2 t' ht' hst
          exact le_trans (hle_a h₁ hh₁) (by linarith)
        · obtain ⟨h₂, hh₂, ht₂⟩ := hb_spec.2 t' ht' hen
          exact le_trans (hle_b h₂ hh₂) (by linarith)
      rcases hmem_ab with hh | hh
      · obtain ⟨hpos, hden, hk, hpt⟩ := ha_spec.1 hc hh
        refine ⟨hpos, hden, ?_, hmin, ?_⟩
        · rw [hpt]; exact s.startPt_mem_segmentSet
        · rw [hk]; exact ⟨hpt, Or.inl rfl⟩
      · obtain ⟨hpos, hden, hk, hpt⟩ := hb_spec.1 hc hh
        refine ⟨hpos, hden, ?_, hmin, ?_⟩
        · rw [hpt]; exact s.endPt_mem_segmentSet
        · rw [hk]; exact ⟨hpt, Or.inr rfl⟩
    · intro t ht hmem
      obtain ⟨t', ht', ht'le, hhit'⟩ := hpar_ep t ht hmem
      rcases hhit' with hst | hen
      · obtain ⟨h₁, hh₁, ht₁⟩ := ha_spec.2 t' ht' hst
        have hsome := hpick.2 (Or.inl (by simp [hh₁]))
        obtain ⟨hc, hhc⟩ := Option.isSome_iff_exists.mp hsome
        exact ⟨hc, hhc, le_trans ((hpick.1 hc hhc).2.1 h₁ hh₁) (by linarith)⟩
      · obtain ⟨h₂, hh₂, ht₂⟩ := hb_spec.2 t' ht' hen
        have hsome := hpick.2 (Or.inr (by simp [hh₂]))
        obtain ⟨hc, hhc⟩ := Option.isSome_iff_exists.mp hsome
        exact ⟨hc, hhc, le_trans ((hpick.1 hc hhc).2.2 h₂ hh₂) (by linarith)⟩
  · -- Transverse case: unique intersection with `s.mirror.line` at `t = distN / (o.den * vn)`
    have hvnR : ((v.1 : ℝ) * (n.1 : ℝ) + (v.2 : ℝ) * (n.2 : ℝ)) ≠ 0 := by
      have : (vn : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hvn
      simpa [vn] using this
    set distN : ℤ := s.mirror.offset * (o.den : ℤ) - (o.numX * n.1 + o.numY * n.2)
    set tNum : ℤ := if 0 < vn then distN else -distN
    set tDen : ℕ := o.den * vn.natAbs
    have htDen_pos : 0 < tDen := Nat.mul_pos o.den_pos (Int.natAbs_pos.mpr hvn)
    have htDenR : (0 : ℝ) < (tDen : ℝ) := Nat.cast_pos.mpr htDen_pos
    have hratio : (tNum : ℝ) / (tDen : ℝ) = (distN : ℝ) / ((o.den : ℝ) * (vn : ℝ)) := by
      by_cases hpos : 0 < vn
      · have hnat : (vn.natAbs : ℝ) = (vn : ℝ) := by
          have hz : (vn.natAbs : ℤ) = vn := Int.natAbs_of_nonneg (le_of_lt hpos)
          rw [← Int.cast_natCast, hz]
        simp only [tNum, tDen, hpos, ↓reduceIte, Nat.cast_mul, hnat]
      · have hneg : vn < 0 := by omega
        have hnat : (vn.natAbs : ℝ) = -(vn : ℝ) := by
          have hz : (vn.natAbs : ℤ) = -vn := by omega
          rw [← Int.cast_natCast, hz, Int.cast_neg]
        simp only [tNum, tDen, hpos, ↓reduceIte, Int.cast_neg, Nat.cast_mul, hnat, mul_neg,
          neg_div_neg_eq]
    have hon_line : ∀ t : ℝ,
        o.toE2 + t • toE2 v ∈ s.mirror.line ↔ t = (tNum : ℝ) / (tDen : ℝ) := by
      intro t
      rw [s.mem_line_iff_dot_normal, hratio]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, RatPt.toE2_zero, RatPt.toE2_one,
        toE2_zero, toE2_one]
      have hvn_eq : (v.1 : ℝ) * (s.kind.normalVec.1 : ℝ) + (v.2 : ℝ) * (s.kind.normalVec.2 : ℝ) =
          (vn : ℝ) := by
        simp [vn, n]
      have hdist_eq : (distN : ℝ) =
          (s.mirror.offset : ℝ) * (o.den : ℝ) -
            ((o.numX : ℝ) * (s.kind.normalVec.1 : ℝ) +
              (o.numY : ℝ) * (s.kind.normalVec.2 : ℝ)) := by
        simp [distN, n]
      have hvnR' : (vn : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hvn
      have hmul_ne : (o.den : ℝ) * (vn : ℝ) ≠ 0 := mul_ne_zero (ne_of_gt hodR) hvnR'
      constructor
      · intro h
        rw [eq_div_iff hmul_ne]
        have h1 := congrArg (· * (o.den : ℝ)) h
        have hod_ne : (o.den : ℝ) ≠ 0 := ne_of_gt hodR
        field_simp at h1
        rw [hdist_eq, ← hvn_eq]
        linarith
      · intro ht
        rw [ht]
        have hod_ne : (o.den : ℝ) ≠ 0 := ne_of_gt hodR
        field_simp [hod_ne, hvnR']
        rw [hdist_eq, ← hvn_eq]
        ring
    -- Along `s.mirror.line`, `q ↦ q 0 * v.2 - q 1 * v.1` is strictly affine linear!
    set oCross : ℤ := o.numX * v.2 - o.numY * v.1
    set aCross : ℤ := (s.startPt.1 * v.2 - s.startPt.2 * v.1) * (o.den : ℤ)
    set bCross : ℤ := (s.endPt.1 * v.2 - s.endPt.2 * v.1) * (o.den : ℤ)
    have hq_cross : ∀ t : ℝ,
        (o.toE2 + t • toE2 v) 0 * (v.2 : ℝ) - (o.toE2 + t • toE2 v) 1 * (v.1 : ℝ) =
          (oCross : ℝ) / (o.den : ℝ) := by
      intro t
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, RatPt.toE2_zero, RatPt.toE2_one,
        toE2_zero, toE2_one, oCross, Int.cast_sub, Int.cast_mul]
      have hod_ne : (o.den : ℝ) ≠ 0 := ne_of_gt hodR
      field_simp; ring
    have hba_cross : bCross - aCross =
        (s.gridLen : ℤ) * (s.kind.dirVec.1 * v.2 - s.kind.dirVec.2 * v.1) * (o.den : ℤ) := by
      simp only [bCross, aCross, OctSegment.endPt_eq]; ring
    have hdir_cross_ne : s.kind.dirVec.1 * v.2 - s.kind.dirVec.2 * v.1 ≠ 0 := by
      intro h0
      apply hvn
      cases hk : s.kind <;> rw [hk] at h0 <;>
        simp [MirrorKind.dirVec_horizontal, MirrorKind.dirVec_vertical,
          MirrorKind.dirVec_diagPos, MirrorKind.dirVec_diagNeg] at h0 <;>
        simp [vn, n, hk, MirrorKind.normalVec_horizontal, MirrorKind.normalVec_vertical,
          MirrorKind.normalVec_diagPos, MirrorKind.normalVec_diagNeg] <;> omega
    have hba_ne : bCross ≠ aCross := by
      intro h
      have h0 : bCross - aCross = 0 := sub_eq_zero.mpr h
      rw [hba_cross] at h0
      rcases mul_eq_zero.mp h0 with h1 | h2
      · rcases mul_eq_zero.mp h1 with hL | hd
        · exact absurd (Int.ofNat_eq_zero.mp hL) (Nat.ne_of_gt s.gridLen_pos)
        · exact hdir_cross_ne hd
      · exact absurd (Int.ofNat_eq_zero.mp h2) (Nat.ne_of_gt o.den_pos)
    have hline_cross_inj : ∀ p₁ p₂ : E2, p₁ ∈ s.mirror.line → p₂ ∈ s.mirror.line →
        p₁ 0 * (v.2 : ℝ) - p₁ 1 * (v.1 : ℝ) = p₂ 0 * (v.2 : ℝ) - p₂ 1 * (v.1 : ℝ) →
        p₁ = p₂ := by
      intro p₁ p₂ hp₁ hp₂ hcr
      rw [s.mem_line_iff_dot_normal] at hp₁ hp₂
      have hdet : (n.1 : ℝ) * (v.1 : ℝ) + (n.2 : ℝ) * (v.2 : ℝ) ≠ 0 := by
        simpa [mul_comm] using hvnR
      have hlin1 : (p₁ 0 - p₂ 0) * (n.1 : ℝ) + (p₁ 1 - p₂ 1) * (n.2 : ℝ) = 0 := by
        dsimp only [n]; linarith
      have hlin2 : (p₁ 0 - p₂ 0) * (v.2 : ℝ) - (p₁ 1 - p₂ 1) * (v.1 : ℝ) = 0 := by linarith
      have hx : (p₁ 0 - p₂ 0) * ((n.1 : ℝ) * (v.1 : ℝ) + (n.2 : ℝ) * (v.2 : ℝ)) = 0 := by
        calc (p₁ 0 - p₂ 0) * ((n.1 : ℝ) * (v.1 : ℝ) + (n.2 : ℝ) * (v.2 : ℝ))
            = ((p₁ 0 - p₂ 0) * (n.1 : ℝ) + (p₁ 1 - p₂ 1) * (n.2 : ℝ)) * (v.1 : ℝ) +
              ((p₁ 0 - p₂ 0) * (v.2 : ℝ) - (p₁ 1 - p₂ 1) * (v.1 : ℝ)) * (n.2 : ℝ) := by ring
          _ = 0 := by rw [hlin1, hlin2]; ring
      have hy : (p₁ 1 - p₂ 1) * ((n.1 : ℝ) * (v.1 : ℝ) + (n.2 : ℝ) * (v.2 : ℝ)) = 0 := by
        calc (p₁ 1 - p₂ 1) * ((n.1 : ℝ) * (v.1 : ℝ) + (n.2 : ℝ) * (v.2 : ℝ))
            = ((p₁ 0 - p₂ 0) * (n.1 : ℝ) + (p₁ 1 - p₂ 1) * (n.2 : ℝ)) * (v.2 : ℝ) -
              ((p₁ 0 - p₂ 0) * (v.2 : ℝ) - (p₁ 1 - p₂ 1) * (v.1 : ℝ)) * (n.1 : ℝ) := by ring
          _ = 0 := by rw [hlin1, hlin2]; ring
      have hx0 : p₁ 0 - p₂ 0 = 0 := (mul_eq_zero.mp hx).resolve_right hdet
      have hy0 : p₁ 1 - p₂ 1 = 0 := (mul_eq_zero.mp hy).resolve_right hdet
      exact e2_ext (sub_eq_zero.mp hx0) (sub_eq_zero.mp hy0)
    set qStar : E2 := o.toE2 + ((tNum : ℝ) / (tDen : ℝ)) • toE2 v
    have hqStar_line : qStar ∈ s.mirror.line := (hon_line _).mpr rfl
    have hseg_char :
        (qStar = toE2 s.startPt ↔ oCross = aCross) ∧
        (qStar = toE2 s.endPt ↔ oCross = bCross) ∧
        (qStar ∈ s.openSegmentSet ↔ min aCross bCross < oCross ∧ oCross < max aCross bCross) ∧
        (qStar ∈ s.segmentSet ↔ min aCross bCross ≤ oCross ∧ oCross ≤ max aCross bCross) := by
      have hpt_cross : ∀ θ : ℝ,
          ((1 - θ) • toE2 s.startPt + θ • toE2 s.endPt) 0 * (v.2 : ℝ) -
          ((1 - θ) • toE2 s.startPt + θ • toE2 s.endPt) 1 * (v.1 : ℝ) =
            ((1 - θ) * (aCross : ℝ) + θ * (bCross : ℝ)) / (o.den : ℝ) := by
        intro θ
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toE2_zero, toE2_one,
          aCross, bCross, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
        have hod_ne : (o.den : ℝ) ≠ 0 := ne_of_gt hodR
        field_simp; ring
      have hq_eq_pt : ∀ θ : ℝ,
          qStar = (1 - θ) • toE2 s.startPt + θ • toE2 s.endPt ↔
            (oCross : ℝ) = (1 - θ) * (aCross : ℝ) + θ * (bCross : ℝ) := by
        intro θ
        have hmem_l : (1 - θ) • toE2 s.startPt + θ • toE2 s.endPt ∈ s.mirror.line := by
          have h1 : toE2 s.startPt ∈ s.mirror.line :=
            OctMirror.ofKindPoint_mem_line s.kind s.startPt
          have h2 : toE2 s.endPt ∈ s.mirror.line := s.endPt_mem_mirror_line
          rw [s.mem_line_iff_dot_normal] at h1 h2 ⊢
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          calc ((1 - θ) * (toE2 s.startPt) 0 + θ * (toE2 s.endPt) 0) * (s.kind.normalVec.1 : ℝ) +
              ((1 - θ) * (toE2 s.startPt) 1 + θ * (toE2 s.endPt) 1) * (s.kind.normalVec.2 : ℝ)
              = (1 - θ) * ((toE2 s.startPt) 0 * (s.kind.normalVec.1 : ℝ) +
                  (toE2 s.startPt) 1 * (s.kind.normalVec.2 : ℝ)) +
                θ * ((toE2 s.endPt) 0 * (s.kind.normalVec.1 : ℝ) +
                  (toE2 s.endPt) 1 * (s.kind.normalVec.2 : ℝ)) := by ring
            _ = (1 - θ) * (s.mirror.offset : ℝ) + θ * (s.mirror.offset : ℝ) := by rw [h1, h2]
            _ = (s.mirror.offset : ℝ) := by ring
        constructor
        · intro h
          have hc := congrArg (fun p : E2 => p 0 * (v.2 : ℝ) - p 1 * (v.1 : ℝ)) h
          rw [hq_cross, hpt_cross] at hc
          exact (div_left_inj₀ (ne_of_gt hodR)).mp hc
        · intro hc
          apply hline_cross_inj _ _ hqStar_line hmem_l
          rw [hq_cross, hpt_cross, hc]
      have h1 : qStar = toE2 s.startPt ↔ oCross = aCross := by
        have := hq_eq_pt 0
        simp only [sub_zero, one_smul, zero_smul, add_zero, one_mul, zero_mul] at this
        rw [this]; exact Int.cast_inj
      have h2 : qStar = toE2 s.endPt ↔ oCross = bCross := by
        have := hq_eq_pt 1
        simp only [sub_self, zero_smul, one_smul, zero_add, zero_mul, one_mul] at this
        rw [this]; exact Int.cast_inj
      have hbaR : (bCross : ℝ) - (aCross : ℝ) ≠ 0 := by
        exact_mod_cast sub_ne_zero.mpr hba_ne
      have h3 : qStar ∈ s.openSegmentSet ↔
        min aCross bCross < oCross ∧ oCross < max aCross bCross := by
        rw [OctSegment.openSegmentSet_eq, openSegment_eq_image]
        constructor
        · rintro ⟨θ, ⟨h0, h1⟩, hθ⟩
          have hc := (hq_eq_pt θ).mp hθ.symm
          have hlt1 : ((min aCross bCross : ℤ) : ℝ) < (oCross : ℝ) := by
            rcases lt_or_gt_of_ne hba_ne with hlt | hgt
            · rw [min_eq_right (le_of_lt hlt)]
              have : (bCross : ℝ) < (aCross : ℝ) := by exact_mod_cast hlt
              nlinarith
            · rw [min_eq_left (le_of_lt hgt)]
              have : (aCross : ℝ) < (bCross : ℝ) := by exact_mod_cast hgt
              nlinarith
          have hlt2 : (oCross : ℝ) < ((max aCross bCross : ℤ) : ℝ) := by
            rcases lt_or_gt_of_ne hba_ne with hlt | hgt
            · rw [max_eq_left (le_of_lt hlt)]
              have : (bCross : ℝ) < (aCross : ℝ) := by exact_mod_cast hlt
              nlinarith
            · rw [max_eq_right (le_of_lt hgt)]
              have : (aCross : ℝ) < (bCross : ℝ) := by exact_mod_cast hgt
              nlinarith
          exact ⟨by exact_mod_cast hlt1, by exact_mod_cast hlt2⟩
        · rintro ⟨hlo, hhi⟩
          refine ⟨((oCross : ℝ) - (aCross : ℝ)) / ((bCross : ℝ) - (aCross : ℝ)), ?_, ?_⟩
          · rcases lt_or_gt_of_ne hba_ne with hlt | hgt
            · rw [min_eq_right (le_of_lt hlt)] at hlo
              rw [max_eq_left (le_of_lt hlt)] at hhi
              have hloR : (bCross : ℝ) < (oCross : ℝ) := by exact_mod_cast hlo
              have hhiR : (oCross : ℝ) < (aCross : ℝ) := by exact_mod_cast hhi
              exact ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),
                (div_lt_one_of_neg (by linarith)).mpr (by linarith)⟩
            · rw [min_eq_left (le_of_lt hgt)] at hlo
              rw [max_eq_right (le_of_lt hgt)] at hhi
              have hloR : (aCross : ℝ) < (oCross : ℝ) := by exact_mod_cast hlo
              have hhiR : (oCross : ℝ) < (bCross : ℝ) := by exact_mod_cast hhi
              exact ⟨div_pos (by linarith) (by linarith),
                (div_lt_one (by linarith)).mpr (by linarith)⟩
          · exact ((hq_eq_pt _).mpr (by field_simp; ring)).symm
      have h4 : qStar ∈ s.segmentSet ↔ min aCross bCross ≤ oCross ∧ oCross ≤ max aCross bCross := by
        rw [s.segmentSet_eq_open_union_endpoints]
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, h1, h2, h3]
        omega
      exact ⟨h1, h2, h3, h4⟩
    have hray_eq : rayHitSegment o v idx s =
        if 0 < tNum then
          if oCross = aCross then some ⟨tNum, tDen, .endpoint s.startPt⟩
          else if oCross = bCross then some ⟨tNum, tDen, .endpoint s.endPt⟩
          else if min aCross bCross < oCross ∧ oCross < max aCross bCross then
            some ⟨tNum, tDen, .segInterior idx⟩
          else none
        else none := by
      unfold rayHitSegment
      change (if vn = 0 then _ else _) = _
      simp only [hvn, ↓reduceIte]
      rfl
    rw [hray_eq]
    constructor
    · intro hc hEq
      have hmin : ∀ t : ℝ, 0 < t → o.toE2 + t • toE2 v ∈ s.segmentSet →
          (tNum : ℝ) / (tDen : ℝ) ≤ t := by
        intro t _ hmem
        have ht := (hon_line t).mp (s.segmentSet_subset_mirror_line hmem)
        linarith
      split_ifs at hEq with htpos ha hb hopen
      · cases hEq
        refine ⟨htpos, htDen_pos, hseg_char.2.2.2.mpr (by omega), hmin,
          ⟨hseg_char.1.mpr ha, Or.inl rfl⟩⟩
      · cases hEq
        refine ⟨htpos, htDen_pos, hseg_char.2.2.2.mpr (by omega), hmin,
          ⟨hseg_char.2.1.mpr hb, Or.inr rfl⟩⟩
      · cases hEq
        refine ⟨htpos, htDen_pos, hseg_char.2.2.2.mpr (by omega), hmin,
          ⟨rfl, hseg_char.2.2.1.mpr hopen⟩⟩
    · intro t ht hmem
      have ht_eq : t = (tNum : ℝ) / (tDen : ℝ) :=
        (hon_line t).mp (s.segmentSet_subset_mirror_line hmem)
      have htNum_pos : 0 < tNum := by
        have : (0 : ℝ) < (tNum : ℝ) / (tDen : ℝ) := by linarith
        have : (0 : ℝ) < (tNum : ℝ) := (div_pos_iff_of_pos_right htDenR).mp this
        exact_mod_cast this
      have hq_mem : qStar ∈ s.segmentSet := by dsimp only [qStar]; rw [← ht_eq]; exact hmem
      have hbounds := hseg_char.2.2.2.mp hq_mem
      by_cases ha : oCross = aCross
      · exact ⟨⟨tNum, tDen, .endpoint s.startPt⟩, by simp only [htNum_pos, ha, ↓reduceIte],
          le_of_eq ht_eq.symm⟩
      · by_cases hb : oCross = bCross
        · exact ⟨⟨tNum, tDen, .endpoint s.endPt⟩,
            by simp only [htNum_pos, hb, hba_ne, ↓reduceIte],
            le_of_eq ht_eq.symm⟩
        · have hopen : min aCross bCross < oCross ∧ oCross < max aCross bCross := by omega
          exact ⟨⟨tNum, tDen, .segInterior idx⟩,
            by simp only [htNum_pos, ha, hb, hopen, and_self, ↓reduceIte],
            le_of_eq ht_eq.symm⟩

/-- Exact soundness and completeness of `shootRaySegs` across a list of segments. -/
theorem shootRaySegs_spec (o : RatPt) {v : ℤ × ℤ} (hv : v ≠ (0, 0)) :
    ∀ (base : ℕ) (segs : List OctSegment),
      (∀ s ∈ segs, o.toE2 ∉ s.segmentSet ∨
        v.1 * s.kind.normalVec.1 + v.2 * s.kind.normalVec.2 ≠ 0) →
      (∀ hc, shootRaySegs o v base segs = some hc →
        0 < hc.tNum ∧ 0 < hc.tDen ∧
        let q := o.toE2 + ((hc.tNum : ℝ) / (hc.tDen : ℝ)) • toE2 v
        (∃ s ∈ segs, q ∈ s.segmentSet) ∧
        (∀ s ∈ segs, ∀ t : ℝ, 0 < t → o.toE2 + t • toE2 v ∈ s.segmentSet →
          (hc.tNum : ℝ) / (hc.tDen : ℝ) ≤ t) ∧
        (match hc.kind with
         | .segInterior j => ∃ (hj : j - base < segs.length), base ≤ j ∧
             q ∈ segs[j - base].openSegmentSet
         | .endpoint e => ∃ s ∈ segs, q = toE2 e ∧ (e = s.startPt ∨ e = s.endPt)
         | .startPt => False)) ∧
      (∀ s ∈ segs, ∀ t : ℝ, 0 < t → o.toE2 + t • toE2 v ∈ s.segmentSet →
        ∃ hc, shootRaySegs o v base segs = some hc ∧ (hc.tNum : ℝ) / (hc.tDen : ℝ) ≤ t) := by
  intro base segs
  induction segs generalizing base with
  | nil =>
    intro _
    simp [shootRaySegs]
  | cons s rest ih =>
    intro hval
    have hs := rayHitSegment_spec o hv base s (hval s List.mem_cons_self)
    have hrest := ih (base + 1) (fun s' hs' => hval s' (List.mem_cons_of_mem _ hs'))
    have hpick := pickCloserHit_spec (rayHitSegment o v base s) (shootRaySegs o v (base + 1) rest)
      (fun h hh => (hs.1 h hh).2.1) (fun h hh => (hrest.1 h hh).2.1)
    simp only [shootRaySegs]
    constructor
    · intro hc hEq
      obtain ⟨hmem_or, hle_s, hle_r⟩ := hpick.1 hc hEq
      have hmin : ∀ s' ∈ s :: rest, ∀ t : ℝ, 0 < t → o.toE2 + t • toE2 v ∈ s'.segmentSet →
          (hc.tNum : ℝ) / (hc.tDen : ℝ) ≤ t := by
        intro s' hs' t ht hmem
        rcases List.mem_cons.mp hs' with rfl | hmr
        · obtain ⟨h₁, hh₁, hle₁⟩ := hs.2 t ht hmem
          exact le_trans (hle_s h₁ hh₁) hle₁
        · obtain ⟨h₂, hh₂, hle₂⟩ := hrest.2 s' hmr t ht hmem
          exact le_trans (hle_r h₂ hh₂) hle₂
      rcases hmem_or with hh | hh
      · obtain ⟨hpos, hden, hmem, _, hkind⟩ := hs.1 hc hh
        refine ⟨hpos, hden, ⟨s, List.mem_cons_self, hmem⟩, hmin, ?_⟩
        cases hk : hc.kind with
        | segInterior j =>
          rw [hk] at hkind
          rcases hkind with ⟨rfl, hopen⟩
          exact ⟨by simp, le_refl _, by simpa using hopen⟩
        | endpoint e =>
          rw [hk] at hkind
          exact ⟨s, List.mem_cons_self, hkind.1, hkind.2⟩
        | startPt =>
          rw [hk] at hkind; exact hkind
      · obtain ⟨hpos, hden, ⟨s', hs', hmem⟩, _, hkind⟩ := hrest.1 hc hh
        refine ⟨hpos, hden, ⟨s', List.mem_cons_of_mem _ hs', hmem⟩, hmin, ?_⟩
        cases hk : hc.kind with
        | segInterior j =>
          rw [hk] at hkind
          rcases hkind with ⟨hj, hbase_le, hopen⟩
          have hsub : j - base = (j - (base + 1)) + 1 := by omega
          refine ⟨by simp; omega, by omega, ?_⟩
          simpa [hsub] using hopen
        | endpoint e =>
          rw [hk] at hkind
          rcases hkind with ⟨s'', hs'', heq, hep⟩
          exact ⟨s'', List.mem_cons_of_mem _ hs'', heq, hep⟩
        | startPt =>
          rw [hk] at hkind; exact hkind
    · intro s' hs' t ht hmem
      rcases List.mem_cons.mp hs' with rfl | hmr
      · obtain ⟨h₁, hh₁, hle₁⟩ := hs.2 t ht hmem
        obtain ⟨hc, hhc⟩ := Option.isSome_iff_exists.mp (hpick.2 (Or.inl (by simp [hh₁])))
        exact ⟨hc, hhc, le_trans ((hpick.1 hc hhc).2.1 h₁ hh₁) hle₁⟩
      · obtain ⟨h₂, hh₂, hle₂⟩ := hrest.2 s' hmr t ht hmem
        obtain ⟨hc, hhc⟩ := Option.isSome_iff_exists.mp (hpick.2 (Or.inr (by simp [hh₂])))
        exact ⟨hc, hhc, le_trans ((hpick.1 hc hhc).2.2 h₂ hh₂) hle₂⟩

/-- **Exact Ray-Shooter Equivalence**: for any valid ray origin `o` and primitive direction `v`,
`shootRayExact maze.segments maze.startPt (decide (v = primitiveDir maze.startDir)) o v` matches
`IsFirstHit maze o.toE2 (toE2 v)` with 1:1 fidelity. -/
theorem shootRayExact_spec (maze : MirrorMaze) (o : RatPt) {v : ℤ × ℤ}
    (hcop : Nat.Coprime v.1.natAbs v.2.natAbs)
    (hvalid : ∀ s ∈ maze.segments, o.toE2 ∉ s.segmentSet ∨
      v.1 * s.kind.normalVec.1 + v.2 * s.kind.normalVec.2 ≠ 0) :
    let checkStart := decide (v = primitiveDir maze.startDir)
    let res := shootRayExact maze.segments maze.startPt checkStart o v
    (res = none ↔ hitTimes maze o.toE2 (toE2 v) = ∅) ∧
    (∀ hc, res = some hc →
      0 < hc.tNum ∧ 0 < hc.tDen ∧
      let tStar : ℝ := (hc.tNum : ℝ) / (hc.tDen : ℝ)
      let q := o.toE2 + tStar • toE2 v
      IsFirstHit maze o.toE2 (toE2 v) tStar ∧
      (match hc.kind with
       | .segInterior j => ∃ (hj : j < maze.segments.length), q ∈ maze.segments[j].openSegmentSet
       | .endpoint e => ∃ s ∈ maze.segments, q = toE2 e ∧ (e = s.startPt ∨ e = s.endPt)
       | .startPt => q = toE2 maze.startPt ∧ SameRayDir (toE2 v) (toE2 maze.startDir))) := by
  intro checkStart res
  have hv : v ≠ (0, 0) := by
    intro h0; rw [h0] at hcop; simp at hcop
  have hsame : checkStart = true ↔ SameRayDir (toE2 v) (toE2 maze.startDir) := by
    have hprim := sameRayDir_primitiveDir maze.startDir_ne_zero
    have hcop0 := primitiveDir_coprime maze.startDir_ne_zero
    simp only [checkStart, decide_eq_true_eq]
    rw [← sameRayDir_toE2_iff_eq hcop hcop0]
    exact ⟨fun h => sameRayDir_trans h hprim, fun h => sameRayDir_trans h (sameRayDir_symm hprim)⟩
  have hsegs := shootRaySegs_spec o hv 0 maze.segments hvalid
  have hst := rayHitGridPt_spec o hv maze.startPt .startPt
  by_cases hcs : checkStart = true
  · have hsame_v : SameRayDir (toE2 v) (toE2 maze.startDir) := hsame.mp hcs
    have hres_eq : res = pickCloserHit (rayHitGridPt o v maze.startPt .startPt)
        (shootRaySegs o v 0 maze.segments) := by
      simp [res, shootRayExact, hcs]
    have hpick := pickCloserHit_spec
      (rayHitGridPt o v maze.startPt .startPt) (shootRaySegs o v 0 maze.segments)
      (fun h hh => (hst.1 h hh).2.1) (fun h hh => (hsegs.1 h hh).2.1)
    have hsome_spec : ∀ hc, res = some hc →
        0 < hc.tNum ∧ 0 < hc.tDen ∧
        let tStar : ℝ := (hc.tNum : ℝ) / (hc.tDen : ℝ)
        let q := o.toE2 + tStar • toE2 v
        IsFirstHit maze o.toE2 (toE2 v) tStar ∧
        (match hc.kind with
         | .segInterior j => ∃ (hj : j < maze.segments.length), q ∈ maze.segments[j].openSegmentSet
         | .endpoint e => ∃ s ∈ maze.segments, q = toE2 e ∧ (e = s.startPt ∨ e = s.endPt)
         | .startPt => q = toE2 maze.startPt ∧ SameRayDir (toE2 v) (toE2 maze.startDir)) := by
      intro hc hEq
      rw [hres_eq] at hEq
      obtain ⟨hmem_or, hle_st, hle_sg⟩ := hpick.1 hc hEq
      have hmin : ∀ t ∈ hitTimes maze o.toE2 (toE2 v), (hc.tNum : ℝ) / (hc.tDen : ℝ) ≤ t := by
        intro t ht_in
        rcases (mem_hitTimes_iff _ _ _ _).mp ht_in with ⟨ht, ⟨s, hs, hmem⟩ | ⟨hpt, _⟩⟩
        · obtain ⟨h₂, hh₂, hle₂⟩ := hsegs.2 s hs t ht hmem
          exact le_trans (hle_sg h₂ hh₂) hle₂
        · obtain ⟨h₁, hh₁, ht₁⟩ := hst.2 t ht hpt
          exact le_trans (hle_st h₁ hh₁) (le_of_eq ht₁.symm)
      rcases hmem_or with hh | hh
      · obtain ⟨hpos, hden, hk, hpt⟩ := hst.1 hc hh
        have htStar_pos : (0 : ℝ) < (hc.tNum : ℝ) / (hc.tDen : ℝ) :=
          div_pos (Int.cast_pos.mpr hpos) (Nat.cast_pos.mpr hden)
        refine ⟨hpos, hden, (isFirstHit_iff _ _ _ _).mpr
          ⟨(mem_hitTimes_iff _ _ _ _).mpr ⟨htStar_pos, Or.inr ⟨hpt, hsame_v⟩⟩, hmin⟩, ?_⟩
        rw [hk]; exact ⟨hpt, hsame_v⟩
      · obtain ⟨hpos, hden, hmem_s, _, hkind⟩ := hsegs.1 hc hh
        have htStar_pos : (0 : ℝ) < (hc.tNum : ℝ) / (hc.tDen : ℝ) :=
          div_pos (Int.cast_pos.mpr hpos) (Nat.cast_pos.mpr hden)
        refine ⟨hpos, hden, (isFirstHit_iff _ _ _ _).mpr
          ⟨(mem_hitTimes_iff _ _ _ _).mpr ⟨htStar_pos, Or.inl hmem_s⟩, hmin⟩, ?_⟩
        cases hk : hc.kind with
        | segInterior j =>
          rw [hk] at hkind; rcases hkind with ⟨hj, _, hopen⟩
          exact ⟨by simpa using hj, by simpa using hopen⟩
        | endpoint e => rw [hk] at hkind; exact hkind
        | startPt => rw [hk] at hkind; exact hkind.elim
    refine ⟨?_, hsome_spec⟩
    constructor
    · intro hnone
      rw [Set.eq_empty_iff_forall_notMem]
      intro t ht_in
      rcases (mem_hitTimes_iff _ _ _ _).mp ht_in with ⟨ht, ⟨s, hs, hmem⟩ | ⟨hpt, _⟩⟩
      · obtain ⟨h₂, hh₂, _⟩ := hsegs.2 s hs t ht hmem
        have hsome := hpick.2 (Or.inr (by simp [hh₂]))
        rw [← hres_eq, hnone] at hsome; simp at hsome
      · obtain ⟨h₁, hh₁, _⟩ := hst.2 t ht hpt
        have hsome := hpick.2 (Or.inl (by simp [hh₁]))
        rw [← hres_eq, hnone] at hsome; simp at hsome
    · intro hemp
      cases hres : res with
      | none => rfl
      | some hc =>
        have hfh := ((isFirstHit_iff _ _ _ _).mp (hsome_spec hc hres).2.2.1).1
        rw [hemp] at hfh; exact hfh.elim
  · have hnsame : ¬ SameRayDir (toE2 v) (toE2 maze.startDir) := fun h => hcs (hsame.mpr h)
    have hres_eq : res = shootRaySegs o v 0 maze.segments := by
      simp [res, shootRayExact, hcs]
    have hsome_spec : ∀ hc, res = some hc →
        0 < hc.tNum ∧ 0 < hc.tDen ∧
        let tStar : ℝ := (hc.tNum : ℝ) / (hc.tDen : ℝ)
        let q := o.toE2 + tStar • toE2 v
        IsFirstHit maze o.toE2 (toE2 v) tStar ∧
        (match hc.kind with
         | .segInterior j => ∃ (hj : j < maze.segments.length), q ∈ maze.segments[j].openSegmentSet
         | .endpoint e => ∃ s ∈ maze.segments, q = toE2 e ∧ (e = s.startPt ∨ e = s.endPt)
         | .startPt => q = toE2 maze.startPt ∧ SameRayDir (toE2 v) (toE2 maze.startDir)) := by
      intro hc hEq
      rw [hres_eq] at hEq
      obtain ⟨hpos, hden, hmem_s, hmin_s, hkind⟩ := hsegs.1 hc hEq
      have htStar_pos : (0 : ℝ) < (hc.tNum : ℝ) / (hc.tDen : ℝ) :=
        div_pos (Int.cast_pos.mpr hpos) (Nat.cast_pos.mpr hden)
      have hmin : ∀ t ∈ hitTimes maze o.toE2 (toE2 v), (hc.tNum : ℝ) / (hc.tDen : ℝ) ≤ t := by
        intro t ht_in
        rcases (mem_hitTimes_iff _ _ _ _).mp ht_in with ⟨ht, ⟨s, hs, hmem⟩ | ⟨_, hsrd⟩⟩
        · exact hmin_s s hs t ht hmem
        · exact (hnsame hsrd).elim
      refine ⟨hpos, hden, (isFirstHit_iff _ _ _ _).mpr
        ⟨(mem_hitTimes_iff _ _ _ _).mpr ⟨htStar_pos, Or.inl hmem_s⟩, hmin⟩, ?_⟩
      cases hk : hc.kind with
      | segInterior j =>
        rw [hk] at hkind; rcases hkind with ⟨hj, _, hopen⟩
        exact ⟨by simpa using hj, by simpa using hopen⟩
      | endpoint e => rw [hk] at hkind; exact hkind
      | startPt => rw [hk] at hkind; exact hkind.elim
    refine ⟨?_, hsome_spec⟩
    constructor
    · intro hnone
      rw [Set.eq_empty_iff_forall_notMem]
      intro t ht_in
      rcases (mem_hitTimes_iff _ _ _ _).mp ht_in with ⟨ht, ⟨s, hs, hmem⟩ | ⟨_, hsrd⟩⟩
      · obtain ⟨hc, hhc, _⟩ := hsegs.2 s hs t ht hmem
        rw [← hres_eq, hnone] at hhc; cases hhc
      · exact hnsame hsrd
    · intro hemp
      cases hres : res with
      | none => rfl
      | some hc =>
        have hfh := ((isFirstHit_iff _ _ _ _).mp (hsome_spec hc hres).2.2.1).1
        rw [hemp] at hfh; exact hfh.elim

end

end Papers.arxiv_2206_11413
