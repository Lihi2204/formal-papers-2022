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

public import Papers.arxiv_2206_11413.MirrorMaze
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Degenerate Intended-Domain Witnesses for Octagonal Mirror Mazes

This module provides four concrete, pairwise non-crossing octagonal mirror mazes satisfying all
joint hypotheses of **Lemma 6** (`mazeToPartialIET_eval_iff`) and **Theorem 7**
(`solveMirrorMaze_correct`, `solveMirrorMazeTimeM_time_le`), exercising all four `MirrorKind`
orientations, both axis-aligned and oblique initial directions, multi-bounce reflections, and all
four `RayFate` outcomes:

* `witnessAbsorbedSegment`: 2 reflections across `±45°` mirrors followed by absorption in the
  interior of a vertical absorbing segment at `(-1, 3)`.
* `witnessEscaped`: oblique ray `(2, 1)` bouncing off vertical and horizontal mirrors before
  escaping to infinity from `(-2, 3)` in direction `(-2, -1)`.
* `witnessReturnedToStart`: 4-mirror diamond cavity returning the ray to its start position in its
  initial direction after 4 bounces.
* `witnessAbsorbedEndpoint`: reflection off a `+45°` mirror straight into an endpoint `(2, 3)` of
  a horizontal segment.

## Main results

* `Papers.arxiv_2206_11413.witnessAbsorbedSegment_fate`: concrete `.absorbedAtSegment` witness.
* `Papers.arxiv_2206_11413.witnessEscaped_fate`: concrete oblique `.escaped` witness.
* `Papers.arxiv_2206_11413.witnessReturnedToStart_fate`: concrete `.returnedToStart` witness.
* `Papers.arxiv_2206_11413.witnessAbsorbedEndpoint_fate`: concrete `.absorbedAtEndpoint` witness.
-/

namespace Papers.arxiv_2206_11413

public section

/-! ### Executable Trace Certification & Half-Plane Separation Helpers -/

private def evalBandsExec : List Band → ℕ → Option ℕ
  | [], _ => none
  | b :: bs, x =>
    if b.srcStart ≤ x ∧ x < b.srcStart + b.len then some (b.apply x)
    else evalBandsExec bs x

private theorem evalBandsExec_eq_some {f : PartialIET} {x y : ℕ}
    (h : evalBandsExec f.bands x = some y) : f.eval x = some y := by
  have hmem : ∀ (bs : List Band), evalBandsExec bs x = some y →
      ∃ b ∈ bs, b.inSrc x ∧ b.apply x = y := by
    intro bs
    induction bs with
    | nil => intro h0; simp [evalBandsExec] at h0
    | cons b rest ih =>
      intro h0
      simp only [evalBandsExec] at h0
      split_ifs at h0 with hin
      · cases h0
        exact ⟨b, List.mem_cons_self, (Band.inSrc_iff _ _).mpr hin, rfl⟩
      · obtain ⟨b', hb', h1, h2⟩ := ih h0
        exact ⟨b', List.mem_cons_of_mem _ hb', h1, h2⟩
  exact (PartialIET.eval_eq_some_iff f).mpr (hmem f.bands h)

private theorem evalBandsExec_eq_none {f : PartialIET} {x : ℕ}
    (h : evalBandsExec f.bands x = none) : ¬ f.inDomain x := by
  have hno : ∀ (bs : List Band), evalBandsExec bs x = none →
      ∀ b ∈ bs, ¬ b.inSrc x := by
    intro bs
    induction bs with
    | nil => intro _ _ hb; cases hb
    | cons b rest ih =>
      intro h0 b' hb'
      simp only [evalBandsExec] at h0
      by_cases hin : b.srcStart ≤ x ∧ x < b.srcStart + b.len
      · simp only [hin, and_self, ↓reduceIte, reduceCtorEq] at h0
      · simp only [hin, ↓reduceIte] at h0
        rcases List.mem_cons.mp hb' with rfl | hrest
        · intro h1; exact hin ((Band.inSrc_iff _ _).mp h1)
        · exact ih h0 b' hrest
  rw [PartialIET.inDomain_iff]
  rintro ⟨b, hb, hin⟩
  exact hno f.bands h b hb hin

private def traceBandsExec (bs : List Band) : ℕ → ℕ → Option ℕ
  | 0, x => some x
  | k + 1, x =>
    match evalBandsExec bs x with
    | none => none
    | some y => traceBandsExec bs k y

private theorem traceBandsExec_reaches {f : PartialIET} {k x y : ℕ}
    (h : traceBandsExec f.bands k x = some y) : f.ReachesIn k x y := by
  induction k generalizing x with
  | zero =>
    simp only [traceBandsExec, Option.some.injEq] at h
    subst h
    exact .zero x
  | succ k ih =>
    simp only [traceBandsExec] at h
    cases hstep : evalBandsExec f.bands x with
    | none => rw [hstep] at h; cases h
    | some z =>
      rw [hstep] at h
      exact .succ (evalBandsExec_eq_some hstep) (ih h)

private def runMazeExec (w : MirrorMaze) (k : ℕ) : Option RayFate :=
  let bs := mazeToPartialIETBands (primitiveDir w.startDir) w.segments w.startPt
  match traceBandsExec bs k 0 with
  | none => none
  | some y =>
    match evalBandsExec bs y with
    | some _ => none
    | none => some (decodeMazeExit w y k)

private theorem solveMirrorMaze_eq_of_runMazeExec (w : MirrorMaze) (k : ℕ) (fate : RayFate)
    (h : runMazeExec w k = some fate) : solveMirrorMaze w = fate := by
  simp only [runMazeExec] at h
  rw [← mazeToPartialIET_bands w] at h
  cases htr : traceBandsExec (mazeToPartialIET w).bands k 0 with
  | none => rw [htr] at h; cases h
  | some y =>
    rw [htr] at h
    dsimp only at h
    cases hst : evalBandsExec (mazeToPartialIET w).bands y with
    | some _ => rw [hst] at h; cases h
    | none =>
      rw [hst] at h
      cases h
      have hreach := traceBandsExec_reaches htr
      have hnd := evalBandsExec_eq_none hst
      have h0_lt : 0 < (mazeToPartialIET w).rangeLen := by
        rw [mazeToPartialIET_rangeLen]; simp [mazeTotalRange_eq]
      have hcor := solvePartialIET_correct (mazeToPartialIET w) h0_lt
        (mazeToPartialIET_not_inCodomain_zero w)
      obtain ⟨ht_eq, hy_eq⟩ := partialIET_exit_unique (mazeToPartialIET w)
        hcor.2.2.1 hcor.2.2.2 hreach hnd
      simp only [solveMirrorMaze_eq]
      rw [hy_eq, ht_eq]

private theorem linear_lt_on_segment (s : OctSegment) (a b c : ℝ)
    (hs : a * (s.startPt.1 : ℝ) + b * (s.startPt.2 : ℝ) < c)
    (he : a * (s.endPt.1 : ℝ) + b * (s.endPt.2 : ℝ) < c)
    {q : E2} (hq : q ∈ s.segmentSet) :
    a * q 0 + b * q 1 < c := by
  rw [OctSegment.segmentSet_eq, segment_eq_image] at hq
  rcases hq with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toE2_zero, toE2_one]
  have h1 : (1 - θ) * (a * (s.startPt.1 : ℝ) + b * (s.startPt.2 : ℝ)) +
      θ * (a * (s.endPt.1 : ℝ) + b * (s.endPt.2 : ℝ)) < (1 - θ) * c + θ * c := by
    by_cases hθz : θ = 0
    · subst hθz; linarith
    · have hθp : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθz)
      have hA : (1 - θ) * (a * (s.startPt.1 : ℝ) + b * (s.startPt.2 : ℝ)) ≤ (1 - θ) * c :=
        mul_le_mul_of_nonneg_left (le_of_lt hs) (by linarith)
      have hB : θ * (a * (s.endPt.1 : ℝ) + b * (s.endPt.2 : ℝ)) < θ * c :=
        mul_lt_mul_of_pos_left he hθp
      linarith
  linarith

private theorem linear_gt_on_segment (s : OctSegment) (a b c : ℝ)
    (hs : c < a * (s.startPt.1 : ℝ) + b * (s.startPt.2 : ℝ))
    (he : c < a * (s.endPt.1 : ℝ) + b * (s.endPt.2 : ℝ))
    {q : E2} (hq : q ∈ s.segmentSet) :
    c < a * q 0 + b * q 1 := by
  have := linear_lt_on_segment s (-a) (-b) (-c) (by linarith) (by linarith) hq
  linarith

private theorem nonCrossing_pair_of_sep (s₁ s₂ : OctSegment) (a b c : ℝ)
    (h1s : a * (s₁.startPt.1 : ℝ) + b * (s₁.startPt.2 : ℝ) < c)
    (h1e : a * (s₁.endPt.1 : ℝ) + b * (s₁.endPt.2 : ℝ) < c)
    (h2s : c < a * (s₂.startPt.1 : ℝ) + b * (s₂.startPt.2 : ℝ))
    (h2e : c < a * (s₂.endPt.1 : ℝ) + b * (s₂.endPt.2 : ℝ)) :
    (Disjoint s₁.openSegmentSet s₂.openSegmentSet ∧
      toE2 s₁.startPt ∉ s₂.openSegmentSet ∧ toE2 s₁.endPt ∉ s₂.openSegmentSet) ∧
    (Disjoint s₂.openSegmentSet s₁.openSegmentSet ∧
      toE2 s₂.startPt ∉ s₁.openSegmentSet ∧ toE2 s₂.endPt ∉ s₁.openSegmentSet) := by
  have hdisj : Disjoint s₁.openSegmentSet s₂.openSegmentSet := by
    rw [Set.disjoint_left]
    intro q hq1 hq2
    have hlt := linear_lt_on_segment s₁ a b c h1s h1e (openSegmentSet_subset_segmentSet _ hq1)
    have hgt := linear_gt_on_segment s₂ a b c h2s h2e (openSegmentSet_subset_segmentSet _ hq2)
    linarith
  refine ⟨⟨hdisj, ?_, ?_⟩, ⟨hdisj.symm, ?_, ?_⟩⟩
  · intro h
    have hgt := linear_gt_on_segment s₂ a b c h2s h2e (openSegmentSet_subset_segmentSet _ h)
    simp only [toE2_zero, toE2_one] at hgt; linarith
  · intro h
    have hgt := linear_gt_on_segment s₂ a b c h2s h2e (openSegmentSet_subset_segmentSet _ h)
    simp only [toE2_zero, toE2_one] at hgt; linarith
  · intro h
    have hlt := linear_lt_on_segment s₁ a b c h1s h1e (openSegmentSet_subset_segmentSet _ h)
    simp only [toE2_zero, toE2_one] at hlt; linarith
  · intro h
    have hlt := linear_lt_on_segment s₁ a b c h1s h1e (openSegmentSet_subset_segmentSet _ h)
    simp only [toE2_zero, toE2_one] at hlt; linarith

private theorem not_mem_segmentSet_of_sep (p : ℤ × ℤ) (s : OctSegment) (a b c : ℝ)
    (hp : a * (p.1 : ℝ) + b * (p.2 : ℝ) < c)
    (hs : c < a * (s.startPt.1 : ℝ) + b * (s.startPt.2 : ℝ))
    (he : c < a * (s.endPt.1 : ℝ) + b * (s.endPt.2 : ℝ)) :
    toE2 p ∉ s.segmentSet := by
  intro h
  have hgt := linear_gt_on_segment s a b c hs he h
  simp only [toE2_zero, toE2_one] at hgt
  linarith

private theorem nonCrossing_pair_of_sepInt (s₁ s₂ : OctSegment) (a b c : ℤ)
    (h1s : a * s₁.startPt.1 + b * s₁.startPt.2 < c)
    (h1e : a * s₁.endPt.1 + b * s₁.endPt.2 < c)
    (h2s : c < a * s₂.startPt.1 + b * s₂.startPt.2)
    (h2e : c < a * s₂.endPt.1 + b * s₂.endPt.2) :
    (Disjoint s₁.openSegmentSet s₂.openSegmentSet ∧
      toE2 s₁.startPt ∉ s₂.openSegmentSet ∧ toE2 s₁.endPt ∉ s₂.openSegmentSet) ∧
    (Disjoint s₂.openSegmentSet s₁.openSegmentSet ∧
      toE2 s₂.startPt ∉ s₁.openSegmentSet ∧ toE2 s₂.endPt ∉ s₁.openSegmentSet) :=
  nonCrossing_pair_of_sep s₁ s₂ (a : ℝ) (b : ℝ) (c : ℝ)
    (by exact_mod_cast h1s) (by exact_mod_cast h1e)
    (by exact_mod_cast h2s) (by exact_mod_cast h2e)

private theorem not_mem_segmentSet_of_sepInt (p : ℤ × ℤ) (s : OctSegment) (a b c : ℤ)
    (hp : a * p.1 + b * p.2 < c)
    (hs : c < a * s.startPt.1 + b * s.startPt.2)
    (he : c < a * s.endPt.1 + b * s.endPt.2) :
    toE2 p ∉ s.segmentSet :=
  not_mem_segmentSet_of_sep p s (a : ℝ) (b : ℝ) (c : ℝ)
    (by exact_mod_cast hp) (by exact_mod_cast hs) (by exact_mod_cast he)

/-! ### Witness 1: Absorbed at Segment Interior (`bounces = 2`) -/

private def segAbs0 : OctSegment :=
  ⟨(1, -1), .diagPos, 2, by omega, true, true⟩

private def segAbs1 : OctSegment :=
  ⟨(1, 4), .diagNeg, 2, by omega, true, true⟩

private def segAbs2 : OctSegment :=
  ⟨(-1, 2), .vertical, 2, by omega, false, false⟩

/-- Concrete 3-segment maze where the ray reflects twice (`+45°`, `-45°`) and is absorbed in the
interior of a vertical absorbing segment at `(-1, 3)`. -/
def witnessAbsorbedSegment : MirrorMaze where
  segments := [segAbs0, segAbs1, segAbs2]
  nonCrossing := by
    intro i j hij
    have h01 := nonCrossing_pair_of_sepInt segAbs0 segAbs1 0 2 3
      (by decide) (by decide) (by decide) (by decide)
    have h20 := nonCrossing_pair_of_sepInt segAbs2 segAbs0 1 0 0
      (by decide) (by decide) (by decide) (by decide)
    have h21 := nonCrossing_pair_of_sepInt segAbs2 segAbs1 1 0 0
      (by decide) (by decide) (by decide) (by decide)
    fin_cases i <;> fin_cases j <;>
      (first
        | exact absurd rfl hij
        | exact h01.1 | exact h01.2
        | exact h20.1 | exact h20.2
        | exact h21.1 | exact h21.2)
  startPt := (0, 0)
  startDir := (1, 0)
  startDir_ne_zero := by decide
  start_not_on_segment := by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact not_mem_segmentSet_of_sepInt (0, 0) segAbs0 2 0 1 (by decide) (by decide) (by decide)
    · exact not_mem_segmentSet_of_sepInt (0, 0) segAbs1 0 1 1 (by decide) (by decide) (by decide)
    · exact not_mem_segmentSet_of_sepInt (0, 0) segAbs2 0 1 1 (by decide) (by decide) (by decide)

theorem witnessAbsorbedSegment_bounded : witnessAbsorbedSegment.CoordsBoundedBy 5 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro s hs
  simp only [witnessAbsorbedSegment, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide⟩

theorem witnessAbsorbedSegment_solve :
    solveMirrorMaze witnessAbsorbedSegment =
      .absorbedAtSegment 2 ⟨-4, 12, 4, by omega⟩ (-1, 0) 2 :=
  solveMirrorMaze_eq_of_runMazeExec witnessAbsorbedSegment 2 _ rfl

theorem witnessAbsorbedSegment_fate :
    ∃ pt : RatPt, pt.toE2 = toE2 (-1, 3) ∧
      HasEventualFate witnessAbsorbedSegment (.absorbedAtSegment 2 pt (-1, 0) 2) := by
  refine ⟨⟨-4, 12, 4, by omega⟩, ?_, ?_⟩
  · apply e2_ext <;>
      (simp only [RatPt.toE2_zero, RatPt.toE2_one, toE2_zero, toE2_one]; norm_num)
  · rw [← witnessAbsorbedSegment_solve]
    exact solveMirrorMaze_correct witnessAbsorbedSegment

/-! ### Witness 2: Oblique Ray Escaping to Infinity (`bounces = 2`) -/

private def segEsc0 : OctSegment :=
  ⟨(2, 0), .vertical, 2, by omega, true, true⟩

private def segEsc1 : OctSegment :=
  ⟨(-3, 3), .horizontal, 2, by omega, true, true⟩

/-- Concrete 2-segment maze with oblique initial direction `(2, 1)` reflecting off a vertical
mirror at `(2, 1)` and a horizontal mirror at `(-2, 3)` before escaping in direction `(-2, -1)`. -/
def witnessEscaped : MirrorMaze where
  segments := [segEsc0, segEsc1]
  nonCrossing := by
    intro i j hij
    have h10 := nonCrossing_pair_of_sepInt segEsc1 segEsc0 1 0 0
      (by decide) (by decide) (by decide) (by decide)
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact h10.1 | exact h10.2
  startPt := (0, 0)
  startDir := (2, 1)
  startDir_ne_zero := by decide
  start_not_on_segment := by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact not_mem_segmentSet_of_sepInt (0, 0) segEsc0 1 0 1 (by decide) (by decide) (by decide)
    · exact not_mem_segmentSet_of_sepInt (0, 0) segEsc1 0 1 1 (by decide) (by decide) (by decide)

theorem witnessEscaped_bounded : witnessEscaped.CoordsBoundedBy 5 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro s hs
  simp only [witnessEscaped, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide⟩

theorem witnessEscaped_solve :
    solveMirrorMaze witnessEscaped =
      .escaped ⟨-4, 6, 2, by omega⟩ (-2, -1) 2 :=
  solveMirrorMaze_eq_of_runMazeExec witnessEscaped 2 _ rfl

theorem witnessEscaped_fate :
    ∃ orig : RatPt, orig.toE2 = toE2 (-2, 3) ∧
      HasEventualFate witnessEscaped (.escaped orig (-2, -1) 2) := by
  refine ⟨⟨-4, 6, 2, by omega⟩, ?_, ?_⟩
  · apply e2_ext <;>
      (simp only [RatPt.toE2_zero, RatPt.toE2_one, toE2_zero, toE2_one]; norm_num)
  · rw [← witnessEscaped_solve]
    exact solveMirrorMaze_correct witnessEscaped

/-! ### Witness 3: Periodic Cavity Returning to Start (`bounces = 4`) -/

private def segRet0 : OctSegment :=
  ⟨(1, -1), .diagPos, 2, by omega, true, true⟩

private def segRet1 : OctSegment :=
  ⟨(1, 5), .diagNeg, 2, by omega, true, true⟩

private def segRet2 : OctSegment :=
  ⟨(-3, 3), .diagPos, 2, by omega, true, true⟩

private def segRet3 : OctSegment :=
  ⟨(-3, 1), .diagNeg, 2, by omega, true, true⟩

/-- Concrete 4-mirror diamond cavity returning the ray to `(0, 0)` in its initial direction
`(1, 0)` after 4 reflections at `(2, 0)`, `(2, 4)`, `(-2, 4)`, and `(-2, 0)`. -/
def witnessReturnedToStart : MirrorMaze where
  segments := [segRet0, segRet1, segRet2, segRet3]
  nonCrossing := by
    intro i j hij
    have h01 := nonCrossing_pair_of_sepInt segRet0 segRet1 0 1 2
      (by decide) (by decide) (by decide) (by decide)
    have h20 := nonCrossing_pair_of_sepInt segRet2 segRet0 1 0 0
      (by decide) (by decide) (by decide) (by decide)
    have h30 := nonCrossing_pair_of_sepInt segRet3 segRet0 1 0 0
      (by decide) (by decide) (by decide) (by decide)
    have h21 := nonCrossing_pair_of_sepInt segRet2 segRet1 1 0 0
      (by decide) (by decide) (by decide) (by decide)
    have h31 := nonCrossing_pair_of_sepInt segRet3 segRet1 1 0 0
      (by decide) (by decide) (by decide) (by decide)
    have h32 := nonCrossing_pair_of_sepInt segRet3 segRet2 0 1 2
      (by decide) (by decide) (by decide) (by decide)
    fin_cases i <;> fin_cases j <;>
      (first
        | exact absurd rfl hij
        | exact h01.1 | exact h01.2
        | exact h20.1 | exact h20.2
        | exact h30.1 | exact h30.2
        | exact h21.1 | exact h21.2
        | exact h31.1 | exact h31.2
        | exact h32.1 | exact h32.2)
  startPt := (0, 0)
  startDir := (1, 0)
  startDir_ne_zero := by decide
  start_not_on_segment := by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact not_mem_segmentSet_of_sepInt (0, 0) segRet0 2 0 1 (by decide) (by decide) (by decide)
    · exact not_mem_segmentSet_of_sepInt (0, 0) segRet1 2 0 1 (by decide) (by decide) (by decide)
    · exact not_mem_segmentSet_of_sepInt (0, 0) segRet2 (-2) 0 1 (by decide) (by decide) (by decide)
    · exact not_mem_segmentSet_of_sepInt (0, 0) segRet3 (-2) 0 1 (by decide) (by decide) (by decide)

theorem witnessReturnedToStart_bounded : witnessReturnedToStart.CoordsBoundedBy 5 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro s hs
  simp only [witnessReturnedToStart, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide⟩

theorem witnessReturnedToStart_solve :
    solveMirrorMaze witnessReturnedToStart = .returnedToStart 4 :=
  solveMirrorMaze_eq_of_runMazeExec witnessReturnedToStart 4 _ rfl

theorem witnessReturnedToStart_fate :
    HasEventualFate witnessReturnedToStart (.returnedToStart 4) := by
  rw [← witnessReturnedToStart_solve]
  exact solveMirrorMaze_correct witnessReturnedToStart

/-! ### Witness 4: Absorbed at Segment Endpoint (`bounces = 1`) -/

private def segEnd0 : OctSegment :=
  ⟨(1, -1), .diagPos, 2, by omega, true, true⟩

private def segEnd1 : OctSegment :=
  ⟨(2, 3), .horizontal, 2, by omega, true, true⟩

/-- Concrete 2-segment maze where the ray reflects off a `+45°` mirror at `(2, 0)` and is
absorbed upon striking the endpoint `(2, 3)` of a horizontal segment. -/
def witnessAbsorbedEndpoint : MirrorMaze where
  segments := [segEnd0, segEnd1]
  nonCrossing := by
    intro i j hij
    have h01 := nonCrossing_pair_of_sepInt segEnd0 segEnd1 0 1 2
      (by decide) (by decide) (by decide) (by decide)
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact h01.1 | exact h01.2
  startPt := (0, 0)
  startDir := (1, 0)
  startDir_ne_zero := by decide
  start_not_on_segment := by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact not_mem_segmentSet_of_sepInt (0, 0) segEnd0 2 0 1 (by decide) (by decide) (by decide)
    · exact not_mem_segmentSet_of_sepInt (0, 0) segEnd1 0 1 1 (by decide) (by decide) (by decide)

theorem witnessAbsorbedEndpoint_bounded : witnessAbsorbedEndpoint.CoordsBoundedBy 5 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro s hs
  simp only [witnessAbsorbedEndpoint, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide⟩

theorem witnessAbsorbedEndpoint_solve :
    solveMirrorMaze witnessAbsorbedEndpoint =
      .absorbedAtEndpoint (2, 3) (0, 1) 1 :=
  solveMirrorMaze_eq_of_runMazeExec witnessAbsorbedEndpoint 1 _ rfl

theorem witnessAbsorbedEndpoint_fate :
    HasEventualFate witnessAbsorbedEndpoint
      (.absorbedAtEndpoint (2, 3) (0, 1) 1) := by
  rw [← witnessAbsorbedEndpoint_solve]
  exact solveMirrorMaze_correct witnessAbsorbedEndpoint

end

end Papers.arxiv_2206_11413
