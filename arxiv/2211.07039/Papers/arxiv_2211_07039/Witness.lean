module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joachim Gudmundsson, Zijin Huang, Sampson
   Wong, "Approximating the lambda-low-density value", arXiv:2211.07039,
   https://arxiv.org/abs/2211.07039. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07039.QuadtreeAlgo
public import Papers.arxiv_2211_07039.DynamicAlgo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Joint Non-Vacuity Witness (`arXiv:2211.07039`)

Constructs an explicit non-degenerate 3-segment configuration `witnessSegments` inside
`[15/32, 17/32]²` of mixed orientations and lengths with exact low-density value `λ = 3`,
simultaneously inhabiting all hypotheses of the 25-approximation, quadratic 3-approximation,
static quadtree 3-approximation, and dynamic insertion theorems.

## Main definitions

- `Papers.arxiv_2211_07039.witnessSegments`: three distinct non-degenerate segments meeting at
  `(1/2, 1/2)` with `Q_s ⊂ (0, 1)²` and exact `λ = 3`.

## Main results

- `Papers.arxiv_2211_07039.nonvacuity_witness`: joint non-vacuity and simultaneous instantiation
  of `alg25Approx_correct`, `thm_3_approx_correct`, `thm_quadtree_3_approx_unitSquare`,
  `thm_quadtree_3_approx`, and `thm_insertion`.
-/

public section

namespace Papers.arxiv_2211_07039

open Cslib.Algorithms.Lean.TimeM

/-- Horizontal witness segment `[(15/32, 1/2), (17/32, 1/2)]` of length `1/16`. -/
noncomputable def witnessSeg1 : Segment where
  p := mkPoint (15 / 32) (1 / 2)
  q := mkPoint (17 / 32) (1 / 2)

/-- Vertical witness segment `[(1/2, 15/32), (1/2, 17/32)]` of length `1/16`. -/
noncomputable def witnessSeg2 : Segment where
  p := mkPoint (1 / 2) (15 / 32)
  q := mkPoint (1 / 2) (17 / 32)

/-- Diagonal witness segment `[(15/32, 15/32), (17/32, 17/32)]` of length `√(1/128)`. -/
noncomputable def witnessSeg3 : Segment where
  p := mkPoint (15 / 32) (15 / 32)
  q := mkPoint (17 / 32) (17 / 32)

/-- Concrete non-degenerate 3-segment configuration with mixed orientations and `λ = 3`. -/
noncomputable def witnessSegments : List Segment :=
  [witnessSeg1, witnessSeg2, witnessSeg3]

private lemma witnessSeg1_length : witnessSeg1.length = 1 / 16 := by
  rw [Segment.length_eq_dist, EuclideanSpace.dist_eq]
  simp only [witnessSeg1, Fin.sum_univ_two, mkPoint_zero, mkPoint_one, Real.dist_eq]
  rw [show |(15 / 32 : ℝ) - 17 / 32| ^ 2 + |(1 / 2 : ℝ) - 1 / 2| ^ 2 = (1 / 16) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

private lemma witnessSeg2_length : witnessSeg2.length = 1 / 16 := by
  rw [Segment.length_eq_dist, EuclideanSpace.dist_eq]
  simp only [witnessSeg2, Fin.sum_univ_two, mkPoint_zero, mkPoint_one, Real.dist_eq]
  rw [show |(1 / 2 : ℝ) - 1 / 2| ^ 2 + |(15 / 32 : ℝ) - 17 / 32| ^ 2 = (1 / 16) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

private lemma witnessSeg3_length_bounds :
    (1 / 16 : ℝ) ≤ witnessSeg3.length ∧ witnessSeg3.length < 1 / 8 := by
  have hlen : witnessSeg3.length = Real.sqrt (1 / 128) := by
    rw [Segment.length_eq_dist, EuclideanSpace.dist_eq]
    simp only [witnessSeg3, Fin.sum_univ_two, mkPoint_zero, mkPoint_one, Real.dist_eq]
    norm_num
  rw [hlen]
  constructor
  · exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

private lemma witnessSeg_midpoints (s : Segment) (hs : s ∈ witnessSegments) :
    s.midpoint = mkPoint (1 / 2) (1 / 2) := by
  ext i
  simp only [witnessSegments, List.mem_cons, List.not_mem_nil, or_false] at hs
  fin_cases i
  · rcases hs with rfl | rfl | rfl <;>
      simp only [Segment.midpoint_coord, witnessSeg1, witnessSeg2, witnessSeg3] <;>
      norm_num
  · rcases hs with rfl | rfl | rfl <;>
      simp only [Segment.midpoint_coord, witnessSeg1, witnessSeg2, witnessSeg3] <;>
      norm_num

private lemma witnessSeg_lengths (s : Segment) (hs : s ∈ witnessSegments) :
    (1 / 16 : ℝ) ≤ s.length ∧ s.length < 1 / 8 := by
  simp only [witnessSegments, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · rw [witnessSeg1_length]; constructor <;> norm_num
  · rw [witnessSeg2_length]; constructor <;> norm_num
  · exact witnessSeg3_length_bounds

lemma witnessSegments_nodup : witnessSegments.Nodup := by
  have h12 : witnessSeg1 ≠ witnessSeg2 := by
    intro h
    have hp := congrArg (fun s : Segment ↦ s.p 0) h
    simp only [witnessSeg1, witnessSeg2, mkPoint_zero] at hp
    norm_num at hp
  have h13 : witnessSeg1 ≠ witnessSeg3 := by
    intro h
    have hp := congrArg (fun s : Segment ↦ s.p 1) h
    simp only [witnessSeg1, witnessSeg3, mkPoint_one] at hp
    norm_num at hp
  have h23 : witnessSeg2 ≠ witnessSeg3 := by
    intro h
    have hp := congrArg (fun s : Segment ↦ s.p 0) h
    simp only [witnessSeg2, witnessSeg3, mkPoint_zero] at hp
    norm_num at hp
  simp [witnessSegments, h12, h13, h23]

lemma witnessSegments_inOpenUnitSquareQs :
    ∀ s ∈ witnessSegments, s.InOpenUnitSquareQs := by
  intro s hs
  rw [Segment.inOpenUnitSquareQs_iff]
  obtain ⟨hlo, hhi⟩ := witnessSeg_lengths s hs
  have hmid := witnessSeg_midpoints s hs
  refine ⟨(Segment.isNonDegenerate_iff s).mpr (by linarith), ?_⟩
  intro p hp
  rw [mem_squareQs_iff, hmid, mkPoint_zero, mkPoint_one] at hp
  have hx := abs_le.mp hp.1
  have hy := abs_le.mp hp.2
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma witnessSegments_lowDensityValue :
    lowDensityValue (segmentListToFinset witnessSegments) = 3 := by
  set Sf := segmentListToFinset witnessSegments
  have hcard : Sf.card = 3 := by
    rw [segmentListToFinset_card_nodup witnessSegments_nodup]
    rfl
  have hle : lowDensityValue Sf ≤ 3 := by
    rw [← hcard]
    exact lowDensityValue_le_of_isLowDensity (isLowDensity_card Sf)
  let B : Ball := ⟨mkPoint (1 / 2) (1 / 2), ⟨1 / 16, by positivity⟩⟩
  have hge : 3 ≤ lowDensityValue Sf := by
    have hall : intersectingSegments Sf B = Sf := by
      ext s
      simp only [mem_intersectingSegments, and_iff_left_iff_imp]
      intro hsSf
      have hs : s ∈ witnessSegments := mem_segmentListToFinset.mp hsSf
      rw [Segment.densityIntersects_iff]
      refine ⟨(witnessSeg_lengths s hs).1, mkPoint (1 / 2) (1 / 2), ?_, ?_⟩
      · rw [← witnessSeg_midpoints s hs]
        exact s.midpoint_mem_points
      · rw [Ball.toSet_eq_closedBall]
        exact Metric.mem_closedBall_self (by positivity)
    have hld := (isLowDensity_lowDensityValue Sf).card_le B
    rwa [hall, hcard] at hld
  omega

/-- Joint non-vacuity witness on a concrete 3-segment configuration of exact low-density value
`λ = 3`, simultaneously inhabiting all five main approximation algorithms in the paper. -/
theorem nonvacuity_witness :
    let Sf := segmentListToFinset witnessSegments
    witnessSegments.Nodup ∧
      (∀ s ∈ witnessSegments, s.InOpenUnitSquareQs) ∧
      lowDensityValue Sf = 3 ∧
      IsApproxLowDensity 25 Sf ⟪alg25Approx witnessSegments⟫ ∧
      IsApproxLowDensity 3 Sf ⟪alg3ApproxQuadratic witnessSegments⟫ ∧
      IsApproxLowDensity 3 Sf
        ⟪algQuadtree3Approx witnessSegments witnessSegments_inOpenUnitSquareQs⟫ ∧
      IsApproxLowDensity 3 Sf
        ⟪algQuadtree3ApproxGeneral witnessSegments
          (fun s hs ↦ (Segment.inOpenUnitSquareQs_iff s).mp
            (witnessSegments_inOpenUnitSquareQs s hs) |>.1)⟫ ∧
      IsApproxLowDensity 3 Sf
        ⟪dynamicInsertAll DynamicLowDensityState.empty witnessSegments
          witnessSegments_inOpenUnitSquareQs⟫.estLambda := by
  have hnondeg : ∀ s ∈ witnessSegments, s.IsNonDegenerate :=
    fun s hs ↦ ((Segment.inOpenUnitSquareQs_iff s).mp (witnessSegments_inOpenUnitSquareQs s hs)).1
  exact ⟨witnessSegments_nodup, witnessSegments_inOpenUnitSquareQs,
    witnessSegments_lowDensityValue,
    alg25Approx_correct witnessSegments_nodup,
    thm_3_approx_correct witnessSegments_nodup,
    (thm_quadtree_3_approx_unitSquare witnessSegments_nodup witnessSegments_inOpenUnitSquareQs).1,
    (thm_quadtree_3_approx witnessSegments_nodup hnondeg).1,
    (thm_insertion witnessSegments_nodup witnessSegments_inOpenUnitSquareQs).2.1⟩

end Papers.arxiv_2211_07039
