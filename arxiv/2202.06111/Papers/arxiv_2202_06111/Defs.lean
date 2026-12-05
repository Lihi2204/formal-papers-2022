module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Benjamin Decardi-Nelson and Jinfeng Liu, "An efficient implementation of graph-based invariant
set algorithm for constrained nonlinear dynamical systems", arXiv:2202.06111 (v1),
https://arxiv.org/abs/2202.06111. Original paper copyright (c) 2022 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
definitions, statements, and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.Control.InvariantSet
public import Mathlib.Analysis.BoxIntegral.Box.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Controlled Systems, Largest Control Invariant Sets, and Box Subdivisions

Foundational definitions and geometric/dynamical properties for the graph-based invariant set
(GIS) algorithm of Benjamin Decardi-Nelson and Jinfeng Liu, *An efficient implementation of
graph-based invariant set algorithm for constrained nonlinear dynamical systems*
(`arXiv:2202.06111v1`):

1. **Controlled discrete-time dynamical systems and largest control invariant set `R_X`**:
   bridges `Dynamics.IsControlInvariantSet` on `EuclideanSpace ℝ (Fin n)` with the union
   `largestControlInvariantSet f X U` of all control invariant subsets of `X`, proving
   `IsGreatest` maximality, infinite viable trajectory equivalence, and the triviality
   specialization `R_X = X` when `f` maps `X × U` into `X`.
2. **Closed axis-aligned box cells, coverings, and coordinate bisection**:
   realizes closed cells `closedBoxSet B` in `EuclideanSpace ℝ (Fin n)` via `BoxIntegral.Box`,
   proving compactness, convexity, exact Euclidean diameter `boxDiag B`, covering union
   preservation under `subdivideCovering`, strict diameter reduction `d_k < d_{k-1}`, and
   asymptotic convergence `d_k → 0` under cyclic coordinate bisection `cyclicSubdivide`.

## Main declarations

- **Control invariance**: `largestControlInvariantSet`, `largestControlInvariantSet_def`,
  `mem_largestControlInvariantSet_iff`, `largestControlInvariantSet_subset`,
  `isControlInvariantSet_largestControlInvariantSet`,
  `subset_largestControlInvariantSet_of_isControlInvariantSet`,
  `isGreatest_largestControlInvariantSet`, `exists_step_mem_largestControlInvariantSet`,
  `mem_largestControlInvariantSet_iff_exists_trajectory`,
  `largestControlInvariantSet_eq_self_of_mapsTo`.
- **Closed boxes and diameters**: `closedBoxSet`, `closedBoxSet_def`, `mem_closedBoxSet_iff`,
  `lowerVec`, `lowerVec_def`, `lowerVec_apply`, `upperVec`, `upperVec_def`, `upperVec_apply`,
  `boxCenter`, `boxCenter_def`, `boxCenter_apply`, `lowerVec_mem_closedBoxSet`,
  `upperVec_mem_closedBoxSet`, `boxCenter_mem_closedBoxSet`, `closedBoxSet_nonempty`,
  `isClosed_closedBoxSet`, `isBounded_closedBoxSet`, `isCompact_closedBoxSet`,
  `convex_closedBoxSet`, `boxDiag`, `boxDiag_def`, `boxDiag_nonneg`, `boxDiag_pos`,
  `dist_le_boxDiag_of_mem_closedBoxSet`, `dist_lowerVec_upperVec`, `diam_closedBoxSet_eq`.
- **Box coverings and coordinate bisection**: `coveringUnion`, `coveringUnion_def`,
  `mem_coveringUnion_iff`, `isClosed_coveringUnion`, `isCompact_coveringUnion`,
  `coveringUnion_mono`, `coveringDiam`, `coveringDiam_def`, `coveringDiam_of_nonempty`,
  `coveringDiam_nonneg`, `diam_le_coveringDiam`, `exists_mem_coveringDiam_eq`,
  `bisectBoxLower`, `bisectBoxUpper`, `closedBoxSet_bisectBoxLower_union_upper`,
  `diam_bisectBoxLower_lt`, `diam_bisectBoxUpper_lt`, `subdivideCovering`,
  `subdivideCovering_def`, `mem_subdivideCovering_iff`, `nonempty_subdivideCovering`,
  `coveringUnion_subdivideCovering`, `card_subdivideCovering_le`,
  `coveringDiam_subdivideCovering_lt`, `cyclicSubdivide`, `cyclicSubdivide_zero`,
  `cyclicSubdivide_succ`, `nonempty_cyclicSubdivide`, `coveringUnion_cyclicSubdivide`,
  `coveringDiam_cyclicSubdivide_antitone`, `tendsto_coveringDiam_cyclicSubdivide`.

## Source correspondence

- `main.tex` (`arXiv:2202.06111v1`), Section 1 (line 74),
  Section 2 (, lines 96–101), and Section 2.1 (,
  lines 106–121).

## Formalization Notes

- In Section 2 (, line 100), the vector field is written with codomain `X`
  (`f : X × U → X`), whereas Section 2.3 (line 206) and Section 4.1 require `f` to take values
  in ambient `ℝⁿ` so trajectories starting in zero-out-degree cells can exit `X` (`R_X ⊂ X`).
  `largestControlInvariantSet_eq_self_of_mapsTo` records that when `f` maps `X × U` into `X`
  with nonempty `U`, `R_X = X` identically.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2202_06111

/-! ### 1. Controlled Discrete-Time Systems and Largest Control Invariant Set `R_X` -/

section ControlInvariance

variable {n m : ℕ}
variable (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
variable (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))

/-- The largest control invariant subset `R_X` of `X` for the discrete-time system
`x⁺ = f(x, u)` subject to `x ∈ X` and `u ∈ U`, defined as the union of all control invariant
subsets of `X`. -/
def largestControlInvariantSet : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃₀ {Ω : Set (EuclideanSpace ℝ (Fin n)) | Dynamics.IsControlInvariantSet f X U Ω}

/-- Definitional characterization of `largestControlInvariantSet`. -/
theorem largestControlInvariantSet_def :
    largestControlInvariantSet f X U =
      ⋃₀ {Ω : Set (EuclideanSpace ℝ (Fin n)) | Dynamics.IsControlInvariantSet f X U Ω} :=
  rfl

/-- Membership characterization of `largestControlInvariantSet`. -/
@[simp, grind =]
theorem mem_largestControlInvariantSet_iff {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ largestControlInvariantSet f X U ↔
      ∃ Ω, Dynamics.IsControlInvariantSet f X U Ω ∧ x ∈ Ω :=
  Set.mem_sUnion

/-- Every point of `largestControlInvariantSet f X U` satisfies the state constraint `X`. -/
theorem largestControlInvariantSet_subset : largestControlInvariantSet f X U ⊆ X :=
  Set.sUnion_subset fun _ hΩ ↦ hΩ.subset

/-- `largestControlInvariantSet f X U` is itself a control invariant set inside `X`. -/
theorem isControlInvariantSet_largestControlInvariantSet :
    Dynamics.IsControlInvariantSet f X U (largestControlInvariantSet f X U) := by
  refine ⟨Set.sUnion_subset fun _ hΩ ↦ hΩ.subset, fun x hx ↦ ?_⟩
  rcases Set.mem_sUnion.mp hx with ⟨Ω, hΩ, hxΩ⟩
  rcases hΩ.exists_step_mem hxΩ with ⟨u, hu, hfu⟩
  exact ⟨u, hu, Set.mem_sUnion.mpr ⟨Ω, hΩ, hfu⟩⟩

/-- Every control invariant subset of `X` is contained in `largestControlInvariantSet f X U`. -/
theorem subset_largestControlInvariantSet_of_isControlInvariantSet
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Dynamics.IsControlInvariantSet f X U Ω) :
    Ω ⊆ largestControlInvariantSet f X U :=
  Set.subset_sUnion_of_mem hΩ

/-- `largestControlInvariantSet f X U` is the greatest element (under inclusion) of the family
of control invariant subsets of `X`. -/
theorem isGreatest_largestControlInvariantSet :
    IsGreatest {Ω : Set (EuclideanSpace ℝ (Fin n)) | Dynamics.IsControlInvariantSet f X U Ω}
      (largestControlInvariantSet f X U) :=
  ⟨isControlInvariantSet_largestControlInvariantSet f X U,
    fun _ hΩ ↦ subset_largestControlInvariantSet_of_isControlInvariantSet f X U hΩ⟩

/-- Every state in `largestControlInvariantSet f X U` admits an admissible control keeping the
next state inside `largestControlInvariantSet f X U`. -/
theorem exists_step_mem_largestControlInvariantSet {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ largestControlInvariantSet f X U) :
    ∃ u ∈ U, f x u ∈ largestControlInvariantSet f X U :=
  (isControlInvariantSet_largestControlInvariantSet f X U).exists_step_mem hx

/-- A state `x` belongs to `largestControlInvariantSet f X U` if and only if there exists an
infinite controlled trajectory starting at `x` whose states remain in `X` and whose controls
remain in `U` at every step. -/
theorem mem_largestControlInvariantSet_iff_exists_trajectory {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ largestControlInvariantSet f X U ↔
      ∃ (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (uSeq : ℕ → EuclideanSpace ℝ (Fin m)),
        xSeq 0 = x ∧ ∀ k : ℕ, xSeq k ∈ X ∧ uSeq k ∈ U ∧ xSeq (k + 1) = f (xSeq k) (uSeq k) := by
  classical
  constructor
  · intro hx
    have hinv := isControlInvariantSet_largestControlInvariantSet f X U
    let step : {y : EuclideanSpace ℝ (Fin n) // y ∈ largestControlInvariantSet f X U} →
        {y : EuclideanSpace ℝ (Fin n) // y ∈ largestControlInvariantSet f X U} ×
          EuclideanSpace ℝ (Fin m) := fun y ↦
      let u := Classical.choose (hinv.exists_step_mem y.2)
      let hu := Classical.choose_spec (hinv.exists_step_mem y.2)
      (⟨f y.1 u, hu.2⟩, u)
    let pairSeq : ℕ →
        {y : EuclideanSpace ℝ (Fin n) // y ∈ largestControlInvariantSet f X U} ×
          EuclideanSpace ℝ (Fin m) :=
      Nat.rec (step ⟨x, hx⟩) fun _ p ↦ step p.1
    refine ⟨fun k ↦ if k = 0 then x else (pairSeq (k - 1)).1.1,
      fun k ↦ (pairSeq k).2, rfl, fun k ↦ ?_⟩
    cases k with
    | zero =>
      refine ⟨largestControlInvariantSet_subset f X U hx, ?_, rfl⟩
      exact (Classical.choose_spec (hinv.exists_step_mem hx)).1
    | succ k =>
      refine ⟨largestControlInvariantSet_subset f X U (pairSeq k).1.2, ?_, rfl⟩
      exact (Classical.choose_spec (hinv.exists_step_mem (pairSeq k).1.2)).1
  · rintro ⟨xSeq, uSeq, hx0, htraj⟩
    rw [mem_largestControlInvariantSet_iff]
    refine ⟨Set.range xSeq, ⟨?_, ?_⟩, ⟨0, hx0⟩⟩
    · rintro _ ⟨k, rfl⟩
      exact (htraj k).1
    · rintro _ ⟨k, rfl⟩
      exact ⟨uSeq k, (htraj k).2.1, ⟨k + 1, (htraj k).2.2⟩⟩

/-- When `f` maps `X × U` into `X` and `U` is nonempty, `X` itself is control invariant and
hence `largestControlInvariantSet f X U = X`. -/
theorem largestControlInvariantSet_eq_self_of_mapsTo
    (hmaps : ∀ x ∈ X, ∀ u ∈ U, f x u ∈ X) {u₀ : EuclideanSpace ℝ (Fin m)} (hu₀ : u₀ ∈ U) :
    largestControlInvariantSet f X U = X := by
  refine Set.Subset.antisymm (largestControlInvariantSet_subset f X U) ?_
  exact subset_largestControlInvariantSet_of_isControlInvariantSet f X U
    ⟨Set.Subset.rfl, fun x hx ↦ ⟨u₀, hu₀, hmaps x hx u₀ hu₀⟩⟩

end ControlInvariance

/-! ### 2. Closed Axis-Aligned Box Cells and Euclidean Diameter -/

section ClosedBoxes

variable {n : ℕ}

/-- The closed axis-aligned box in `EuclideanSpace ℝ (Fin n)` corresponding to
`B : BoxIntegral.Box (Fin n)`. -/
def closedBoxSet (B : BoxIntegral.Box (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Set.Icc (B.lower i) (B.upper i)}

/-- Definitional characterization of `closedBoxSet`. -/
theorem closedBoxSet_def (B : BoxIntegral.Box (Fin n)) :
    closedBoxSet B = {x : EuclideanSpace ℝ (Fin n) |
      ∀ i : Fin n, x i ∈ Set.Icc (B.lower i) (B.upper i)} :=
  rfl

/-- Coordinatewise membership characterization for `closedBoxSet`. -/
@[simp, grind =]
theorem mem_closedBoxSet_iff {B : BoxIntegral.Box (Fin n)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ closedBoxSet B ↔ ∀ i : Fin n, B.lower i ≤ x i ∧ x i ≤ B.upper i :=
  Iff.rfl

/-- Lower corner of a box `B` as a point in `EuclideanSpace ℝ (Fin n)`. -/
def lowerVec (B : BoxIntegral.Box (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 B.lower

/-- Definitional characterization of `lowerVec`. -/
theorem lowerVec_def (B : BoxIntegral.Box (Fin n)) :
    lowerVec B = WithLp.toLp 2 B.lower :=
  rfl

/-- Coordinate evaluation of `lowerVec`. -/
@[simp, grind =]
theorem lowerVec_apply (B : BoxIntegral.Box (Fin n)) (i : Fin n) :
    lowerVec B i = B.lower i :=
  rfl

/-- Upper corner of a box `B` as a point in `EuclideanSpace ℝ (Fin n)`. -/
def upperVec (B : BoxIntegral.Box (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 B.upper

/-- Definitional characterization of `upperVec`. -/
theorem upperVec_def (B : BoxIntegral.Box (Fin n)) :
    upperVec B = WithLp.toLp 2 B.upper :=
  rfl

/-- Coordinate evaluation of `upperVec`. -/
@[simp, grind =]
theorem upperVec_apply (B : BoxIntegral.Box (Fin n)) (i : Fin n) :
    upperVec B i = B.upper i :=
  rfl

/-- Geometric center of a box `B` in `EuclideanSpace ℝ (Fin n)`. -/
def boxCenter (B : BoxIntegral.Box (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ (B.lower i + B.upper i) / 2

/-- Definitional characterization of `boxCenter`. -/
theorem boxCenter_def (B : BoxIntegral.Box (Fin n)) :
    boxCenter B = WithLp.toLp 2 fun i ↦ (B.lower i + B.upper i) / 2 :=
  rfl

/-- Coordinate evaluation of `boxCenter`. -/
@[simp, grind =]
theorem boxCenter_apply (B : BoxIntegral.Box (Fin n)) (i : Fin n) :
    boxCenter B i = (B.lower i + B.upper i) / 2 :=
  rfl

/-- The lower corner `lowerVec B` belongs to `closedBoxSet B`. -/
theorem lowerVec_mem_closedBoxSet (B : BoxIntegral.Box (Fin n)) :
    lowerVec B ∈ closedBoxSet B :=
  fun i ↦ ⟨le_rfl, B.lower_le_upper i⟩

/-- The upper corner `upperVec B` belongs to `closedBoxSet B`. -/
theorem upperVec_mem_closedBoxSet (B : BoxIntegral.Box (Fin n)) :
    upperVec B ∈ closedBoxSet B :=
  fun i ↦ ⟨B.lower_le_upper i, le_rfl⟩

/-- The center `boxCenter B` belongs to `closedBoxSet B`. -/
theorem boxCenter_mem_closedBoxSet (B : BoxIntegral.Box (Fin n)) :
    boxCenter B ∈ closedBoxSet B := by
  intro i
  rw [boxCenter_apply]
  exact ⟨by linarith [B.lower_le_upper i], by linarith [B.lower_le_upper i]⟩

/-- Every `closedBoxSet B` is nonempty. -/
theorem closedBoxSet_nonempty (B : BoxIntegral.Box (Fin n)) :
    (closedBoxSet B).Nonempty :=
  ⟨lowerVec B, lowerVec_mem_closedBoxSet B⟩

/-- Every `closedBoxSet B` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_closedBoxSet (B : BoxIntegral.Box (Fin n)) :
    IsClosed (closedBoxSet B) := by
  have hpi : closedBoxSet B =
      ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹'
        Set.Icc (B.lower i) (B.upper i) := by
    ext x
    simp [mem_closedBoxSet_iff]
  rw [hpi]
  exact isClosed_iInter fun i ↦
    isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)

/-- Every `closedBoxSet B` is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_closedBoxSet (B : BoxIntegral.Box (Fin n)) :
    IsCompact (closedBoxSet B) := by
  have himg : closedBoxSet B =
      (EuclideanSpace.equiv (Fin n) ℝ).symm '' Set.Icc B.lower B.upper := by
    ext x
    constructor
    · intro hx
      exact ⟨WithLp.ofLp x, ⟨fun i ↦ (hx i).1, fun i ↦ (hx i).2⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩ i
      exact ⟨hy.1 i, hy.2 i⟩
  rw [himg]
  exact isCompact_Icc.image (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous

/-- Every `closedBoxSet B` is bounded in `EuclideanSpace ℝ (Fin n)`. -/
theorem isBounded_closedBoxSet (B : BoxIntegral.Box (Fin n)) :
    Bornology.IsBounded (closedBoxSet B) :=
  (isCompact_closedBoxSet B).isBounded

/-- Every `closedBoxSet B` is convex in `EuclideanSpace ℝ (Fin n)`. -/
theorem convex_closedBoxSet (B : BoxIntegral.Box (Fin n)) :
    Convex ℝ (closedBoxSet B) := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hlo : B.lower i ≤ a * x i + b * y i := calc
    B.lower i = (a + b) * B.lower i := by rw [hab, one_mul]
    _ = a * B.lower i + b * B.lower i := by ring
    _ ≤ a * x i + b * y i :=
      add_le_add (mul_le_mul_of_nonneg_left (hx i).1 ha) (mul_le_mul_of_nonneg_left (hy i).1 hb)
  have hhi : a * x i + b * y i ≤ B.upper i := calc
    a * x i + b * y i ≤ a * B.upper i + b * B.upper i :=
      add_le_add (mul_le_mul_of_nonneg_left (hx i).2 ha) (mul_le_mul_of_nonneg_left (hy i).2 hb)
    _ = (a + b) * B.upper i := by ring
    _ = B.upper i := by rw [hab, one_mul]
  exact ⟨hlo, hhi⟩

/-- Euclidean diagonal length `√(∑ i, (B.upper i - B.lower i) ^ 2)` of a box `B`. -/
def boxDiag (B : BoxIntegral.Box (Fin n)) : ℝ :=
  √(∑ i : Fin n, (B.upper i - B.lower i) ^ 2)

/-- Definitional characterization of `boxDiag`. -/
theorem boxDiag_def (B : BoxIntegral.Box (Fin n)) :
    boxDiag B = √(∑ i : Fin n, (B.upper i - B.lower i) ^ 2) :=
  rfl

/-- `boxDiag B` is always nonnegative. -/
theorem boxDiag_nonneg (B : BoxIntegral.Box (Fin n)) : 0 ≤ boxDiag B :=
  Real.sqrt_nonneg _

/-- `boxDiag B` is strictly positive whenever the ambient dimension `n` is positive. -/
theorem boxDiag_pos (B : BoxIntegral.Box (Fin n)) (hn : 0 < n) : 0 < boxDiag B := by
  rw [boxDiag_def, Real.sqrt_pos]
  let i₀ : Fin n := ⟨0, hn⟩
  have hterm : 0 < (B.upper i₀ - B.lower i₀) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr (B.lower_lt_upper i₀))
  exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, hterm⟩

/-- Any two points in `closedBoxSet B` lie at Euclidean distance at most `boxDiag B`. -/
theorem dist_le_boxDiag_of_mem_closedBoxSet {B : BoxIntegral.Box (Fin n)}
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBoxSet B) (hy : y ∈ closedBoxSet B) :
    dist x y ≤ boxDiag B := by
  rw [EuclideanSpace.dist_eq, boxDiag_def]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Real.dist_eq]
  have hsub : |x i - y i| ≤ B.upper i - B.lower i := by
    rw [abs_le]
    constructor <;> linarith [(hx i).1, (hx i).2, (hy i).1, (hy i).2]
  have hnonneg : 0 ≤ B.upper i - B.lower i := sub_nonneg.mpr (B.lower_le_upper i)
  exact pow_le_pow_left₀ (abs_nonneg _) hsub 2

/-- The Euclidean distance between `lowerVec B` and `upperVec B` equals `boxDiag B`. -/
theorem dist_lowerVec_upperVec (B : BoxIntegral.Box (Fin n)) :
    dist (lowerVec B) (upperVec B) = boxDiag B := by
  rw [EuclideanSpace.dist_eq, boxDiag_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lowerVec_apply, upperVec_apply, Real.dist_eq, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (B.lower_le_upper i))]

/-- The metric diameter of `closedBoxSet B` equals `boxDiag B`. -/
theorem diam_closedBoxSet_eq (B : BoxIntegral.Box (Fin n)) :
    Metric.diam (closedBoxSet B) = boxDiag B := by
  refine le_antisymm
    (Metric.diam_le_of_forall_dist_le (boxDiag_nonneg B)
      fun x hx y hy ↦ dist_le_boxDiag_of_mem_closedBoxSet hx hy) ?_
  rw [← dist_lowerVec_upperVec B]
  exact Metric.dist_le_diam_of_mem (isBounded_closedBoxSet B)
    (lowerVec_mem_closedBoxSet B) (upperVec_mem_closedBoxSet B)

end ClosedBoxes

/-! ### 3. Finite Box Coverings and Coordinate Bisection Subdivision -/

section Subdivision

variable {n : ℕ}

/-- Union of the closed boxes in a finite covering `C`. -/
def coveringUnion (C : Finset (BoxIntegral.Box (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ B ∈ C, closedBoxSet B

/-- Definitional characterization of `coveringUnion`. -/
theorem coveringUnion_def (C : Finset (BoxIntegral.Box (Fin n))) :
    coveringUnion C = ⋃ B ∈ C, closedBoxSet B :=
  rfl

/-- Membership characterization for `coveringUnion`. -/
@[simp, grind =]
theorem mem_coveringUnion_iff {C : Finset (BoxIntegral.Box (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ coveringUnion C ↔ ∃ B ∈ C, x ∈ closedBoxSet B := by
  simp only [coveringUnion_def, Set.mem_iUnion, exists_prop]

/-- `coveringUnion C` is closed for any finite box covering `C`. -/
theorem isClosed_coveringUnion (C : Finset (BoxIntegral.Box (Fin n))) :
    IsClosed (coveringUnion C) :=
  C.finite_toSet.isClosed_biUnion fun B _ ↦ isClosed_closedBoxSet B

/-- `coveringUnion C` is compact for any finite box covering `C`. -/
theorem isCompact_coveringUnion (C : Finset (BoxIntegral.Box (Fin n))) :
    IsCompact (coveringUnion C) :=
  C.finite_toSet.isCompact_biUnion fun B _ ↦ isCompact_closedBoxSet B

/-- Monotonicity of `coveringUnion` under `Finset` inclusion. -/
theorem coveringUnion_mono {C₁ C₂ : Finset (BoxIntegral.Box (Fin n))} (h : C₁ ⊆ C₂) :
    coveringUnion C₁ ⊆ coveringUnion C₂ :=
  fun _ hx ↦ let ⟨B, hB, hxB⟩ := mem_coveringUnion_iff.mp hx
    mem_coveringUnion_iff.mpr ⟨B, h hB, hxB⟩

/-- Diameter `d(C) = max_{B ∈ C} diam(B)` of a finite box covering `C` (defaulting to `0`). -/
def coveringDiam (C : Finset (BoxIntegral.Box (Fin n))) : ℝ :=
  if h : C.Nonempty then
    (C.image fun B ↦ Metric.diam (closedBoxSet B)).max' (h.image _)
  else
    0

/-- Definitional characterization of `coveringDiam`. -/
theorem coveringDiam_def (C : Finset (BoxIntegral.Box (Fin n))) :
    coveringDiam C = if h : C.Nonempty then
      (C.image fun B ↦ Metric.diam (closedBoxSet B)).max' (h.image _) else 0 :=
  rfl

/-- Evaluation of `coveringDiam` on a nonempty finite box covering. -/
@[simp]
theorem coveringDiam_of_nonempty {C : Finset (BoxIntegral.Box (Fin n))} (hC : C.Nonempty) :
    coveringDiam C = (C.image fun B ↦ Metric.diam (closedBoxSet B)).max' (hC.image _) := by
  rw [coveringDiam_def]
  split_ifs
  rfl

/-- `coveringDiam C` is always nonnegative. -/
theorem coveringDiam_nonneg (C : Finset (BoxIntegral.Box (Fin n))) : 0 ≤ coveringDiam C := by
  classical
  by_cases hC : C.Nonempty
  · rw [coveringDiam_of_nonempty hC]
    obtain ⟨B, hB⟩ := hC
    exact le_trans Metric.diam_nonneg
      (Finset.le_max' (C.image fun B ↦ Metric.diam (closedBoxSet B)) _
        (Finset.mem_image_of_mem _ hB))
  · simp [coveringDiam_def, hC]

/-- Every cell `B ∈ C` has Euclidean diameter at most `coveringDiam C`. -/
theorem diam_le_coveringDiam {C : Finset (BoxIntegral.Box (Fin n))}
    {B : BoxIntegral.Box (Fin n)} (hB : B ∈ C) :
    Metric.diam (closedBoxSet B) ≤ coveringDiam C := by
  classical
  have hC : C.Nonempty := ⟨B, hB⟩
  rw [coveringDiam_of_nonempty hC]
  exact Finset.le_max' (C.image fun B ↦ Metric.diam (closedBoxSet B)) _
    (Finset.mem_image_of_mem _ hB)

/-- Every nonempty finite box covering contains a cell attaining `coveringDiam C`. -/
theorem exists_mem_coveringDiam_eq {C : Finset (BoxIntegral.Box (Fin n))} (hC : C.Nonempty) :
    ∃ B ∈ C, Metric.diam (closedBoxSet B) = coveringDiam C := by
  rw [coveringDiam_of_nonempty hC]
  obtain ⟨B, hB, hmax⟩ :=
    Finset.mem_image.mp (Finset.max'_mem _ (hC.image fun B ↦ Metric.diam (closedBoxSet B)))
  exact ⟨B, hB, hmax⟩

/-- Lower half-box obtained by bisecting `B` along coordinate `i₀`. -/
def bisectBoxLower (B : BoxIntegral.Box (Fin n)) (i₀ : Fin n) : BoxIntegral.Box (Fin n) where
  lower := B.lower
  upper := Function.update B.upper i₀ ((B.lower i₀ + B.upper i₀) / 2)
  lower_lt_upper i := by
    by_cases hi : i = i₀
    · subst hi
      simp only [Function.update_self]
      linarith [B.lower_lt_upper i]
    · simp only [Function.update_of_ne hi]
      exact B.lower_lt_upper i

/-- Upper half-box obtained by bisecting `B` along coordinate `i₀`. -/
def bisectBoxUpper (B : BoxIntegral.Box (Fin n)) (i₀ : Fin n) : BoxIntegral.Box (Fin n) where
  lower := Function.update B.lower i₀ ((B.lower i₀ + B.upper i₀) / 2)
  upper := B.upper
  lower_lt_upper i := by
    by_cases hi : i = i₀
    · subst hi
      simp only [Function.update_self]
      linarith [B.lower_lt_upper i]
    · simp only [Function.update_of_ne hi]
      exact B.lower_lt_upper i

@[simp]
theorem bisectBoxLower_lower (B : BoxIntegral.Box (Fin n)) (i₀ : Fin n) :
    (bisectBoxLower B i₀).lower = B.lower :=
  rfl

@[simp]
theorem bisectBoxLower_upper (B : BoxIntegral.Box (Fin n)) (i₀ : Fin n) :
    (bisectBoxLower B i₀).upper =
      Function.update B.upper i₀ ((B.lower i₀ + B.upper i₀) / 2) :=
  rfl

@[simp]
theorem bisectBoxUpper_lower (B : BoxIntegral.Box (Fin n)) (i₀ : Fin n) :
    (bisectBoxUpper B i₀).lower =
      Function.update B.lower i₀ ((B.lower i₀ + B.upper i₀) / 2) :=
  rfl

@[simp]
theorem bisectBoxUpper_upper (B : BoxIntegral.Box (Fin n)) (i₀ : Fin n) :
    (bisectBoxUpper B i₀).upper = B.upper :=
  rfl

/-- Bisecting a box `B` along coordinate `i₀` preserves its closed point set:
`closedBoxSet (bisectBoxLower B i₀) ∪ closedBoxSet (bisectBoxUpper B i₀) = closedBoxSet B`. -/
theorem closedBoxSet_bisectBoxLower_union_upper (B : BoxIntegral.Box (Fin n)) (i₀ : Fin n) :
    closedBoxSet (bisectBoxLower B i₀) ∪ closedBoxSet (bisectBoxUpper B i₀) = closedBoxSet B := by
  ext x
  simp only [Set.mem_union, mem_closedBoxSet_iff]
  constructor
  · rintro (hx | hx) <;> intro i
    · by_cases hi : i = i₀
      · subst hi
        have hxi := hx i
        simp only [bisectBoxLower_lower, bisectBoxLower_upper, Function.update_self] at hxi
        exact ⟨hxi.1, by linarith [B.lower_le_upper i]⟩
      · have hxi := hx i
        simpa [bisectBoxLower_lower, bisectBoxLower_upper, hi] using hxi
    · by_cases hi : i = i₀
      · subst hi
        have hxi := hx i
        simp only [bisectBoxUpper_lower, bisectBoxUpper_upper, Function.update_self] at hxi
        exact ⟨by linarith [B.lower_le_upper i], hxi.2⟩
      · have hxi := hx i
        simpa [bisectBoxUpper_lower, bisectBoxUpper_upper, hi] using hxi
  · intro hx
    by_cases hmid : x i₀ ≤ (B.lower i₀ + B.upper i₀) / 2
    · left
      intro i
      by_cases hi : i = i₀
      · subst hi
        simp only [bisectBoxLower_lower, bisectBoxLower_upper, Function.update_self]
        exact ⟨(hx i).1, hmid⟩
      · simpa [bisectBoxLower_lower, bisectBoxLower_upper, hi] using hx i
    · right
      intro i
      by_cases hi : i = i₀
      · subst hi
        simp only [bisectBoxUpper_lower, bisectBoxUpper_upper, Function.update_self]
        exact ⟨le_of_not_ge hmid, (hx i).2⟩
      · simpa [bisectBoxUpper_lower, bisectBoxUpper_upper, hi] using hx i

private lemma boxDiag_bisect_lt_aux (B : BoxIntegral.Box (Fin n)) (i₀ : Fin n)
    {B' : BoxIntegral.Box (Fin n)}
    (hside₀ : B'.upper i₀ - B'.lower i₀ = (B.upper i₀ - B.lower i₀) / 2)
    (hsiden : ∀ i ≠ i₀, B'.upper i - B'.lower i = B.upper i - B.lower i) :
    boxDiag B' < boxDiag B := by
  rw [boxDiag_def, boxDiag_def]
  refine Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · by_cases hi : i = i₀
    · subst hi
      rw [hside₀]
      have hpos : 0 < B.upper i - B.lower i := sub_pos.mpr (B.lower_lt_upper i)
      nlinarith
    · rw [hsiden i hi]
  · rw [hside₀]
    have hpos : 0 < B.upper i₀ - B.lower i₀ := sub_pos.mpr (B.lower_lt_upper i₀)
    nlinarith

/-- Bisecting a box `B` along coordinate `i₀` strictly decreases the Euclidean diameter of the
lower half-box. -/
theorem diam_bisectBoxLower_lt (B : BoxIntegral.Box (Fin n)) (i₀ : Fin n) :
    Metric.diam (closedBoxSet (bisectBoxLower B i₀)) < Metric.diam (closedBoxSet B) := by
  rw [diam_closedBoxSet_eq, diam_closedBoxSet_eq]
  refine boxDiag_bisect_lt_aux B i₀ ?_ fun i hi ↦ ?_
  · simp only [bisectBoxLower_lower, bisectBoxLower_upper, Function.update_self]
    ring
  · simp only [bisectBoxLower_lower, bisectBoxLower_upper, Function.update_of_ne hi]

/-- Bisecting a box `B` along coordinate `i₀` strictly decreases the Euclidean diameter of the
upper half-box. -/
theorem diam_bisectBoxUpper_lt (B : BoxIntegral.Box (Fin n)) (i₀ : Fin n) :
    Metric.diam (closedBoxSet (bisectBoxUpper B i₀)) < Metric.diam (closedBoxSet B) := by
  rw [diam_closedBoxSet_eq, diam_closedBoxSet_eq]
  refine boxDiag_bisect_lt_aux B i₀ ?_ fun i hi ↦ ?_
  · simp only [bisectBoxUpper_lower, bisectBoxUpper_upper, Function.update_self]
    ring
  · simp only [bisectBoxUpper_lower, bisectBoxUpper_upper, Function.update_of_ne hi]

/-- Standard uniform subdivision step: bisects every cell in `C` along coordinate `i₀`. -/
def subdivideCovering (C : Finset (BoxIntegral.Box (Fin n))) (i₀ : Fin n) :
    Finset (BoxIntegral.Box (Fin n)) := by
  classical
  exact C.biUnion fun B ↦ {bisectBoxLower B i₀, bisectBoxUpper B i₀}

/-- Definitional characterization of `subdivideCovering`. -/
theorem subdivideCovering_def (C : Finset (BoxIntegral.Box (Fin n))) (i₀ : Fin n) :
    subdivideCovering C i₀ = by
      classical
      exact C.biUnion fun B ↦ {bisectBoxLower B i₀, bisectBoxUpper B i₀} :=
  rfl

/-- Membership characterization for `subdivideCovering`. -/
@[simp, grind =]
theorem mem_subdivideCovering_iff {C : Finset (BoxIntegral.Box (Fin n))} {i₀ : Fin n}
    {B' : BoxIntegral.Box (Fin n)} :
    B' ∈ subdivideCovering C i₀ ↔
      ∃ B ∈ C, B' = bisectBoxLower B i₀ ∨ B' = bisectBoxUpper B i₀ := by
  classical
  simp [subdivideCovering]

/-- Subdividing a nonempty box covering yields a nonempty box covering. -/
theorem nonempty_subdivideCovering {C : Finset (BoxIntegral.Box (Fin n))} (hC : C.Nonempty)
    (i₀ : Fin n) : (subdivideCovering C i₀).Nonempty := by
  obtain ⟨B, hB⟩ := hC
  exact ⟨bisectBoxLower B i₀, mem_subdivideCovering_iff.mpr ⟨B, hB, .inl rfl⟩⟩

/-- Uniform subdivision preserves the covered subset of `EuclideanSpace ℝ (Fin n)`:
`⋃_{B ∈ subdivide(C)} B = ⋃_{B ∈ C} B`. -/
theorem coveringUnion_subdivideCovering (C : Finset (BoxIntegral.Box (Fin n))) (i₀ : Fin n) :
    coveringUnion (subdivideCovering C i₀) = coveringUnion C := by
  ext x
  simp only [mem_coveringUnion_iff, mem_subdivideCovering_iff]
  constructor
  · rintro ⟨B', ⟨B, hB, rfl | rfl⟩, hx⟩
    · refine ⟨B, hB, ?_⟩
      rw [← closedBoxSet_bisectBoxLower_union_upper B i₀]
      exact Set.mem_union_left _ hx
    · refine ⟨B, hB, ?_⟩
      rw [← closedBoxSet_bisectBoxLower_union_upper B i₀]
      exact Set.mem_union_right _ hx
  · rintro ⟨B, hB, hx⟩
    rw [← closedBoxSet_bisectBoxLower_union_upper B i₀] at hx
    rcases hx with hx | hx
    · exact ⟨bisectBoxLower B i₀, ⟨B, hB, .inl rfl⟩, hx⟩
    · exact ⟨bisectBoxUpper B i₀, ⟨B, hB, .inr rfl⟩, hx⟩

/-- Subdividing `C` at most doubles the number of cells: `|subdivide(C)| ≤ 2 |C|`. -/
theorem card_subdivideCovering_le (C : Finset (BoxIntegral.Box (Fin n))) (i₀ : Fin n) :
    (subdivideCovering C i₀).card ≤ 2 * C.card := by
  classical
  calc
    (subdivideCovering C i₀).card
      ≤ ∑ B ∈ C, ({bisectBoxLower B i₀, bisectBoxUpper B i₀} :
          Finset (BoxIntegral.Box (Fin n))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _B ∈ C, 2 := Finset.sum_le_sum fun B _ ↦ Finset.card_le_two
    _ = 2 * C.card := by simp [mul_comm]

/-- Subdividing a nonempty covering `C` along coordinate `i₀` strictly reduces the covering
diameter: `d(subdivide(C)) < d(C)`. -/
theorem coveringDiam_subdivideCovering_lt {C : Finset (BoxIntegral.Box (Fin n))} (hC : C.Nonempty)
    (i₀ : Fin n) :
    coveringDiam (subdivideCovering C i₀) < coveringDiam C := by
  obtain ⟨B', hB', hmax⟩ := exists_mem_coveringDiam_eq (nonempty_subdivideCovering hC i₀)
  rw [← hmax]
  rcases mem_subdivideCovering_iff.mp hB' with ⟨B, hB, rfl | rfl⟩
  · exact (diam_bisectBoxLower_lt B i₀).trans_le (diam_le_coveringDiam hB)
  · exact (diam_bisectBoxUpper_lt B i₀).trans_le (diam_le_coveringDiam hB)

/-- Iterative cyclic coordinate bisection starting from `C₀` (for `0 < n`). -/
def cyclicSubdivide (hn : 0 < n) (C₀ : Finset (BoxIntegral.Box (Fin n))) :
    ℕ → Finset (BoxIntegral.Box (Fin n))
  | 0 => C₀
  | k + 1 => subdivideCovering (cyclicSubdivide hn C₀ k) ⟨k % n, Nat.mod_lt k hn⟩

/-- At iteration `0`, `cyclicSubdivide` equals `C₀`. -/
@[simp]
theorem cyclicSubdivide_zero (hn : 0 < n) (C₀ : Finset (BoxIntegral.Box (Fin n))) :
    cyclicSubdivide hn C₀ 0 = C₀ :=
  rfl

/-- At iteration `k + 1`, `cyclicSubdivide` bisects along coordinate `k mod n`. -/
@[simp]
theorem cyclicSubdivide_succ (hn : 0 < n) (C₀ : Finset (BoxIntegral.Box (Fin n))) (k : ℕ) :
    cyclicSubdivide hn C₀ (k + 1) =
      subdivideCovering (cyclicSubdivide hn C₀ k) ⟨k % n, Nat.mod_lt k hn⟩ :=
  rfl

/-- `cyclicSubdivide` preserves nonemptiness across all iterations. -/
theorem nonempty_cyclicSubdivide (hn : 0 < n) {C₀ : Finset (BoxIntegral.Box (Fin n))}
    (hC₀ : C₀.Nonempty) (k : ℕ) : (cyclicSubdivide hn C₀ k).Nonempty := by
  induction k with
  | zero => exact hC₀
  | succ k ih => exact nonempty_subdivideCovering ih _

/-- Every iteration of `cyclicSubdivide` covers the exact same set as `C₀`. -/
theorem coveringUnion_cyclicSubdivide (hn : 0 < n) (C₀ : Finset (BoxIntegral.Box (Fin n)))
    (k : ℕ) :
    coveringUnion (cyclicSubdivide hn C₀ k) = coveringUnion C₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [cyclicSubdivide_succ, coveringUnion_subdivideCovering, ih]

private lemma coveringDiam_subdivideCovering_le (C : Finset (BoxIntegral.Box (Fin n)))
    (i₀ : Fin n) :
    coveringDiam (subdivideCovering C i₀) ≤ coveringDiam C := by
  by_cases hC : C.Nonempty
  · exact (coveringDiam_subdivideCovering_lt hC i₀).le
  · have hnot : ¬ (subdivideCovering C i₀).Nonempty := by
      rintro ⟨B', hB'⟩
      rcases mem_subdivideCovering_iff.mp hB' with ⟨B, hB, _⟩
      exact hC ⟨B, hB⟩
    simp [coveringDiam_def, hC, hnot]

/-- The covering diameter along `cyclicSubdivide` is antitone in the iteration step `k`. -/
theorem coveringDiam_cyclicSubdivide_antitone (hn : 0 < n)
    (C₀ : Finset (BoxIntegral.Box (Fin n))) :
    Antitone (fun k ↦ coveringDiam (cyclicSubdivide hn C₀ k)) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [cyclicSubdivide_succ]
    exact coveringDiam_subdivideCovering_le _ _

private lemma side_length_subdivide_chain (C₀ : Finset (BoxIntegral.Box (Fin n)))
    (coord : ℕ → Fin n) (m t : ℕ) :
    ∀ B' ∈ Nat.rec (motive := fun _ ↦ Finset (BoxIntegral.Box (Fin n)))
        C₀ (fun k C ↦ subdivideCovering C (coord k)) (m + t),
      ∃ B ∈ Nat.rec (motive := fun _ ↦ Finset (BoxIntegral.Box (Fin n)))
          C₀ (fun k C ↦ subdivideCovering C (coord k)) m,
        ∀ j : Fin n, B'.upper j - B'.lower j =
          (B.upper j - B.lower j) /
            2 ^ ((Finset.range t).filter fun r ↦ coord (m + r) = j).card := by
  induction t with
  | zero =>
    intro B' hB'
    exact ⟨B', hB', fun j ↦ by simp⟩
  | succ t ih =>
    intro B'' hB''
    change B'' ∈ subdivideCovering
      (Nat.rec (motive := fun _ ↦ Finset (BoxIntegral.Box (Fin n)))
        C₀ (fun k C ↦ subdivideCovering C (coord k)) (m + t)) (coord (m + t)) at hB''
    rcases mem_subdivideCovering_iff.mp hB'' with ⟨B', hB', rfl | rfl⟩
    · obtain ⟨B, hB, hlen⟩ := ih B' hB'
      refine ⟨B, hB, fun j ↦ ?_⟩
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hj : coord (m + t) = j
      · subst hj
        split_ifs <;> try exact absurd rfl ‹_›
        rw [Finset.card_insert_of_notMem (by simp), pow_succ]
        have hstep : (bisectBoxLower B' (coord (m + t))).upper (coord (m + t)) -
            (bisectBoxLower B' (coord (m + t))).lower (coord (m + t)) =
            (B'.upper (coord (m + t)) - B'.lower (coord (m + t))) / 2 := by
          simp only [bisectBoxLower_lower, bisectBoxLower_upper, Function.update_self]
          ring
        rw [hstep, hlen (coord (m + t)), div_div]
      · split_ifs
        have hstep : (bisectBoxLower B' (coord (m + t))).upper j -
            (bisectBoxLower B' (coord (m + t))).lower j = B'.upper j - B'.lower j := by
          simp only [bisectBoxLower_lower, bisectBoxLower_upper,
            Function.update_of_ne (Ne.symm hj)]
        rw [hstep, hlen j]
    · obtain ⟨B, hB, hlen⟩ := ih B' hB'
      refine ⟨B, hB, fun j ↦ ?_⟩
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hj : coord (m + t) = j
      · subst hj
        split_ifs <;> try exact absurd rfl ‹_›
        rw [Finset.card_insert_of_notMem (by simp), pow_succ]
        have hstep : (bisectBoxUpper B' (coord (m + t))).upper (coord (m + t)) -
            (bisectBoxUpper B' (coord (m + t))).lower (coord (m + t)) =
            (B'.upper (coord (m + t)) - B'.lower (coord (m + t))) / 2 := by
          simp only [bisectBoxUpper_lower, bisectBoxUpper_upper, Function.update_self]
          ring
        rw [hstep, hlen (coord (m + t)), div_div]
      · split_ifs
        have hstep : (bisectBoxUpper B' (coord (m + t))).upper j -
            (bisectBoxUpper B' (coord (m + t))).lower j = B'.upper j - B'.lower j := by
          simp only [bisectBoxUpper_lower, bisectBoxUpper_upper,
            Function.update_of_ne (Ne.symm hj)]
        rw [hstep, hlen j]

private lemma not_nonempty_cyclicSubdivide (hn : 0 < n)
    {C₀ : Finset (BoxIntegral.Box (Fin n))} (hC₀ : ¬ C₀.Nonempty) (k : ℕ) :
    ¬ (cyclicSubdivide hn C₀ k).Nonempty := by
  induction k with
  | zero => exact hC₀
  | succ k ih =>
    rintro ⟨B, hB⟩
    rw [cyclicSubdivide_succ] at hB
    rcases mem_subdivideCovering_iff.mp hB with ⟨B₀, hB₀, _⟩
    exact ih ⟨B₀, hB₀⟩

private lemma coveringDiam_cyclicSubdivide_cycle_le (hn : 0 < n)
    (C₀ : Finset (BoxIntegral.Box (Fin n))) (m : ℕ) :
    coveringDiam (cyclicSubdivide hn C₀ (m + n)) ≤ coveringDiam (cyclicSubdivide hn C₀ m) / 2 := by
  by_cases hC₀ : C₀.Nonempty
  · have hmn_ne : (cyclicSubdivide hn C₀ (m + n)).Nonempty :=
      nonempty_cyclicSubdivide hn hC₀ (m + n)
    obtain ⟨B', hB', hmax⟩ := exists_mem_coveringDiam_eq hmn_ne
    rw [← hmax]
    let coord : ℕ → Fin n := fun k ↦ ⟨k % n, Nat.mod_lt k hn⟩
    have hrec_eq : ∀ k, cyclicSubdivide hn C₀ k =
        Nat.rec (motive := fun _ ↦ Finset (BoxIntegral.Box (Fin n)))
          C₀ (fun s C ↦ subdivideCovering C (coord s)) k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [cyclicSubdivide_succ, ih]
    rw [hrec_eq (m + n)] at hB'
    obtain ⟨B, hB, hlen⟩ := side_length_subdivide_chain C₀ coord m n B' hB'
    rw [← hrec_eq m] at hB
    have hle_half : Metric.diam (closedBoxSet B') ≤ Metric.diam (closedBoxSet B) / 2 := by
      rw [diam_closedBoxSet_eq, diam_closedBoxSet_eq, boxDiag_def, boxDiag_def]
      have hhalf_eq : √(∑ j : Fin n, (B.upper j - B.lower j) ^ 2) / 2 =
          √(∑ j : Fin n, ((B.upper j - B.lower j) / 2) ^ 2) := by
        have h2 : (2 : ℝ) = √(2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        conv_lhs =>
          rw [h2, ← Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hhalf_eq]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [hlen j]
      have hcnt_pos : 1 ≤ ((Finset.range n).filter fun r ↦ coord (m + r) = j).card := by
        let r : ℕ := (j.val + n - m % n) % n
        have hr_lt : r < n := Nat.mod_lt _ hn
        have hr_mod : (m + r) % n = j.val := by
          have h1 : m % n < n := Nat.mod_lt m hn
          have h2 : m % n + (j.val + n - m % n) = j.val + n := by omega
          calc
            (m + (j.val + n - m % n) % n) % n
              = ((j.val + n - m % n) % n + m) % n := by rw [Nat.add_comm]
            _ = (j.val + n - m % n + m) % n := Nat.mod_add_mod _ _ _
            _ = (m + (j.val + n - m % n)) % n := by rw [Nat.add_comm]
            _ = (m % n + (j.val + n - m % n)) % n := (Nat.mod_add_mod _ _ _).symm
            _ = (j.val + n) % n := by rw [h2]
            _ = j.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        have hr_mem : r ∈ (Finset.range n).filter fun r ↦ coord (m + r) = j := by
          rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨hr_lt, Fin.ext hr_mod⟩
        exact Finset.card_pos.mpr ⟨r, hr_mem⟩
      have hpow_ge : (2 : ℝ) ≤ 2 ^ ((Finset.range n).filter fun r ↦ coord (m + r) = j).card := by
        calc
          (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ ((Finset.range n).filter fun r ↦ coord (m + r) = j).card :=
            pow_le_pow_right₀ (by norm_num) hcnt_pos
      have hnonneg : 0 ≤ B.upper j - B.lower j := sub_nonneg.mpr (B.lower_le_upper j)
      have hdiv_le : (B.upper j - B.lower j) /
          2 ^ ((Finset.range n).filter fun r ↦ coord (m + r) = j).card ≤
          (B.upper j - B.lower j) / 2 :=
        div_le_div_of_nonneg_left hnonneg (by norm_num) hpow_ge
      exact pow_le_pow_left₀ (div_nonneg hnonneg (by positivity)) hdiv_le 2
    exact hle_half.trans (div_le_div_of_nonneg_right (diam_le_coveringDiam hB) (by norm_num))
  · have h1 : ¬ (cyclicSubdivide hn C₀ m).Nonempty := not_nonempty_cyclicSubdivide hn hC₀ m
    have h2 : ¬ (cyclicSubdivide hn C₀ (m + n)).Nonempty :=
      not_nonempty_cyclicSubdivide hn hC₀ (m + n)
    simp [coveringDiam_def, h1, h2]

/-- Under cyclic coordinate bisection, the covering diameter `d_k = coveringDiam (C_k)` converges
to `0` as `k → ∞`. -/
theorem tendsto_coveringDiam_cyclicSubdivide (hn : 0 < n)
    (C₀ : Finset (BoxIntegral.Box (Fin n))) :
    Tendsto (fun k ↦ coveringDiam (cyclicSubdivide hn C₀ k)) atTop (𝓝 0) := by
  have hblocks : ∀ q : ℕ,
      coveringDiam (cyclicSubdivide hn C₀ (q * n)) ≤ coveringDiam C₀ * (1 / 2 : ℝ) ^ q := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, pow_succ]
      calc
        coveringDiam (cyclicSubdivide hn C₀ (q * n + n))
          ≤ coveringDiam (cyclicSubdivide hn C₀ (q * n)) / 2 :=
            coveringDiam_cyclicSubdivide_cycle_le hn C₀ (q * n)
        _ ≤ (coveringDiam C₀ * (1 / 2 : ℝ) ^ q) / 2 :=
            div_le_div_of_nonneg_right ih (by norm_num)
        _ = coveringDiam C₀ * ((1 / 2 : ℝ) ^ q * (1 / 2)) := by ring
  have hupper : Tendsto (fun k : ℕ ↦ coveringDiam C₀ * (1 / 2 : ℝ) ^ (k / n)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun q : ℕ ↦ coveringDiam C₀ * (1 / 2 : ℝ) ^ q) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (coveringDiam C₀)
    have hdiv : Tendsto (fun k : ℕ ↦ k / n) atTop atTop :=
      Nat.tendsto_div_const_atTop hn.ne'
    exact hpow.comp hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun k ↦ coveringDiam_nonneg _) (fun k ↦ ?_)
  have hle_k : (k / n) * n ≤ k := Nat.div_mul_le_self k n
  exact (coveringDiam_cyclicSubdivide_antitone hn C₀ hle_k).trans (hblocks (k / n))

end Subdivision

end Papers.arxiv_2202_06111
