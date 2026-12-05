module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaclav Skala, "Algorithm for Finding an
   Exact Maximum Distance in E2 with Oexp(N) Complexity: Analysis and Experimental Results",
   arXiv:2209.01543, https://arxiv.org/abs/2209.01543, DOI: https://doi.org/10.1063/1.4826047.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2209_01543.Defs
public import Papers.arxiv_2209_01543.Geometry

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 2: Skala's Exact Maximum Distance Algorithm and Correctness

This module defines Skala's space-subdivision exact maximum distance algorithm (Algorithm 2,
`arXiv:2209.01543`, Section 4, lines 130–230) together with its exact `distance_2` evaluation
counter, proves its exactness (`fastMaxDistPts_eq_diam` and `fastMaxDist_eq_diam`), proves the
`O(N)` deterministic preprocessing bound and `O(N²)` worst-case bound, and includes concrete
non-degenerate witnesses.

Note on repairs documented in `README.md` (`## Formalization Notes`):
1. In Step 3 (`paper.md`, line 203), `d_M` is preserved as a genuine point-pair squared distance
   lower bound while per-region opposite-corner maxima are tracked separately to extract `XX_i`
   (matching the inline comment `# update the maximum distance d_i for the region i #`).
2. In Step 6 (`paper.md`, line 157), the neighbor-skip check uses the symmetric threshold
   `B.neighborThresholdSq = max(a, b)² + (min(a, b) / 2)²` so both horizontal and vertical
   adjacent quadrant pairs are sound for arbitrary aspect ratios `a, b ≥ 0`.

## Main definitions

- `Papers.arxiv_2209_01543.extremeIndices`, `initialDistSq`, `reduceRegion`, `initialRegion`,
  `regionExtremes`, `afterStep4DistSq`, `Step5State`, `runStep5`: Steps 1–5 of Algorithm 2.
- `Papers.arxiv_2209_01543.fastMaxDistSqPts`, `fastMaxDistPts`, `fastMaxDist`: Steps 6–7 of
  Algorithm 2 on indexed families and finite point sets.
- `Papers.arxiv_2209_01543.fastMaxDistComparisons`, `fastMaxDistPreprocComparisons`:
  exact total and preprocessing `distance_2` evaluation counts.
- `Papers.arxiv_2209_01543.initialSurvivors`: indices surviving Step 3 pruning.

## Main results

- `Papers.arxiv_2209_01543.initialDistSq_ge_max_side_sq`: `d₀ ≥ max(a, b)` (Step 1d).
- `Papers.arxiv_2209_01543.fastMaxDistPts_eq_diam` and `fastMaxDist_eq_diam`: Algorithm 2
  computes `Metric.diam` exactly for every finite planar point set.
- `Papers.arxiv_2209_01543.fastMaxDistPreprocComparisons_isBigO_linear`: Steps 1–4 use `O(N)`
  distance evaluations.
- `Papers.arxiv_2209_01543.fastMaxDistComparisons_isBigO_sq`: worst-case `O(N²)` bound.
- `Papers.arxiv_2209_01543.fastMaxDistComparisons_le_linear_add_pairs`: deterministic bound
  `fastMaxDistComparisons pts ≤ 11 * N + 72 + |Ω_rem| * (|Ω_rem| - 1) / 2`.
-/

namespace Papers.arxiv_2209_01543

public section

/-! ### Algorithm 2 Definitions (Section 4, lines 130–230) -/

/-- Step 1 (a–c): indices of the up to 12 extreme points of `pts` — 4 axis-extreme points plus
4 corner-maximum and 4 corner-minimum points relative to the tight AABB
(`paper.md`, Section 4, lines 134–136). -/
public noncomputable def extremeIndices {N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin 2)) : Finset (Fin N) :=
  let B := AABB.ofPts hN pts
  let axisPts : Finset (Fin N) :=
    {argminFin hN (fun i ↦ pts i 0), argmaxFin hN (fun i ↦ pts i 0),
     argminFin hN (fun i ↦ pts i 1), argmaxFin hN (fun i ↦ pts i 1)}
  let cornerMax : Finset (Fin N) :=
    Finset.univ.image fun q : Quadrant ↦
      argmaxFin hN (fun i ↦ distSq (pts i) (B.quadrantCorner q))
  let cornerMin : Finset (Fin N) :=
    Finset.univ.image fun q : Quadrant ↦
      argminFin hN (fun i ↦ distSq (pts i) (B.quadrantCorner q))
  axisPts ∪ cornerMax ∪ cornerMin

public lemma mem_extremeIndices_iff {N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin 2)) (idx : Fin N) :
    idx ∈ extremeIndices hN pts ↔
      idx = argminFin hN (fun i ↦ pts i 0) ∨
      idx = argmaxFin hN (fun i ↦ pts i 0) ∨
      idx = argminFin hN (fun i ↦ pts i 1) ∨
      idx = argmaxFin hN (fun i ↦ pts i 1) ∨
      (∃ q : Quadrant,
        idx = argmaxFin hN (fun i ↦ distSq (pts i) ((AABB.ofPts hN pts).quadrantCorner q))) ∨
      (∃ q : Quadrant,
        idx = argminFin hN (fun i ↦ distSq (pts i) ((AABB.ofPts hN pts).quadrantCorner q))) := by
  simp only [extremeIndices, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and, eq_comm (a := idx)]
  tauto

public lemma extremeIndices_card_le {N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (extremeIndices hN pts).card ≤ 12 := by
  unfold extremeIndices
  have h1 : ({argminFin hN (fun i ↦ pts i 0), argmaxFin hN (fun i ↦ pts i 0),
      argminFin hN (fun i ↦ pts i 1), argmaxFin hN (fun i ↦ pts i 1)} : Finset (Fin N)).card
      ≤ 4 := by
    refine le_trans (Finset.card_insert_le _ _) ?_
    refine le_trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1) ?_
    simp
  have h2 : (Finset.univ.image fun q : Quadrant ↦
      argmaxFin hN (fun i ↦ distSq (pts i) ((AABB.ofPts hN pts).quadrantCorner q))).card ≤ 4 :=
    le_trans Finset.card_image_le (by decide)
  have h3 : (Finset.univ.image fun q : Quadrant ↦
      argminFin hN (fun i ↦ distSq (pts i) ((AABB.ofPts hN pts).quadrantCorner q))).card ≤ 4 :=
    le_trans Finset.card_image_le (by decide)
  calc
    _ ≤ _ + _ := Finset.card_union_le _ _
    _ ≤ (_ + _) + _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ (4 + 4) + 4 := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    _ = 12 := rfl

/-- Step 2: initial squared distance lower bound `d_M` among the extreme points `Q`
(`paper.md`, lines 137, 192). -/
public noncomputable def initialDistSq {N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let Q := extremeIndices hN pts
  sDistSqPts pts Q Q

public lemma initialDistSq_eq {N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin 2)) :
    initialDistSq hN pts = sDistSqPts pts (extremeIndices hN pts) (extremeIndices hN pts) := by
  rfl

public lemma initialDistSq_nonneg {N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin 2)) : 0 ≤ initialDistSq hN pts :=
  sDistSqPts_nonneg pts _ _

public lemma distSq_le_initialDistSq {N : ℕ} {hN : 0 < N}
    {pts : Fin N → EuclideanSpace ℝ (Fin 2)} {i j : Fin N}
    (hi : i ∈ extremeIndices hN pts) (hj : j ∈ extremeIndices hN pts) :
    distSq (pts i) (pts j) ≤ initialDistSq hN pts :=
  distSq_le_sDistSqPts hi hj

/-- `REDUCE(Ω_q, dSq)`: retain points in `R` whose squared distance to the opposite AABB corner of
quadrant `q` is at least `dSq` (`paper.md`, lines 201, 211). -/
public noncomputable def reduceRegion {N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin 2))
    (B : AABB 2) (q : Quadrant) (dSq : ℝ) (R : Finset (Fin N)) : Finset (Fin N) :=
  R.filter fun i ↦ dSq ≤ distSq (pts i) (B.quadrantOppositeCorner q)

public lemma mem_reduceRegion_iff {N : ℕ} {pts : Fin N → EuclideanSpace ℝ (Fin 2)}
    {B : AABB 2} {q : Quadrant} {dSq : ℝ} {R : Finset (Fin N)} {i : Fin N} :
    i ∈ reduceRegion pts B q dSq R ↔
      i ∈ R ∧ dSq ≤ distSq (pts i) (B.quadrantOppositeCorner q) := by
  simp only [reduceRegion, Finset.mem_filter]

public lemma reduceRegion_subset {N : ℕ} {pts : Fin N → EuclideanSpace ℝ (Fin 2)}
    {B : AABB 2} {q : Quadrant} {dSq : ℝ} {R : Finset (Fin N)} :
    reduceRegion pts B q dSq R ⊆ R :=
  Finset.filter_subset _ _

/-- Step 3: points assigned to quadrant `q` surviving the initial pruning bound `d₀`
(`paper.md`, lines 196–206). -/
public noncomputable def initialRegion {N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin 2)) (q : Quadrant) : Finset (Fin N) :=
  let B := AABB.ofPts hN pts
  let d₀ := initialDistSq hN pts
  reduceRegion pts B q d₀ (Finset.univ.filter fun i ↦ B.quadrantOf (pts i) = q)

public lemma mem_initialRegion_iff {N : ℕ} {hN : 0 < N}
    {pts : Fin N → EuclideanSpace ℝ (Fin 2)} {q : Quadrant} {i : Fin N} :
    i ∈ initialRegion hN pts q ↔
      (AABB.ofPts hN pts).quadrantOf (pts i) = q ∧
      initialDistSq hN pts ≤ distSq (pts i) ((AABB.ofPts hN pts).quadrantOppositeCorner q) := by
  simp only [initialRegion, mem_reduceRegion_iff, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Step 3 extreme-point set `XX`: up to 4 per-region extreme points maximizing opposite-corner
distance in each nonempty region `Ω_q` (`paper.md`, lines 203–204, 207–209). -/
public noncomputable def regionExtremes {N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin 2)) : Finset (Fin N) :=
  let B := AABB.ofPts hN pts
  Finset.univ.biUnion fun q : Quadrant ↦
    match argmaxIn (initialRegion hN pts q)
        (fun i ↦ distSq (pts i) (B.quadrantOppositeCorner q)) with
    | none => ∅
    | some idx => {idx}

public lemma mem_regionExtremes_iff {N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin 2)) (idx : Fin N) :
    idx ∈ regionExtremes hN pts ↔
      ∃ q : Quadrant,
        argmaxIn (initialRegion hN pts q)
          (fun i ↦ distSq (pts i) ((AABB.ofPts hN pts).quadrantOppositeCorner q)) = some idx := by
  simp only [regionExtremes, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, hq⟩
    cases h : argmaxIn (initialRegion hN pts q)
        (fun i ↦ distSq (pts i) ((AABB.ofPts hN pts).quadrantOppositeCorner q)) with
    | none => rw [h] at hq; simp at hq
    | some b =>
      rw [h] at hq
      simp only [Finset.mem_singleton] at hq
      exact ⟨q, hq ▸ h⟩
  · rintro ⟨q, hq⟩
    exact ⟨q, by rw [hq]; simp⟩

public lemma regionExtremes_card_le {N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (regionExtremes hN pts).card ≤ 4 := by
  unfold regionExtremes
  refine le_trans Finset.card_biUnion_le ?_
  have hle : ∀ q ∈ (Finset.univ : Finset Quadrant),
      (match argmaxIn (initialRegion hN pts q)
          (fun i ↦ distSq (pts i) ((AABB.ofPts hN pts).quadrantOppositeCorner q)) with
        | none => (∅ : Finset (Fin N))
        | some idx => {idx}).card ≤ 1 := by
    intro q _
    cases argmaxIn (initialRegion hN pts q)
        (fun i ↦ distSq (pts i) ((AABB.ofPts hN pts).quadrantOppositeCorner q)) <;> simp
  exact le_trans (Finset.sum_le_sum hle) (by decide)

/-- Step 4: updated squared distance bound after pairwise comparisons among `XX`
(`paper.md`, lines 207–209). -/
public noncomputable def afterStep4DistSq {N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let XX := regionExtremes hN pts
  max (initialDistSq hN pts) (sDistSqPts pts XX XX)

public lemma afterStep4DistSq_eq {N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin 2)) :
    afterStep4DistSq hN pts =
      max (initialDistSq hN pts)
        (sDistSqPts pts (regionExtremes hN pts) (regionExtremes hN pts)) := by rfl

/-- Intermediate state produced by Step 5 (diagonal region reduction and comparison) of
Algorithm 2 (`paper.md`, lines 210–216). -/
public structure Step5State (N : ℕ) where
  /-- Reduced region `Ω₁` after `d₁`. -/
  omega1 : Finset (Fin N)
  /-- Reduced region `Ω₃` after `d₁`. -/
  omega3 : Finset (Fin N)
  /-- Squared distance lower bound after comparing `(Ω₁, Ω₃)`. -/
  distSqAfter13 : ℝ
  /-- Reduced region `Ω₂` after `distSqAfter13`. -/
  omega2 : Finset (Fin N)
  /-- Reduced region `Ω₄` after `distSqAfter13`. -/
  omega4 : Finset (Fin N)
  /-- Squared distance lower bound after comparing `(Ω₂, Ω₄)`. -/
  distSqAfter24 : ℝ

/-- Step 5 of Algorithm 2: reduce and compare diagonal regions `(Ω₁, Ω₃)` and then `(Ω₂, Ω₄)`
(`paper.md`, lines 210–216). -/
public noncomputable def runStep5 {N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin 2)) : Step5State N :=
  let B := AABB.ofPts hN pts
  let d₁ := afterStep4DistSq hN pts
  let r1 := reduceRegion pts B .q1 d₁ (initialRegion hN pts .q1)
  let r3 := reduceRegion pts B .q3 d₁ (initialRegion hN pts .q3)
  let d₂ := max d₁ (sDistSqPts pts r1 r3)
  let r2 := reduceRegion pts B .q2 d₂ (initialRegion hN pts .q2)
  let r4 := reduceRegion pts B .q4 d₂ (initialRegion hN pts .q4)
  let d₃ := max d₂ (sDistSqPts pts r2 r4)
  ⟨r1, r3, d₂, r2, r4, d₃⟩

public lemma runStep5_omega1_eq {N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (runStep5 hN pts).omega1 =
      reduceRegion pts (AABB.ofPts hN pts) .q1 (afterStep4DistSq hN pts)
        (initialRegion hN pts .q1) := by rfl

public lemma runStep5_omega3_eq {N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (runStep5 hN pts).omega3 =
      reduceRegion pts (AABB.ofPts hN pts) .q3 (afterStep4DistSq hN pts)
        (initialRegion hN pts .q3) := by rfl

public lemma runStep5_distSqAfter13_eq {N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (runStep5 hN pts).distSqAfter13 =
      max (afterStep4DistSq hN pts)
        (sDistSqPts pts (runStep5 hN pts).omega1 (runStep5 hN pts).omega3) := by rfl

public lemma runStep5_omega2_eq {N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (runStep5 hN pts).omega2 =
      reduceRegion pts (AABB.ofPts hN pts) .q2 (runStep5 hN pts).distSqAfter13
        (initialRegion hN pts .q2) := by rfl

public lemma runStep5_omega4_eq {N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (runStep5 hN pts).omega4 =
      reduceRegion pts (AABB.ofPts hN pts) .q4 (runStep5 hN pts).distSqAfter13
        (initialRegion hN pts .q4) := by rfl

public lemma runStep5_distSqAfter24_eq {N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (runStep5 hN pts).distSqAfter24 =
      max (runStep5 hN pts).distSqAfter13
        (sDistSqPts pts (runStep5 hN pts).omega2 (runStep5 hN pts).omega4) := by rfl

/-- Step 6 + 7 (squared distance) of Algorithm 2: if `d₃ ≤ dd²` (symmetric threshold), reduce all
four regions and compare all four adjacent region pairs; otherwise return `d₃`
(`paper.md`, lines 165–171, 218–227). -/
public noncomputable def fastMaxDistSqPts {N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if hN : 0 < N then
    let B := AABB.ofPts hN pts
    let st := runStep5 hN pts
    let d₃ := st.distSqAfter24
    if d₃ ≤ B.neighborThresholdSq then
      let r1 := reduceRegion pts B .q1 d₃ st.omega1
      let r2 := reduceRegion pts B .q2 d₃ st.omega2
      let r3 := reduceRegion pts B .q3 d₃ st.omega3
      let r4 := reduceRegion pts B .q4 d₃ st.omega4
      max d₃ (max (max (sDistSqPts pts r1 r2) (sDistSqPts pts r2 r3))
                  (max (sDistSqPts pts r3 r4) (sDistSqPts pts r4 r1)))
    else
      d₃
  else
    0

/-- Step 7 of Algorithm 2: exact maximum Euclidean distance of `pts : Fin N → ℝ²`
(`paper.md`, line 227). -/
public noncomputable def fastMaxDistPts {N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (fastMaxDistSqPts pts)

/-- Algorithm 2 lifted to an arbitrary finite point set `S : Finset (EuclideanSpace ℝ (Fin 2))`. -/
public noncomputable def fastMaxDist (S : Finset (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  fastMaxDistPts (fun i : Fin S.card ↦ (S.equivFin.symm i).1)

/-- The set of point indices surviving the initial Step 3 pruning threshold `d₀`. -/
public noncomputable def initialSurvivors {N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin 2)) : Finset (Fin N) :=
  let B := AABB.ofPts hN pts
  let d₀ := initialDistSq hN pts
  Finset.univ.filter fun i ↦ d₀ ≤ distSq (pts i) (B.oppositeCorner (B.orthantSign (pts i)))

public lemma mem_initialSurvivors_iff {N : ℕ} {hN : 0 < N}
    {pts : Fin N → EuclideanSpace ℝ (Fin 2)} {i : Fin N} :
    i ∈ initialSurvivors hN pts ↔
      initialDistSq hN pts ≤
        distSq (pts i) ((AABB.ofPts hN pts).oppositeCorner
          ((AABB.ofPts hN pts).orthantSign (pts i))) := by
  simp only [initialSurvivors, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Exact number of `distance_2` evaluations performed during preprocessing (Steps 1–4) of
Algorithm 2 (`paper.md`, Section 4, lines 132–140, 189–209). -/
public noncomputable def fastMaxDistPreprocComparisons {N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin 2)) : ℕ :=
  if hN : 0 < N then
    let Q := extremeIndices hN pts
    let XX := regionExtremes hN pts
    8 * N + Q.card * (Q.card - 1) / 2 + N + XX.card * (XX.card - 1) / 2
  else
    0

/-- Exact total count of `distance_2` evaluations performed across Steps 1–6 of Algorithm 2:
Steps 1–4 preprocessing, Step 5 `REDUCE` scans + diagonal `S_Dist` pairs, and (when `d₃ ≤ dd²`)
Step 6 `REDUCE` scans + all four adjacent `S_Dist` pairs. -/
public noncomputable def fastMaxDistComparisons {N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin 2)) : ℕ :=
  if hN : 0 < N then
    let B := AABB.ofPts hN pts
    let st := runStep5 hN pts
    let d₃ := st.distSqAfter24
    let step5Reduce :=
      (initialRegion hN pts .q1).card + (initialRegion hN pts .q3).card +
      (initialRegion hN pts .q2).card + (initialRegion hN pts .q4).card
    let step5Pairs :=
      st.omega1.card * st.omega3.card + st.omega2.card * st.omega4.card
    let step6 :=
      if d₃ ≤ B.neighborThresholdSq then
        let r1 := reduceRegion pts B .q1 d₃ st.omega1
        let r2 := reduceRegion pts B .q2 d₃ st.omega2
        let r3 := reduceRegion pts B .q3 d₃ st.omega3
        let r4 := reduceRegion pts B .q4 d₃ st.omega4
        (st.omega1.card + st.omega2.card + st.omega3.card + st.omega4.card) +
          (r1.card * r2.card + r2.card * r3.card +
            r3.card * r4.card + r4.card * r1.card)
      else
        0
    fastMaxDistPreprocComparisons pts + step5Reduce + step5Pairs + step6
  else
    0

public lemma fastMaxDistPreprocComparisons_eq_of_pos {N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin 2)) :
    fastMaxDistPreprocComparisons pts =
      8 * N + (extremeIndices hN pts).card * ((extremeIndices hN pts).card - 1) / 2 +
        N + (regionExtremes hN pts).card * ((regionExtremes hN pts).card - 1) / 2 := by
  simp only [fastMaxDistPreprocComparisons, hN, ↓reduceDIte]

public lemma fastMaxDistComparisons_eq_of_pos {N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin 2)) :
    fastMaxDistComparisons pts =
      fastMaxDistPreprocComparisons pts +
        ((initialRegion hN pts .q1).card + (initialRegion hN pts .q3).card +
          (initialRegion hN pts .q2).card + (initialRegion hN pts .q4).card) +
        ((runStep5 hN pts).omega1.card * (runStep5 hN pts).omega3.card +
          (runStep5 hN pts).omega2.card * (runStep5 hN pts).omega4.card) +
        if (runStep5 hN pts).distSqAfter24 ≤ (AABB.ofPts hN pts).neighborThresholdSq then
          ((runStep5 hN pts).omega1.card + (runStep5 hN pts).omega2.card +
            (runStep5 hN pts).omega3.card + (runStep5 hN pts).omega4.card) +
            ((reduceRegion pts (AABB.ofPts hN pts) .q1 (runStep5 hN pts).distSqAfter24
                (runStep5 hN pts).omega1).card *
              (reduceRegion pts (AABB.ofPts hN pts) .q2 (runStep5 hN pts).distSqAfter24
                (runStep5 hN pts).omega2).card +
             (reduceRegion pts (AABB.ofPts hN pts) .q2 (runStep5 hN pts).distSqAfter24
                (runStep5 hN pts).omega2).card *
              (reduceRegion pts (AABB.ofPts hN pts) .q3 (runStep5 hN pts).distSqAfter24
                (runStep5 hN pts).omega3).card +
             (reduceRegion pts (AABB.ofPts hN pts) .q3 (runStep5 hN pts).distSqAfter24
                (runStep5 hN pts).omega3).card *
              (reduceRegion pts (AABB.ofPts hN pts) .q4 (runStep5 hN pts).distSqAfter24
                (runStep5 hN pts).omega4).card +
             (reduceRegion pts (AABB.ofPts hN pts) .q4 (runStep5 hN pts).distSqAfter24
                (runStep5 hN pts).omega4).card *
              (reduceRegion pts (AABB.ofPts hN pts) .q1 (runStep5 hN pts).distSqAfter24
                (runStep5 hN pts).omega1).card)
        else 0 := by
  simp only [fastMaxDistComparisons, hN, ↓reduceDIte]

public lemma fastMaxDistComparisons_zero (pts : Fin 0 → EuclideanSpace ℝ (Fin 2)) :
    fastMaxDistComparisons pts = 0 := by
  simp [fastMaxDistComparisons]

/-! ### Exactness of Algorithm 2 (Section 4) -/

/-- **Step 1d Lower Bound** (`paper.md`, Section 4, line 137): the initial extreme-point distance
satisfies `max(a, b)² ≤ initialDistSq hN pts` (hence `d₀ ≥ max(a, b)`). -/
public theorem initialDistSq_ge_max_side_sq {N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin 2)) :
    max ((AABB.ofPts hN pts).side 0) ((AABB.ofPts hN pts).side 1) ^ 2 ≤
      initialDistSq hN pts := by
  set B := AABB.ofPts hN pts
  have h0 : B.side 0 ^ 2 ≤ initialDistSq hN pts := by
    let imin := argminFin hN (fun i ↦ pts i 0)
    let imax := argmaxFin hN (fun i ↦ pts i 0)
    have hmin_mem : imin ∈ extremeIndices hN pts := (mem_extremeIndices_iff hN pts imin).mpr
      (Or.inl rfl)
    have hmax_mem : imax ∈ extremeIndices hN pts := (mem_extremeIndices_iff hN pts imax).mpr
      (Or.inr (Or.inl rfl))
    have hside : B.side 0 = pts imax 0 - pts imin 0 := by
      rw [AABB.side_eq_sub, AABB.ofPts_lo_eq_argmin, AABB.ofPts_hi_eq_argmax]
    calc
      B.side 0 ^ 2 = (pts imax 0 - pts imin 0) ^ 2 := by rw [hside]
      _ ≤ (pts imax 0 - pts imin 0) ^ 2 + (pts imax 1 - pts imin 1) ^ 2 := by
        nlinarith [sq_nonneg (pts imax 1 - pts imin 1)]
      _ = distSq (pts imax) (pts imin) := (distSq_fin2 _ _).symm
      _ ≤ initialDistSq hN pts := distSq_le_initialDistSq hmax_mem hmin_mem
  have h1 : B.side 1 ^ 2 ≤ initialDistSq hN pts := by
    let imin := argminFin hN (fun i ↦ pts i 1)
    let imax := argmaxFin hN (fun i ↦ pts i 1)
    have hmin_mem : imin ∈ extremeIndices hN pts := (mem_extremeIndices_iff hN pts imin).mpr
      (Or.inr (Or.inr (Or.inl rfl)))
    have hmax_mem : imax ∈ extremeIndices hN pts := (mem_extremeIndices_iff hN pts imax).mpr
      (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have hside : B.side 1 = pts imax 1 - pts imin 1 := by
      rw [AABB.side_eq_sub, AABB.ofPts_lo_eq_argmin, AABB.ofPts_hi_eq_argmax]
    calc
      B.side 1 ^ 2 = (pts imax 1 - pts imin 1) ^ 2 := by rw [hside]
      _ ≤ (pts imax 0 - pts imin 0) ^ 2 + (pts imax 1 - pts imin 1) ^ 2 := by
        nlinarith [sq_nonneg (pts imax 0 - pts imin 0)]
      _ = distSq (pts imax) (pts imin) := (distSq_fin2 _ _).symm
      _ ≤ initialDistSq hN pts := distSq_le_initialDistSq hmax_mem hmin_mem
  rcases le_total (B.side 0) (B.side 1) with hab | hba
  · rw [max_eq_right hab]; exact h1
  · rw [max_eq_left hba]; exact h0

/-- Corner-min lower bound: `initialDistSq` is at least the squared distance between the closest
points to any two AABB corners `q₁, q₂` (used in the expected `O(N)` complexity proof). -/
public lemma distSq_cornerMin_le_initialDistSq {N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin 2)) (q₁ q₂ : Quadrant) :
    let B := AABB.ofPts hN pts
    let i₁ := argminFin hN (fun i ↦ distSq (pts i) (B.quadrantCorner q₁))
    let i₂ := argminFin hN (fun i ↦ distSq (pts i) (B.quadrantCorner q₂))
    distSq (pts i₁) (pts i₂) ≤ initialDistSq hN pts := by
  intro B i₁ i₂
  have h1 : i₁ ∈ extremeIndices hN pts :=
    (mem_extremeIndices_iff hN pts i₁).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q₁, rfl⟩)))))
  have h2 : i₂ ∈ extremeIndices hN pts :=
    (mem_extremeIndices_iff hN pts i₂).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q₂, rfl⟩)))))
  exact distSq_le_initialDistSq h1 h2

private lemma fastMaxDistSqPts_le_diam_sq {N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin 2)) :
    fastMaxDistSqPts pts ≤ Metric.diam (Set.range pts) ^ 2 := by
  have hdiam_sq : 0 ≤ Metric.diam (Set.range pts) ^ 2 := sq_nonneg _
  have hall : ∀ A B : Finset (Fin N), sDistSqPts pts A B ≤ Metric.diam (Set.range pts) ^ 2 := by
    intro A B
    rw [sDistSqPts_le_iff hdiam_sq]
    intro i _ j _
    rw [distSq_le_iff_le_sqrt Metric.diam_nonneg]
    exact Metric.dist_le_diam_of_mem (Set.finite_range pts).isBounded ⟨i, rfl⟩ ⟨j, rfl⟩
  unfold fastMaxDistSqPts
  split_ifs with hN
  · dsimp only
    have hd0 : initialDistSq hN pts ≤ Metric.diam (Set.range pts) ^ 2 := hall _ _
    have hd1 : afterStep4DistSq hN pts ≤ Metric.diam (Set.range pts) ^ 2 :=
      max_le hd0 (hall _ _)
    have hd2 : (runStep5 hN pts).distSqAfter13 ≤ Metric.diam (Set.range pts) ^ 2 :=
      max_le hd1 (hall _ _)
    have hd3 : (runStep5 hN pts).distSqAfter24 ≤ Metric.diam (Set.range pts) ^ 2 :=
      max_le hd2 (hall _ _)
    split_ifs
    · exact max_le hd3 (max_le (max_le (hall _ _) (hall _ _)) (max_le (hall _ _) (hall _ _)))
    · exact hd3
  · exact hdiam_sq

private lemma distSq_le_of_not_mem_filter {N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin 2)) {i j : Fin N} {q : Quadrant} {d : ℝ}
    (hq : (AABB.ofPts hN pts).quadrantOf (pts i) = q)
    (hnot : ¬ d ≤ distSq (pts i) ((AABB.ofPts hN pts).quadrantOppositeCorner q)) :
    distSq (pts i) (pts j) ≤ d := by
  set B := AABB.ofPts hN pts
  have hle := B.distSq_le_oppositeCorner_of_mem_box
    (AABB.pts_mem_box_ofPts hN pts i) (AABB.pts_mem_box_ofPts hN pts j)
  rw [← B.quadrantOf_oppositeCorner, hq] at hle
  linarith [not_le.mp hnot]

private lemma distSq_le_step5_of_opposite {N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin 2)) {i j : Fin N}
    (hopp : (AABB.ofPts hN pts).quadrantOf (pts i) =
      ((AABB.ofPts hN pts).quadrantOf (pts j)).opposite) :
    distSq (pts i) (pts j) ≤ (runStep5 hN pts).distSqAfter24 := by
  set B := AABB.ofPts hN pts
  set d₀ := initialDistSq hN pts
  set d₁ := afterStep4DistSq hN pts
  set st := runStep5 hN pts
  have hd01 : d₀ ≤ d₁ := le_max_left _ _
  have hd12 : d₁ ≤ st.distSqAfter13 := le_max_left _ _
  have hd23 : st.distSqAfter13 ≤ st.distSqAfter24 := le_max_left _ _
  have hpair : ∀ (a b : Fin N) (q₁ q₂ : Quadrant) (r₁ r₂ : Finset (Fin N)) (d : ℝ) (D : ℝ),
      d₀ ≤ d → d ≤ D →
      r₁ = reduceRegion pts B q₁ d (initialRegion hN pts q₁) →
      r₂ = reduceRegion pts B q₂ d (initialRegion hN pts q₂) →
      sDistSqPts pts r₁ r₂ ≤ D →
      B.quadrantOf (pts a) = q₁ → B.quadrantOf (pts b) = q₂ →
      distSq (pts a) (pts b) ≤ D := by
    intro a b q₁ q₂ r₁ r₂ d D hd0d hdD hr₁ hr₂ hsD hqa hqb
    by_cases ha : d ≤ distSq (pts a) (B.quadrantOppositeCorner q₁)
    · by_cases hb : d ≤ distSq (pts b) (B.quadrantOppositeCorner q₂)
      · have ha_r : a ∈ r₁ := by
          rw [hr₁, mem_reduceRegion_iff, mem_initialRegion_iff]
          exact ⟨⟨hqa, le_trans hd0d ha⟩, ha⟩
        have hb_r : b ∈ r₂ := by
          rw [hr₂, mem_reduceRegion_iff, mem_initialRegion_iff]
          exact ⟨⟨hqb, le_trans hd0d hb⟩, hb⟩
        exact le_trans (distSq_le_sDistSqPts ha_r hb_r) hsD
      · rw [distSq_comm]
        exact le_trans (distSq_le_of_not_mem_filter hN pts hqb hb) hdD
    · exact le_trans (distSq_le_of_not_mem_filter hN pts hqa ha) hdD
  cases hqj : B.quadrantOf (pts j) with
  | q1 =>
    rw [hqj, Quadrant.opposite_q1] at hopp
    rw [distSq_comm]
    exact le_trans
      (hpair j i .q1 .q3 st.omega1 st.omega3 d₁ st.distSqAfter13 hd01 hd12 rfl rfl
        (le_max_right _ _) hqj hopp)
      hd23
  | q3 =>
    rw [hqj, Quadrant.opposite_q3] at hopp
    exact le_trans
      (hpair i j .q1 .q3 st.omega1 st.omega3 d₁ st.distSqAfter13 hd01 hd12 rfl rfl
        (le_max_right _ _) hopp hqj)
      hd23
  | q2 =>
    rw [hqj, Quadrant.opposite_q2] at hopp
    rw [distSq_comm]
    exact hpair j i .q2 .q4 st.omega2 st.omega4 st.distSqAfter13 st.distSqAfter24
      (le_trans hd01 hd12) hd23 rfl rfl (le_max_right _ _) hqj hopp
  | q4 =>
    rw [hqj, Quadrant.opposite_q4] at hopp
    exact hpair i j .q2 .q4 st.omega2 st.omega4 st.distSqAfter13 st.distSqAfter24
      (le_trans hd01 hd12) hd23 rfl rfl (le_max_right _ _) hopp hqj

private lemma distSq_le_fastMaxDistSqPts {N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin 2))
    (i j : Fin N) : distSq (pts i) (pts j) ≤ fastMaxDistSqPts pts := by
  have hN : 0 < N := Fin.pos i
  set B := AABB.ofPts hN pts
  set d₀ := initialDistSq hN pts
  set d₁ := afterStep4DistSq hN pts
  set st := runStep5 hN pts
  set d₃ := st.distSqAfter24
  have hd01 : d₀ ≤ d₁ := le_max_left _ _
  have hd12 : d₁ ≤ st.distSqAfter13 := le_max_left _ _
  have hd23 : st.distSqAfter13 ≤ d₃ := le_max_left _ _
  have hd03 : d₀ ≤ d₃ := le_trans (le_trans hd01 hd12) hd23
  have hd3_le_out : d₃ ≤ fastMaxDistSqPts pts := by
    simp only [fastMaxDistSqPts, hN, ↓reduceDIte]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  by_cases hsame : B.quadrantOf (pts i) = B.quadrantOf (pts j)
  · calc
      distSq (pts i) (pts j)
          ≤ max (B.side 0) (B.side 1) ^ 2 :=
        B.same_quadrant_distSq_le_max_side_sq (AABB.pts_mem_box_ofPts hN pts i)
          (AABB.pts_mem_box_ofPts hN pts j) hsame
      _ ≤ d₀ := initialDistSq_ge_max_side_sq hN pts
      _ ≤ d₃ := hd03
      _ ≤ fastMaxDistSqPts pts := hd3_le_out
  · by_cases hopp : B.quadrantOf (pts i) = (B.quadrantOf (pts j)).opposite
    · exact le_trans (distSq_le_step5_of_opposite hN pts hopp) hd3_le_out
    · simp only [fastMaxDistSqPts, hN, ↓reduceDIte]
      split_ifs with hdd
      · set r1 := reduceRegion pts B .q1 d₃ st.omega1
        set r2 := reduceRegion pts B .q2 d₃ st.omega2
        set r3 := reduceRegion pts B .q3 d₃ st.omega3
        set r4 := reduceRegion pts B .q4 d₃ st.omega4
        set out := max d₃ (max (max (sDistSqPts pts r1 r2) (sDistSqPts pts r2 r3))
                               (max (sDistSqPts pts r3 r4) (sDistSqPts pts r4 r1)))
        have hmem_r1 : ∀ idx : Fin N, B.quadrantOf (pts idx) = .q1 →
            d₃ ≤ distSq (pts idx) (B.quadrantOppositeCorner .q1) → idx ∈ r1 := by
          intro idx hq hd
          simp only [r1, st, runStep5, mem_reduceRegion_iff, mem_initialRegion_iff]
          exact ⟨⟨⟨hq, le_trans hd03 hd⟩, le_trans (le_trans hd12 hd23) hd⟩, hd⟩
        have hmem_r2 : ∀ idx : Fin N, B.quadrantOf (pts idx) = .q2 →
            d₃ ≤ distSq (pts idx) (B.quadrantOppositeCorner .q2) → idx ∈ r2 := by
          intro idx hq hd
          simp only [r2, st, runStep5, mem_reduceRegion_iff, mem_initialRegion_iff]
          exact ⟨⟨⟨hq, le_trans hd03 hd⟩, le_trans hd23 hd⟩, hd⟩
        have hmem_r3 : ∀ idx : Fin N, B.quadrantOf (pts idx) = .q3 →
            d₃ ≤ distSq (pts idx) (B.quadrantOppositeCorner .q3) → idx ∈ r3 := by
          intro idx hq hd
          simp only [r3, st, runStep5, mem_reduceRegion_iff, mem_initialRegion_iff]
          exact ⟨⟨⟨hq, le_trans hd03 hd⟩, le_trans (le_trans hd12 hd23) hd⟩, hd⟩
        have hmem_r4 : ∀ idx : Fin N, B.quadrantOf (pts idx) = .q4 →
            d₃ ≤ distSq (pts idx) (B.quadrantOppositeCorner .q4) → idx ∈ r4 := by
          intro idx hq hd
          simp only [r4, st, runStep5, mem_reduceRegion_iff, mem_initialRegion_iff]
          exact ⟨⟨⟨hq, le_trans hd03 hd⟩, le_trans hd23 hd⟩, hd⟩
        have hadj : ∀ (a b : Fin N) (q₁ q₂ : Quadrant) (ra rb : Finset (Fin N)),
            (∀ idx, B.quadrantOf (pts idx) = q₁ →
              d₃ ≤ distSq (pts idx) (B.quadrantOppositeCorner q₁) → idx ∈ ra) →
            (∀ idx, B.quadrantOf (pts idx) = q₂ →
              d₃ ≤ distSq (pts idx) (B.quadrantOppositeCorner q₂) → idx ∈ rb) →
            sDistSqPts pts ra rb ≤ out →
            B.quadrantOf (pts a) = q₁ → B.quadrantOf (pts b) = q₂ →
            distSq (pts a) (pts b) ≤ out := by
          intro a b q₁ q₂ ra rb hra hrb hle hqa hqb
          by_cases ha : d₃ ≤ distSq (pts a) (B.quadrantOppositeCorner q₁)
          · by_cases hb : d₃ ≤ distSq (pts b) (B.quadrantOppositeCorner q₂)
            · exact le_trans (distSq_le_sDistSqPts (hra a hqa ha) (hrb b hqb hb)) hle
            · rw [distSq_comm]
              exact le_trans (distSq_le_of_not_mem_filter hN pts hqb hb) (le_max_left _ _)
          · exact le_trans (distSq_le_of_not_mem_filter hN pts hqa ha) (le_max_left _ _)
        have h12 : sDistSqPts pts r1 r2 ≤ out :=
          le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
        have h23 : sDistSqPts pts r2 r3 ≤ out :=
          le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
        have h34 : sDistSqPts pts r3 r4 ≤ out :=
          le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
        have h41 : sDistSqPts pts r4 r1 ≤ out :=
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
        cases hqi : B.quadrantOf (pts i) <;> cases hqj : B.quadrantOf (pts j) <;>
          rw [hqi, hqj] at hsame hopp
        · exact False.elim (hsame rfl)
        · exact hadj i j .q1 .q2 r1 r2 hmem_r1 hmem_r2 h12 hqi hqj
        · exact False.elim (hopp Quadrant.opposite_q3.symm)
        · rw [distSq_comm]
          exact hadj j i .q4 .q1 r4 r1 hmem_r4 hmem_r1 h41 hqj hqi
        · rw [distSq_comm]
          exact hadj j i .q1 .q2 r1 r2 hmem_r1 hmem_r2 h12 hqj hqi
        · exact False.elim (hsame rfl)
        · exact hadj i j .q2 .q3 r2 r3 hmem_r2 hmem_r3 h23 hqi hqj
        · exact False.elim (hopp Quadrant.opposite_q4.symm)
        · exact False.elim (hopp Quadrant.opposite_q1.symm)
        · rw [distSq_comm]
          exact hadj j i .q2 .q3 r2 r3 hmem_r2 hmem_r3 h23 hqj hqi
        · exact False.elim (hsame rfl)
        · exact hadj i j .q3 .q4 r3 r4 hmem_r3 hmem_r4 h34 hqi hqj
        · exact hadj i j .q4 .q1 r4 r1 hmem_r4 hmem_r1 h41 hqi hqj
        · exact False.elim (hopp Quadrant.opposite_q2.symm)
        · rw [distSq_comm]
          exact hadj j i .q3 .q4 r3 r4 hmem_r3 hmem_r4 h34 hqj hqi
        · exact False.elim (hsame rfl)
      · have hle := B.nonOpposite_quadrant_distSq_le_neighborThresholdSq
          (AABB.pts_mem_box_ofPts hN pts i) (AABB.pts_mem_box_ofPts hN pts j) hopp
        exact le_trans hle (le_of_lt (not_le.mp hdd))

/-- **Algorithm 2 Exactness (Indexed Family)** (`paper.md`, Section 4, Algorithm 2):
for every finite planar point family `pts : Fin N → EuclideanSpace ℝ (Fin 2)`, Algorithm 2 returns
the exact Euclidean diameter `Metric.diam (Set.range pts)`. -/
public theorem fastMaxDistPts_eq_diam {N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin 2)) :
    fastMaxDistPts pts = Metric.diam (Set.range pts) := by
  have hnonneg : 0 ≤ fastMaxDistSqPts pts := by
    unfold fastMaxDistSqPts
    split_ifs with hN
    · dsimp only
      have hd3 : 0 ≤ (runStep5 hN pts).distSqAfter24 := by
        unfold runStep5
        exact le_trans (le_trans (initialDistSq_nonneg hN pts) (le_max_left _ _))
          (le_trans (le_max_left _ _) (le_max_left _ _))
      split_ifs
      · exact le_trans hd3 (le_max_left _ _)
      · exact hd3
    · exact le_rfl
  apply le_antisymm
  · rw [fastMaxDistPts]
    calc
      Real.sqrt (fastMaxDistSqPts pts) ≤ Real.sqrt (Metric.diam (Set.range pts) ^ 2) :=
        Real.sqrt_le_sqrt (fastMaxDistSqPts_le_diam_sq pts)
      _ = Metric.diam (Set.range pts) := Real.sqrt_sq Metric.diam_nonneg
  · refine diam_range_le pts (Real.sqrt_nonneg _) fun i j ↦ ?_
    rw [fastMaxDistPts, ← distSq_le_iff_le_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hnonneg]
    exact distSq_le_fastMaxDistSqPts pts i j

/-- **Algorithm 2 Exactness (Finite Point Set)** (`paper.md`, Section 4, Algorithm 2):
for every finite subset `S : Finset (EuclideanSpace ℝ (Fin 2))`, `fastMaxDist S` equals the exact
Euclidean diameter `Metric.diam (S : Set (EuclideanSpace ℝ (Fin 2)))`. -/
public theorem fastMaxDist_eq_diam (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    fastMaxDist S = Metric.diam (S : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [fastMaxDist, fastMaxDistPts_eq_diam]
  congr 1
  ext p
  simp only [Set.mem_range, Finset.mem_coe]
  constructor
  · rintro ⟨i, rfl⟩
    exact (S.equivFin.symm i).2
  · intro hp
    exact ⟨S.equivFin ⟨p, hp⟩, by simp⟩

/-! ### Deterministic Complexity Bounds (Preprocessing `O(N)`, Survivor & Worst-Case Bounds) -/

private lemma initialRegion_disjoint {N : ℕ} {hN : 0 < N}
    {pts : Fin N → EuclideanSpace ℝ (Fin 2)} {q₁ q₂ : Quadrant} (hne : q₁ ≠ q₂) :
    Disjoint (initialRegion hN pts q₁) (initialRegion hN pts q₂) := by
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  rw [mem_initialRegion_iff] at hi₁ hi₂
  exact hne (hi₁.1.symm.trans hi₂.1)

/-- The four initial regions partition `initialSurvivors`. -/
public lemma sum_card_initialRegion_eq {N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (initialRegion hN pts .q1).card + (initialRegion hN pts .q2).card +
      (initialRegion hN pts .q3).card + (initialRegion hN pts .q4).card =
      (initialSurvivors hN pts).card := by
  have hunion :
      initialSurvivors hN pts =
        ((initialRegion hN pts .q1 ∪ initialRegion hN pts .q2) ∪
          initialRegion hN pts .q3) ∪ initialRegion hN pts .q4 := by
    ext i
    simp only [Finset.mem_union, mem_initialSurvivors_iff, mem_initialRegion_iff]
    constructor
    · intro h
      rw [← AABB.quadrantOf_oppositeCorner] at h
      cases hq : (AABB.ofPts hN pts).quadrantOf (pts i) with
      | q1 => rw [hq] at h; exact Or.inl (Or.inl (Or.inl ⟨rfl, h⟩))
      | q2 => rw [hq] at h; exact Or.inl (Or.inl (Or.inr ⟨rfl, h⟩))
      | q3 => rw [hq] at h; exact Or.inl (Or.inr ⟨rfl, h⟩)
      | q4 => rw [hq] at h; exact Or.inr ⟨rfl, h⟩
    · rintro (((⟨hq, h⟩ | ⟨hq, h⟩) | ⟨hq, h⟩) | ⟨hq, h⟩) <;>
        · rw [← AABB.quadrantOf_oppositeCorner, hq]; exact h
  rw [hunion,
    Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · exact initialRegion_disjoint (by decide)
  · simp only [Finset.disjoint_union_left]
    exact ⟨initialRegion_disjoint (by decide), initialRegion_disjoint (by decide)⟩
  · simp only [Finset.disjoint_union_left]
    exact ⟨⟨initialRegion_disjoint (by decide), initialRegion_disjoint (by decide)⟩,
      initialRegion_disjoint (by decide)⟩

/-- Deterministic linear preprocessing bound: Steps 1–4 perform at most `9 * N + 72` distance
evaluations (`paper.md`, Section 4, Step 1, line 132). -/
public theorem fastMaxDistPreprocComparisons_le {N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin 2)) :
    fastMaxDistPreprocComparisons pts ≤ 9 * N + 72 := by
  unfold fastMaxDistPreprocComparisons
  split_ifs with hN
  · dsimp only
    have hQ : (extremeIndices hN pts).card * ((extremeIndices hN pts).card - 1) / 2 ≤ 66 := by
      have hQc := extremeIndices_card_le hN pts
      have hmul := Nat.mul_le_mul hQc (Nat.sub_le_sub_right hQc 1)
      exact Nat.div_le_of_le_mul (by omega)
    have hXX : (regionExtremes hN pts).card * ((regionExtremes hN pts).card - 1) / 2 ≤ 6 := by
      have hXc := regionExtremes_card_le hN pts
      have hmul := Nat.mul_le_mul hXc (Nat.sub_le_sub_right hXc 1)
      exact Nat.div_le_of_le_mul (by omega)
    omega
  · omega

/-- **Deterministic Linear-Plus-Survivor-Pairs Bound**: the exact total comparison count of
Algorithm 2 is bounded by `11 * N + 72 + |Ω_rem| * (|Ω_rem| - 1) / 2`, where `Ω_rem` is the set
of indices surviving the Step 3 pruning threshold `d₀`. -/
public theorem fastMaxDistComparisons_le_linear_add_pairs {N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin 2)) :
    fastMaxDistComparisons pts ≤
      11 * N + 72 +
        (initialSurvivors hN pts).card * ((initialSurvivors hN pts).card - 1) / 2 := by
  rw [fastMaxDistComparisons_eq_of_pos hN pts]
  have hpre : fastMaxDistPreprocComparisons pts ≤ 9 * N + 72 :=
    fastMaxDistPreprocComparisons_le pts
  set B := AABB.ofPts hN pts
  set st := runStep5 hN pts
  set c1 := (initialRegion hN pts .q1).card
  set c2 := (initialRegion hN pts .q2).card
  set c3 := (initialRegion hN pts .q3).card
  set c4 := (initialRegion hN pts .q4).card
  have hS : c1 + c2 + c3 + c4 = (initialSurvivors hN pts).card :=
    sum_card_initialRegion_eq hN pts
  have hSN : (initialSurvivors hN pts).card ≤ N := by
    have hsub := Finset.card_le_card (Finset.subset_univ (initialSurvivors hN pts))
    simpa only [Finset.card_univ, Fintype.card_fin] using hsub
  have h1 : st.omega1.card ≤ c1 := Finset.card_le_card reduceRegion_subset
  have h2 : st.omega2.card ≤ c2 := Finset.card_le_card reduceRegion_subset
  have h3 : st.omega3.card ≤ c3 := Finset.card_le_card reduceRegion_subset
  have h4 : st.omega4.card ≤ c4 := Finset.card_le_card reduceRegion_subset
  have hcross :
      c1 * c3 + c2 * c4 + (c1 * c2 + c2 * c3 + c3 * c4 + c4 * c1) ≤
        (initialSurvivors hN pts).card * ((initialSurvivors hN pts).card - 1) / 2 := by
    rw [← hS]
    have hsq : ∀ m : ℕ, m ≤ m * m := fun m ↦ Nat.le_mul_self m
    have h2le :
        2 * (c1 * c3 + c2 * c4 + (c1 * c2 + c2 * c3 + c3 * c4 + c4 * c1)) ≤
          (c1 + c2 + c3 + c4) * ((c1 + c2 + c3 + c4) - 1) := by
      have hid :
          (c1 + c2 + c3 + c4) * (c1 + c2 + c3 + c4) =
            c1 * c1 + c2 * c2 + c3 * c3 + c4 * c4 +
              2 * (c1 * c3 + c2 * c4 + (c1 * c2 + c2 * c3 + c3 * c4 + c4 * c1)) := by
        ring
      have hge : c1 + c2 + c3 + c4 ≤ c1 * c1 + c2 * c2 + c3 * c3 + c4 * c4 :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hsq c1) (hsq c2)) (hsq c3)) (hsq c4)
      cases hm : c1 + c2 + c3 + c4 with
      | zero =>
        have hc1 : c1 = 0 := by omega
        have hc2 : c2 = 0 := by omega
        have hc3 : c3 = 0 := by omega
        have hc4 : c4 = 0 := by omega
        simp [hc1, hc2, hc3, hc4]
      | succ k =>
        rw [hm] at hid hge
        simp only [Nat.add_sub_cancel]
        have hmul : (k + 1) * k + (k + 1) = (k + 1) * (k + 1) := by ring
        omega
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by rw [mul_comm]; exact h2le)
  split_ifs
  · have hr1 : (reduceRegion pts B .q1 st.distSqAfter24 st.omega1).card ≤ c1 :=
      le_trans (Finset.card_le_card reduceRegion_subset) h1
    have hr2 : (reduceRegion pts B .q2 st.distSqAfter24 st.omega2).card ≤ c2 :=
      le_trans (Finset.card_le_card reduceRegion_subset) h2
    have hr3 : (reduceRegion pts B .q3 st.distSqAfter24 st.omega3).card ≤ c3 :=
      le_trans (Finset.card_le_card reduceRegion_subset) h3
    have hr4 : (reduceRegion pts B .q4 st.distSqAfter24 st.omega4).card ≤ c4 :=
      le_trans (Finset.card_le_card reduceRegion_subset) h4
    have hp13 := Nat.mul_le_mul h1 h3
    have hp24 := Nat.mul_le_mul h2 h4
    have hp12 := Nat.mul_le_mul hr1 hr2
    have hp23 := Nat.mul_le_mul hr2 hr3
    have hp34 := Nat.mul_le_mul hr3 hr4
    have hp41 := Nat.mul_le_mul hr4 hr1
    omega
  · have hp13 := Nat.mul_le_mul h1 h3
    have hp24 := Nat.mul_le_mul h2 h4
    omega

/-- **Worst-Case Quadratic Bound**: for every `N` and every planar configuration `pts`,
`fastMaxDistComparisons pts ≤ 11 * N + 72 + N * (N - 1) / 2`. -/
public theorem fastMaxDistComparisons_le_worstCase {N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin 2)) :
    fastMaxDistComparisons pts ≤ 11 * N + 72 + N * (N - 1) / 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [fastMaxDistComparisons_zero]
    exact Nat.zero_le _
  · have h1 := fastMaxDistComparisons_le_linear_add_pairs hN pts
    have hSN : (initialSurvivors hN pts).card ≤ N := by
      have hsub := Finset.card_le_card (Finset.subset_univ (initialSurvivors hN pts))
      simpa only [Finset.card_univ, Fintype.card_fin] using hsub
    have hpair :
        (initialSurvivors hN pts).card * ((initialSurvivors hN pts).card - 1) / 2 ≤
          N * (N - 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul hSN (Nat.sub_le_sub_right hSN 1))
    omega

/-- Asymptotic `O(N)` preprocessing complexity (`paper.md`, Section 4, Step 1, line 132). -/
public theorem fastMaxDistPreprocComparisons_isBigO_linear
    (family : (N : ℕ) → Fin N → EuclideanSpace ℝ (Fin 2)) :
    Asymptotics.IsBigO Filter.atTop
      (fun N : ℕ ↦ (fastMaxDistPreprocComparisons (family N) : ℝ))
      (fun N : ℕ ↦ (N : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨81, Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hle : fastMaxDistPreprocComparisons (family N) ≤ 9 * N + 72 :=
    fastMaxDistPreprocComparisons_le (family N)
  have hcast : (fastMaxDistPreprocComparisons (family N) : ℝ) ≤ 9 * (N : ℝ) + 72 := by
    exact_mod_cast hle
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

/-- Asymptotic `O(N²)` worst-case complexity of Algorithm 2. -/
public theorem fastMaxDistComparisons_isBigO_sq
    (family : (N : ℕ) → Fin N → EuclideanSpace ℝ (Fin 2)) :
    Asymptotics.IsBigO Filter.atTop
      (fun N : ℕ ↦ (fastMaxDistComparisons (family N) : ℝ))
      (fun N : ℕ ↦ (N : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨84, Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have hle := fastMaxDistComparisons_le_worstCase (family N)
  have hpair : N * (N - 1) / 2 ≤ N * N :=
    le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left N (Nat.sub_le N 1))
  have htot : fastMaxDistComparisons (family N) ≤ 11 * N + 72 + N * N := by omega
  have hcast : (fastMaxDistComparisons (family N) : ℝ) ≤ 11 * (N : ℝ) + 72 + (N : ℝ) ^ 2 := by
    have hc : ((fastMaxDistComparisons (family N) : ℕ) : ℝ) ≤ ((11 * N + 72 + N * N : ℕ) : ℝ) :=
      Nat.cast_le.mpr htot
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, sq] using hc
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  nlinarith

/-! ### Non-Degenerate Intended-Domain Witness -/

/-- Concrete non-degenerate planar 5-point configuration (`(0,0), (3,0), (0,4), (3,4), (1,2)`)
witnessing exactness of both Algorithm 1 and Algorithm 2 with diameter `5`, interior point
`(1, 2) ∈ Ω₀(5)`, and nontrivial AABB `[0, 3] × [0, 4]`. -/
public theorem nonvacuity_planar_five_points :
    let pts : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
      ![mkE2 0 0, mkE2 3 0, mkE2 0 4, mkE2 3 4, mkE2 1 2]
    fastMaxDistPts pts = 5 ∧ bruteForceDiam pts = 5 ∧
      mkE2 1 2 ∈ (AABB.ofPts (by decide : 0 < 5) pts).omega0 5 := by
  intro pts
  have hdiam : Metric.diam (Set.range pts) = 5 := by
    apply le_antisymm
    · refine diam_range_le pts (by norm_num) fun i j ↦ ?_
      rw [← distSq_le_iff_le_sqrt (by norm_num)]
      fin_cases i <;> fin_cases j <;>
        simp [pts, distSq_fin2] <;> norm_num
    · have h03 : dist (pts 0) (pts 3) = 5 := by
        rw [← sqrt_distSq, distSq_fin2]
        have hsq : ((pts 0) 0 - (pts 3) 0) ^ 2 + ((pts 0) 1 - (pts 3) 1) ^ 2 = 5 ^ 2 := by
          simp only [pts, Fin.isValue, Matrix.cons_val_zero, mkE2_apply_zero, mkE2_apply_one]
          norm_num
        rw [hsq, Real.sqrt_sq (by norm_num)]
      rw [← h03]
      exact Metric.dist_le_diam_of_mem (Set.finite_range pts).isBounded ⟨0, rfl⟩ ⟨3, rfl⟩
  refine ⟨by rw [fastMaxDistPts_eq_diam, hdiam], by rw [bruteForceDiam_eq_diam, hdiam], ?_⟩
  set B := AABB.ofPts (by decide : 0 < 5) pts
  have hmem : mkE2 1 2 ∈ B.box := AABB.pts_mem_box_ofPts (by decide : 0 < 5) pts 4
  rw [AABB.mem_omega0_iff]
  refine ⟨hmem, fun s ↦ ?_⟩
  have hlo0 : B.lo 0 = 0 := by
    apply le_antisymm
    · simpa [pts] using AABB.ofPts_lo_le (by decide : 0 < 5) pts 0 0
    · rw [AABB.ofPts_lo_eq_inf']
      exact Finset.le_inf' _ _ fun j _ ↦ by fin_cases j <;> simp [pts]
  have hhi0 : B.hi 0 = 3 := by
    apply le_antisymm
    · rw [AABB.ofPts_hi_eq_sup']
      exact Finset.sup'_le _ _ fun j _ ↦ by fin_cases j <;> simp [pts]
    · simpa [pts] using AABB.le_ofPts_hi (by decide : 0 < 5) pts 1 0
  have hlo1 : B.lo 1 = 0 := by
    apply le_antisymm
    · simpa [pts] using AABB.ofPts_lo_le (by decide : 0 < 5) pts 0 1
    · rw [AABB.ofPts_lo_eq_inf']
      exact Finset.le_inf' _ _ fun j _ ↦ by fin_cases j <;> simp [pts]
  have hhi1 : B.hi 1 = 4 := by
    apply le_antisymm
    · rw [AABB.ofPts_hi_eq_sup']
      exact Finset.sup'_le _ _ fun j _ ↦ by fin_cases j <;> simp [pts]; norm_num
    · simpa [pts] using AABB.le_ofPts_hi (by decide : 0 < 5) pts 2 1
  have hsq : distSq (mkE2 1 2) (B.corner s) < 5 ^ 2 := by
    rw [distSq_fin2]
    simp only [mkE2_apply_zero, mkE2_apply_one, AABB.corner_apply, hlo0, hhi0, hlo1, hhi1]
    cases s 0 <;> cases s 1 <;> norm_num
  have hlt : dist (mkE2 1 2) (B.corner s) < 5 := by
    by_contra hge
    push Not at hge
    have : 5 ^ 2 ≤ distSq (mkE2 1 2) (B.corner s) :=
      (le_distSq_iff_sqrt_le (by norm_num)).mpr hge
    linarith
  exact hlt

end

end Papers.arxiv_2209_01543
