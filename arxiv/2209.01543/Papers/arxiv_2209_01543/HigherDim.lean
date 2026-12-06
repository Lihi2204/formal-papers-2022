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
# Generalization of Algorithm 2 to `E³` and `E^k`

This module formalizes the `E³` and general `E^k` extension of Skala's exact maximum distance
algorithm (`arXiv:2209.01543`, Abstract, Section 2 line 106, Section 4 line 123, Section 6
line 295) on `EuclideanSpace ℝ (Fin k)`:

- Space subdivision into the `2^k` orthants `s : Fin k → Bool` (`Ω₁, ..., Ω₈` in `E³`,
  `Ω₁, ..., Ω_{2^k}` in `E^k`).
- `2 * k` axis-extreme points plus `2^k` corner-max and `2^k` corner-min points (`extremeIndicesK`),
  giving `O(N)` preprocessing for every fixed dimension `k`.
- Exactness (`fastMaxDistKPts_eq_diam`, `fastMaxDistK_eq_diam`, and the `E³` specialization
  `fastMaxDistE3_eq_diam`), `O(N)` preprocessing complexity
  (`fastMaxDistKPreprocComparisons_isBigO_linear`), and `O(N²)` worst-case complexity
  (`fastMaxDistKComparisons_isBigO_sq`).
- A concrete non-degenerate 7-point witness in `E³` (`nonvacuity_E3_seven_points`).
-/

namespace Papers.arxiv_2209_01543

public section

/-! ### `E^k` Algorithm 2 Definitions -/

/-- Step 1 (a–c) in `E^k`: up to `2 * k + 2 * 2^k` extreme point indices — two axis-extreme
points per coordinate plus corner-maximum and corner-minimum points for each of the `2^k`
AABB corners (`paper.md`, lines 106, 134–136, 295). -/
public noncomputable def extremeIndicesK {k N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin k)) : Finset (Fin N) :=
  let B := AABB.ofPts hN pts
  let axisMin : Finset (Fin N) :=
    Finset.univ.image fun i : Fin k ↦ argminFin hN (fun j ↦ pts j i)
  let axisMax : Finset (Fin N) :=
    Finset.univ.image fun i : Fin k ↦ argmaxFin hN (fun j ↦ pts j i)
  let cornerMax : Finset (Fin N) :=
    Finset.univ.image fun s : Fin k → Bool ↦
      argmaxFin hN (fun j ↦ distSq (pts j) (B.corner s))
  let cornerMin : Finset (Fin N) :=
    Finset.univ.image fun s : Fin k → Bool ↦
      argminFin hN (fun j ↦ distSq (pts j) (B.corner s))
  axisMin ∪ axisMax ∪ cornerMax ∪ cornerMin

public lemma extremeIndicesK_card_le {k N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin k)) :
    (extremeIndicesK hN pts).card ≤ 2 * k + 2 * 2 ^ k := by
  unfold extremeIndicesK
  set B := AABB.ofPts hN pts
  set axisMin := Finset.univ.image fun i : Fin k ↦ argminFin hN (fun j ↦ pts j i)
  set axisMax := Finset.univ.image fun i : Fin k ↦ argmaxFin hN (fun j ↦ pts j i)
  set cornerMax := Finset.univ.image fun s : Fin k → Bool ↦
    argmaxFin hN (fun j ↦ distSq (pts j) (B.corner s))
  set cornerMin := Finset.univ.image fun s : Fin k → Bool ↦
    argminFin hN (fun j ↦ distSq (pts j) (B.corner s))
  have h1 : axisMin.card ≤ k := by
    simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin k)))
  have h2 : axisMax.card ≤ k := by
    simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin k)))
  have h3 : cornerMax.card ≤ 2 ^ k := by
    simpa [Fintype.card_bool] using
      Finset.card_image_le (s := (Finset.univ : Finset (Fin k → Bool)))
  have h4 : cornerMin.card ≤ 2 ^ k := by
    simpa [Fintype.card_bool] using
      Finset.card_image_le (s := (Finset.univ : Finset (Fin k → Bool)))
  calc
    (axisMin ∪ axisMax ∪ cornerMax ∪ cornerMin).card
        ≤ (axisMin ∪ axisMax ∪ cornerMax).card + cornerMin.card := Finset.card_union_le _ _
    _ ≤ ((axisMin ∪ axisMax).card + cornerMax.card) + cornerMin.card := by
      gcongr; exact Finset.card_union_le _ _
    _ ≤ ((axisMin.card + axisMax.card) + cornerMax.card) + cornerMin.card := by
      gcongr; exact Finset.card_union_le _ _
    _ ≤ ((k + k) + 2 ^ k) + 2 ^ k := by gcongr
    _ = 2 * k + 2 * 2 ^ k := by ring

/-- Step 2 in `E^k`: initial squared distance lower bound among `extremeIndicesK`. -/
public noncomputable def initialDistSqK {k N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin k)) : ℝ :=
  let Q := extremeIndicesK hN pts
  sDistSqPts pts Q Q

public lemma initialDistSqK_nonneg {k N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin k)) : 0 ≤ initialDistSqK hN pts :=
  sDistSqPts_nonneg pts _ _

/-- Step 1d lower bound in `E^k`: every AABB side length squared is at most `initialDistSqK`. -/
public theorem AABB.side_sq_le_initialDistSqK {k N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    (AABB.ofPts hN pts).side i ^ 2 ≤ initialDistSqK hN pts := by
  set B := AABB.ofPts hN pts
  set imin := argminFin hN (fun j ↦ pts j i)
  set imax := argmaxFin hN (fun j ↦ pts j i)
  have himin : imin ∈ extremeIndicesK hN pts := by
    unfold extremeIndicesK
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have himax : imax ∈ extremeIndicesK hN pts := by
    unfold extremeIndicesK
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have hlo : pts imin i = B.lo i := AABB.ofPts_lo_eq_argmin hN pts i
  have hhi : pts imax i = B.hi i := AABB.ofPts_hi_eq_argmax hN pts i
  have hside : B.side i ^ 2 ≤ distSq (pts imin) (pts imax) := by
    rw [distSq_eq_sum]
    have hterm : B.side i ^ 2 = (pts imin i - pts imax i) ^ 2 := by
      rw [AABB.side_eq_sub, hlo, hhi]
      ring
    rw [hterm]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (pts imin j - pts imax j)) (Finset.mem_univ i)
  exact le_trans hside (distSq_le_sDistSqPts himin himax)

/-- `REDUCE(Ω_s, dSq)` in `E^k`: retain points in `R` whose squared distance to the opposite
AABB corner of orthant `s` is at least `dSq`. -/
public noncomputable def reduceOrthantK {k N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin k))
    (B : AABB k) (s : Fin k → Bool) (dSq : ℝ) (R : Finset (Fin N)) : Finset (Fin N) :=
  R.filter fun i ↦ dSq ≤ distSq (pts i) (B.oppositeCorner s)

public lemma mem_reduceOrthantK_iff {k N : ℕ} {pts : Fin N → EuclideanSpace ℝ (Fin k)}
    {B : AABB k} {s : Fin k → Bool} {dSq : ℝ} {R : Finset (Fin N)} {i : Fin N} :
    i ∈ reduceOrthantK pts B s dSq R ↔
      i ∈ R ∧ dSq ≤ distSq (pts i) (B.oppositeCorner s) := by
  simp only [reduceOrthantK, Finset.mem_filter]

/-- Step 3 in `E^k`: points in orthant `s` surviving the initial pruning bound `initialDistSqK`. -/
public noncomputable def initialOrthantK {k N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin k)) (s : Fin k → Bool) : Finset (Fin N) :=
  let B := AABB.ofPts hN pts
  let d₀ := initialDistSqK hN pts
  reduceOrthantK pts B s d₀ (Finset.univ.filter fun i ↦ B.orthantSign (pts i) = s)

public lemma mem_initialOrthantK_iff {k N : ℕ} {hN : 0 < N}
    {pts : Fin N → EuclideanSpace ℝ (Fin k)} {s : Fin k → Bool} {i : Fin N} :
    i ∈ initialOrthantK hN pts s ↔
      (AABB.ofPts hN pts).orthantSign (pts i) = s ∧
      initialDistSqK hN pts ≤ distSq (pts i) ((AABB.ofPts hN pts).oppositeCorner s) := by
  simp only [initialOrthantK, mem_reduceOrthantK_iff, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Step 3 per-orthant extreme points `XX` in `E^k` (at most `2^k` points). -/
public noncomputable def orthantExtremesK {k N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin k)) : Finset (Fin N) :=
  let B := AABB.ofPts hN pts
  Finset.univ.biUnion fun s : Fin k → Bool ↦
    match argmaxIn (initialOrthantK hN pts s)
        (fun i ↦ distSq (pts i) (B.oppositeCorner s)) with
    | none => ∅
    | some idx => {idx}

public lemma orthantExtremesK_card_le {k N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin k)) :
    (orthantExtremesK hN pts).card ≤ 2 ^ k := by
  unfold orthantExtremesK
  set B := AABB.ofPts hN pts
  calc
    (Finset.univ.biUnion fun s : Fin k → Bool ↦
      match argmaxIn (initialOrthantK hN pts s)
          (fun i ↦ distSq (pts i) (B.oppositeCorner s)) with
      | none => ∅
      | some idx => {idx}).card
        ≤ ∑ _s : Fin k → Bool, 1 := by
          refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun s _ ↦ ?_)
          cases argmaxIn (initialOrthantK hN pts s)
              (fun i ↦ distSq (pts i) (B.oppositeCorner s)) <;> simp
    _ = 2 ^ k := by
          simp [Finset.card_univ, Fintype.card_bool]

/-- Step 4 in `E^k`: updated squared distance bound from pairwise distances among
`orthantExtremesK`. -/
public noncomputable def afterStep4DistSqK {k N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin k)) : ℝ :=
  let XX := orthantExtremesK hN pts
  max (initialDistSqK hN pts) (sDistSqPts pts XX XX)

public lemma afterStep4DistSqK_nonneg {k N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin k)) : 0 ≤ afterStep4DistSqK hN pts :=
  le_trans (initialDistSqK_nonneg hN pts) (le_max_left _ _)

/-- Step 5 in `E^k`: reduce each orthant by `d₁ = afterStep4DistSqK` and compare all diagonally
opposite orthant pairs `(s, !s)`. -/
public noncomputable def afterStep5DistSqK {k N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin k)) : ℝ :=
  let B := AABB.ofPts hN pts
  let d₁ := afterStep4DistSqK hN pts
  let oppMax :=
    (Finset.univ : Finset (Fin k → Bool)).sup'
      ⟨fun _ ↦ false, Finset.mem_univ _⟩
      fun s ↦
        let r1 := reduceOrthantK pts B s d₁ (initialOrthantK hN pts s)
        let r2 := reduceOrthantK pts B (fun j ↦ !(s j)) d₁
          (initialOrthantK hN pts (fun j ↦ !(s j)))
        sDistSqPts pts r1 r2
  max d₁ oppMax

public lemma afterStep5DistSqK_nonneg {k N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin k)) : 0 ≤ afterStep5DistSqK hN pts :=
  le_trans (afterStep4DistSqK_nonneg hN pts) (le_max_left _ _)

/-- Step 6 + 7 (squared distance) in `E^k`: for every orthant pair `(s₁, s₂)` that is not
diagonally opposite and whose orthant distance bound `B.orthantPairDistSqBound s₁ s₂` exceeds
`d₅`, reduce both orthants by `d₅` and compare via `S_Dist`. Note that for `k ≤ 4` (including
`E²` and `E³`), same-orthant pairs `s₁ = s₂` always have `B.diagSq / 4 ≤ d₀ ≤ d₅` and are
automatically skipped. -/
public noncomputable def fastMaxDistKSqPts {k N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin k)) : ℝ :=
  if hN : 0 < N then
    let B := AABB.ofPts hN pts
    let d₅ := afterStep5DistSqK hN pts
    let nonOppMax :=
      (Finset.univ : Finset ((Fin k → Bool) × (Fin k → Bool))).sup'
        ⟨(fun _ ↦ false, fun _ ↦ false), Finset.mem_univ _⟩
        fun p ↦
          if p.1 ≠ (fun j ↦ !(p.2 j)) ∧ d₅ < B.orthantPairDistSqBound p.1 p.2 then
            let r1 := reduceOrthantK pts B p.1 d₅ (initialOrthantK hN pts p.1)
            let r2 := reduceOrthantK pts B p.2 d₅ (initialOrthantK hN pts p.2)
            sDistSqPts pts r1 r2
          else 0
    max d₅ nonOppMax
  else
    0

/-- Exact maximum Euclidean distance computed by the `E^k` extension of Algorithm 2. -/
public noncomputable def fastMaxDistKPts {k N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin k)) : ℝ :=
  Real.sqrt (fastMaxDistKSqPts pts)

/-- `E^k` extension of Algorithm 2 lifted to any finite point set `S : Finset (ℝ^k)`. -/
public noncomputable def fastMaxDistK {k : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin k))) : ℝ :=
  fastMaxDistKPts (fun i : Fin S.card ↦ (S.equivFin.symm i).1)

/-- Exact preprocessing `distance_2` comparison count for the `E^k` extension of Algorithm 2:
`2 * 2^k * N` corner-distance scans in Step 1(b–c), `|Q|(|Q|-1)/2` in Step 2, `N` in Step 3, and
`|XX|(|XX|-1)/2` in Step 4. -/
public noncomputable def fastMaxDistKPreprocComparisons {k N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin k)) : ℕ :=
  if hN : 0 < N then
    let Q := extremeIndicesK hN pts
    let XX := orthantExtremesK hN pts
    2 * 2 ^ k * N + Q.card * (Q.card - 1) / 2 + N + XX.card * (XX.card - 1) / 2
  else
    0

/-- Exact total `distance_2` comparison count for the `E^k` extension of Algorithm 2 across Steps
1–6. -/
public noncomputable def fastMaxDistKComparisons {k N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin k)) : ℕ :=
  if hN : 0 < N then
    let B := AABB.ofPts hN pts
    let d₁ := afterStep4DistSqK hN pts
    let d₅ := afterStep5DistSqK hN pts
    let step5Reduce :=
      ∑ s : Fin k → Bool,
        ((initialOrthantK hN pts s).card +
          (initialOrthantK hN pts (fun j ↦ !(s j))).card)
    let step5Pairs :=
      ∑ s : Fin k → Bool,
        (reduceOrthantK pts B s d₁ (initialOrthantK hN pts s)).card *
          (reduceOrthantK pts B (fun j ↦ !(s j)) d₁
            (initialOrthantK hN pts (fun j ↦ !(s j)))).card
    let step6 :=
      ∑ p : (Fin k → Bool) × (Fin k → Bool),
        if p.1 ≠ (fun j ↦ !(p.2 j)) ∧ d₅ < B.orthantPairDistSqBound p.1 p.2 then
          let r1 := reduceOrthantK pts B p.1 d₅ (initialOrthantK hN pts p.1)
          let r2 := reduceOrthantK pts B p.2 d₅ (initialOrthantK hN pts p.2)
          (initialOrthantK hN pts p.1).card + (initialOrthantK hN pts p.2).card +
            r1.card * r2.card
        else 0
    fastMaxDistKPreprocComparisons pts + step5Reduce + step5Pairs + step6
  else
    0

/-! ### Exactness of the `E^k` and `E³` Algorithm 2 Extension -/

private lemma fastMaxDistKSqPts_le_diam_sq {k N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin k)) :
    fastMaxDistKSqPts pts ≤ Metric.diam (Set.range pts) ^ 2 := by
  unfold fastMaxDistKSqPts
  split_ifs with hN
  · dsimp only
    have hpair : ∀ A B : Finset (Fin N), sDistSqPts pts A B ≤ Metric.diam (Set.range pts) ^ 2 := by
      intro A B
      rw [sDistSqPts_le_iff (sq_nonneg _)]
      intro i _ j _
      rw [distSq_eq_dist_sq]
      exact (sq_le_sq₀ dist_nonneg Metric.diam_nonneg).mpr
        (Metric.dist_le_diam_of_mem (Set.finite_range pts).isBounded ⟨i, rfl⟩ ⟨j, rfl⟩)
    have hd0 : initialDistSqK hN pts ≤ Metric.diam (Set.range pts) ^ 2 :=
      hpair _ _
    have hd1 : afterStep4DistSqK hN pts ≤ Metric.diam (Set.range pts) ^ 2 :=
      max_le hd0 (hpair _ _)
    have hd5 : afterStep5DistSqK hN pts ≤ Metric.diam (Set.range pts) ^ 2 := by
      refine max_le hd1 (Finset.sup'_le _ _ fun s _ ↦ hpair _ _)
    refine max_le hd5 (Finset.sup'_le _ _ fun p _ ↦ ?_)
    split_ifs
    · exact hpair _ _
    · exact sq_nonneg _
  · exact sq_nonneg _

private lemma distSq_le_of_not_mem_reduceK {k N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin k)) {i j : Fin N} {s : Fin k → Bool} {d : ℝ}
    (hs : (AABB.ofPts hN pts).orthantSign (pts i) = s)
    (hnot : ¬ d ≤ distSq (pts i) ((AABB.ofPts hN pts).oppositeCorner s)) :
    distSq (pts i) (pts j) ≤ d := by
  have hopp := (AABB.ofPts hN pts).distSq_le_oppositeCorner_of_mem_box
    (AABB.pts_mem_box_ofPts hN pts i) (AABB.pts_mem_box_ofPts hN pts j)
  rw [hs] at hopp
  exact le_trans hopp (le_of_lt (not_le.mp hnot))

private lemma distSq_le_fastMaxDistKSqPts {k N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin k)) (i j : Fin N) :
    distSq (pts i) (pts j) ≤ fastMaxDistKSqPts pts := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Fin.elim0 i
  set B := AABB.ofPts hN pts
  set d₀ := initialDistSqK hN pts
  set d₁ := afterStep4DistSqK hN pts
  set d₅ := afterStep5DistSqK hN pts
  have hd0_le_d1 : d₀ ≤ d₁ := le_max_left _ _
  have hd1_le_d5 : d₁ ≤ d₅ := le_max_left _ _
  have hd5_le : d₅ ≤ fastMaxDistKSqPts pts := by
    simp only [fastMaxDistKSqPts, hN, ↓reduceDIte]
    exact le_max_left _ _
  by_cases hi0 : d₀ ≤ distSq (pts i) (B.oppositeCorner (B.orthantSign (pts i)))
  swap
  · have hle := distSq_le_of_not_mem_reduceK hN pts (j := j) rfl hi0
    exact le_trans hle (le_trans hd0_le_d1 (le_trans hd1_le_d5 hd5_le))
  by_cases hj0 : d₀ ≤ distSq (pts j) (B.oppositeCorner (B.orthantSign (pts j)))
  swap
  · rw [distSq_comm]
    have hle := distSq_le_of_not_mem_reduceK hN pts (j := i) rfl hj0
    exact le_trans hle (le_trans hd0_le_d1 (le_trans hd1_le_d5 hd5_le))
  have hi_init : i ∈ initialOrthantK hN pts (B.orthantSign (pts i)) :=
    mem_initialOrthantK_iff.mpr ⟨rfl, hi0⟩
  have hj_init : j ∈ initialOrthantK hN pts (B.orthantSign (pts j)) :=
    mem_initialOrthantK_iff.mpr ⟨rfl, hj0⟩
  by_cases hi1 : d₁ ≤ distSq (pts i) (B.oppositeCorner (B.orthantSign (pts i)))
  swap
  · have hle := distSq_le_of_not_mem_reduceK hN pts (j := j) rfl hi1
    exact le_trans hle (le_trans hd1_le_d5 hd5_le)
  by_cases hj1 : d₁ ≤ distSq (pts j) (B.oppositeCorner (B.orthantSign (pts j)))
  swap
  · rw [distSq_comm]
    have hle := distSq_le_of_not_mem_reduceK hN pts (j := i) rfl hj1
    exact le_trans hle (le_trans hd1_le_d5 hd5_le)
  by_cases hopp : B.orthantSign (pts j) = fun l ↦ !(B.orthantSign (pts i) l)
  · have hi_r1 : i ∈ reduceOrthantK pts B (B.orthantSign (pts i)) d₁
        (initialOrthantK hN pts (B.orthantSign (pts i))) :=
      mem_reduceOrthantK_iff.mpr ⟨hi_init, hi1⟩
    have hj_r2 : j ∈ reduceOrthantK pts B (fun l ↦ !(B.orthantSign (pts i) l)) d₁
        (initialOrthantK hN pts (fun l ↦ !(B.orthantSign (pts i) l))) := by
      rw [← hopp]
      exact mem_reduceOrthantK_iff.mpr ⟨hj_init, hj1⟩
    have hpair : distSq (pts i) (pts j) ≤ d₅ := by
      refine le_trans (distSq_le_sDistSqPts hi_r1 hj_r2) ?_
      exact le_trans
        (Finset.le_sup' (fun s ↦ sDistSqPts pts
          (reduceOrthantK pts B s d₁ (initialOrthantK hN pts s))
          (reduceOrthantK pts B (fun l ↦ !(s l)) d₁
            (initialOrthantK hN pts (fun l ↦ !(s l)))))
          (Finset.mem_univ (B.orthantSign (pts i))))
        (le_max_right _ _)
    exact le_trans hpair hd5_le
  · have hnotOpp : B.orthantSign (pts i) ≠ fun l ↦ !(B.orthantSign (pts j) l) := by
      intro h
      apply hopp
      ext l
      have hl := congrFun h l
      cases hql : B.orthantSign (pts j) l <;> cases hpl : B.orthantSign (pts i) l <;> simp_all
    by_cases hi5 : d₅ ≤ distSq (pts i) (B.oppositeCorner (B.orthantSign (pts i)))
    swap
    · exact le_trans (distSq_le_of_not_mem_reduceK hN pts (j := j) rfl hi5) hd5_le
    by_cases hj5 : d₅ ≤ distSq (pts j) (B.oppositeCorner (B.orthantSign (pts j)))
    swap
    · rw [distSq_comm]
      exact le_trans (distSq_le_of_not_mem_reduceK hN pts (j := i) rfl hj5) hd5_le
    by_cases hbd : d₅ < B.orthantPairDistSqBound (B.orthantSign (pts i)) (B.orthantSign (pts j))
    · have hi_r1 : i ∈ reduceOrthantK pts B (B.orthantSign (pts i)) d₅
          (initialOrthantK hN pts (B.orthantSign (pts i))) :=
        mem_reduceOrthantK_iff.mpr ⟨hi_init, hi5⟩
      have hj_r2 : j ∈ reduceOrthantK pts B (B.orthantSign (pts j)) d₅
          (initialOrthantK hN pts (B.orthantSign (pts j))) :=
        mem_reduceOrthantK_iff.mpr ⟨hj_init, hj5⟩
      have hsup : sDistSqPts pts
          (reduceOrthantK pts B (B.orthantSign (pts i)) d₅
            (initialOrthantK hN pts (B.orthantSign (pts i))))
          (reduceOrthantK pts B (B.orthantSign (pts j)) d₅
            (initialOrthantK hN pts (B.orthantSign (pts j)))) ≤
          fastMaxDistKSqPts pts := by
        simp only [fastMaxDistKSqPts, hN, ↓reduceDIte]
        have hmem := Finset.le_sup' (fun p : (Fin k → Bool) × (Fin k → Bool) ↦
          if p.1 ≠ (fun l ↦ !(p.2 l)) ∧
              afterStep5DistSqK hN pts < (AABB.ofPts hN pts).orthantPairDistSqBound p.1 p.2 then
            let r1 := reduceOrthantK pts (AABB.ofPts hN pts) p.1 (afterStep5DistSqK hN pts)
              (initialOrthantK hN pts p.1)
            let r2 := reduceOrthantK pts (AABB.ofPts hN pts) p.2 (afterStep5DistSqK hN pts)
              (initialOrthantK hN pts p.2)
            sDistSqPts pts r1 r2
          else 0) (Finset.mem_univ (B.orthantSign (pts i), B.orthantSign (pts j)))
        dsimp only at hmem
        split_ifs at hmem with hif
        · exact le_trans hmem (le_max_right _ _)
        · exfalso; exact hif ⟨hnotOpp, hbd⟩
      exact le_trans (distSq_le_sDistSqPts hi_r1 hj_r2) hsup
    · have hle_bd := B.orthantPair_distSq_le
        (AABB.pts_mem_box_ofPts hN pts i) (AABB.pts_mem_box_ofPts hN pts j)
      exact le_trans hle_bd (le_trans (not_lt.mp hbd) hd5_le)

/-- **Exactness of the `E^k` Algorithm 2 Extension (Indexed Family)** (`paper.md`, Abstract,
Section 2 line 106, Section 6 line 295): for every dimension `k` and every finite point family
`pts : Fin N → EuclideanSpace ℝ (Fin k)`, `fastMaxDistKPts pts` equals
`Metric.diam (Set.range pts)`. -/
public theorem fastMaxDistKPts_eq_diam {k N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin k)) :
    fastMaxDistKPts pts = Metric.diam (Set.range pts) := by
  have hnonneg : 0 ≤ fastMaxDistKSqPts pts := by
    unfold fastMaxDistKSqPts
    split_ifs with hN
    · exact le_max_of_le_left (afterStep5DistSqK_nonneg hN pts)
    · exact le_rfl
  apply le_antisymm
  · rw [fastMaxDistKPts]
    calc
      Real.sqrt (fastMaxDistKSqPts pts) ≤ Real.sqrt (Metric.diam (Set.range pts) ^ 2) :=
        Real.sqrt_le_sqrt (fastMaxDistKSqPts_le_diam_sq pts)
      _ = Metric.diam (Set.range pts) := Real.sqrt_sq Metric.diam_nonneg
  · refine diam_range_le pts (Real.sqrt_nonneg _) fun i j ↦ ?_
    rw [fastMaxDistKPts, ← distSq_le_iff_le_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hnonneg]
    exact distSq_le_fastMaxDistKSqPts pts i j

/-- **Exactness of the `E^k` Algorithm 2 Extension (Finite Point Set)**:
for every `k` and every finite subset `S : Finset (EuclideanSpace ℝ (Fin k))`,
`fastMaxDistK S = Metric.diam (S : Set (EuclideanSpace ℝ (Fin k)))`. -/
public theorem fastMaxDistK_eq_diam {k : ℕ} (S : Finset (EuclideanSpace ℝ (Fin k))) :
    fastMaxDistK S = Metric.diam (S : Set (EuclideanSpace ℝ (Fin k))) := by
  rw [fastMaxDistK, fastMaxDistKPts_eq_diam]
  congr 1
  ext p
  simp only [Set.mem_range, Finset.mem_coe]
  constructor
  · rintro ⟨i, rfl⟩
    exact (S.equivFin.symm i).2
  · intro hp
    exact ⟨S.equivFin ⟨p, hp⟩, by simp⟩

/-- **Exactness in `E³`** (`paper.md`, Sections 1, 2, 4, and 6): specialization of `fastMaxDistK`
to three-dimensional Euclidean space `EuclideanSpace ℝ (Fin 3)` (8 octants `Ω₁, …, Ω₈`). -/
public theorem fastMaxDistE3_eq_diam (S : Finset (EuclideanSpace ℝ (Fin 3))) :
    fastMaxDistK S = Metric.diam (S : Set (EuclideanSpace ℝ (Fin 3))) :=
  fastMaxDistK_eq_diam S

/-! ### `O(N)` Preprocessing and `O(N²)` Worst-Case Complexity in `E^k` -/

/-- Deterministic linear preprocessing bound in `E^k`: for fixed dimension `k`, Steps 1–4 perform
at most `(2 * 2^k + 1) * N + (2 * k + 2 * 2^k)^2 + (2^k)^2` distance evaluations. -/
public theorem fastMaxDistKPreprocComparisons_le {k N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin k)) :
    fastMaxDistKPreprocComparisons pts ≤
      (2 * 2 ^ k + 1) * N + (2 * k + 2 * 2 ^ k) ^ 2 + (2 ^ k) ^ 2 := by
  unfold fastMaxDistKPreprocComparisons
  split_ifs with hN
  · have hQ : (extremeIndicesK hN pts).card ≤ 2 * k + 2 * 2 ^ k :=
      extremeIndicesK_card_le hN pts
    have hXX : (orthantExtremesK hN pts).card ≤ 2 ^ k :=
      orthantExtremesK_card_le hN pts
    have hQ2 : (extremeIndicesK hN pts).card * ((extremeIndicesK hN pts).card - 1) / 2 ≤
        (2 * k + 2 * 2 ^ k) ^ 2 := by
      refine le_trans (Nat.div_le_self _ _) ?_
      have hsub : (extremeIndicesK hN pts).card - 1 ≤ 2 * k + 2 * 2 ^ k :=
        le_trans (Nat.sub_le _ _) hQ
      simpa [sq] using Nat.mul_le_mul hQ hsub
    have hXX2 : (orthantExtremesK hN pts).card * ((orthantExtremesK hN pts).card - 1) / 2 ≤
        (2 ^ k) ^ 2 := by
      refine le_trans (Nat.div_le_self _ _) ?_
      have hsub : (orthantExtremesK hN pts).card - 1 ≤ 2 ^ k :=
        le_trans (Nat.sub_le _ _) hXX
      simpa [sq] using Nat.mul_le_mul hXX hsub
    linarith
  · exact Nat.zero_le _

/-- Asymptotic `O(N)` preprocessing complexity for every fixed dimension `k` (`paper.md`,
Section 2, line 106; Section 6, line 295). -/
public theorem fastMaxDistKPreprocComparisons_isBigO_linear (k : ℕ)
    (family : (N : ℕ) → Fin N → EuclideanSpace ℝ (Fin k)) :
    Asymptotics.IsBigO Filter.atTop
      (fun N : ℕ ↦ (fastMaxDistKPreprocComparisons (family N) : ℝ))
      (fun N : ℕ ↦ (N : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨((2 * 2 ^ k + 1 + (2 * k + 2 * 2 ^ k) ^ 2 + (2 ^ k) ^ 2 : ℕ) : ℝ),
    Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg N)]
  have hle : (fastMaxDistKPreprocComparisons (family N) : ℝ) ≤
      ((2 * 2 ^ k + 1 : ℕ) : ℝ) * (N : ℝ) +
        (((2 * k + 2 * 2 ^ k) ^ 2 + (2 ^ k) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast (by linarith [fastMaxDistKPreprocComparisons_le (family N)])
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hC0 : (0 : ℝ) ≤ ((2 * k + 2 * 2 ^ k) ^ 2 + (2 ^ k) ^ 2 : ℕ) := Nat.cast_nonneg _
  have hC1 : (0 : ℝ) ≤ (2 * 2 ^ k + 1 : ℕ) := Nat.cast_nonneg _
  push_cast at hle ⊢
  nlinarith

private lemma initialOrthantK_card_le {k N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin k)) (s : Fin k → Bool) :
    (initialOrthantK hN pts s).card ≤ N := by
  have hsub := Finset.card_le_card (Finset.subset_univ (initialOrthantK hN pts s))
  simpa only [Finset.card_univ, Fintype.card_fin] using hsub

private lemma reduceOrthantK_card_le {k N : ℕ} (_hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin k)) (B : AABB k) (s : Fin k → Bool) (dSq : ℝ)
    (R : Finset (Fin N)) :
    (reduceOrthantK pts B s dSq R).card ≤ N := by
  have hsub := Finset.card_le_card (Finset.subset_univ (reduceOrthantK pts B s dSq R))
  simpa only [Finset.card_univ, Fintype.card_fin] using hsub

/-- Worst-case quadratic bound in `E^k` for fixed dimension `k`. -/
public theorem fastMaxDistKComparisons_le_worstCase {k N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin k)) :
    fastMaxDistKComparisons pts ≤
      (2 * 2 ^ k + 1 + 2 * 2 ^ k + 2 * 4 ^ k) * N +
        (2 * k + 2 * 2 ^ k) ^ 2 + (2 ^ k) ^ 2 + (2 ^ k + 4 ^ k) * N ^ 2 := by
  unfold fastMaxDistKComparisons
  split_ifs with hN
  · have hpre := fastMaxDistKPreprocComparisons_le pts
    have hstep5Red :
        (∑ s : Fin k → Bool,
          ((initialOrthantK hN pts s).card +
            (initialOrthantK hN pts (fun j ↦ !(s j))).card)) ≤ 2 * 2 ^ k * N := by
      have hterm : ∀ s : Fin k → Bool,
          (initialOrthantK hN pts s).card +
            (initialOrthantK hN pts (fun j ↦ !(s j))).card ≤ 2 * N := fun s ↦ by
        have h1 := initialOrthantK_card_le hN pts s
        have h2 := initialOrthantK_card_le hN pts (fun j ↦ !(s j))
        omega
      calc
        _ ≤ ∑ _s : Fin k → Bool, (2 * N) := Finset.sum_le_sum fun s _ ↦ hterm s
        _ = 2 ^ k * (2 * N) := by simp [Fintype.card_bool]
        _ = 2 * 2 ^ k * N := by ring
    have hstep5Pairs :
        (∑ s : Fin k → Bool,
          (reduceOrthantK pts (AABB.ofPts hN pts) s (afterStep4DistSqK hN pts)
            (initialOrthantK hN pts s)).card *
          (reduceOrthantK pts (AABB.ofPts hN pts) (fun j ↦ !(s j)) (afterStep4DistSqK hN pts)
            (initialOrthantK hN pts (fun j ↦ !(s j)))).card) ≤ 2 ^ k * N ^ 2 := by
      have hterm : ∀ s : Fin k → Bool,
          (reduceOrthantK pts (AABB.ofPts hN pts) s (afterStep4DistSqK hN pts)
            (initialOrthantK hN pts s)).card *
          (reduceOrthantK pts (AABB.ofPts hN pts) (fun j ↦ !(s j)) (afterStep4DistSqK hN pts)
            (initialOrthantK hN pts (fun j ↦ !(s j)))).card ≤ N ^ 2 := fun s ↦ by
        have h1 := reduceOrthantK_card_le hN pts (AABB.ofPts hN pts) s
          (afterStep4DistSqK hN pts) (initialOrthantK hN pts s)
        have h2 := reduceOrthantK_card_le hN pts (AABB.ofPts hN pts) (fun j ↦ !(s j))
          (afterStep4DistSqK hN pts) (initialOrthantK hN pts (fun j ↦ !(s j)))
        simpa [sq] using Nat.mul_le_mul h1 h2
      calc
        _ ≤ ∑ _s : Fin k → Bool, N ^ 2 := Finset.sum_le_sum fun s _ ↦ hterm s
        _ = 2 ^ k * N ^ 2 := by simp [Fintype.card_bool]
    have hstep6 :
        (∑ p : (Fin k → Bool) × (Fin k → Bool),
          if p.1 ≠ (fun j ↦ !(p.2 j)) ∧
              afterStep5DistSqK hN pts <
                (AABB.ofPts hN pts).orthantPairDistSqBound p.1 p.2 then
            (initialOrthantK hN pts p.1).card + (initialOrthantK hN pts p.2).card +
              (reduceOrthantK pts (AABB.ofPts hN pts) p.1 (afterStep5DistSqK hN pts)
                (initialOrthantK hN pts p.1)).card *
              (reduceOrthantK pts (AABB.ofPts hN pts) p.2 (afterStep5DistSqK hN pts)
                (initialOrthantK hN pts p.2)).card
          else 0) ≤ 2 * 4 ^ k * N + 4 ^ k * N ^ 2 := by
      have hterm : ∀ p : (Fin k → Bool) × (Fin k → Bool),
          (if p.1 ≠ (fun j ↦ !(p.2 j)) ∧
              afterStep5DistSqK hN pts <
                (AABB.ofPts hN pts).orthantPairDistSqBound p.1 p.2 then
            (initialOrthantK hN pts p.1).card + (initialOrthantK hN pts p.2).card +
              (reduceOrthantK pts (AABB.ofPts hN pts) p.1 (afterStep5DistSqK hN pts)
                (initialOrthantK hN pts p.1)).card *
              (reduceOrthantK pts (AABB.ofPts hN pts) p.2 (afterStep5DistSqK hN pts)
                (initialOrthantK hN pts p.2)).card
          else 0) ≤ 2 * N + N ^ 2 := fun p ↦ by
        split_ifs
        · have h1 := initialOrthantK_card_le hN pts p.1
          have h2 := initialOrthantK_card_le hN pts p.2
          have h3 := reduceOrthantK_card_le hN pts (AABB.ofPts hN pts) p.1
            (afterStep5DistSqK hN pts) (initialOrthantK hN pts p.1)
          have h4 := reduceOrthantK_card_le hN pts (AABB.ofPts hN pts) p.2
            (afterStep5DistSqK hN pts) (initialOrthantK hN pts p.2)
          have hm :
              (reduceOrthantK pts (AABB.ofPts hN pts) p.1 (afterStep5DistSqK hN pts)
                (initialOrthantK hN pts p.1)).card *
              (reduceOrthantK pts (AABB.ofPts hN pts) p.2 (afterStep5DistSqK hN pts)
                (initialOrthantK hN pts p.2)).card ≤ N ^ 2 := by
            simpa [sq] using Nat.mul_le_mul h3 h4
          omega
        · exact Nat.zero_le _
      calc
        _ ≤ ∑ _p : (Fin k → Bool) × (Fin k → Bool), (2 * N + N ^ 2) :=
          Finset.sum_le_sum fun p _ ↦ hterm p
        _ = 4 ^ k * (2 * N + N ^ 2) := by
          have hcard : Fintype.card ((Fin k → Bool) × (Fin k → Bool)) = 4 ^ k := by
            rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
            calc
              2 ^ k * 2 ^ k = (2 * 2) ^ k := (Nat.mul_pow 2 2 k).symm
              _ = 4 ^ k := by norm_num
          rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul]
        _ = 2 * 4 ^ k * N + 4 ^ k * N ^ 2 := by ring
    dsimp only
    calc
      fastMaxDistKPreprocComparisons pts +
          (∑ s : Fin k → Bool,
            ((initialOrthantK hN pts s).card +
              (initialOrthantK hN pts (fun j ↦ !(s j))).card)) +
          (∑ s : Fin k → Bool,
            (reduceOrthantK pts (AABB.ofPts hN pts) s (afterStep4DistSqK hN pts)
              (initialOrthantK hN pts s)).card *
            (reduceOrthantK pts (AABB.ofPts hN pts) (fun j ↦ !(s j)) (afterStep4DistSqK hN pts)
              (initialOrthantK hN pts (fun j ↦ !(s j)))).card) +
          (∑ p : (Fin k → Bool) × (Fin k → Bool),
            if p.1 ≠ (fun j ↦ !(p.2 j)) ∧
                afterStep5DistSqK hN pts <
                  (AABB.ofPts hN pts).orthantPairDistSqBound p.1 p.2 then
              (initialOrthantK hN pts p.1).card + (initialOrthantK hN pts p.2).card +
                (reduceOrthantK pts (AABB.ofPts hN pts) p.1 (afterStep5DistSqK hN pts)
                  (initialOrthantK hN pts p.1)).card *
                (reduceOrthantK pts (AABB.ofPts hN pts) p.2 (afterStep5DistSqK hN pts)
                  (initialOrthantK hN pts p.2)).card
            else 0)
          ≤ ((2 * 2 ^ k + 1) * N + (2 * k + 2 * 2 ^ k) ^ 2 + (2 ^ k) ^ 2) +
              (2 * 2 ^ k * N) + (2 ^ k * N ^ 2) + (2 * 4 ^ k * N + 4 ^ k * N ^ 2) := by
            gcongr
      _ = (2 * 2 ^ k + 1 + 2 * 2 ^ k + 2 * 4 ^ k) * N +
            (2 * k + 2 * 2 ^ k) ^ 2 + (2 ^ k) ^ 2 + (2 ^ k + 4 ^ k) * N ^ 2 := by ring
  · exact Nat.zero_le _

/-- Asymptotic `O(N²)` worst-case complexity for every fixed dimension `k`. -/
public theorem fastMaxDistKComparisons_isBigO_sq (k : ℕ)
    (family : (N : ℕ) → Fin N → EuclideanSpace ℝ (Fin k)) :
    Asymptotics.IsBigO Filter.atTop
      (fun N : ℕ ↦ (fastMaxDistKComparisons (family N) : ℝ))
      (fun N : ℕ ↦ (N : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  set C1 : ℕ := 2 * 2 ^ k + 1 + 2 * 2 ^ k + 2 * 4 ^ k
  set C0 : ℕ := (2 * k + 2 * 2 ^ k) ^ 2 + (2 ^ k) ^ 2
  set C2 : ℕ := 2 ^ k + 4 ^ k
  refine ⟨((C1 + C0 + C2 : ℕ) : ℝ),
    Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg (N : ℝ))]
  have hleNat : fastMaxDistKComparisons (family N) ≤ C1 * N + C0 + C2 * N ^ 2 := by
    simpa [C1, C0, C2, Nat.add_assoc] using fastMaxDistKComparisons_le_worstCase (family N)
  have hle : (fastMaxDistKComparisons (family N) : ℝ) ≤
      (C1 : ℝ) * (N : ℝ) + (C0 : ℝ) + (C2 : ℝ) * (N : ℝ) ^ 2 := by
    exact_mod_cast hleNat
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_le_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have h1_le_sq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hC1 : (0 : ℝ) ≤ (C1 : ℝ) := Nat.cast_nonneg _
  have hC0 : (0 : ℝ) ≤ (C0 : ℝ) := Nat.cast_nonneg _
  have hcast : ((C1 + C0 + C2 : ℕ) : ℝ) = (C1 : ℝ) + (C0 : ℝ) + (C2 : ℝ) := by
    push_cast
    ring
  rw [hcast]
  nlinarith

/-! ### Non-Degenerate Intended-Domain Witness in `E³` -/

/-- Construct a point `(x, y, z)` in `EuclideanSpace ℝ (Fin 3)`. -/
public def mkE3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

@[simp]
public lemma mkE3_apply_zero (x y z : ℝ) : mkE3 x y z 0 = x := by rfl

@[simp]
public lemma mkE3_apply_one (x y z : ℝ) : mkE3 x y z 1 = y := by rfl

@[simp]
public lemma mkE3_apply_two (x y z : ℝ) : mkE3 x y z 2 = z := by rfl

/-- Concrete non-degenerate 7-point configuration in `E³` (`[0, 3] × [0, 4] × [0, 12]`,
diameter `13`, interior point `(1, 2, 6) ∈ Ω₀(13)`) witnessing exactness and nontrivial
`Ω₀`-pruning of `fastMaxDistKPts` in `E³`. -/
public theorem nonvacuity_E3_seven_points :
    let pts : Fin 7 → EuclideanSpace ℝ (Fin 3) :=
      ![mkE3 0 0 0, mkE3 3 0 0, mkE3 0 4 0, mkE3 0 0 12,
        mkE3 3 4 0, mkE3 3 4 12, mkE3 1 2 6]
    fastMaxDistKPts pts = 13 ∧
      mkE3 1 2 6 ∈ (AABB.ofPts (by decide : 0 < 7) pts).omega0 13 := by
  intro pts
  have hN : (0 : ℕ) < 7 := by decide
  set B := AABB.ofPts hN pts
  have hlo0 : B.lo 0 = 0 := by
    apply le_antisymm
    · simpa [pts] using AABB.ofPts_lo_le hN pts 0 0
    · rw [AABB.ofPts_lo_eq_inf']
      exact Finset.le_inf' _ _ fun j _ ↦ by fin_cases j <;> simp [pts]
  have hhi0 : B.hi 0 = 3 := by
    apply le_antisymm
    · rw [AABB.ofPts_hi_eq_sup']
      exact Finset.sup'_le _ _ fun j _ ↦ by
        fin_cases j <;> simp [pts]
    · simpa [pts] using AABB.le_ofPts_hi hN pts 1 0
  have hlo1 : B.lo 1 = 0 := by
    apply le_antisymm
    · simpa [pts] using AABB.ofPts_lo_le hN pts 0 1
    · rw [AABB.ofPts_lo_eq_inf']
      exact Finset.le_inf' _ _ fun j _ ↦ by fin_cases j <;> simp [pts]
  have hhi1 : B.hi 1 = 4 := by
    apply le_antisymm
    · rw [AABB.ofPts_hi_eq_sup']
      exact Finset.sup'_le _ _ fun j _ ↦ by
        (fin_cases j <;> simp [pts]); norm_num
    · simpa [pts] using AABB.le_ofPts_hi hN pts 2 1
  have hlo2 : B.lo 2 = 0 := by
    apply le_antisymm
    · simpa [pts] using AABB.ofPts_lo_le hN pts 0 2
    · rw [AABB.ofPts_lo_eq_inf']
      exact Finset.le_inf' _ _ fun j _ ↦ by fin_cases j <;> simp [pts]
  have hhi2 : B.hi 2 = 12 := by
    apply le_antisymm
    · rw [AABB.ofPts_hi_eq_sup']
      exact Finset.sup'_le _ _ fun j _ ↦ by
        (fin_cases j <;> simp [pts]); norm_num
    · simpa [pts] using AABB.le_ofPts_hi hN pts 3 2
  have hdiam : Metric.diam (Set.range pts) = 13 := by
    apply le_antisymm
    · refine diam_range_le pts (by norm_num) fun i j ↦ ?_
      rw [← distSq_le_iff_le_sqrt (by norm_num)]
      fin_cases i <;> fin_cases j <;> rw [distSq_fin3] <;> simp [pts] <;> norm_num
    · have h05 : dist (pts 0) (pts 5) = 13 := by
        rw [← sqrt_distSq, distSq_fin3]
        have hsq :
            ((pts 0) 0 - (pts 5) 0) ^ 2 + ((pts 0) 1 - (pts 5) 1) ^ 2 +
              ((pts 0) 2 - (pts 5) 2) ^ 2 = 13 ^ 2 := by
          simp [pts]; norm_num
        rw [hsq, Real.sqrt_sq (by norm_num)]
      rw [← h05]
      exact Metric.dist_le_diam_of_mem (Set.finite_range pts).isBounded ⟨0, rfl⟩ ⟨5, rfl⟩
  refine ⟨by rw [fastMaxDistKPts_eq_diam, hdiam], ?_⟩
  rw [AABB.mem_omega0_iff]
  refine ⟨?_, fun s ↦ ?_⟩
  · rw [AABB.mem_box_iff]
    intro idx
    fin_cases idx <;> simp [hlo0, hhi0, hlo1, hhi1, hlo2, hhi2] <;> norm_num
  · have hlt : distSq (mkE3 1 2 6) (B.corner s) < 13 ^ 2 := by
      rw [distSq_fin3, AABB.corner_apply, AABB.corner_apply, AABB.corner_apply,
        hlo0, hhi0, hlo1, hhi1, hlo2, hhi2]
      cases s 0 <;> cases s 1 <;> cases s 2 <;> simp <;> norm_num
    rw [distSq_eq_dist_sq] at hlt
    exact (sq_lt_sq₀ dist_nonneg (by norm_num)).mp hlt

end

end Papers.arxiv_2209_01543
