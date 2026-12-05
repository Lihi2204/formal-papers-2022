module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanni Kouskoulas, T. J. Machado, Daniel
   Genin, Aurora Schmidt, Ivan Papusha, Joshua Brulé, "Envelopes and Waves: Safe Multivehicle
   Collision Avoidance for Horizontal Non-deterministic Turns", arXiv:2205.04833 (v1),
   https://arxiv.org/abs/2205.04833, DOI: https://doi.org/10.1007/s10009-022-00654-2. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2205_04833.CollisionTiming
public import Papers.arxiv_2205_04833.WaveApprox

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Basic.ENNReal.Real
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.Order.Compact

/-!
# Conflict Waves, Wave-Intersection Loci, Critical Points, and Open-Polygon Rays

Formalization under standard Lean axioms of instantaneous conflict waves, region-restricted
earliest and latest collision times, the four wave-intersection loci and ordering chambers,
first-touch and frontier critical-point localization for earliest conflict time, strict interior
non-maximality and frontier attainment for circular latest conflict time, and the asymptotic
open-polygon ray theorem yielding unbounded collision times for Kouskoulas et al.
(`arXiv:2205.04833v1`).

## Main declarations

* `conflictWave`, `mem_conflictWave_iff_collisionAtTime`, `regionCollisionTimes`,
  `regionEarliestTime`, `isGLB_regionEarliestTime`, `regionLatestTimeReal`,
  `isLUB_regionLatestTimeReal`, `regionLatestTime`, `regionLatestTime_eq_top_of_not_bddAbove`:
  instantaneous conflict waves and region-restricted collision-timing bounds.
* `locusLeadLead`, `locusTrailTrail`, `locusOwnTrailIntrLead`, `locusIntrTrailOwnLead`,
  `circularArrivalTime`, `mem_locusLeadLead_circularArrivalTime_iff`, `locusRegionA`,
  `locusRegionB`, `locusRegionC`, `locusRegionCSymm`, `locusRegionD`, `locusRegionE`,
  `existsUnique_locusChamber_of_notMem_loci`, `existsUnique_five_locusChambers_of_width_le`,
  `exists_five_locusRegions_circularArrivalTime`: the four wave-intersection loci, exact overlap
  intervals, chamber decomposition, and explicit five-chamber expanding-annulus example.
* `continuous_circularArrivalTime`, `convexOn_univ_circularArrivalTime`,
  `exists_isLeast_isLocalMin_or_mem_frontier`, `mem_locusLeadLead_or_eq_center_of_isLocalMin_max`,
  `exists_isLeast_max_circularArrivalTime_critical`, `activeWavePoly`,
  `frontier_activeWavePoly_subset`, `isClosed_activeWavePoly`, `isCompact_activeWavePoly`,
  `exists_isLeast_max_circularArrivalTime_activeWavePoly`, `isLeast_inf'_of_exists_le`: convexity
  and critical-point localization for earliest conflict time.
* `not_isLocalMax_min_circularArrivalTime`, `exists_frontier_isGreatest_min_circularArrivalTime`,
  `exists_isGreatest_min_circularArrivalTime_activeWavePoly`,
  `activeWavePoly_critical_nonempty_witness`, `tendsto_circularArrivalTime_div_atTop`,
  `eventually_active_and_tendsto_atTop_of_ray`, `not_bddAbove_activeWavePoly_of_ray`,
  `exists_unbounded_encounterCollisionTimes`: strict interior non-maximality for circular latest
  overlap, compact frontier attainment, asymptotic ray unboundedness, and two-aircraft unbounded
  collision-time construction.

## Source correspondence

* `happrox-approx.tex` (`arXiv:2205.04833v1`):
  - Section "The overlap property" (lines 267--289) and conflict-wave formulation (lines
    493--503): `conflictWave`, `mem_conflictWave_iff_collisionAtTime`, `regionCollisionTimes`,
    `regionEarliestTime`, `regionLatestTimeReal`, `regionLatestTime`.
  - Section "Visualizing the solutions of wave intersections" (`ss:locimethod`, lines 398--494,
    `fig:loci`, `fig:loci-collision-wavefront`): `locusLeadLead`, `locusTrailTrail`,
    `locusOwnTrailIntrLead`, `locusIntrTrailOwnLead`, `circularArrivalTime`, `locusRegionA`,
    `locusRegionB`, `locusRegionC`, `locusRegionCSymm`, `locusRegionD`, `locusRegionE`,
    `existsUnique_locusChamber_of_notMem_loci`, `existsUnique_five_locusChambers_of_width_le`,
    `exists_five_locusRegions_circularArrivalTime`.
  - Subsection "Computing the earliest conflict time" (`ss:comp-te`, lines 511--573,
    `fig:critical-points-te`): `convexOn_univ_circularArrivalTime`,
    `exists_isLeast_isLocalMin_or_mem_frontier`,
    `mem_locusLeadLead_or_eq_center_of_isLocalMin_max`,
    `exists_isLeast_max_circularArrivalTime_critical`, `activeWavePoly`,
    `frontier_activeWavePoly_subset`, `isClosed_activeWavePoly`, `isCompact_activeWavePoly`,
    `exists_isLeast_max_circularArrivalTime_activeWavePoly`, `isLeast_inf'_of_exists_le`.
  - Subsection "Computing the latest conflict time" (`ss:comp-tx`, lines 575--618,
    `fig:critical-points-tx`): `not_isLocalMax_min_circularArrivalTime`,
    `exists_frontier_isGreatest_min_circularArrivalTime`,
    `exists_isGreatest_min_circularArrivalTime_activeWavePoly`,
    `activeWavePoly_critical_nonempty_witness`, `isGreatest_sup'_of_exists_ge`,
    `tendsto_circularArrivalTime_div_atTop`, `eventually_active_and_tendsto_atTop_of_ray`,
    `not_bddAbove_activeWavePoly_of_ray`, `exists_unbounded_encounterCollisionTimes`.

## Formalization Notes

None.
-/

public section

open Filter Topology Set
open scoped Real ENNReal EuclideanGeometry InnerProductSpace

namespace Papers.arxiv_2205_04833

/-! ### Conflict Wave and Region-Restricted Collision Timing -/

/-- Instantaneous conflict wave at time `t`, given by the intersection of the ownship and
intruder propagating position waves. -/
def conflictWave (own intr : TurnBounds) (t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  positionWave own t ∩ positionWave intr t

/-- Definitional unfolding of `conflictWave`. -/
theorem conflictWave_def (own intr : TurnBounds) (t : ℝ) :
    conflictWave own intr t = positionWave own t ∩ positionWave intr t := by rfl

/-- Membership characterization for `conflictWave`. -/
@[simp, grind =]
theorem mem_conflictWave_iff {own intr : TurnBounds} {t : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ conflictWave own intr t ↔ p ∈ positionWave own t ∧ p ∈ positionWave intr t := by rfl

/-- Every point in `conflictWave own intr t` lies in `conflictArea own intr`. -/
theorem conflictWave_subset_conflictArea (own intr : TurnBounds) (t : ℝ) :
    conflictWave own intr t ⊆ conflictArea own intr := fun _ hp ↦
  mem_conflictArea_iff.mpr ⟨(mem_positionWave_iff.mp hp.1).1, (mem_positionWave_iff.mp hp.2).1⟩

/-- For one-sided turns at any positive future time `t > 0`, membership in `conflictWave` is
equivalent to `CollisionAtTime`. -/
theorem mem_conflictWave_iff_collisionAtTime {own intr : TurnBounds} (hown : own.IsOneSidedTurn)
    (hintr : intr.IsOneSidedTurn) {t : ℝ} (ht : 0 < t) {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ conflictWave own intr t ↔ CollisionAtTime own intr p t := by
  rw [mem_conflictWave_iff, mem_positionWave_iff_exists_traj hown ht,
    mem_positionWave_iff_exists_traj hintr ht, collisionAtTime_def]
  exact ⟨fun h ↦ ⟨ht, h⟩, fun h ↦ h.2⟩

/-- Set of positive future times at which a collision between `own` and `intr` occurs inside `P`. -/
def regionCollisionTimes (own intr : TurnBounds) (P : Set (EuclideanSpace ℝ (Fin 2))) : Set ℝ :=
  {t | ∃ p ∈ P, CollisionAtTime own intr p t}

/-- Definitional unfolding of `regionCollisionTimes`. -/
theorem regionCollisionTimes_def (own intr : TurnBounds) (P : Set (EuclideanSpace ℝ (Fin 2))) :
    regionCollisionTimes own intr P = {t | ∃ p ∈ P, CollisionAtTime own intr p t} := by rfl

/-- Membership characterization for `regionCollisionTimes`. -/
@[simp, grind =]
theorem mem_regionCollisionTimes_iff {own intr : TurnBounds}
    {P : Set (EuclideanSpace ℝ (Fin 2))} {t : ℝ} :
    t ∈ regionCollisionTimes own intr P ↔ ∃ p ∈ P, CollisionAtTime own intr p t := by rfl

/-- Decomposition of `regionCollisionTimes` as the union of pointwise collision-timing intervals
over `P ∩ activeConflictSet own intr`. -/
theorem regionCollisionTimes_eq_biUnion {own intr : TurnBounds} (hown : own.IsOneSidedTurn)
    (hintr : intr.IsOneSidedTurn) (P : Set (EuclideanSpace ℝ (Fin 2))) :
    regionCollisionTimes own intr P =
      ⋃ p ∈ P ∩ activeConflictSet own intr,
        Set.Icc (max (earliestArrival intr p) (earliestArrival own p))
          (min (latestArrival intr p) (latestArrival own p)) := by
  ext t
  simp only [mem_regionCollisionTimes_iff, Set.mem_iUnion, Set.mem_inter_iff,
    mem_activeConflictSet_iff, exists_prop]
  refine ⟨fun ⟨p, hpP, hcol⟩ ↦ ?_, fun ⟨p, ⟨hpP, hp, hW⟩, ht⟩ ↦
    ⟨p, hpP, ((collision_timing hown hintr hp hW).2 t).mpr ht⟩⟩
  have hact := (collisionPossibleAt_iff hown hintr).mp ((collisionPossibleAt_def _ _ _).mpr
    ⟨t, hcol⟩)
  exact ⟨p, ⟨hpP, hact⟩, ((collision_timing hown hintr hact.1 hact.2).2 t).mp hcol⟩

/-- Over `Set.univ`, `regionCollisionTimes` agrees with `encounterCollisionTimes`. -/
@[simp]
theorem regionCollisionTimes_univ (own intr : TurnBounds) :
    regionCollisionTimes own intr Set.univ = encounterCollisionTimes own intr := by ext t; simp

/-- Earliest possible collision time within a planar region `P`. -/
noncomputable def regionEarliestTime (own intr : TurnBounds)
    (P : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  sInf ((fun p ↦ max (earliestArrival intr p) (earliestArrival own p)) ''
    (P ∩ activeConflictSet own intr))

/-- Definitional unfolding of `regionEarliestTime`. -/
theorem regionEarliestTime_def (own intr : TurnBounds) (P : Set (EuclideanSpace ℝ (Fin 2))) :
    regionEarliestTime own intr P =
      sInf ((fun p ↦ max (earliestArrival intr p) (earliestArrival own p)) ''
        (P ∩ activeConflictSet own intr)) := by rfl

private lemma leftEndpoint_mem_regionCollisionTimes {own intr : TurnBounds}
    (hown : own.IsOneSidedTurn) (hintr : intr.IsOneSidedTurn)
    {P : Set (EuclideanSpace ℝ (Fin 2))} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ P ∩ activeConflictSet own intr) :
    max (earliestArrival intr p) (earliestArrival own p) ∈ regionCollisionTimes own intr P := by
  obtain ⟨hpc, hW⟩ := mem_activeConflictSet_iff.mp hp.2
  rw [regionCollisionTimes_eq_biUnion hown hintr]
  exact Set.mem_biUnion hp ⟨le_rfl, (w_iff_max_le_min hown hintr hpc).mp hW⟩

private lemma rightEndpoint_mem_regionCollisionTimes {own intr : TurnBounds}
    (hown : own.IsOneSidedTurn) (hintr : intr.IsOneSidedTurn)
    {P : Set (EuclideanSpace ℝ (Fin 2))} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ P ∩ activeConflictSet own intr) :
    min (latestArrival intr p) (latestArrival own p) ∈ regionCollisionTimes own intr P := by
  obtain ⟨hpc, hW⟩ := mem_activeConflictSet_iff.mp hp.2
  rw [regionCollisionTimes_eq_biUnion hown hintr]
  exact Set.mem_biUnion hp ⟨(w_iff_max_le_min hown hintr hpc).mp hW, le_rfl⟩

/-- When `P ∩ activeConflictSet own intr` is nonempty, `regionEarliestTime own intr P` is the
greatest lower bound of `regionCollisionTimes own intr P`. -/
theorem isGLB_regionEarliestTime {own intr : TurnBounds} (hown : own.IsOneSidedTurn)
    (hintr : intr.IsOneSidedTurn) {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hne : (P ∩ activeConflictSet own intr).Nonempty) :
    IsGLB (regionCollisionTimes own intr P) (regionEarliestTime own intr P) := by
  set f : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p ↦ max (earliestArrival intr p) (earliestArrival own p)
  have hbdd : BddBelow (f '' (P ∩ activeConflictSet own intr)) := ⟨0, by
    rintro _ ⟨p, hp, rfl⟩
    have hpc := (mem_activeConflictSet_iff.mp hp.2).1
    exact (earliestArrival_pos hown (mem_conflictArea_iff.mp hpc).1).le.trans (le_max_right _ _)⟩
  have hlb_eq : lowerBounds (regionCollisionTimes own intr P) =
      lowerBounds (f '' (P ∩ activeConflictSet own intr)) := by
    ext x; simp only [mem_lowerBounds]
    refine ⟨fun hx y hy ↦ ?_, fun hx t ht ↦ ?_⟩
    · rcases hy with ⟨p, hp, rfl⟩
      exact hx _ (leftEndpoint_mem_regionCollisionTimes hown hintr hp)
    · rw [regionCollisionTimes_eq_biUnion hown hintr] at ht
      obtain ⟨p, hp, ht_icc⟩ := Set.mem_iUnion₂.mp ht
      exact (hx (f p) ⟨p, hp, rfl⟩).trans ht_icc.1
  rw [IsGLB, IsGreatest, hlb_eq, regionEarliestTime_def]
  exact isGLB_csInf (hne.image f) hbdd

/-- Real-valued latest collision time within region `P` when bounded above. -/
noncomputable def regionLatestTimeReal (own intr : TurnBounds)
    (P : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  sSup ((fun p ↦ min (latestArrival intr p) (latestArrival own p)) ''
    (P ∩ activeConflictSet own intr))

/-- Definitional unfolding of `regionLatestTimeReal`. -/
theorem regionLatestTimeReal_def (own intr : TurnBounds) (P : Set (EuclideanSpace ℝ (Fin 2))) :
    regionLatestTimeReal own intr P =
      sSup ((fun p ↦ min (latestArrival intr p) (latestArrival own p)) ''
        (P ∩ activeConflictSet own intr)) := by rfl

/-- When `P ∩ activeConflictSet own intr` is nonempty and `regionCollisionTimes own intr P` is
bounded above, `regionLatestTimeReal own intr P` is its least upper bound. -/
theorem isLUB_regionLatestTimeReal {own intr : TurnBounds} (hown : own.IsOneSidedTurn)
    (hintr : intr.IsOneSidedTurn) {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hne : (P ∩ activeConflictSet own intr).Nonempty)
    (hbdd : BddAbove (regionCollisionTimes own intr P)) :
    IsLUB (regionCollisionTimes own intr P) (regionLatestTimeReal own intr P) := by
  set g : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p ↦ min (latestArrival intr p) (latestArrival own p)
  have hsub : g '' (P ∩ activeConflictSet own intr) ⊆ regionCollisionTimes own intr P := by
    rintro _ ⟨p, hp, rfl⟩; exact rightEndpoint_mem_regionCollisionTimes hown hintr hp
  have hub_eq : upperBounds (regionCollisionTimes own intr P) =
      upperBounds (g '' (P ∩ activeConflictSet own intr)) := by
    ext x; simp only [mem_upperBounds]
    refine ⟨fun hx y hy ↦ hx y (hsub hy), fun hx t ht ↦ ?_⟩
    rw [regionCollisionTimes_eq_biUnion hown hintr] at ht
    obtain ⟨p, hp, ht_icc⟩ := Set.mem_iUnion₂.mp ht
    exact ht_icc.2.trans (hx (g p) ⟨p, hp, rfl⟩)
  rw [IsLUB, IsLeast, hub_eq, regionLatestTimeReal_def]
  exact isLUB_csSup (hne.image g) (hbdd.mono hsub)

/-- Extended-nonnegative-real latest collision time in region `P`, taking value `⊤` when
collision times in `P` are unbounded above. -/
noncomputable def regionLatestTime (own intr : TurnBounds)
    (P : Set (EuclideanSpace ℝ (Fin 2))) : ℝ≥0∞ :=
  ⨆ p ∈ P ∩ activeConflictSet own intr,
    ENNReal.ofReal (min (latestArrival intr p) (latestArrival own p))

/-- Definitional unfolding of `regionLatestTime`. -/
theorem regionLatestTime_def (own intr : TurnBounds) (P : Set (EuclideanSpace ℝ (Fin 2))) :
    regionLatestTime own intr P =
      ⨆ p ∈ P ∩ activeConflictSet own intr,
        ENNReal.ofReal (min (latestArrival intr p) (latestArrival own p)) := by rfl

/-- Whenever `regionCollisionTimes own intr P` is unbounded above, `regionLatestTime own intr P`
equals `⊤`. -/
theorem regionLatestTime_eq_top_of_not_bddAbove {own intr : TurnBounds}
    (hown : own.IsOneSidedTurn) (hintr : intr.IsOneSidedTurn)
    {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hunbdd : ¬ BddAbove (regionCollisionTimes own intr P)) :
    regionLatestTime own intr P = ⊤ := by
  by_contra hne_top
  refine hunbdd ⟨(regionLatestTime own intr P).toReal, fun t ht ↦ ?_⟩
  rw [regionCollisionTimes_eq_biUnion hown hintr] at ht
  obtain ⟨p, hp, ht_icc⟩ := Set.mem_iUnion₂.mp ht
  have hle_sup : ENNReal.ofReal (min (latestArrival intr p) (latestArrival own p)) ≤
      regionLatestTime own intr P := by
    rw [regionLatestTime_def]
    exact le_iSup₂ (f := fun q _ ↦ ENNReal.ofReal (min (latestArrival intr q)
      (latestArrival own q))) p hp
  exact ht_icc.2.trans ((ENNReal.ofReal_le_iff_le_toReal hne_top).mp hle_sup)

/-! ### Wave-Intersection Loci and Ordering Chambers -/

section Loci

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Leading-leading wave-intersection locus where both vehicles share earliest arrival time. -/
def locusLeadLead (teOwn teIntr : Plane → ℝ) : Set Plane := {p | teOwn p = teIntr p}
/-- Definitional unfolding of `locusLeadLead`. -/
theorem locusLeadLead_def (teOwn teIntr : Plane → ℝ) :
    locusLeadLead teOwn teIntr = {p | teOwn p = teIntr p} := by rfl
/-- Membership characterization for `locusLeadLead`. -/
@[simp, grind =] theorem mem_locusLeadLead_iff {teOwn teIntr : Plane → ℝ} {p : Plane} :
    p ∈ locusLeadLead teOwn teIntr ↔ teOwn p = teIntr p := by rfl

/-- Trailing-trailing wave-intersection locus where both vehicles share latest arrival time. -/
def locusTrailTrail (tlOwn tlIntr : Plane → ℝ) : Set Plane := {p | tlOwn p = tlIntr p}
/-- Definitional unfolding of `locusTrailTrail`. -/
theorem locusTrailTrail_def (tlOwn tlIntr : Plane → ℝ) :
    locusTrailTrail tlOwn tlIntr = {p | tlOwn p = tlIntr p} := by rfl
/-- Membership characterization for `locusTrailTrail`. -/
@[simp, grind =] theorem mem_locusTrailTrail_iff {tlOwn tlIntr : Plane → ℝ} {p : Plane} :
    p ∈ locusTrailTrail tlOwn tlIntr ↔ tlOwn p = tlIntr p := by rfl

/-- Mixed locus where the ownship trailing wavefront meets the intruder leading wavefront. -/
def locusOwnTrailIntrLead (tlOwn teIntr : Plane → ℝ) : Set Plane := {p | tlOwn p = teIntr p}
/-- Definitional unfolding of `locusOwnTrailIntrLead`. -/
theorem locusOwnTrailIntrLead_def (tlOwn teIntr : Plane → ℝ) :
    locusOwnTrailIntrLead tlOwn teIntr = {p | tlOwn p = teIntr p} := by rfl
/-- Membership characterization for `locusOwnTrailIntrLead`. -/
@[simp, grind =] theorem mem_locusOwnTrailIntrLead_iff {tlOwn teIntr : Plane → ℝ} {p : Plane} :
    p ∈ locusOwnTrailIntrLead tlOwn teIntr ↔ tlOwn p = teIntr p := by rfl

/-- Mixed locus where the intruder trailing wavefront meets the ownship leading wavefront. -/
def locusIntrTrailOwnLead (tlIntr teOwn : Plane → ℝ) : Set Plane := {p | tlIntr p = teOwn p}
/-- Definitional unfolding of `locusIntrTrailOwnLead`. -/
theorem locusIntrTrailOwnLead_def (tlIntr teOwn : Plane → ℝ) :
    locusIntrTrailOwnLead tlIntr teOwn = {p | tlIntr p = teOwn p} := by rfl
/-- Membership characterization for `locusIntrTrailOwnLead`. -/
@[simp, grind =] theorem mem_locusIntrTrailOwnLead_iff {tlIntr teOwn : Plane → ℝ} {p : Plane} :
    p ∈ locusIntrTrailOwnLead tlIntr teOwn ↔ tlIntr p = teOwn p := by rfl

/-- Arrival time `(dist p center - c) / v` of an isotropically expanding circular wavefront. -/
noncomputable def circularArrivalTime (center : Plane) (v c : ℝ) (p : Plane) : ℝ :=
  (dist p center - c) / v
/-- Unapplied definitional equality for `circularArrivalTime`. -/
theorem circularArrivalTime_def (center : Plane) (v c : ℝ) :
    circularArrivalTime center v c = fun p ↦ (dist p center - c) / v := by rfl
/-- Pointwise evaluation of `circularArrivalTime`. -/
@[simp, grind =] theorem circularArrivalTime_apply (center : Plane) (v c : ℝ) (p : Plane) :
    circularArrivalTime center v c p = (dist p center - c) / v := by rfl

/-- Algebraic equation of the leading-leading locus for two positive-speed circular wavefronts. -/
theorem mem_locusLeadLead_circularArrivalTime_iff {c₁ c₂ : Plane} {v₁ v₂ o₁ o₂ : ℝ}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) {p : Plane} :
    p ∈ locusLeadLead (circularArrivalTime c₁ v₁ o₁) (circularArrivalTime c₂ v₂ o₂) ↔
      v₂ * (dist p c₁ - o₁) = v₁ * (dist p c₂ - o₂) := by
  rw [mem_locusLeadLead_iff, circularArrivalTime_apply, circularArrivalTime_apply,
    div_eq_div_iff hv₁.ne' hv₂.ne']
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Safe ordering chamber where the ownship departs strictly before the intruder can arrive. -/
def locusRegionA (tlOwn teIntr : Plane → ℝ) : Set Plane := {p | tlOwn p < teIntr p}
/-- Definitional unfolding of `locusRegionA`. -/
theorem locusRegionA_def (tlOwn teIntr : Plane → ℝ) :
    locusRegionA tlOwn teIntr = {p | tlOwn p < teIntr p} := by rfl
/-- Membership characterization for `locusRegionA`. -/
@[simp, grind =] theorem mem_locusRegionA_iff {tlOwn teIntr : Plane → ℝ} {p : Plane} :
    p ∈ locusRegionA tlOwn teIntr ↔ tlOwn p < teIntr p := by rfl

/-- Safe ordering chamber where the intruder departs strictly before the ownship can arrive. -/
def locusRegionE (tlIntr teOwn : Plane → ℝ) : Set Plane := {p | tlIntr p < teOwn p}
/-- Definitional unfolding of `locusRegionE`. -/
theorem locusRegionE_def (tlIntr teOwn : Plane → ℝ) :
    locusRegionE tlIntr teOwn = {p | tlIntr p < teOwn p} := by rfl
/-- Membership characterization for `locusRegionE`. -/
@[simp, grind =] theorem mem_locusRegionE_iff {tlIntr teOwn : Plane → ℝ} {p : Plane} :
    p ∈ locusRegionE tlIntr teOwn ↔ tlIntr p < teOwn p := by rfl

/-- Staggered overlap chamber with `teOwn p < teIntr p < tlOwn p < tlIntr p`. -/
def locusRegionB (teOwn tlOwn teIntr tlIntr : Plane → ℝ) : Set Plane :=
  {p | teOwn p < teIntr p ∧ teIntr p < tlOwn p ∧ tlOwn p < tlIntr p}
/-- Definitional unfolding of `locusRegionB`. -/
theorem locusRegionB_def (teOwn tlOwn teIntr tlIntr : Plane → ℝ) :
    locusRegionB teOwn tlOwn teIntr tlIntr =
      {p | teOwn p < teIntr p ∧ teIntr p < tlOwn p ∧ tlOwn p < tlIntr p} := by rfl
/-- Membership characterization for `locusRegionB`. -/
@[simp, grind =] theorem mem_locusRegionB_iff {teOwn tlOwn teIntr tlIntr : Plane → ℝ} {p : Plane} :
    p ∈ locusRegionB teOwn tlOwn teIntr tlIntr ↔
      teOwn p < teIntr p ∧ teIntr p < tlOwn p ∧ tlOwn p < tlIntr p := by rfl

/-- Containment overlap chamber with `teIntr p < teOwn p < tlOwn p < tlIntr p`. -/
def locusRegionC (teOwn tlOwn teIntr tlIntr : Plane → ℝ) : Set Plane :=
  {p | teIntr p < teOwn p ∧ teOwn p < tlOwn p ∧ tlOwn p < tlIntr p}
/-- Definitional unfolding of `locusRegionC`. -/
theorem locusRegionC_def (teOwn tlOwn teIntr tlIntr : Plane → ℝ) :
    locusRegionC teOwn tlOwn teIntr tlIntr =
      {p | teIntr p < teOwn p ∧ teOwn p < tlOwn p ∧ tlOwn p < tlIntr p} := by rfl
/-- Membership characterization for `locusRegionC`. -/
@[simp, grind =] theorem mem_locusRegionC_iff {teOwn tlOwn teIntr tlIntr : Plane → ℝ} {p : Plane} :
    p ∈ locusRegionC teOwn tlOwn teIntr tlIntr ↔
      teIntr p < teOwn p ∧ teOwn p < tlOwn p ∧ tlOwn p < tlIntr p := by rfl

/-- Symmetric containment overlap chamber with `teOwn p < teIntr p < tlIntr p < tlOwn p`. -/
def locusRegionCSymm (teOwn tlOwn teIntr tlIntr : Plane → ℝ) : Set Plane :=
  {p | teOwn p < teIntr p ∧ teIntr p < tlIntr p ∧ tlIntr p < tlOwn p}
/-- Definitional unfolding of `locusRegionCSymm`. -/
theorem locusRegionCSymm_def (teOwn tlOwn teIntr tlIntr : Plane → ℝ) :
    locusRegionCSymm teOwn tlOwn teIntr tlIntr =
      {p | teOwn p < teIntr p ∧ teIntr p < tlIntr p ∧ tlIntr p < tlOwn p} := by rfl
/-- Membership characterization for `locusRegionCSymm`. -/
@[simp, grind =] theorem mem_locusRegionCSymm_iff {teOwn tlOwn teIntr tlIntr : Plane → ℝ}
    {p : Plane} : p ∈ locusRegionCSymm teOwn tlOwn teIntr tlIntr ↔
      teOwn p < teIntr p ∧ teIntr p < tlIntr p ∧ tlIntr p < tlOwn p := by rfl

/-- Staggered overlap chamber with `teIntr p < teOwn p < tlIntr p < tlOwn p`. -/
def locusRegionD (teOwn tlOwn teIntr tlIntr : Plane → ℝ) : Set Plane :=
  {p | teIntr p < teOwn p ∧ teOwn p < tlIntr p ∧ tlIntr p < tlOwn p}
/-- Definitional unfolding of `locusRegionD`. -/
theorem locusRegionD_def (teOwn tlOwn teIntr tlIntr : Plane → ℝ) :
    locusRegionD teOwn tlOwn teIntr tlIntr =
      {p | teIntr p < teOwn p ∧ teOwn p < tlIntr p ∧ tlIntr p < tlOwn p} := by rfl
/-- Membership characterization for `locusRegionD`. -/
@[simp, grind =] theorem mem_locusRegionD_iff {teOwn tlOwn teIntr tlIntr : Plane → ℝ} {p : Plane} :
    p ∈ locusRegionD teOwn tlOwn teIntr tlIntr ↔
      teIntr p < teOwn p ∧ teOwn p < tlIntr p ∧ tlIntr p < tlOwn p := by rfl

/-- Arrival intervals have empty intersection throughout `locusRegionA`. -/
theorem Icc_inter_eq_empty_of_mem_locusRegionA {teOwn tlOwn teIntr tlIntr : Plane → ℝ} {p : Plane}
    (hp : p ∈ locusRegionA tlOwn teIntr) :
    Set.Icc (teOwn p) (tlOwn p) ∩ Set.Icc (teIntr p) (tlIntr p) = ∅ := by
  rw [Set.Icc_inter_Icc, Set.Icc_eq_empty_iff]
  exact fun hle ↦ not_lt_of_ge ((le_max_right _ _).trans (hle.trans (min_le_left _ _))) hp

/-- Arrival intervals have empty intersection throughout `locusRegionE`. -/
theorem Icc_inter_eq_empty_of_mem_locusRegionE {teOwn tlOwn teIntr tlIntr : Plane → ℝ} {p : Plane}
    (hp : p ∈ locusRegionE tlIntr teOwn) :
    Set.Icc (teOwn p) (tlOwn p) ∩ Set.Icc (teIntr p) (tlIntr p) = ∅ := by
  rw [Set.Icc_inter_Icc, Set.Icc_eq_empty_iff]
  exact fun hle ↦ not_lt_of_ge ((le_max_left _ _).trans (hle.trans (min_le_right _ _))) hp

/-- In `locusRegionA` of exact arrival bounds, no conflict wave visits `p` and no collision is
possible at `p`. -/
theorem safety_of_mem_locusRegionA {own intr : TurnBounds} (hown : own.IsOneSidedTurn)
    (hintr : intr.IsOneSidedTurn) {p : Plane}
    (hp : p ∈ locusRegionA (latestArrival own) (earliestArrival intr)) :
    ¬ CollisionPossibleAt own intr p ∧ ∀ t, p ∉ conflictWave own intr t := by
  rw [mem_locusRegionA_iff] at hp
  refine ⟨fun hcol ↦ ?_, fun t hmem ↦ ?_⟩
  · obtain ⟨hpc, hW⟩ := (collisionPossibleAt_iff hown hintr).mp hcol
    have hle := (w_iff_max_le_min hown hintr hpc).mp hW
    linarith [le_max_left (earliestArrival intr p) (earliestArrival own p),
      min_le_right (latestArrival intr p) (latestArrival own p)]
  · obtain ⟨ho, hi⟩ := mem_conflictWave_iff.mp hmem
    linarith [(mem_positionWave_iff.mp ho).2.2, (mem_positionWave_iff.mp hi).2.1]

/-- In `locusRegionE` of exact arrival bounds, no conflict wave visits `p` and no collision is
possible at `p`. -/
theorem safety_of_mem_locusRegionE {own intr : TurnBounds} (hown : own.IsOneSidedTurn)
    (hintr : intr.IsOneSidedTurn) {p : Plane}
    (hp : p ∈ locusRegionE (latestArrival intr) (earliestArrival own)) :
    ¬ CollisionPossibleAt own intr p ∧ ∀ t, p ∉ conflictWave own intr t := by
  rw [mem_locusRegionE_iff] at hp
  refine ⟨fun hcol ↦ ?_, fun t hmem ↦ ?_⟩
  · obtain ⟨hpc, hW⟩ := (collisionPossibleAt_iff hown hintr).mp hcol
    have hle := (w_iff_max_le_min hown hintr hpc).mp hW
    linarith [le_max_right (earliestArrival intr p) (earliestArrival own p),
      min_le_left (latestArrival intr p) (latestArrival own p)]
  · obtain ⟨ho, hi⟩ := mem_conflictWave_iff.mp hmem
    linarith [(mem_positionWave_iff.mp ho).2.1, (mem_positionWave_iff.mp hi).2.2]

/-- Exact overlap interval `[teIntr p, tlOwn p]` on `locusRegionB`. -/
theorem Icc_inter_eq_of_mem_locusRegionB {teOwn tlOwn teIntr tlIntr : Plane → ℝ} {p : Plane}
    (hp : p ∈ locusRegionB teOwn tlOwn teIntr tlIntr) :
    Set.Icc (teOwn p) (tlOwn p) ∩ Set.Icc (teIntr p) (tlIntr p) =
      Set.Icc (teIntr p) (tlOwn p) := by
  rw [Set.Icc_inter_Icc, max_eq_right hp.1.le, min_eq_left hp.2.2.le]

/-- Exact overlap interval `[teOwn p, tlOwn p]` on `locusRegionC`. -/
theorem Icc_inter_eq_of_mem_locusRegionC {teOwn tlOwn teIntr tlIntr : Plane → ℝ} {p : Plane}
    (hp : p ∈ locusRegionC teOwn tlOwn teIntr tlIntr) :
    Set.Icc (teOwn p) (tlOwn p) ∩ Set.Icc (teIntr p) (tlIntr p) =
      Set.Icc (teOwn p) (tlOwn p) := by
  rw [Set.Icc_inter_Icc, max_eq_left hp.1.le, min_eq_left hp.2.2.le]

/-- Exact overlap interval `[teIntr p, tlIntr p]` on `locusRegionCSymm`. -/
theorem Icc_inter_eq_of_mem_locusRegionCSymm {teOwn tlOwn teIntr tlIntr : Plane → ℝ} {p : Plane}
    (hp : p ∈ locusRegionCSymm teOwn tlOwn teIntr tlIntr) :
    Set.Icc (teOwn p) (tlOwn p) ∩ Set.Icc (teIntr p) (tlIntr p) =
      Set.Icc (teIntr p) (tlIntr p) := by
  rw [Set.Icc_inter_Icc, max_eq_right hp.1.le, min_eq_right hp.2.2.le]

/-- Exact overlap interval `[teOwn p, tlIntr p]` on `locusRegionD`. -/
theorem Icc_inter_eq_of_mem_locusRegionD {teOwn tlOwn teIntr tlIntr : Plane → ℝ} {p : Plane}
    (hp : p ∈ locusRegionD teOwn tlOwn teIntr tlIntr) :
    Set.Icc (teOwn p) (tlOwn p) ∩ Set.Icc (teIntr p) (tlIntr p) =
      Set.Icc (teOwn p) (tlIntr p) := by
  rw [Set.Icc_inter_Icc, max_eq_left hp.1.le, min_eq_right hp.2.2.le]

/-- Chamber decomposition off the four wave-intersection loci: whenever `teOwn p < tlOwn p` and
`teIntr p < tlIntr p`, every point outside the four loci belongs to a unique chamber among
`{locusRegionA, locusRegionB, locusRegionC, locusRegionCSymm, locusRegionD, locusRegionE}`. -/
theorem existsUnique_locusChamber_of_notMem_loci {teOwn tlOwn teIntr tlIntr : Plane → ℝ}
    {p : Plane} (hOwn : teOwn p < tlOwn p) (hIntr : teIntr p < tlIntr p)
    (hloci : p ∉ locusLeadLead teOwn teIntr ∪ locusTrailTrail tlOwn tlIntr ∪
      locusOwnTrailIntrLead tlOwn teIntr ∪ locusIntrTrailOwnLead tlIntr teOwn) :
    ∃! i : Fin 6, p ∈ ![locusRegionA tlOwn teIntr, locusRegionB teOwn tlOwn teIntr tlIntr,
      locusRegionC teOwn tlOwn teIntr tlIntr, locusRegionCSymm teOwn tlOwn teIntr tlIntr,
      locusRegionD teOwn tlOwn teIntr tlIntr, locusRegionE tlIntr teOwn] i := by
  simp only [Set.mem_union, mem_locusLeadLead_iff, mem_locusTrailTrail_iff,
    mem_locusOwnTrailIntrLead_iff, mem_locusIntrTrailOwnLead_iff] at hloci
  push Not at hloci
  obtain ⟨⟨⟨hne1, hne2⟩, hne3⟩, hne4⟩ := hloci
  have hex : ∃ i : Fin 6, p ∈ ![locusRegionA tlOwn teIntr,
      locusRegionB teOwn tlOwn teIntr tlIntr, locusRegionC teOwn tlOwn teIntr tlIntr,
      locusRegionCSymm teOwn tlOwn teIntr tlIntr, locusRegionD teOwn tlOwn teIntr tlIntr,
      locusRegionE tlIntr teOwn] i := by
    rcases lt_or_gt_of_ne hne3 with hA | hgt3
    · exact ⟨0, hA⟩
    · rcases lt_or_gt_of_ne hne4 with hE | hgt4
      · exact ⟨5, hE⟩
      · rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1 <;>
          rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
        · exact ⟨1, hlt1, hgt3, hlt2⟩
        · exact ⟨3, hlt1, hIntr, hgt2⟩
        · exact ⟨2, hgt1, hOwn, hlt2⟩
        · exact ⟨4, hgt1, hgt4, hgt2⟩
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all <;> linarith

/-- Under the window-width bound `tlOwn p - teOwn p ≤ tlIntr p - teIntr p`, `locusRegionCSymm`
cannot contain `p`. -/
theorem notMem_locusRegionCSymm_of_width_le {teOwn tlOwn teIntr tlIntr : Plane → ℝ} {p : Plane}
    (hw : tlOwn p - teOwn p ≤ tlIntr p - teIntr p) :
    p ∉ locusRegionCSymm teOwn tlOwn teIntr tlIntr := by
  rw [mem_locusRegionCSymm_iff]; rintro ⟨h1, _, h3⟩; linarith

/-- Global emptiness of `locusRegionCSymm` when ownship windows are never wider than intruder
windows. -/
theorem locusRegionCSymm_eq_empty_of_width_le {teOwn tlOwn teIntr tlIntr : Plane → ℝ}
    (hw : ∀ p, tlOwn p - teOwn p ≤ tlIntr p - teIntr p) :
    locusRegionCSymm teOwn tlOwn teIntr tlIntr = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun p ↦ notMem_locusRegionCSymm_of_width_le (hw p)

/-- Five-chamber exhaustion off the four loci under `tlOwn p - teOwn p ≤ tlIntr p - teIntr p`:
every point outside the four loci belongs to a unique chamber among `{A, B, C, D, E}`. -/
theorem existsUnique_five_locusChambers_of_width_le {teOwn tlOwn teIntr tlIntr : Plane → ℝ}
    {p : Plane} (hOwn : teOwn p < tlOwn p) (hIntr : teIntr p < tlIntr p)
    (hw : tlOwn p - teOwn p ≤ tlIntr p - teIntr p)
    (hloci : p ∉ locusLeadLead teOwn teIntr ∪ locusTrailTrail tlOwn tlIntr ∪
      locusOwnTrailIntrLead tlOwn teIntr ∪ locusIntrTrailOwnLead tlIntr teOwn) :
    ∃! i : Fin 5, p ∈ ![locusRegionA tlOwn teIntr, locusRegionB teOwn tlOwn teIntr tlIntr,
      locusRegionC teOwn tlOwn teIntr tlIntr, locusRegionD teOwn tlOwn teIntr tlIntr,
      locusRegionE tlIntr teOwn] i := by
  obtain ⟨k, hk, _⟩ := existsUnique_locusChamber_of_notMem_loci hOwn hIntr hloci
  have hk3 : k ≠ 3 := by rintro rfl; exact notMem_locusRegionCSymm_of_width_le hw hk
  have hex : ∃ i : Fin 5, p ∈ ![locusRegionA tlOwn teIntr,
      locusRegionB teOwn tlOwn teIntr tlIntr, locusRegionC teOwn tlOwn teIntr tlIntr,
      locusRegionD teOwn tlOwn teIntr tlIntr, locusRegionE tlIntr teOwn] i := by
    fin_cases k
    · exact ⟨0, hk⟩
    · exact ⟨1, hk⟩
    · exact ⟨2, hk⟩
    · exact absurd rfl hk3
    · exact ⟨3, hk⟩
    · exact ⟨4, hk⟩
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all <;> linarith

private lemma dist_planarPoint_zero_y (x₁ x₂ : ℝ) :
    dist (EuclideanGeometry.planarPoint x₁ 0) (EuclideanGeometry.planarPoint x₂ 0) = |x₁ - x₂| := by
  rw [dist_eq_norm]
  have hsq : ‖EuclideanGeometry.planarPoint x₁ 0 - EuclideanGeometry.planarPoint x₂ 0‖ ^ 2 =
      (x₁ - x₂) ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]

/-- Explicit expanding-annulus configuration with centers `(0, 0)` and `(10, 0)` simultaneously
realizing all five chambers `locusRegionA`, `locusRegionB`, `locusRegionC`, `locusRegionD`, and
`locusRegionE` at explicit planar points. -/
theorem exists_five_locusRegions_circularArrivalTime :
    let cₒ := EuclideanGeometry.planarPoint 0 0
    let cᵢ := EuclideanGeometry.planarPoint 10 0
    let teOwn := circularArrivalTime cₒ 2 0
    let tlOwn := circularArrivalTime cₒ 1 0
    let teIntr := circularArrivalTime cᵢ 3 0
    let tlIntr := circularArrivalTime cᵢ (1 / 2) 0
    EuclideanGeometry.planarPoint 1 0 ∈ locusRegionA tlOwn teIntr ∧
      EuclideanGeometry.planarPoint 3 0 ∈ locusRegionB teOwn tlOwn teIntr tlIntr ∧
      EuclideanGeometry.planarPoint 5 0 ∈ locusRegionC teOwn tlOwn teIntr tlIntr ∧
      EuclideanGeometry.planarPoint 7 0 ∈ locusRegionD teOwn tlOwn teIntr tlIntr ∧
      EuclideanGeometry.planarPoint 9 0 ∈ locusRegionE tlIntr teOwn := by
  simp only [mem_locusRegionA_iff, mem_locusRegionB_iff, mem_locusRegionC_iff,
    mem_locusRegionD_iff, mem_locusRegionE_iff, circularArrivalTime_apply, dist_planarPoint_zero_y]
  norm_num

/-! ### Critical-Point Localization for Earliest Conflict Time -/

/-- Continuity of `circularArrivalTime center v c` on the Euclidean plane. -/
theorem continuous_circularArrivalTime (center : Plane) (v c : ℝ) :
    Continuous (circularArrivalTime center v c) := by
  rw [circularArrivalTime_def]
  exact ((continuous_id.dist continuous_const).sub continuous_const).div_const v

/-- Convexity of `circularArrivalTime center v c` on `Set.univ` for `0 < v`. -/
theorem convexOn_univ_circularArrivalTime (center : Plane) {v : ℝ} (hv : 0 < v) (c : ℝ) :
    ConvexOn ℝ Set.univ (circularArrivalTime center v c) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [circularArrivalTime_apply, smul_eq_mul]
  have hdist := (convexOn_univ_dist center).2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hdist
  have hnum : dist (a • x + b • y) center - c ≤
      a * (dist x center - c) + b * (dist y center - c) := by
    calc
      dist (a • x + b • y) center - c
          ≤ (a * dist x center + b * dist y center) - (a + b) * c := by rw [hab]; linarith
      _ = a * (dist x center - c) + b * (dist y center - c) := by ring
  calc
    (dist (a • x + b • y) center - c) / v
        ≤ (a * (dist x center - c) + b * (dist y center - c)) / v :=
      div_le_div_of_nonneg_right hnum hv.le
    _ = a * ((dist x center - c) / v) + b * ((dist y center - c) / v) := by ring

/-- Pointwise maximum of two positive-speed circular arrival times is continuous and convex. -/
theorem convexOn_univ_max_circularArrivalTime (cₒ cᵢ : Plane) {vₒ vᵢ : ℝ} (hvₒ : 0 < vₒ)
    (hvᵢ : 0 < vᵢ) (oₒ oᵢ : ℝ) :
    Continuous (fun p ↦ max (circularArrivalTime cₒ vₒ oₒ p) (circularArrivalTime cᵢ vᵢ oᵢ p)) ∧
      ConvexOn ℝ Set.univ
        (fun p ↦ max (circularArrivalTime cₒ vₒ oₒ p) (circularArrivalTime cᵢ vᵢ oᵢ p)) :=
  ⟨(continuous_circularArrivalTime cₒ vₒ oₒ).max (continuous_circularArrivalTime cᵢ vᵢ oᵢ),
    (convexOn_univ_circularArrivalTime cₒ hvₒ oₒ).sup
      (convexOn_univ_circularArrivalTime cᵢ hvᵢ oᵢ)⟩

/-- Every unconstrained local minimizer of a globally convex function on the plane is a global
minimizer. -/
theorem isMinOn_univ_of_convexOn_of_isLocalMin {τe : Plane → ℝ} (hconv : ConvexOn ℝ Set.univ τe)
    {p : Plane} (hloc : IsLocalMin τe p) : ∀ q, τe p ≤ τe q := by
  intro q
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hloc
  let d := ‖q - p‖ + 1
  have hd : 0 < d := by positivity
  let t := min (1 / 2) (r / (2 * d))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hr (by positivity))
  have ht_lt : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let z := (1 - t) • p + t • q
  have hz_mem : z ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_eq_norm, show z - p = t • (q - p) by dsimp [z]; module,
      norm_smul, Real.norm_of_nonneg ht_pos.le]
    have htd : t * d ≤ r / 2 := by
      calc
        t * d ≤ (r / (2 * d)) * d := mul_le_mul_of_nonneg_right (min_le_right _ _) hd.le
        _ = r / 2 := by field_simp [hd.ne']
    linarith [mul_lt_mul_of_pos_left (show ‖q - p‖ < d by dsimp [d]; linarith) ht_pos]
  have hge : τe p ≤ τe z := hball hz_mem
  have hle : τe z ≤ (1 - t) * τe p + t * τe q := by
    simpa only [smul_eq_mul] using hconv.2 (mem_univ p) (mem_univ q)
      (show 0 ≤ 1 - t by linarith) ht_pos.le (by ring)
  nlinarith

/-- Attainment of `IsLeast (τe '' K)` on any nonempty compact set `K`. -/
theorem exists_isLeast_of_isCompact {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty)
    {τe : Plane → ℝ} (hτe : Continuous τe) : ∃ p ∈ K, IsLeast (τe '' K) (τe p) := by
  obtain ⟨p, hpK, hmin⟩ := hK.exists_isMinOn hne hτe.continuousOn
  exact ⟨p, hpK, ⟨p, hpK, rfl⟩, by rintro _ ⟨q, hqK, rfl⟩; exact hmin hqK⟩

/-- Every minimizer of `τe` over `K` either satisfies `IsLocalMin τe` or lies on `frontier K`. -/
theorem isLocalMin_or_mem_frontier_of_isLeast {K : Set Plane} {τe : Plane → ℝ} {p : Plane}
    (hpK : p ∈ K) (hle : IsLeast (τe '' K) (τe p)) : IsLocalMin τe p ∨ p ∈ frontier K := by
  by_cases hp_int : p ∈ interior K
  · exact Or.inl ((show IsMinOn τe K p from fun q hq ↦ hle.2 ⟨q, hq, rfl⟩).isLocalMin
      (mem_nhds_iff.mpr ⟨interior K, interior_subset, isOpen_interior, hp_int⟩))
  · exact Or.inr ⟨subset_closure hpK, hp_int⟩

/-- On any nonempty compact set `K`, a continuous function `τe` attains its minimum at a point in
`K` satisfying `IsLocalMin τe` or lying in `frontier K`. -/
theorem exists_isLeast_isLocalMin_or_mem_frontier {K : Set Plane} (hK : IsCompact K)
    (hne : K.Nonempty) {τe : Plane → ℝ} (hτe : Continuous τe) :
    ∃ p ∈ K, IsLeast (τe '' K) (τe p) ∧ (IsLocalMin τe p ∨ p ∈ frontier K) := by
  obtain ⟨p, hpK, hleast⟩ := exists_isLeast_of_isCompact hK hne hτe
  exact ⟨p, hpK, hleast, isLocalMin_or_mem_frontier_of_isLeast hpK hleast⟩

/-- Away from its center, a positive-speed circular arrival time has no local minimum. -/
theorem not_isLocalMin_circularArrivalTime_of_ne {center : Plane} {v : ℝ} (hv : 0 < v) (c : ℝ)
    {p : Plane} (hne : p ≠ center) : ¬ IsLocalMin (circularArrivalTime center v c) p := by
  intro hloc
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hloc
  have hd : 0 < ‖p - center‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let t := min (1 / 2) (r / (2 * ‖p - center‖))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hr (by positivity))
  have ht_lt : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let q := p - t • (p - center)
  have hq_mem : q ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_eq_norm, show q - p = -(t • (p - center)) by simp [q],
      norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hle : t * ‖p - center‖ ≤ r / 2 := by
      calc
        t * ‖p - center‖ ≤ (r / (2 * ‖p - center‖)) * ‖p - center‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hd.le
        _ = r / 2 := by field_simp [hd.ne']
    linarith
  have hge : circularArrivalTime center v c p ≤ circularArrivalTime center v c q := hball hq_mem
  have hdist_lt : dist q center < dist p center := by
    rw [dist_eq_norm, dist_eq_norm, show q - center = (1 - t) • (p - center) by dsimp [q]; module,
      norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith
  simp only [circularArrivalTime_apply] at hge
  linarith [div_lt_div_of_pos_right (sub_lt_sub_right hdist_lt c) hv]

/-- First-touch localization: any unconstrained local minimizer of the maximum of two
positive-speed circular arrival times lies on `locusLeadLead` or equals one of the centers. -/
theorem mem_locusLeadLead_or_eq_center_of_isLocalMin_max {cₒ cᵢ : Plane} {vₒ vᵢ : ℝ}
    (hvₒ : 0 < vₒ) (hvᵢ : 0 < vᵢ) (oₒ oᵢ : ℝ) {p : Plane}
    (hmin : IsLocalMin
      (fun q ↦ max (circularArrivalTime cₒ vₒ oₒ q) (circularArrivalTime cᵢ vᵢ oᵢ q)) p) :
    p ∈ locusLeadLead (circularArrivalTime cₒ vₒ oₒ) (circularArrivalTime cᵢ vᵢ oᵢ) ∨
      p = cₒ ∨ p = cᵢ := by
  set fₒ := circularArrivalTime cₒ vₒ oₒ
  set fᵢ := circularArrivalTime cᵢ vᵢ oᵢ
  rcases lt_trichotomy (fₒ p) (fᵢ p) with hlt | heq | hgt
  · by_cases hpc : p = cᵢ
    · exact Or.inr (Or.inr hpc)
    · exfalso
      have hnhds : {q | fₒ q < fᵢ q} ∈ 𝓝 p :=
        (isOpen_lt (continuous_circularArrivalTime cₒ vₒ oₒ)
          (continuous_circularArrivalTime cᵢ vᵢ oᵢ)).mem_nhds hlt
      have hlocᵢ : IsLocalMin fᵢ p := by
        filter_upwards [hmin, hnhds] with q hq hlt_q
        calc fᵢ p = max (fₒ p) (fᵢ p) := (max_eq_right hlt.le).symm
          _ ≤ max (fₒ q) (fᵢ q) := hq
          _ = fᵢ q := max_eq_right hlt_q.le
      exact not_isLocalMin_circularArrivalTime_of_ne hvᵢ oᵢ hpc hlocᵢ
  · exact Or.inl heq
  · by_cases hpc : p = cₒ
    · exact Or.inr (Or.inl hpc)
    · exfalso
      have hnhds : {q | fᵢ q < fₒ q} ∈ 𝓝 p :=
        (isOpen_lt (continuous_circularArrivalTime cᵢ vᵢ oᵢ)
          (continuous_circularArrivalTime cₒ vₒ oₒ)).mem_nhds hgt
      have hlocₒ : IsLocalMin fₒ p := by
        filter_upwards [hmin, hnhds] with q hq hgt_q
        calc fₒ p = max (fₒ p) (fᵢ p) := (max_eq_left hgt.le).symm
          _ ≤ max (fₒ q) (fᵢ q) := hq
          _ = fₒ q := max_eq_left hgt_q.le
      exact not_isLocalMin_circularArrivalTime_of_ne hvₒ oₒ hpc hlocₒ

/-- Critical-point localization for circular earliest conflict time on any nonempty compact set
`K`: the minimum is attained in `frontier K`, on `locusLeadLead`, or at a wavefront center. -/
theorem exists_isLeast_max_circularArrivalTime_critical {K : Set Plane} (hK : IsCompact K)
    (hne : K.Nonempty) (cₒ cᵢ : Plane) {vₒ vᵢ : ℝ} (hvₒ : 0 < vₒ) (hvᵢ : 0 < vᵢ) (oₒ oᵢ : ℝ) :
    ∃ p ∈ K,
      IsLeast
        ((fun q ↦ max (circularArrivalTime cₒ vₒ oₒ q) (circularArrivalTime cᵢ vᵢ oᵢ q)) '' K)
        (max (circularArrivalTime cₒ vₒ oₒ p) (circularArrivalTime cᵢ vᵢ oᵢ p)) ∧
        (p ∈ frontier K ∨
          p ∈ locusLeadLead (circularArrivalTime cₒ vₒ oₒ) (circularArrivalTime cᵢ vᵢ oᵢ) ∨
          p = cₒ ∨ p = cᵢ) := by
  have hcont := (convexOn_univ_max_circularArrivalTime cₒ cᵢ hvₒ hvᵢ oₒ oᵢ).1
  obtain ⟨p, hpK, hleast, hloc | hfr⟩ := exists_isLeast_isLocalMin_or_mem_frontier hK hne hcont
  · exact ⟨p, hpK, hleast, Or.inr (mem_locusLeadLead_or_eq_center_of_isLocalMin_max
      hvₒ hvᵢ oₒ oᵢ hloc)⟩
  · exact ⟨p, hpK, hleast, Or.inl hfr⟩

/-- Active conflict subregion of `P` where wave arrival windows overlap. -/
def activeWavePoly (P : Set Plane) (teOwn tlOwn teIntr tlIntr : Plane → ℝ) : Set Plane :=
  {p ∈ P | max (teIntr p) (teOwn p) ≤ min (tlIntr p) (tlOwn p)}
/-- Definitional unfolding of `activeWavePoly`. -/
theorem activeWavePoly_def (P : Set Plane) (teOwn tlOwn teIntr tlIntr : Plane → ℝ) :
    activeWavePoly P teOwn tlOwn teIntr tlIntr =
      {p ∈ P | max (teIntr p) (teOwn p) ≤ min (tlIntr p) (tlOwn p)} := by rfl
/-- Membership characterization for `activeWavePoly`. -/
@[simp, grind =] theorem mem_activeWavePoly_iff {P : Set Plane}
    {teOwn tlOwn teIntr tlIntr : Plane → ℝ} {p : Plane} :
    p ∈ activeWavePoly P teOwn tlOwn teIntr tlIntr ↔
      p ∈ P ∧ max (teIntr p) (teOwn p) ≤ min (tlIntr p) (tlOwn p) := by rfl

/-- For `P ⊆ conflictArea own intr`, `activeWavePoly` with exact arrival bounds equals
`P ∩ activeConflictSet own intr`. -/
theorem activeWavePoly_eq_inter_activeConflictSet {own intr : TurnBounds}
    (hown : own.IsOneSidedTurn) (hintr : intr.IsOneSidedTurn) {P : Set Plane}
    (hP : P ⊆ conflictArea own intr) :
    activeWavePoly P (earliestArrival own) (latestArrival own)
        (earliestArrival intr) (latestArrival intr) = P ∩ activeConflictSet own intr := by
  ext p; simp only [mem_activeWavePoly_iff, Set.mem_inter_iff, mem_activeConflictSet_iff]
  exact ⟨fun ⟨hp, hle⟩ ↦ ⟨hp, hP hp, (w_iff_max_le_min hown hintr (hP hp)).mpr hle⟩,
    fun ⟨hp, hpc, hW⟩ ↦ ⟨hp, (w_iff_max_le_min hown hintr hpc).mp hW⟩⟩

/-- Frontier localization for `activeWavePoly`: for continuous arrival bounds satisfying
`teOwn ≤ tlOwn` and `teIntr ≤ tlIntr` on `P`, every frontier point of `activeWavePoly` lies on
`frontier P` or on one of the two mixed leading-trailing loci. -/
theorem frontier_activeWavePoly_subset {P : Set Plane} {teOwn tlOwn teIntr tlIntr : Plane → ℝ}
    (hteOwn : Continuous teOwn) (htlOwn : Continuous tlOwn)
    (hteIntr : Continuous teIntr) (htlIntr : Continuous tlIntr)
    (hOwn : ∀ p ∈ P, teOwn p ≤ tlOwn p) (hIntr : ∀ p ∈ P, teIntr p ≤ tlIntr p) :
    frontier (activeWavePoly P teOwn tlOwn teIntr tlIntr) ⊆
      frontier P ∪ locusOwnTrailIntrLead tlOwn teIntr ∪ locusIntrTrailOwnLead tlIntr teOwn := by
  intro p hp
  set A := activeWavePoly P teOwn tlOwn teIntr tlIntr
  have hp_clP : p ∈ closure P := closure_mono (s := A) (fun _ hq ↦ hq.1) hp.1
  have hsub1 : A ⊆ {q | teIntr q ≤ tlOwn q} :=
    fun _ hq ↦ (le_max_left _ _).trans (hq.2.trans (min_le_right _ _))
  have hsub2 : A ⊆ {q | teOwn q ≤ tlIntr q} :=
    fun _ hq ↦ (le_max_right _ _).trans (hq.2.trans (min_le_left _ _))
  have hp1 : teIntr p ≤ tlOwn p := (isClosed_le hteIntr htlOwn).closure_subset_iff.mpr hsub1 hp.1
  have hp2 : teOwn p ≤ tlIntr p := (isClosed_le hteOwn htlIntr).closure_subset_iff.mpr hsub2 hp.1
  by_contra hnot
  simp only [Set.mem_union, mem_locusOwnTrailIntrLead_iff, mem_locusIntrTrailOwnLead_iff] at hnot
  push Not at hnot
  obtain ⟨⟨hnot_fr, hne1⟩, hne2⟩ := hnot
  have hp_intP : p ∈ interior P := by by_contra hn; exact hnot_fr ⟨hp_clP, hn⟩
  let U := interior P ∩ {q | teIntr q < tlOwn q} ∩ {q | teOwn q < tlIntr q}
  have hU_open : IsOpen U :=
    (isOpen_interior.inter (isOpen_lt hteIntr htlOwn)).inter (isOpen_lt hteOwn htlIntr)
  have hpU : p ∈ U := ⟨⟨hp_intP, lt_of_le_of_ne hp1 hne1.symm⟩, lt_of_le_of_ne hp2 hne2.symm⟩
  have hUA : U ⊆ A := fun q ⟨⟨hq_int, hq1⟩, hq2⟩ ↦
    ⟨interior_subset hq_int, max_le (le_min (hIntr q (interior_subset hq_int)) hq1.le)
      (le_min hq2.le (hOwn q (interior_subset hq_int)))⟩
  exact hp.2 (mem_interior.mpr ⟨U, hUA, hU_open, hpU⟩)

/-- For continuous arrival bounds on a closed region `P`, `activeWavePoly` is closed. -/
theorem isClosed_activeWavePoly {P : Set Plane} (hP : IsClosed P)
    {teOwn tlOwn teIntr tlIntr : Plane → ℝ}
    (hteOwn : Continuous teOwn) (htlOwn : Continuous tlOwn)
    (hteIntr : Continuous teIntr) (htlIntr : Continuous tlIntr) :
    IsClosed (activeWavePoly P teOwn tlOwn teIntr tlIntr) :=
  hP.isClosed_le (hteIntr.max hteOwn).continuousOn (htlIntr.min htlOwn).continuousOn

/-- For continuous arrival bounds on a compact region `P`, `activeWavePoly` is compact. -/
theorem isCompact_activeWavePoly {P : Set Plane} (hP : IsCompact P)
    {teOwn tlOwn teIntr tlIntr : Plane → ℝ}
    (hteOwn : Continuous teOwn) (htlOwn : Continuous tlOwn)
    (hteIntr : Continuous teIntr) (htlIntr : Continuous tlIntr) :
    IsCompact (activeWavePoly P teOwn tlOwn teIntr tlIntr) :=
  hP.of_isClosed_subset
    (isClosed_activeWavePoly hP.isClosed hteOwn htlOwn hteIntr htlIntr)
    (fun _ hp ↦ hp.1)

private lemma exists_ne_mem_openSegment_of_notMem_extremePoints {P : Set Plane} {p : Plane}
    (hpP : p ∈ P) (hp_ext : p ∉ Set.extremePoints ℝ P) :
    ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ p ∈ openSegment ℝ a b := by
  rw [mem_extremePoints] at hp_ext
  push Not at hp_ext
  obtain ⟨a, haP, b, hbP, hp_seg, hne⟩ := hp_ext hpP
  refine ⟨a, haP, b, hbP, ?_, hp_seg⟩
  rintro rfl
  rw [openSegment_same, Set.mem_singleton_iff] at hp_seg
  exact hne hp_seg.symm hp_seg.symm

private lemma exists_pos_forall_abs_lt_add_smul_mem {P : Set Plane} (hconv : Convex ℝ P)
    {a b p : Plane} (ha : a ∈ P) (hb : b ∈ P) (hp_seg : p ∈ openSegment ℝ a b)
    {U : Set Plane} (hU_open : IsOpen U) (hpU : p ∈ U) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ → p + t • (b - a) ∈ U ∩ P := by
  rw [openSegment_eq_image] at hp_seg
  obtain ⟨θ₀, ⟨hθ₀_pos, hθ₀_lt⟩, hθ₀_eq⟩ := hp_seg
  dsimp only at hθ₀_eq
  have hcont : Continuous (fun t : ℝ ↦ p + t • (b - a)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨r, hr_pos, hr_ball⟩ :=
    Metric.isOpen_iff.mp (hU_open.preimage hcont) 0 (by simpa using hpU)
  refine ⟨min r (min θ₀ (1 - θ₀)), lt_min hr_pos (lt_min hθ₀_pos (sub_pos.mpr hθ₀_lt)),
    fun t ht ↦ ?_⟩
  have htr : t ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact ht.trans_le (min_le_left _ _)
  have hmem_U : p + t • (b - a) ∈ U := hr_ball htr
  have ht_min : |t| < min θ₀ (1 - θ₀) := ht.trans_le (min_le_right _ _)
  have hθ_mem : θ₀ + t ∈ Set.Ioo (0 : ℝ) 1 := by
    rcases abs_lt.mp ht_min with ⟨hlo, hhi⟩
    have h1 : -θ₀ < t := by linarith [min_le_left θ₀ (1 - θ₀)]
    have h2 : t < 1 - θ₀ := hhi.trans_le (min_le_right θ₀ (1 - θ₀))
    exact ⟨by linarith, by linarith⟩
  have h_eq : (1 - (θ₀ + t)) • a + (θ₀ + t) • b = p + t • (b - a) := by
    calc (1 - (θ₀ + t)) • a + (θ₀ + t) • b
        = ((1 - θ₀) • a + θ₀ • b) + t • (b - a) := by module
      _ = p + t • (b - a) := by rw [hθ₀_eq]
  have hmem_P : p + t • (b - a) ∈ P := by
    refine hconv.openSegment_subset ha hb ?_
    rw [openSegment_eq_image]
    exact ⟨θ₀ + t, hθ_mem, h_eq⟩
  exact ⟨hmem_U, hmem_P⟩

private lemma inner_eq_zero_of_isMinOn_open_ball {P : Set Plane} (hconv : Convex ℝ P)
    {a b p c : Plane} (ha : a ∈ P) (hb : b ∈ P) (hp_seg : p ∈ openSegment ℝ a b)
    {v : ℝ} (o : ℝ) (hv : 0 < v) {U : Set Plane} (hU_open : IsOpen U) (hpU : p ∈ U)
    (hmin : ∀ q ∈ U ∩ P, circularArrivalTime c v o p ≤ circularArrivalTime c v o q) :
    ⟪p - c, b - a⟫_ℝ = 0 := by
  obtain ⟨δ, hδ, hmem⟩ := exists_pos_forall_abs_lt_add_smul_mem hconv ha hb hp_seg hU_open hpU
  have hsq : ∀ t : ℝ, |t| < δ → 0 ≤ 2 * t * ⟪p - c, b - a⟫_ℝ + t ^ 2 * ‖b - a‖ ^ 2 := by
    intro t ht
    have hle := hmin (p + t • (b - a)) (hmem t ht)
    simp only [circularArrivalTime_apply] at hle
    have hdist : dist p c ≤ dist (p + t • (b - a)) c := by
      have := mul_le_mul_of_nonneg_right hle hv.le
      rw [div_mul_cancel₀ _ hv.ne', div_mul_cancel₀ _ hv.ne'] at this
      linarith
    rw [dist_eq_norm, dist_eq_norm] at hdist
    have hsq_le : ‖p - c‖ ^ 2 ≤ ‖p - c + t • (b - a)‖ ^ 2 := by
      have h1 : p + t • (b - a) - c = p - c + t • (b - a) := by abel
      rw [← h1]
      exact sq_le_sq' (by linarith [norm_nonneg (p - c), norm_nonneg (p + t • (b - a) - c)]) hdist
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs] at hsq_le
    linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let t := min (δ / 2) (-⟪p - c, b - a⟫_ℝ / (‖b - a‖ ^ 2 + 1))
    have ht_pos : 0 < t := lt_min (half_pos hδ) (div_pos (neg_pos.mpr hlt) (by positivity))
    have ht_abs : |t| < δ := by
      rw [abs_of_pos ht_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hbad := hsq t ht_abs
    have hden : 0 < ‖b - a‖ ^ 2 + 1 := by positivity
    have hmul : t * (‖b - a‖ ^ 2 + 1) ≤ -⟪p - c, b - a⟫_ℝ :=
      (le_div_iff₀ hden).mp (min_le_right _ _)
    have h1 : t * (t * (‖b - a‖ ^ 2 + 1)) ≤ t * (-⟪p - c, b - a⟫_ℝ) :=
      mul_le_mul_of_nonneg_left hmul ht_pos.le
    nlinarith [sq_pos_of_pos ht_pos]
  · let t := -min (δ / 2) (⟪p - c, b - a⟫_ℝ / (‖b - a‖ ^ 2 + 1))
    have hnt_pos : 0 < -t := by
      dsimp [t]; rw [neg_neg]; exact lt_min (half_pos hδ) (div_pos hgt (by positivity))
    have ht_abs : |t| < δ := by
      rw [← abs_neg, abs_of_pos hnt_pos]
      dsimp [t]; rw [neg_neg]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hbad := hsq t ht_abs
    have hden : 0 < ‖b - a‖ ^ 2 + 1 := by positivity
    have hmul : -t * (‖b - a‖ ^ 2 + 1) ≤ ⟪p - c, b - a⟫_ℝ := by
      refine (le_div_iff₀ hden).mp ?_
      dsimp [t]; rw [neg_neg]; exact min_le_right _ _
    have h1 : (-t) * ((-t) * (‖b - a‖ ^ 2 + 1)) ≤ (-t) * ⟪p - c, b - a⟫_ℝ :=
      mul_le_mul_of_nonneg_left hmul hnt_pos.le
    nlinarith [sq_pos_of_pos hnt_pos]

/-- Critical-point localization on `activeWavePoly` for circular earliest conflict time: the
minimum over a nonempty `activeWavePoly P ...` on a compact convex set `P` is attained at an
extreme point of `P`, on `locusLeadLead`, on either mixed locus, at a center, or at an interior
point of a segment of `P` tangent to a leading circular wavefront. -/
theorem exists_isLeast_max_circularArrivalTime_activeWavePoly {P : Set Plane} (hP : IsCompact P)
    (hconv : Convex ℝ P) (cₒ cᵢ : Plane) {vₑₒ vₑᵢ : ℝ} (hvₑₒ : 0 < vₑₒ) (hvₑᵢ : 0 < vₑᵢ)
    (oₑₒ oₑᵢ : ℝ) {tlOwn tlIntr : Plane → ℝ} (htlOwn : Continuous tlOwn)
    (htlIntr : Continuous tlIntr)
    (hOwn : ∀ p ∈ P, circularArrivalTime cₒ vₑₒ oₑₒ p ≤ tlOwn p)
    (hIntr : ∀ p ∈ P, circularArrivalTime cᵢ vₑᵢ oₑᵢ p ≤ tlIntr p)
    (hne : (activeWavePoly P (circularArrivalTime cₒ vₑₒ oₑₒ) tlOwn
      (circularArrivalTime cᵢ vₑᵢ oₑᵢ) tlIntr).Nonempty) :
    ∃ p ∈ activeWavePoly P (circularArrivalTime cₒ vₑₒ oₑₒ) tlOwn
        (circularArrivalTime cᵢ vₑᵢ oₑᵢ) tlIntr,
      IsLeast
        ((fun q ↦ max (circularArrivalTime cₒ vₑₒ oₑₒ q) (circularArrivalTime cᵢ vₑᵢ oₑᵢ q)) ''
          activeWavePoly P (circularArrivalTime cₒ vₑₒ oₑₒ) tlOwn
            (circularArrivalTime cᵢ vₑᵢ oₑᵢ) tlIntr)
        (max (circularArrivalTime cₒ vₑₒ oₑₒ p) (circularArrivalTime cᵢ vₑᵢ oₑᵢ p)) ∧
        (p ∈ Set.extremePoints ℝ P ∨
          p ∈ locusLeadLead (circularArrivalTime cₒ vₑₒ oₑₒ) (circularArrivalTime cᵢ vₑᵢ oₑᵢ) ∨
          p ∈ locusOwnTrailIntrLead tlOwn (circularArrivalTime cᵢ vₑᵢ oₑᵢ) ∨
          p ∈ locusIntrTrailOwnLead tlIntr (circularArrivalTime cₒ vₑₒ oₑₒ) ∨
          p = cₒ ∨ p = cᵢ ∨
          ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ p ∈ openSegment ℝ a b ∧
            (⟪p - cₒ, b - a⟫_ℝ = 0 ∨ ⟪p - cᵢ, b - a⟫_ℝ = 0)) := by
  set teOwn := circularArrivalTime cₒ vₑₒ oₑₒ
  set teIntr := circularArrivalTime cᵢ vₑᵢ oₑᵢ
  set A := activeWavePoly P teOwn tlOwn teIntr tlIntr
  have hteOwn : Continuous teOwn := continuous_circularArrivalTime cₒ vₑₒ oₑₒ
  have hteIntr : Continuous teIntr := continuous_circularArrivalTime cᵢ vₑᵢ oₑᵢ
  have hA : IsCompact A := isCompact_activeWavePoly hP hteOwn htlOwn hteIntr htlIntr
  have hf : Continuous (fun q ↦ max (teOwn q) (teIntr q)) := hteOwn.max hteIntr
  obtain ⟨p, hpA, hleast, hloc | _⟩ := exists_isLeast_isLocalMin_or_mem_frontier hA hne hf
  · obtain hll | hcₒ | hcᵢ :=
      mem_locusLeadLead_or_eq_center_of_isLocalMin_max hvₑₒ hvₑᵢ oₑₒ oₑᵢ hloc
    · exact ⟨p, hpA, hleast, Or.inr (Or.inl hll)⟩
    · exact ⟨p, hpA, hleast, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hcₒ))))⟩
    · exact ⟨p, hpA, hleast, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hcᵢ)))))⟩
  · refine ⟨p, hpA, hleast, ?_⟩
    by_cases hp_ext : p ∈ Set.extremePoints ℝ P
    · exact Or.inl hp_ext
    by_cases hll : p ∈ locusLeadLead teOwn teIntr
    · exact Or.inr (Or.inl hll)
    by_cases hot : p ∈ locusOwnTrailIntrLead tlOwn teIntr
    · exact Or.inr (Or.inr (Or.inl hot))
    by_cases hit : p ∈ locusIntrTrailOwnLead tlIntr teOwn
    · exact Or.inr (Or.inr (Or.inr (Or.inl hit)))
    by_cases hcₒ : p = cₒ
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hcₒ))))
    by_cases hcᵢ : p = cᵢ
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hcᵢ)))))
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))
    obtain ⟨a, haP, b, hbP, hab, hp_seg⟩ :=
      exists_ne_mem_openSegment_of_notMem_extremePoints hpA.1 hp_ext
    refine ⟨a, haP, b, hbP, hab, hp_seg, ?_⟩
    have h1_lt : teIntr p < tlOwn p := by
      have hle : teIntr p ≤ tlOwn p :=
        (le_max_left _ _).trans (hpA.2.trans (min_le_right _ _))
      exact lt_of_le_of_ne hle (fun h ↦ hot h.symm)
    have h2_lt : teOwn p < tlIntr p := by
      have hle : teOwn p ≤ tlIntr p :=
        (le_max_right _ _).trans (hpA.2.trans (min_le_left _ _))
      exact lt_of_le_of_ne hle (fun h ↦ hit h.symm)
    have hmem_A : ∀ q ∈ P, teIntr q < tlOwn q → teOwn q < tlIntr q → q ∈ A :=
      fun q hqP hq1 hq2 ↦ ⟨hqP, max_le (le_min (hIntr q hqP) hq1.le) (le_min hq2.le (hOwn q hqP))⟩
    rcases lt_or_gt_of_ne (show teOwn p ≠ teIntr p from hll) with hlt | hgt
    · right
      let U := {q | teIntr q < tlOwn q} ∩ {q | teOwn q < tlIntr q} ∩ {q | teOwn q < teIntr q}
      have hU_open : IsOpen U :=
        ((isOpen_lt hteIntr htlOwn).inter (isOpen_lt hteOwn htlIntr)).inter
          (isOpen_lt hteOwn hteIntr)
      have hpU : p ∈ U := ⟨⟨h1_lt, h2_lt⟩, hlt⟩
      refine inner_eq_zero_of_isMinOn_open_ball hconv haP hbP hp_seg oₑᵢ hvₑᵢ hU_open hpU
        fun q ⟨⟨⟨hq1, hq2⟩, hq_ord⟩, hqP⟩ ↦ ?_
      have hqA := hmem_A q hqP hq1 hq2
      have hmin_q : max (teOwn p) (teIntr p) ≤ max (teOwn q) (teIntr q) :=
        hleast.2 ⟨q, hqA, rfl⟩
      rwa [max_eq_right hlt.le, max_eq_right hq_ord.le] at hmin_q
    · left
      let U := {q | teIntr q < tlOwn q} ∩ {q | teOwn q < tlIntr q} ∩ {q | teIntr q < teOwn q}
      have hU_open : IsOpen U :=
        ((isOpen_lt hteIntr htlOwn).inter (isOpen_lt hteOwn htlIntr)).inter
          (isOpen_lt hteIntr hteOwn)
      have hpU : p ∈ U := ⟨⟨h1_lt, h2_lt⟩, hgt⟩
      refine inner_eq_zero_of_isMinOn_open_ball hconv haP hbP hp_seg oₑₒ hvₑₒ hU_open hpU
        fun q ⟨⟨⟨hq1, hq2⟩, hq_ord⟩, hqP⟩ ↦ ?_
      have hqA := hmem_A q hqP hq1 hq2
      have hmin_q : max (teOwn p) (teIntr p) ≤ max (teOwn q) (teIntr q) :=
        hleast.2 ⟨q, hqA, rfl⟩
      rwa [max_eq_left hgt.le, max_eq_left hq_ord.le] at hmin_q

/-- Finite critical-point evaluation for earliest conflict time. -/
theorem isLeast_inf'_of_exists_le {K : Set Plane} {S : Finset Plane} (hS : S.Nonempty)
    (hSK : (S : Set Plane) ⊆ K) (τe : Plane → ℝ) (hmin : ∃ p ∈ S, ∀ q ∈ K, τe p ≤ τe q) :
    IsLeast (τe '' K) (S.inf' hS τe) := by
  obtain ⟨p, hpS, hpmin⟩ := hmin
  rw [le_antisymm (Finset.inf'_le τe hpS) (Finset.le_inf' hS _ fun s hs ↦ hpmin s (hSK hs))]
  exact ⟨⟨p, hSK hpS, rfl⟩, by rintro _ ⟨q, hqK, rfl⟩; exact hpmin q hqK⟩

/-! ### Boundary Localization and Unbounded Open-Polygon Ray Theorem for Latest Conflict Time -/

private lemma exists_unit_orth_nonneg_inner (u₁ u₂ : Plane) :
    ∃ n : Plane, ‖n‖ = 1 ∧ ⟪u₁, n⟫_ℝ = 0 ∧ 0 ≤ ⟪u₂, n⟫_ℝ := by
  have hex_orth : ∃ w : Plane, ‖w‖ = 1 ∧ ⟪u₁, w⟫_ℝ = 0 := by
    by_cases hu : u₁ = 0
    · refine ⟨EuclideanGeometry.planarPoint 1 0, ?_, by simp [hu]⟩
      rw [← EuclideanGeometry.unitDir_zero, EuclideanGeometry.norm_unitDir]
    · have hpos : 0 < ‖u₁‖ := norm_pos_iff.mpr hu
      let v := EuclideanGeometry.planarPoint (-u₁ 1) (u₁ 0)
      have hnv : ‖v‖ = ‖u₁‖ := by
        have hsq : ‖v‖ ^ 2 = ‖u₁‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
            Fin.sum_univ_two]; simp [v]; ring
        nlinarith [norm_nonneg v, norm_nonneg u₁]
      refine ⟨‖u₁‖⁻¹ • v, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), hnv, inv_mul_cancel₀ hpos.ne']
      · rw [inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two]
        simp only [v, EuclideanGeometry.planarPoint_apply_zero,
          EuclideanGeometry.planarPoint_apply_one, RCLike.inner_apply, conj_trivial]
        ring
  obtain ⟨w, hnw, horth⟩ := hex_orth
  by_cases h₂ : 0 ≤ ⟪u₂, w⟫_ℝ
  · exact ⟨w, hnw, horth, h₂⟩
  · refine ⟨-w, by rw [norm_neg, hnw], by rw [inner_neg_right, horth, neg_zero], ?_⟩
    rw [inner_neg_right]; linarith

private lemma norm_lt_norm_add_smul_of_inner_nonneg {u n : Plane} (hn : ‖n‖ = 1)
    (hinner : 0 ≤ ⟪u, n⟫_ℝ) {ε : ℝ} (hε : 0 < ε) : ‖u‖ < ‖u + ε • n‖ := by
  have hsq : ‖u‖ ^ 2 < ‖u + ε • n‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hε.le, hn, mul_one]
    nlinarith [sq_pos_of_pos hε]
  nlinarith [norm_nonneg u, norm_nonneg (u + ε • n)]

/-- Strict interior non-maximality of circular latest overlap: at every point in the plane, the
pointwise minimum of two positive-speed circular arrival times has no local maximum. -/
theorem not_isLocalMax_min_circularArrivalTime (cₒ cᵢ : Plane) {vₒ vᵢ : ℝ}
    (hvₒ : 0 < vₒ) (hvᵢ : 0 < vᵢ) (oₒ oᵢ : ℝ) (p : Plane) :
    ¬ IsLocalMax
      (fun q ↦ min (circularArrivalTime cₒ vₒ oₒ q) (circularArrivalTime cᵢ vᵢ oᵢ q)) p := by
  intro hmax
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hmax
  obtain ⟨n, hn, horth, hinner₂⟩ := exists_unit_orth_nonneg_inner (p - cₒ) (p - cᵢ)
  let ε := r / 2
  have hε : 0 < ε := half_pos hr
  let q := p + ε • n
  have hq_mem : q ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_eq_norm, show q - p = ε • n by simp [q],
      norm_smul, Real.norm_of_nonneg hε.le, hn, mul_one]
    dsimp [ε]; linarith
  have hle := hball hq_mem
  have hdₒ : dist p cₒ < dist q cₒ := by
    rw [dist_eq_norm, dist_eq_norm, show q - cₒ = (p - cₒ) + ε • n by dsimp [q]; abel]
    exact norm_lt_norm_add_smul_of_inner_nonneg hn (by linarith) hε
  have hdᵢ : dist p cᵢ < dist q cᵢ := by
    rw [dist_eq_norm, dist_eq_norm, show q - cᵢ = (p - cᵢ) + ε • n by dsimp [q]; abel]
    exact norm_lt_norm_add_smul_of_inner_nonneg hn hinner₂ hε
  have hltₒ : circularArrivalTime cₒ vₒ oₒ p < circularArrivalTime cₒ vₒ oₒ q :=
    div_lt_div_of_pos_right (sub_lt_sub_right hdₒ oₒ) hvₒ
  have hltᵢ : circularArrivalTime cᵢ vᵢ oᵢ p < circularArrivalTime cᵢ vᵢ oᵢ q :=
    div_lt_div_of_pos_right (sub_lt_sub_right hdᵢ oᵢ) hvᵢ
  exact not_lt_of_ge hle (lt_min ((min_le_left _ _).trans_lt hltₒ)
    ((min_le_right _ _).trans_lt hltᵢ))

/-- Boundary attainment of circular latest conflict time: on any nonempty compact set `K`, the
maximum of `min (circularArrivalTime cₒ vₒ oₒ) (circularArrivalTime cᵢ vᵢ oᵢ)` is attained on
`K ∩ frontier K`. -/
theorem exists_frontier_isGreatest_min_circularArrivalTime {K : Set Plane} (hK : IsCompact K)
    (hne : K.Nonempty) (cₒ cᵢ : Plane) {vₒ vᵢ : ℝ} (hvₒ : 0 < vₒ) (hvᵢ : 0 < vᵢ) (oₒ oᵢ : ℝ) :
    ∃ p ∈ K ∩ frontier K,
      IsGreatest
        ((fun q ↦ min (circularArrivalTime cₒ vₒ oₒ q) (circularArrivalTime cᵢ vᵢ oᵢ q)) '' K)
        (min (circularArrivalTime cₒ vₒ oₒ p) (circularArrivalTime cᵢ vᵢ oᵢ p)) := by
  set g : Plane → ℝ :=
    fun q ↦ min (circularArrivalTime cₒ vₒ oₒ q) (circularArrivalTime cᵢ vᵢ oᵢ q)
  have hg : Continuous g :=
    (continuous_circularArrivalTime cₒ vₒ oₒ).min (continuous_circularArrivalTime cᵢ vᵢ oᵢ)
  obtain ⟨p, hpK, hmax⟩ := hK.exists_isMaxOn hne hg.continuousOn
  refine ⟨p, ⟨hpK, subset_closure hpK, fun hp_int ↦ ?_⟩,
    ⟨p, hpK, rfl⟩, by rintro _ ⟨q, hqK, rfl⟩; exact hmax hqK⟩
  exact not_isLocalMax_min_circularArrivalTime cₒ cᵢ hvₒ hvᵢ oₒ oᵢ p
    (hmax.isLocalMax (mem_nhds_iff.mpr ⟨interior K, interior_subset, isOpen_interior, hp_int⟩))

private lemma not_isMaxOn_open_ball_of_openSegment {P : Set Plane} (hconv : Convex ℝ P)
    {a b p c : Plane} (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b) (hp_seg : p ∈ openSegment ℝ a b)
    {v : ℝ} (o : ℝ) (hv : 0 < v) {U : Set Plane} (hU_open : IsOpen U) (hpU : p ∈ U) :
    ∃ q ∈ U ∩ P, circularArrivalTime c v o p < circularArrivalTime c v o q := by
  obtain ⟨δ, hδ, hmem⟩ := exists_pos_forall_abs_lt_add_smul_mem hconv ha hb hp_seg hU_open hpU
  let t := δ / 2
  have ht_pos : 0 < t := half_pos hδ
  have ht_abs : |t| < δ := by rw [abs_of_pos ht_pos]; exact half_lt_self hδ
  have hnt_abs : |-t| < δ := by rw [abs_neg]; exact ht_abs
  let q₁ := p + t • (b - a)
  let q₂ := p + (-t) • (b - a)
  have hq₁ : q₁ ∈ U ∩ P := hmem t ht_abs
  have hq₂ : q₂ ∈ U ∩ P := hmem (-t) hnt_abs
  have hd_pos : 0 < ‖t • (b - a)‖ :=
    norm_pos_iff.mpr (smul_ne_zero ht_pos.ne' (sub_ne_zero.mpr hab.symm))
  have hpar : ‖q₁ - c‖ ^ 2 + ‖q₂ - c‖ ^ 2 = 2 * ‖p - c‖ ^ 2 + 2 * ‖t • (b - a)‖ ^ 2 := by
    have h1 : q₁ - c = (p - c) + t • (b - a) := by dsimp [q₁]; abel
    have h2 : q₂ - c = (p - c) - t • (b - a) := by dsimp [q₂]; rw [neg_smul]; abel
    rw [h1, h2]
    rw [norm_add_sq_real (p - c), norm_sub_sq_real (p - c)]
    ring
  have hlt_sq : ‖p - c‖ ^ 2 < ‖q₁ - c‖ ^ 2 ∨ ‖p - c‖ ^ 2 < ‖q₂ - c‖ ^ 2 := by
    by_contra hnot
    push Not at hnot
    nlinarith [sq_pos_of_pos hd_pos]
  rcases hlt_sq with hlt₁ | hlt₂
  · refine ⟨q₁, hq₁, ?_⟩
    simp only [circularArrivalTime_apply]
    have hd : dist p c < dist q₁ c := by
      rw [dist_eq_norm, dist_eq_norm]; nlinarith [norm_nonneg (p - c), norm_nonneg (q₁ - c)]
    exact div_lt_div_of_pos_right (sub_lt_sub_right hd o) hv
  · refine ⟨q₂, hq₂, ?_⟩
    simp only [circularArrivalTime_apply]
    have hd : dist p c < dist q₂ c := by
      rw [dist_eq_norm, dist_eq_norm]; nlinarith [norm_nonneg (p - c), norm_nonneg (q₂ - c)]
    exact div_lt_div_of_pos_right (sub_lt_sub_right hd o) hv

/-- Critical-point localization on `activeWavePoly` for circular latest conflict time: the
maximum over a nonempty `activeWavePoly P ...` on a compact convex set `P` is attained on
`frontier (activeWavePoly P ...)` at an extreme point of `P`, on `locusTrailTrail`, or on either
mixed leading-trailing locus. -/
theorem exists_isGreatest_min_circularArrivalTime_activeWavePoly {P : Set Plane}
    (hP : IsCompact P) (hconv : Convex ℝ P) (cₒ cᵢ : Plane) {vₗₒ vₗᵢ : ℝ}
    (hvₗₒ : 0 < vₗₒ) (hvₗᵢ : 0 < vₗᵢ) (oₗₒ oₗᵢ : ℝ) {teOwn teIntr : Plane → ℝ}
    (hteOwn : Continuous teOwn) (hteIntr : Continuous teIntr)
    (hOwn : ∀ p ∈ P, teOwn p ≤ circularArrivalTime cₒ vₗₒ oₗₒ p)
    (hIntr : ∀ p ∈ P, teIntr p ≤ circularArrivalTime cᵢ vₗᵢ oₗᵢ p)
    (hne : (activeWavePoly P teOwn (circularArrivalTime cₒ vₗₒ oₗₒ)
      teIntr (circularArrivalTime cᵢ vₗᵢ oₗᵢ)).Nonempty) :
    ∃ p ∈ activeWavePoly P teOwn (circularArrivalTime cₒ vₗₒ oₗₒ)
        teIntr (circularArrivalTime cᵢ vₗᵢ oₗᵢ),
      IsGreatest
        ((fun q ↦ min (circularArrivalTime cₒ vₗₒ oₗₒ q) (circularArrivalTime cᵢ vₗᵢ oₗᵢ q)) ''
          activeWavePoly P teOwn (circularArrivalTime cₒ vₗₒ oₗₒ)
            teIntr (circularArrivalTime cᵢ vₗᵢ oₗᵢ))
        (min (circularArrivalTime cₒ vₗₒ oₗₒ p) (circularArrivalTime cᵢ vₗᵢ oₗᵢ p)) ∧
        p ∈ frontier (activeWavePoly P teOwn (circularArrivalTime cₒ vₗₒ oₗₒ)
          teIntr (circularArrivalTime cᵢ vₗᵢ oₗᵢ)) ∧
        (p ∈ Set.extremePoints ℝ P ∨
          p ∈ locusTrailTrail (circularArrivalTime cₒ vₗₒ oₗₒ)
            (circularArrivalTime cᵢ vₗᵢ oₗᵢ) ∨
          p ∈ locusOwnTrailIntrLead (circularArrivalTime cₒ vₗₒ oₗₒ) teIntr ∨
          p ∈ locusIntrTrailOwnLead (circularArrivalTime cᵢ vₗᵢ oₗᵢ) teOwn) := by
  set tlOwn := circularArrivalTime cₒ vₗₒ oₗₒ
  set tlIntr := circularArrivalTime cᵢ vₗᵢ oₗᵢ
  set A := activeWavePoly P teOwn tlOwn teIntr tlIntr
  set g : Plane → ℝ := fun q ↦ min (tlOwn q) (tlIntr q)
  have htlOwn : Continuous tlOwn := continuous_circularArrivalTime cₒ vₗₒ oₗₒ
  have htlIntr : Continuous tlIntr := continuous_circularArrivalTime cᵢ vₗᵢ oₗᵢ
  have hA : IsCompact A := isCompact_activeWavePoly hP hteOwn htlOwn hteIntr htlIntr
  have hg : Continuous g := htlOwn.min htlIntr
  obtain ⟨p, hpA, hmax⟩ := hA.exists_isMaxOn hne hg.continuousOn
  have hgreat : IsGreatest (g '' A) (g p) :=
    ⟨⟨p, hpA, rfl⟩, by rintro _ ⟨q, hqA, rfl⟩; exact hmax hqA⟩
  have hp_frA : p ∈ frontier A := by
    refine ⟨subset_closure hpA, fun hp_int ↦ ?_⟩
    exact not_isLocalMax_min_circularArrivalTime cₒ cᵢ hvₗₒ hvₗᵢ oₗₒ oₗᵢ p
      (hmax.isLocalMax (mem_nhds_iff.mpr ⟨interior A, interior_subset, isOpen_interior, hp_int⟩))
  refine ⟨p, hpA, hgreat, hp_frA, ?_⟩
  by_cases hp_ext : p ∈ Set.extremePoints ℝ P
  · exact Or.inl hp_ext
  by_cases htt : p ∈ locusTrailTrail tlOwn tlIntr
  · exact Or.inr (Or.inl htt)
  by_cases hot : p ∈ locusOwnTrailIntrLead tlOwn teIntr
  · exact Or.inr (Or.inr (Or.inl hot))
  by_cases hit : p ∈ locusIntrTrailOwnLead tlIntr teOwn
  · exact Or.inr (Or.inr (Or.inr hit))
  exfalso
  obtain ⟨a, haP, b, hbP, hab, hp_seg⟩ :=
    exists_ne_mem_openSegment_of_notMem_extremePoints hpA.1 hp_ext
  have h1_lt : teIntr p < tlOwn p := by
    have hle : teIntr p ≤ tlOwn p :=
      (le_max_left _ _).trans (hpA.2.trans (min_le_right _ _))
    exact lt_of_le_of_ne hle (fun h ↦ hot h.symm)
  have h2_lt : teOwn p < tlIntr p := by
    have hle : teOwn p ≤ tlIntr p :=
      (le_max_right _ _).trans (hpA.2.trans (min_le_left _ _))
    exact lt_of_le_of_ne hle (fun h ↦ hit h.symm)
  have hmem_A : ∀ q ∈ P, teIntr q < tlOwn q → teOwn q < tlIntr q → q ∈ A :=
    fun q hqP hq1 hq2 ↦ ⟨hqP, max_le (le_min (hIntr q hqP) hq1.le) (le_min hq2.le (hOwn q hqP))⟩
  rcases lt_or_gt_of_ne (show tlOwn p ≠ tlIntr p from htt) with hlt | hgt
  · let U := {q | teIntr q < tlOwn q} ∩ {q | teOwn q < tlIntr q} ∩ {q | tlOwn q < tlIntr q}
    have hU_open : IsOpen U :=
      ((isOpen_lt hteIntr htlOwn).inter (isOpen_lt hteOwn htlIntr)).inter
        (isOpen_lt htlOwn htlIntr)
    have hpU : p ∈ U := ⟨⟨h1_lt, h2_lt⟩, hlt⟩
    obtain ⟨q, ⟨⟨⟨hq1, hq2⟩, hq_ord⟩, hqP⟩, hq_gt⟩ :=
      not_isMaxOn_open_ball_of_openSegment hconv haP hbP hab hp_seg oₗₒ hvₗₒ hU_open hpU
    have hqA := hmem_A q hqP hq1 hq2
    have hle : g q ≤ g p := hmax hqA
    dsimp [g] at hle
    rw [min_eq_left hq_ord.le, min_eq_left hlt.le] at hle
    linarith
  · let U := {q | teIntr q < tlOwn q} ∩ {q | teOwn q < tlIntr q} ∩ {q | tlIntr q < tlOwn q}
    have hU_open : IsOpen U :=
      ((isOpen_lt hteIntr htlOwn).inter (isOpen_lt hteOwn htlIntr)).inter
        (isOpen_lt htlIntr htlOwn)
    have hpU : p ∈ U := ⟨⟨h1_lt, h2_lt⟩, hgt⟩
    obtain ⟨q, ⟨⟨⟨hq1, hq2⟩, hq_ord⟩, hqP⟩, hq_gt⟩ :=
      not_isMaxOn_open_ball_of_openSegment hconv haP hbP hab hp_seg oₗᵢ hvₗᵢ hU_open hpU
    have hqA := hmem_A q hqP hq1 hq2
    have hle : g q ≤ g p := hmax hqA
    dsimp [g] at hle
    rw [min_eq_right hq_ord.le, min_eq_right hgt.le] at hle
    linarith

/-- Explicit nonempty compact convex box witness realizing both critical-point localization
theorems on `activeWavePoly`. -/
theorem activeWavePoly_critical_nonempty_witness :
    let cₒ := EuclideanGeometry.planarPoint 0 0
    let cᵢ := EuclideanGeometry.planarPoint 6 0
    let teOwn := circularArrivalTime cₒ 2 0
    let tlOwn := circularArrivalTime cₒ 1 0
    let teIntr := circularArrivalTime cᵢ 2 0
    let tlIntr := circularArrivalTime cᵢ 1 0
    let P : Set Plane := {p | p 0 ∈ Set.Icc (1 : ℝ) 5 ∧ p 1 ∈ Set.Icc (-1 : ℝ) 1}
    let A := activeWavePoly P teOwn tlOwn teIntr tlIntr
    IsCompact P ∧ Convex ℝ P ∧ A.Nonempty ∧
      (∃ p ∈ A, IsLeast ((fun q ↦ max (teOwn q) (teIntr q)) '' A) (max (teOwn p) (teIntr p)) ∧
        (p ∈ Set.extremePoints ℝ P ∨ p ∈ locusLeadLead teOwn teIntr ∨
          p ∈ locusOwnTrailIntrLead tlOwn teIntr ∨ p ∈ locusIntrTrailOwnLead tlIntr teOwn ∨
          p = cₒ ∨ p = cᵢ ∨ ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ p ∈ openSegment ℝ a b ∧
            (⟪p - cₒ, b - a⟫_ℝ = 0 ∨ ⟪p - cᵢ, b - a⟫_ℝ = 0))) ∧
      (∃ p ∈ A, IsGreatest ((fun q ↦ min (tlOwn q) (tlIntr q)) '' A)
          (min (tlOwn p) (tlIntr p)) ∧ p ∈ frontier A ∧
        (p ∈ Set.extremePoints ℝ P ∨ p ∈ locusTrailTrail tlOwn tlIntr ∨
          p ∈ locusOwnTrailIntrLead tlOwn teIntr ∨ p ∈ locusIntrTrailOwnLead tlIntr teOwn)) := by
  intro cₒ cᵢ teOwn tlOwn teIntr tlIntr P A
  have hc0 : Continuous (fun p : Plane ↦ p 0) := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hc1 : Continuous (fun p : Plane ↦ p 1) := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hP_closed : IsClosed P :=
    ((isClosed_le continuous_const hc0).inter (isClosed_le hc0 continuous_const)).inter
      ((isClosed_le continuous_const hc1).inter (isClosed_le hc1 continuous_const))
  have hP_sub : P ⊆ Metric.closedBall (0 : Plane) 6 := by
    rintro p ⟨hp0, hp1⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖p‖ ^ 2 ≤ 6 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [hp0.1, hp0.2, hp1.1, hp1.2]
    nlinarith [norm_nonneg p]
  have hP_comp : IsCompact P :=
    (isCompact_closedBall (0 : Plane) 6).of_isClosed_subset hP_closed hP_sub
  have hP_conv : Convex ℝ P := by
    rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ a b ha hb hab
    simp only [P, Set.mem_ofPred_eq, Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨⟨by nlinarith [hx0.1, hy0.1], by nlinarith [hx0.2, hy0.2]⟩,
      ⟨by nlinarith [hx1.1, hy1.1], by nlinarith [hx1.2, hy1.2]⟩⟩
  have hp0_mem : EuclideanGeometry.planarPoint 3 0 ∈ A := by
    refine ⟨?_, ?_⟩
    · simp only [P, Set.mem_ofPred_eq, Set.mem_Icc, EuclideanGeometry.planarPoint_apply_zero,
        EuclideanGeometry.planarPoint_apply_one]
      norm_num
    · simp only [teOwn, tlOwn, teIntr, tlIntr, cₒ, cᵢ, circularArrivalTime_apply,
        dist_planarPoint_zero_y]
      norm_num
  have hne : A.Nonempty := ⟨EuclideanGeometry.planarPoint 3 0, hp0_mem⟩
  have hOwn : ∀ p ∈ P, teOwn p ≤ tlOwn p := fun p _ ↦ by
    simp only [teOwn, tlOwn, circularArrivalTime_apply]
    linarith [dist_nonneg (x := p) (y := cₒ)]
  have hIntr : ∀ p ∈ P, teIntr p ≤ tlIntr p := fun p _ ↦ by
    simp only [teIntr, tlIntr, circularArrivalTime_apply]
    linarith [dist_nonneg (x := p) (y := cᵢ)]
  refine ⟨hP_comp, hP_conv, hne, ?_, ?_⟩
  · exact exists_isLeast_max_circularArrivalTime_activeWavePoly hP_comp hP_conv cₒ cᵢ
      (by norm_num) (by norm_num) 0 0 (continuous_circularArrivalTime cₒ 1 0)
      (continuous_circularArrivalTime cᵢ 1 0) hOwn hIntr hne
  · exact exists_isGreatest_min_circularArrivalTime_activeWavePoly hP_comp hP_conv cₒ cᵢ
      (by norm_num) (by norm_num) 0 0 (continuous_circularArrivalTime cₒ 2 0)
      (continuous_circularArrivalTime cᵢ 2 0) hOwn hIntr hne

/-- Finite critical-point evaluation for latest conflict time. -/
theorem isGreatest_sup'_of_exists_ge {K : Set Plane} {S : Finset Plane} (hS : S.Nonempty)
    (hSK : (S : Set Plane) ⊆ K) (τl : Plane → ℝ) (hmax : ∃ p ∈ S, ∀ q ∈ K, τl q ≤ τl p) :
    IsGreatest (τl '' K) (S.sup' hS τl) := by
  obtain ⟨p, hpS, hpmax⟩ := hmax
  rw [le_antisymm (Finset.sup'_le hS _ fun s hs ↦ hpmax s (hSK hs)) (Finset.le_sup' τl hpS)]
  exact ⟨⟨p, hSK hpS, rfl⟩, by rintro _ ⟨q, hqK, rfl⟩; exact hpmax q hqK⟩

/-- Along any ray `p₀ + ρ • unitDir ψ`, the scaled circular arrival time converges to `1 / v` as
`ρ → +∞`. -/
theorem tendsto_circularArrivalTime_div_atTop (center p₀ : Plane) {v : ℝ} (hv : 0 < v)
    (c ψ : ℝ) :
    Tendsto (fun ρ : ℝ ↦
      circularArrivalTime center v c (p₀ + ρ • EuclideanGeometry.unitDir ψ) / ρ)
      atTop (𝓝 (1 / v)) := by
  let u := EuclideanGeometry.unitDir ψ
  have hu : ‖u‖ = 1 := EuclideanGeometry.norm_unitDir ψ
  let A := ‖p₀ - center‖
  have hlo : Tendsto (fun ρ : ℝ ↦ 1 / v - ((A + c) / v) * ρ⁻¹) atTop (𝓝 (1 / v)) := by
    simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul ((A + c) / v))
  have hhi : Tendsto (fun ρ : ℝ ↦ 1 / v + ((A - c) / v) * ρ⁻¹) atTop (𝓝 (1 / v)) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul ((A - c) / v))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    simp only [circularArrivalTime_apply]
    have htri : ρ - A ≤ dist (p₀ + ρ • u) center := by
      rw [dist_eq_norm]
      have h1 : ‖ρ • u‖ = ‖(p₀ + ρ • u - center) - (p₀ - center)‖ := by congr 1; abel
      have h2 := h1.le.trans (norm_sub_le (p₀ + ρ • u - center) (p₀ - center))
      rw [norm_smul, Real.norm_of_nonneg hρ.le, hu, mul_one] at h2
      linarith
    have hnum : (ρ - A - c) / (v * ρ) ≤ (dist (p₀ + ρ • u) center - c) / v / ρ := by
      rw [div_div]; exact div_le_div_of_nonneg_right (by linarith) (mul_pos hv hρ).le
    have hsplit : 1 / v - ((A + c) / v) * ρ⁻¹ = (ρ - A - c) / (v * ρ) := by
      field_simp [hv.ne', hρ.ne']; ring
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    simp only [circularArrivalTime_apply]
    have htri : dist (p₀ + ρ • u) center ≤ ρ + A := by
      rw [dist_eq_norm, show p₀ + ρ • u - center = (p₀ - center) + ρ • u by abel]
      have h1 := norm_add_le (p₀ - center) (ρ • u)
      rw [norm_smul, Real.norm_of_nonneg hρ.le, hu, mul_one] at h1
      linarith
    have hnum : (dist (p₀ + ρ • u) center - c) / v / ρ ≤ (ρ + A - c) / (v * ρ) := by
      rw [div_div]; exact div_le_div_of_nonneg_right (by linarith) (mul_pos hv hρ).le
    have hsplit : (ρ + A - c) / (v * ρ) = 1 / v + ((A - c) / v) * ρ⁻¹ := by
      field_simp [hv.ne', hρ.ne']; ring
    linarith

/-- Along any ray where scaled arrival bounds converge to strictly overlapping asymptotic rate
intervals with positive upper rate, the arrival windows eventually overlap and the latest overlap
time diverges to `+∞`. -/
theorem eventually_active_and_tendsto_atTop_of_ray {teOwn tlOwn teIntr tlIntr : Plane → ℝ}
    {p₀ u : Plane} {αeOwn αlOwn αeIntr αlIntr : ℝ}
    (hteOwn : Tendsto (fun ρ : ℝ ↦ teOwn (p₀ + ρ • u) / ρ) atTop (𝓝 αeOwn))
    (htlOwn : Tendsto (fun ρ : ℝ ↦ tlOwn (p₀ + ρ • u) / ρ) atTop (𝓝 αlOwn))
    (hteIntr : Tendsto (fun ρ : ℝ ↦ teIntr (p₀ + ρ • u) / ρ) atTop (𝓝 αeIntr))
    (htlIntr : Tendsto (fun ρ : ℝ ↦ tlIntr (p₀ + ρ • u) / ρ) atTop (𝓝 αlIntr))
    (hoverlap : max αeIntr αeOwn < min αlIntr αlOwn) (hpos : 0 < min αlIntr αlOwn) :
    (∀ᶠ ρ : ℝ in atTop,
      max (teIntr (p₀ + ρ • u)) (teOwn (p₀ + ρ • u)) ≤
        min (tlIntr (p₀ + ρ • u)) (tlOwn (p₀ + ρ • u))) ∧
      Tendsto (fun ρ : ℝ ↦ min (tlIntr (p₀ + ρ • u)) (tlOwn (p₀ + ρ • u))) atTop atTop := by
  have hmax := hteIntr.max hteOwn
  have hmin := htlIntr.min htlOwn
  let μ := (max αeIntr αeOwn + min αlIntr αlOwn) / 2
  have hev_lt : ∀ᶠ ρ : ℝ in atTop,
      max (teIntr (p₀ + ρ • u) / ρ) (teOwn (p₀ + ρ • u) / ρ) <
        min (tlIntr (p₀ + ρ • u) / ρ) (tlOwn (p₀ + ρ • u) / ρ) := by
    have h1 := hmax.eventually (gt_mem_nhds (show max αeIntr αeOwn < μ by dsimp [μ]; linarith))
    have h2 := hmin.eventually (lt_mem_nhds (show μ < min αlIntr αlOwn by dsimp [μ]; linarith))
    filter_upwards [h1, h2] with ρ hρ1 hρ2 using hρ1.trans hρ2
  refine ⟨?_, ?_⟩
  · filter_upwards [hev_lt, eventually_gt_atTop (0 : ℝ)] with ρ hlt hρ
    have hle := hlt.le
    simp only [max_le_iff, le_min_iff, div_le_div_iff_of_pos_right hρ] at hle ⊢
    exact hle
  · let c := min αlIntr αlOwn / 2
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop (half_pos hpos))
    filter_upwards [hmin.eventually (lt_mem_nhds (half_lt_self hpos)),
      eventually_gt_atTop (0 : ℝ)] with ρ hρc hρ
    exact le_min ((lt_div_iff₀ hρ).mp (hρc.trans_le (min_le_left _ _))).le
      ((lt_div_iff₀ hρ).mp (hρc.trans_le (min_le_right _ _))).le

/-- Open-polygon asymptotic ray theorem: if `P` contains an unbounded ray `{p₀ + ρ • u | ρ₀ ≤ ρ}`
along which the asymptotic arrival-rate intervals strictly overlap with positive upper rate, then
the latest overlap times over `activeWavePoly P` are unbounded above. -/
theorem not_bddAbove_activeWavePoly_of_ray {P : Set Plane} {teOwn tlOwn teIntr tlIntr : Plane → ℝ}
    {p₀ u : Plane} {ρ₀ αeOwn αlOwn αeIntr αlIntr : ℝ} (hray : ∀ ρ ≥ ρ₀, p₀ + ρ • u ∈ P)
    (hteOwn : Tendsto (fun ρ : ℝ ↦ teOwn (p₀ + ρ • u) / ρ) atTop (𝓝 αeOwn))
    (htlOwn : Tendsto (fun ρ : ℝ ↦ tlOwn (p₀ + ρ • u) / ρ) atTop (𝓝 αlOwn))
    (hteIntr : Tendsto (fun ρ : ℝ ↦ teIntr (p₀ + ρ • u) / ρ) atTop (𝓝 αeIntr))
    (htlIntr : Tendsto (fun ρ : ℝ ↦ tlIntr (p₀ + ρ • u) / ρ) atTop (𝓝 αlIntr))
    (hoverlap : max αeIntr αeOwn < min αlIntr αlOwn) (hpos : 0 < min αlIntr αlOwn) :
    ¬ BddAbove ((fun p ↦ min (tlIntr p) (tlOwn p)) ''
      activeWavePoly P teOwn tlOwn teIntr tlIntr) := by
  obtain ⟨hev_act, htend⟩ := eventually_active_and_tendsto_atTop_of_ray
    hteOwn htlOwn hteIntr htlIntr hoverlap hpos
  rintro ⟨B, hB⟩
  obtain ⟨ρ, ⟨hρ₀, hact⟩, hgt⟩ := (((eventually_ge_atTop ρ₀).and hev_act).and
    (htend.eventually (eventually_ge_atTop (B + 1)))).exists
  linarith [hB ⟨p₀ + ρ • u, ⟨hray ρ hρ₀, hact⟩, rfl⟩]

end Loci

/-- Two-aircraft unbounded collision-time construction: there exist two distinct-origin strict
left-turn vehicles whose trajectories share an unbounded straight ray at common times, yielding
`¬ BddAbove (encounterCollisionTimes own intr)` and `encounterLatestTime own intr = ⊤`. -/
theorem exists_unbounded_encounterCollisionTimes :
    ∃ own intr : TurnBounds,
      own.initPos ≠ intr.initPos ∧ own.IsLeftTurn ∧ intr.IsLeftTurn ∧
        ¬ BddAbove (encounterCollisionTimes own intr) ∧
        encounterLatestTime own intr = ⊤ := by
  let own : TurnBounds := ⟨0, 0, 0, 1, 2, Real.pi / 4, 3 * Real.pi / 4, 1, 2⟩
  let intr : TurnBounds := ⟨-1, 0, 0, 1, 2, Real.pi / 4, 3 * Real.pi / 4, 1, 2⟩
  have hown : own.IsLeftTurn := (TurnBounds.isLeftTurn_def own).mpr
    ⟨by norm_num [own], by norm_num [own], by dsimp [own]; positivity,
      by dsimp [own]; linarith [Real.pi_pos], by dsimp [own]; linarith [Real.pi_pos],
      by norm_num [own], by norm_num [own]⟩
  have hintr : intr.IsLeftTurn := (TurnBounds.isLeftTurn_def intr).mpr
    ⟨by norm_num [intr], by norm_num [intr], by dsimp [intr]; positivity,
      by dsimp [intr]; linarith [Real.pi_pos], by dsimp [intr]; linarith [Real.pi_pos],
      by norm_num [intr], by norm_num [intr]⟩
  have hne : own.initPos ≠ intr.initPos := fun h ↦ by
    have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) h; simp [own, intr] at h0
  have hunbdd : ¬ BddAbove (encounterCollisionTimes own intr) := by
    rintro ⟨B, hB⟩
    let ρ : ℝ := max B 0 + 1
    let t : ℝ := ρ + 2
    have ht : 0 < t := by dsimp [t, ρ]; positivity
    let dₒ : ℝ := Real.pi / 2 + 1 + ρ
    let dᵢ : ℝ := Real.pi + ρ
    let p : EuclideanSpace ℝ (Fin 2) := EuclideanGeometry.planarPoint 1 (2 + ρ)
    have hcol : CollisionAtTime own intr p t := by
      rw [collisionAtTime_def]
      refine ⟨ht, ⟨1, Real.pi / 2, fun _ ↦ dₒ / t, ?_, ?_⟩,
        ⟨2, Real.pi / 2, fun _ ↦ dᵢ / t, ?_, ?_⟩⟩
      · rw [TurnBounds.chi_def]
        refine ⟨⟨by dsimp [own]; linarith [Real.pi_pos], by dsimp [own]; linarith [Real.pi_pos]⟩,
          ⟨by norm_num [own], by norm_num [own]⟩, continuous_const, fun _ ↦ ⟨?_, ?_⟩⟩
        · dsimp [own, dₒ, t, ρ]; rw [le_div_iff₀ ht]; linarith [Real.pi_gt_three, le_max_right B 0]
        · dsimp [own, dₒ, t, ρ]; rw [div_le_iff₀ ht]; linarith [Real.pi_lt_four, le_max_right B 0]
      · have hgtₒ : (1 : ℝ) * (Real.pi / 2) < dₒ := by dsimp [dₒ, ρ]; linarith [le_max_right B 0]
        rw [turnTraj_def, distanceTraveled_const, div_mul_cancel₀ dₒ ht.ne', turnPath_of_gt hgtₒ]
        ext i; fin_cases i <;> simp [own, p, dₒ]; ring
      · rw [TurnBounds.chi_def]
        refine ⟨⟨by dsimp [intr]; linarith [Real.pi_pos],
          by dsimp [intr]; linarith [Real.pi_pos]⟩,
          ⟨by norm_num [intr], by norm_num [intr]⟩, continuous_const, fun _ ↦ ⟨?_, ?_⟩⟩
        · dsimp [intr, dᵢ, t, ρ]; rw [le_div_iff₀ ht]; linarith [Real.pi_gt_three, le_max_right B 0]
        · dsimp [intr, dᵢ, t, ρ]; rw [div_le_iff₀ ht]; linarith [Real.pi_lt_four, le_max_right B 0]
      · have hgtᵢ : (2 : ℝ) * (Real.pi / 2) < dᵢ := by
          dsimp [dᵢ, ρ]; linarith [le_max_right B 0]
        rw [turnTraj_def, distanceTraveled_const, div_mul_cancel₀ dᵢ ht.ne', turnPath_of_gt hgtᵢ]
        ext i; fin_cases i <;> simp [intr, p, dᵢ] <;> ring
    have hle : t ≤ B := hB (mem_encounterCollisionTimes_iff.mpr ⟨p, hcol⟩)
    dsimp [t, ρ] at hle
    linarith [le_max_left B 0]
  exact ⟨own, intr, hne, hown, hintr, hunbdd,
    encounterLatestTime_eq_top_of_not_bddAbove hown.isOneSidedTurn hintr.isOneSidedTurn hunbdd⟩

end Papers.arxiv_2205_04833
