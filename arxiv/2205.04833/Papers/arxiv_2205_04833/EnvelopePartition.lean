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

public import Mathlib.Order.Partition.Basic
public import Papers.arxiv_2205_04833.CollisionTiming
public import Papers.arxiv_2205_04833.WaveApprox

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Envelope Partitions, Strategy Regions, and Polygonal Covering Bounds

Formalization under standard Lean axioms of conflict-area partition refinements, the six piecewise
extremal-distance domains, the seven-region reachable-envelope decomposition, affine half-space
characterizations and convexity of fixed-bearing domains, shifted fixed-radius wedges, circular
and planar wavefront loci, and polygonal covering collision-timing bounds (`arXiv:2205.04833v1`).

## Main declarations

* `domainBinaryPartition`, `domainRefinement`, `domainRefinement_le`,
  `subset_or_disjoint_of_mem_domainRefinement`, `restrictPartition`, `conflictRefinement`,
  `conflictRefinement_le_own`, `conflictRefinement_le_intr`: set partitions and conflict-area
  refinements.
* `minCircDom`, `minLinDom`, `minTurnDom`, `maxCircDom`, `maxLinDom`, `maxTurnDom`,
  `minDom_union_eq_reachableEnvelope`, `maxDom_union_eq_reachableEnvelope`,
  `minTurnDom_subset_maxTurnDom`, `regionA`--`regionG`, `regions_union_eq_reachableEnvelope`,
  `strategyDomains`, `strategyPartition`, `exists_region_subset_of_mem_strategyPartition`,
  `exists_region_inter_subset_of_mem_conflictRefinement`: piecewise strategy domains and bridge.
* `mem_minLinDom_iff_halfSpaces`, `mem_maxLinDom_iff_halfSpaces`, `convex_minLinDom`,
  `convex_maxLinDom`, `convex_regionD`, `shiftedFixedRadiusHalfSpace`,
  `isConvexPolyhedron_shiftedFixedRadiusHalfSpace`,
  `fixedRadius_upper_bound_of_shifted_half_wedge`, `circularWavefrontLocus`,
  `planeWavefrontLocus`: linear-boundary convexity, shifted wedges, and wavefront loci.
* `planarPolyhedron`, `isConvexPolyhedron_planarPolyhedron`,
  `encounterCollisionTimes_subset_biUnion_approx`, `collision_free_of_disjoint_approx_cover`,
  `sInf_approx_le_encounterEarliestTime`, `encounterLatestTime_le_iSup_approx`,
  `envelopeRegions_nonempty_witness`, `envelopeAllRegions_nonempty_witness`: planar matrix
  polyhedra, covering overapproximation soundness, and concrete non-vacuity witnesses.

## Source correspondence

* `happrox-approach.tex` (`arXiv:2205.04833v1`): lines 6--23
  (`strategyDomains`, `strategyPartition`, `exists_region_subset_of_mem_strategyPartition`,
  `exists_region_inter_subset_of_mem_conflictRefinement`), lines 62--75 (`eq:circular-wavefront`,
  `eq:plane-wavefront`), lines 84--118 (`fig:configA`, Table 1 `wave-approx`, covering bounds).
* `happrox-approx.tex` (`arXiv:2205.04833v1`): line 77 (shifted
  fixed-radius wedge, `fixedRadius_upper_bound_of_shifted_half_wedge`), line 130 (convexity),
  lines 258--289 (`def:polyhedron`, covering wave-overlap soundness).

## Formalization Notes

None.
-/

public section

open Set
open scoped Real ENNReal EuclideanGeometry Matrix Pointwise

namespace Papers.arxiv_2205_04833

/-! ### Canonical Set Partitions and Conflict-Area Refinements -/

private lemma binaryParts_sSupIndep {α : Type*} (E D : Set α) :
    _root_.sSupIndep ({D ∩ E, E \ D} : Set (Set α)) := by
  rw [sSupIndep_iff_pairwiseDisjoint]
  have hdisj : Disjoint (D ∩ E) (E \ D) :=
    Set.disjoint_iff.mpr fun _ ⟨⟨hxD, _⟩, ⟨_, hxnotD⟩⟩ ↦ hxnotD hxD
  rintro A (rfl | rfl) B (rfl | rfl) hne <;>
    first | exact (hne rfl).elim | exact hdisj | exact hdisj.symm

private lemma binaryParts_sSup_eq {α : Type*} (E D : Set α) :
    sSup ({D ∩ E, E \ D} : Set (Set α)) = E := by
  rw [sSup_pair, Set.inter_comm, Set.inter_union_sdiff]

/-- Binary partition of `E` into the nonempty sets among `D ∩ E` and `E \ D`. -/
def domainBinaryPartition {α : Type*} (E D : Set α) : Partition E :=
  Partition.removeBot {D ∩ E, E \ D} (binaryParts_sSupIndep E D) (binaryParts_sSup_eq E D)

/-- Carrier-set unfolding of `domainBinaryPartition`. -/
theorem domainBinaryPartition_def {α : Type*} (E D : Set α) :
    (domainBinaryPartition E D : Set (Set α)) = {D ∩ E, E \ D} \ {∅} := by rfl

/-- Membership characterization for `domainBinaryPartition`. -/
@[simp, grind =]
theorem mem_domainBinaryPartition_iff {α : Type*} {E D U : Set α} :
    U ∈ domainBinaryPartition E D ↔ (U = D ∩ E ∨ U = E \ D) ∧ U.Nonempty := by
  change U ∈ ({D ∩ E, E \ D} : Set (Set α)) \ {∅} ↔ _
  simp [Set.mem_sdiff, Set.nonempty_iff_ne_empty]

/-- Every part of `domainBinaryPartition E D` is contained in `D` or disjoint from `D`. -/
theorem subset_or_disjoint_of_mem_domainBinaryPartition {α : Type*} {E D U : Set α}
    (hU : U ∈ domainBinaryPartition E D) : U ⊆ D ∨ Disjoint U D := by
  rcases (mem_domainBinaryPartition_iff.mp hU).1 with rfl | rfl
  · exact Or.inl Set.inter_subset_left
  · exact Or.inr disjoint_sdiff_self_left

/-- Common refinement of `E` across a finite family of domains `D : ι → Set α`. -/
def domainRefinement {α ι : Type*} [Fintype ι] (E : Set α) (D : ι → Set α) : Partition E :=
  Finset.univ.inf fun j ↦ domainBinaryPartition E (D j)

/-- Definitional unfolding of `domainRefinement`. -/
theorem domainRefinement_def {α ι : Type*} [Fintype ι] (E : Set α) (D : ι → Set α) :
    domainRefinement E D = Finset.univ.inf fun j ↦ domainBinaryPartition E (D j) := by rfl

/-- `domainRefinement E D` refines `domainBinaryPartition E (D j)` for every `j`. -/
theorem domainRefinement_le {α ι : Type*} [Fintype ι] (E : Set α) (D : ι → Set α) (j : ι) :
    domainRefinement E D ≤ domainBinaryPartition E (D j) :=
  Finset.inf_le (Finset.mem_univ j)

/-- Every part of `domainRefinement E D` is uniformly inside `D j` or disjoint from `D j`. -/
theorem subset_or_disjoint_of_mem_domainRefinement {α ι : Type*} [Fintype ι] {E : Set α}
    {D : ι → Set α} {U : Set α} (hU : U ∈ domainRefinement E D) (j : ι) :
    U ⊆ D j ∨ Disjoint U (D j) := by
  obtain ⟨V, hV, hUV⟩ := Partition.exists_le_of_mem_le (domainRefinement_le E D j) hU
  exact (subset_or_disjoint_of_mem_domainBinaryPartition hV).imp (hUV.trans ·)
    (fun hd ↦ hd.mono_left hUV)

private lemma restrictParts_sSupIndep {α : Type*} {E₁ : Set α} (R : Partition E₁) (E₂ : Set α) :
    _root_.sSupIndep ((· ∩ E₂) '' (R : Set (Set α))) := by
  rw [sSupIndep_iff_pairwiseDisjoint]
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
  exact (R.disjoint hp hq fun h ↦ hne (congrArg (· ∩ E₂) h)).mono
    Set.inter_subset_left Set.inter_subset_left

private lemma restrictParts_sSup_eq {α : Type*} {E₁ : Set α} (R : Partition E₁) (E₂ : Set α) :
    sSup ((· ∩ E₂) '' (R : Set (Set α))) = E₁ ∩ E₂ := by
  rw [sSup_eq_sUnion, Set.sUnion_image]
  ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff]
  exact ⟨fun ⟨V, hV, hxV, hxE⟩ ↦ ⟨R.subset_of_mem hV hxV, hxE⟩,
    fun ⟨hx1, hx2⟩ ↦ let ⟨V, hV, hxV⟩ := R.mem_iff_exists.mp hx1; ⟨V, hV, hxV, hx2⟩⟩

/-- Restriction of `R : Partition E₁` to `E₁ ∩ E₂` with empty intersections removed. -/
def restrictPartition {α : Type*} {E₁ : Set α} (R : Partition E₁) (E₂ : Set α) :
    Partition (E₁ ∩ E₂) :=
  Partition.removeBot ((· ∩ E₂) '' (R : Set (Set α)))
    (restrictParts_sSupIndep R E₂) (restrictParts_sSup_eq R E₂)

/-- Carrier-set unfolding of `restrictPartition`. -/
theorem restrictPartition_def {α : Type*} {E₁ : Set α} (R : Partition E₁) (E₂ : Set α) :
    (restrictPartition R E₂ : Set (Set α)) = ((· ∩ E₂) '' (R : Set (Set α))) \ {∅} := by rfl

/-- Membership characterization for `restrictPartition`. -/
@[simp, grind =]
theorem mem_restrictPartition_iff {α : Type*} {E₁ E₂ U : Set α} {R : Partition E₁} :
    U ∈ restrictPartition R E₂ ↔ (∃ V ∈ R, V ∩ E₂ = U) ∧ U.Nonempty := by
  change U ∈ ((· ∩ E₂) '' (R : Set (Set α))) \ {∅} ↔ _
  simp [Set.mem_sdiff, Set.nonempty_iff_ne_empty]

/-- Common refinement on `conflictArea own intr` of ownship and intruder envelope partitions. -/
def conflictRefinement {own intr : TurnBounds}
    (Rₒ : Partition (reachableEnvelope own)) (Rᵢ : Partition (reachableEnvelope intr)) :
    Partition (conflictArea own intr) :=
  (restrictPartition Rₒ (reachableEnvelope intr)).copy (conflictArea_def own intr).symm ⊓
    (restrictPartition Rᵢ (reachableEnvelope own)).copy
      ((Set.inter_comm _ _).trans (conflictArea_def own intr).symm)

/-- Definitional unfolding of `conflictRefinement`. -/
theorem conflictRefinement_def {own intr : TurnBounds}
    (Rₒ : Partition (reachableEnvelope own)) (Rᵢ : Partition (reachableEnvelope intr)) :
    conflictRefinement Rₒ Rᵢ =
      (restrictPartition Rₒ (reachableEnvelope intr)).copy (conflictArea_def own intr).symm ⊓
        (restrictPartition Rᵢ (reachableEnvelope own)).copy
          ((Set.inter_comm _ _).trans (conflictArea_def own intr).symm) := by rfl

/-- `conflictRefinement Rₒ Rᵢ` refines the restriction of `Rₒ` to `conflictArea own intr`. -/
theorem conflictRefinement_le_own {own intr : TurnBounds}
    (Rₒ : Partition (reachableEnvelope own)) (Rᵢ : Partition (reachableEnvelope intr)) :
    conflictRefinement Rₒ Rᵢ ≤
      (restrictPartition Rₒ (reachableEnvelope intr)).copy (conflictArea_def own intr).symm :=
  inf_le_left

/-- `conflictRefinement Rₒ Rᵢ` refines the restriction of `Rᵢ` to `conflictArea own intr`. -/
theorem conflictRefinement_le_intr {own intr : TurnBounds}
    (Rₒ : Partition (reachableEnvelope own)) (Rᵢ : Partition (reachableEnvelope intr)) :
    conflictRefinement Rₒ Rᵢ ≤
      (restrictPartition Rᵢ (reachableEnvelope own)).copy
        ((Set.inter_comm _ _).trans (conflictArea_def own intr).symm) :=
  inf_le_right

/-- Every part of `conflictRefinement Rₒ Rᵢ` lies in a single part of `Rₒ` and of `Rᵢ`. -/
theorem exists_parts_of_mem_conflictRefinement {own intr : TurnBounds}
    {Rₒ : Partition (reachableEnvelope own)} {Rᵢ : Partition (reachableEnvelope intr)}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : U ∈ conflictRefinement Rₒ Rᵢ) :
    (∃ Vₒ ∈ Rₒ, U ⊆ Vₒ) ∧ (∃ Vᵢ ∈ Rᵢ, U ⊆ Vᵢ) := by
  obtain ⟨Uₒ, hUₒ, hleₒ⟩ := Partition.exists_le_of_mem_le (conflictRefinement_le_own Rₒ Rᵢ) hU
  obtain ⟨Uᵢ, hUᵢ, hleᵢ⟩ := Partition.exists_le_of_mem_le (conflictRefinement_le_intr Rₒ Rᵢ) hU
  rw [Partition.mem_copy_iff, mem_restrictPartition_iff] at hUₒ hUᵢ
  rcases hUₒ with ⟨⟨Vₒ, hVₒ, rfl⟩, _⟩; rcases hUᵢ with ⟨⟨Vᵢ, hVᵢ, rfl⟩, _⟩
  exact ⟨⟨Vₒ, hVₒ, hleₒ.trans Set.inter_subset_left⟩, ⟨Vᵢ, hVᵢ, hleᵢ.trans Set.inter_subset_left⟩⟩

/-! ### Piecewise Strategy Domains and Seven-Region Reachable-Envelope Decomposition -/

/-- Minimum-distance fixed-radius (`rα`) strategy domain within `reachableEnvelope b`. -/
def minCircDom (b : TurnBounds) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p ∈ reachableEnvelope b |
    let x := toLocalCoords b.initPos b.θ₀ p 0; let y := toLocalCoords b.initPos b.θ₀ p 1
    b.θα ≤ depAngle x y b.rα ∧ depAngle x y b.rα ≤ b.θβ}

/-- Definitional unfolding of `minCircDom`. -/
theorem minCircDom_def (b : TurnBounds) : minCircDom b =
    {p ∈ reachableEnvelope b |
      let x := toLocalCoords b.initPos b.θ₀ p 0; let y := toLocalCoords b.initPos b.θ₀ p 1
      b.θα ≤ depAngle x y b.rα ∧ depAngle x y b.rα ≤ b.θβ} := by rfl

/-- Membership characterization for `minCircDom`. -/
@[simp, grind =]
theorem mem_minCircDom_iff {b : TurnBounds} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ minCircDom b ↔ p ∈ reachableEnvelope b ∧
      (let x := toLocalCoords b.initPos b.θ₀ p 0; let y := toLocalCoords b.initPos b.θ₀ p 1
       b.θα ≤ depAngle x y b.rα ∧ depAngle x y b.rα ≤ b.θβ) := by rfl

/-- Minimum-distance fixed-bearing (`θα`) linear-wavefront domain within `reachableEnvelope b`. -/
def minLinDom (b : TurnBounds) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p ∈ reachableEnvelope b |
    let x := toLocalCoords b.initPos b.θ₀ p 0; let y := toLocalCoords b.initPos b.θ₀ p 1
    ¬ (b.θα ≤ depAngle x y b.rα ∧ depAngle x y b.rα ≤ b.θβ) ∧
      (x ^ 2 + y ^ 2 > 2 * b.rα * y ∧ ((0 ≤ y ∧ (b.rα ≤ radiusM x y ∨ y = 0) ∧
        b.θα < thetaM x y) ∨ (y < 0 ∧ thetaM x y < 0))) ∧ depAngle x y b.rα < b.θα}

/-- Definitional unfolding of `minLinDom`. -/
theorem minLinDom_def (b : TurnBounds) : minLinDom b =
    {p ∈ reachableEnvelope b |
      let x := toLocalCoords b.initPos b.θ₀ p 0; let y := toLocalCoords b.initPos b.θ₀ p 1
      ¬ (b.θα ≤ depAngle x y b.rα ∧ depAngle x y b.rα ≤ b.θβ) ∧
        (x ^ 2 + y ^ 2 > 2 * b.rα * y ∧ ((0 ≤ y ∧ (b.rα ≤ radiusM x y ∨ y = 0) ∧
          b.θα < thetaM x y) ∨ (y < 0 ∧ thetaM x y < 0))) ∧ depAngle x y b.rα < b.θα} := by rfl

/-- Membership characterization for `minLinDom`. -/
@[simp, grind =]
theorem mem_minLinDom_iff {b : TurnBounds} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ minLinDom b ↔ p ∈ reachableEnvelope b ∧
      (let x := toLocalCoords b.initPos b.θ₀ p 0; let y := toLocalCoords b.initPos b.θ₀ p 1
       ¬ (b.θα ≤ depAngle x y b.rα ∧ depAngle x y b.rα ≤ b.θβ) ∧
         (x ^ 2 + y ^ 2 > 2 * b.rα * y ∧ ((0 ≤ y ∧ (b.rα ≤ radiusM x y ∨ y = 0) ∧
           b.θα < thetaM x y) ∨ (y < 0 ∧ thetaM x y < 0))) ∧ depAngle x y b.rα < b.θα) := by rfl

/-- Minimum-distance pure circular-turn domain within `reachableEnvelope b`. -/
def minTurnDom (b : TurnBounds) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p ∈ reachableEnvelope b |
    let x := toLocalCoords b.initPos b.θ₀ p 0; let y := toLocalCoords b.initPos b.θ₀ p 1
    ¬ (b.θα ≤ depAngle x y b.rα ∧ depAngle x y b.rα ≤ b.θβ) ∧
      ¬ ((x ^ 2 + y ^ 2 > 2 * b.rα * y ∧ ((0 ≤ y ∧ (b.rα ≤ radiusM x y ∨ y = 0) ∧
        b.θα < thetaM x y) ∨ (y < 0 ∧ thetaM x y < 0))) ∧ depAngle x y b.rα < b.θα) ∧
      0 < y ∧ b.rα ≤ radiusM x y ∧ radiusM x y ≤ b.rβ ∧
      thetaM x y ≤ max b.θα (depAngle x y b.rα)}

/-- Definitional unfolding of `minTurnDom`. -/
theorem minTurnDom_def (b : TurnBounds) : minTurnDom b =
    {p ∈ reachableEnvelope b |
      let x := toLocalCoords b.initPos b.θ₀ p 0; let y := toLocalCoords b.initPos b.θ₀ p 1
      ¬ (b.θα ≤ depAngle x y b.rα ∧ depAngle x y b.rα ≤ b.θβ) ∧
        ¬ ((x ^ 2 + y ^ 2 > 2 * b.rα * y ∧ ((0 ≤ y ∧ (b.rα ≤ radiusM x y ∨ y = 0) ∧
          b.θα < thetaM x y) ∨ (y < 0 ∧ thetaM x y < 0))) ∧ depAngle x y b.rα < b.θα) ∧
        0 < y ∧ b.rα ≤ radiusM x y ∧ radiusM x y ≤ b.rβ ∧
        thetaM x y ≤ max b.θα (depAngle x y b.rα)} := by rfl

/-- Membership characterization for `minTurnDom`. -/
@[simp, grind =]
theorem mem_minTurnDom_iff {b : TurnBounds} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ minTurnDom b ↔ p ∈ reachableEnvelope b ∧
      (let x := toLocalCoords b.initPos b.θ₀ p 0; let y := toLocalCoords b.initPos b.θ₀ p 1
       ¬ (b.θα ≤ depAngle x y b.rα ∧ depAngle x y b.rα ≤ b.θβ) ∧
         ¬ ((x ^ 2 + y ^ 2 > 2 * b.rα * y ∧ ((0 ≤ y ∧ (b.rα ≤ radiusM x y ∨ y = 0) ∧
           b.θα < thetaM x y) ∨ (y < 0 ∧ thetaM x y < 0))) ∧ depAngle x y b.rα < b.θα) ∧
         0 < y ∧ b.rα ≤ radiusM x y ∧ radiusM x y ≤ b.rβ ∧
         thetaM x y ≤ max b.θα (depAngle x y b.rα)) := by rfl

/-- Maximum-distance fixed-radius (`rβ`) strategy domain within `reachableEnvelope b`. -/
def maxCircDom (b : TurnBounds) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p ∈ reachableEnvelope b |
    let x := toLocalCoords b.initPos b.θ₀ p 0; let y := toLocalCoords b.initPos b.θ₀ p 1
    x ^ 2 + y ^ 2 > 2 * b.rβ * y ∧ depAngle x y b.rβ ≤ b.θβ}

/-- Definitional unfolding of `maxCircDom`. -/
theorem maxCircDom_def (b : TurnBounds) : maxCircDom b =
    {p ∈ reachableEnvelope b |
      let x := toLocalCoords b.initPos b.θ₀ p 0; let y := toLocalCoords b.initPos b.θ₀ p 1
      x ^ 2 + y ^ 2 > 2 * b.rβ * y ∧ depAngle x y b.rβ ≤ b.θβ} := by rfl

/-- Membership characterization for `maxCircDom`. -/
@[simp, grind =]
theorem mem_maxCircDom_iff {b : TurnBounds} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ maxCircDom b ↔ p ∈ reachableEnvelope b ∧
      (let x := toLocalCoords b.initPos b.θ₀ p 0; let y := toLocalCoords b.initPos b.θ₀ p 1
       x ^ 2 + y ^ 2 > 2 * b.rβ * y ∧ depAngle x y b.rβ ≤ b.θβ) := by rfl

/-- Maximum-distance fixed-bearing (`θβ`) linear-wavefront domain within `reachableEnvelope b`. -/
def maxLinDom (b : TurnBounds) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p ∈ reachableEnvelope b |
    let x := toLocalCoords b.initPos b.θ₀ p 0; let y := toLocalCoords b.initPos b.θ₀ p 1
    ¬ (x ^ 2 + y ^ 2 > 2 * b.rβ * y ∧ depAngle x y b.rβ ≤ b.θβ) ∧
      ((x ^ 2 + y ^ 2 > 2 * b.rβ * y ∧ b.θβ < depAngle x y b.rβ) ∨
        (0 < y ∧ b.rα ≤ radiusM x y ∧ radiusM x y ≤ b.rβ ∧ b.θβ < thetaM x y))}

/-- Definitional unfolding of `maxLinDom`. -/
theorem maxLinDom_def (b : TurnBounds) : maxLinDom b =
    {p ∈ reachableEnvelope b |
      let x := toLocalCoords b.initPos b.θ₀ p 0; let y := toLocalCoords b.initPos b.θ₀ p 1
      ¬ (x ^ 2 + y ^ 2 > 2 * b.rβ * y ∧ depAngle x y b.rβ ≤ b.θβ) ∧
        ((x ^ 2 + y ^ 2 > 2 * b.rβ * y ∧ b.θβ < depAngle x y b.rβ) ∨
          (0 < y ∧ b.rα ≤ radiusM x y ∧ radiusM x y ≤ b.rβ ∧ b.θβ < thetaM x y))} := by rfl

/-- Membership characterization for `maxLinDom`. -/
@[simp, grind =]
theorem mem_maxLinDom_iff {b : TurnBounds} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ maxLinDom b ↔ p ∈ reachableEnvelope b ∧
      (let x := toLocalCoords b.initPos b.θ₀ p 0; let y := toLocalCoords b.initPos b.θ₀ p 1
       ¬ (x ^ 2 + y ^ 2 > 2 * b.rβ * y ∧ depAngle x y b.rβ ≤ b.θβ) ∧
         ((x ^ 2 + y ^ 2 > 2 * b.rβ * y ∧ b.θβ < depAngle x y b.rβ) ∨
           (0 < y ∧ b.rα ≤ radiusM x y ∧ radiusM x y ≤ b.rβ ∧ b.θβ < thetaM x y))) := by rfl

/-- Maximum-distance pure circular-turn domain within `reachableEnvelope b`. -/
def maxTurnDom (b : TurnBounds) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p ∈ reachableEnvelope b |
    let x := toLocalCoords b.initPos b.θ₀ p 0; let y := toLocalCoords b.initPos b.θ₀ p 1
    ¬ (x ^ 2 + y ^ 2 > 2 * b.rβ * y ∧ depAngle x y b.rβ ≤ b.θβ) ∧
      ¬ ((x ^ 2 + y ^ 2 > 2 * b.rβ * y ∧ b.θβ < depAngle x y b.rβ) ∨
        (0 < y ∧ b.rα ≤ radiusM x y ∧ radiusM x y ≤ b.rβ ∧ b.θβ < thetaM x y)) ∧
      0 < y ∧ b.rα ≤ radiusM x y ∧ radiusM x y ≤ b.rβ ∧ thetaM x y ≤ b.θβ}

/-- Definitional unfolding of `maxTurnDom`. -/
theorem maxTurnDom_def (b : TurnBounds) : maxTurnDom b =
    {p ∈ reachableEnvelope b |
      let x := toLocalCoords b.initPos b.θ₀ p 0; let y := toLocalCoords b.initPos b.θ₀ p 1
      ¬ (x ^ 2 + y ^ 2 > 2 * b.rβ * y ∧ depAngle x y b.rβ ≤ b.θβ) ∧
        ¬ ((x ^ 2 + y ^ 2 > 2 * b.rβ * y ∧ b.θβ < depAngle x y b.rβ) ∨
          (0 < y ∧ b.rα ≤ radiusM x y ∧ radiusM x y ≤ b.rβ ∧ b.θβ < thetaM x y)) ∧
        0 < y ∧ b.rα ≤ radiusM x y ∧ radiusM x y ≤ b.rβ ∧ thetaM x y ≤ b.θβ} := by rfl

/-- Membership characterization for `maxTurnDom`. -/
@[simp, grind =]
theorem mem_maxTurnDom_iff {b : TurnBounds} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ maxTurnDom b ↔ p ∈ reachableEnvelope b ∧
      (let x := toLocalCoords b.initPos b.θ₀ p 0; let y := toLocalCoords b.initPos b.θ₀ p 1
       ¬ (x ^ 2 + y ^ 2 > 2 * b.rβ * y ∧ depAngle x y b.rβ ≤ b.θβ) ∧
         ¬ ((x ^ 2 + y ^ 2 > 2 * b.rβ * y ∧ b.θβ < depAngle x y b.rβ) ∨
           (0 < y ∧ b.rα ≤ radiusM x y ∧ radiusM x y ≤ b.rβ ∧ b.θβ < thetaM x y)) ∧
         0 < y ∧ b.rα ≤ radiusM x y ∧ radiusM x y ≤ b.rβ ∧ thetaM x y ≤ b.θβ) := by rfl

/-- Exact evaluation of `earliestArrival` on `minCircDom b` for strict left turns. -/
theorem earliestArrival_eq_of_mem_minCircDom {b : TurnBounds} (hb : b.IsLeftTurn)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ minCircDom b) :
    let x := toLocalCoords b.initPos b.θ₀ p 0; let y := toLocalCoords b.initPos b.θ₀ p 1
    earliestArrival b p = pathLength x y (depAngle x y b.rα) b.rα / b.sβ := by
  obtain ⟨hreach, h1⟩ := mem_minCircDom_iff.mp hp
  rw [earliestArrival_eq_dMinLeft_div hb hreach, dMinLeft_def,
    ite_eq_left_iff.mpr fun h ↦ (h h1).elim]

/-- Exact evaluation of `earliestArrival` on `minLinDom b` for strict left turns. -/
theorem earliestArrival_eq_of_mem_minLinDom {b : TurnBounds} (hb : b.IsLeftTurn)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ minLinDom b) :
    let x := toLocalCoords b.initPos b.θ₀ p 0; let y := toLocalCoords b.initPos b.θ₀ p 1
    earliestArrival b p = pathLength x y b.θα (depRadius x y b.θα) / b.sβ := by
  obtain ⟨hreach, hnot1, h2⟩ := mem_minLinDom_iff.mp hp
  rw [earliestArrival_eq_dMinLeft_div hb hreach, dMinLeft_def,
    ite_eq_right_iff.mpr fun h ↦ (hnot1 h).elim, ite_eq_left_iff.mpr fun h ↦ (h h2).elim]

/-- Exact evaluation of `earliestArrival` on `minTurnDom b` for strict left turns. -/
theorem earliestArrival_eq_of_mem_minTurnDom {b : TurnBounds} (hb : b.IsLeftTurn)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ minTurnDom b) :
    let x := toLocalCoords b.initPos b.θ₀ p 0; let y := toLocalCoords b.initPos b.θ₀ p 1
    earliestArrival b p = pathLength x y (thetaM x y) (radiusM x y) / b.sβ := by
  obtain ⟨hreach, hnot1, hnot2, h3⟩ := mem_minTurnDom_iff.mp hp
  rw [earliestArrival_eq_dMinLeft_div hb hreach, dMinLeft_def,
    ite_eq_right_iff.mpr fun h ↦ (hnot1 h).elim, ite_eq_right_iff.mpr fun h ↦ (hnot2 h).elim,
    ite_eq_left_iff.mpr fun h ↦ (h h3).elim]

/-- Exact evaluation of `latestArrival` on `maxCircDom b` for strict left turns. -/
theorem latestArrival_eq_of_mem_maxCircDom {b : TurnBounds} (hb : b.IsLeftTurn)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ maxCircDom b) :
    let x := toLocalCoords b.initPos b.θ₀ p 0; let y := toLocalCoords b.initPos b.θ₀ p 1
    latestArrival b p = pathLength x y (depAngle x y b.rβ) b.rβ / b.sα := by
  obtain ⟨hreach, h1⟩ := mem_maxCircDom_iff.mp hp
  rw [latestArrival_eq_dMaxLeft_div hb hreach, dMaxLeft_def,
    ite_eq_left_iff.mpr fun h ↦ (h h1).elim]

/-- Exact evaluation of `latestArrival` on `maxLinDom b` for strict left turns. -/
theorem latestArrival_eq_of_mem_maxLinDom {b : TurnBounds} (hb : b.IsLeftTurn)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ maxLinDom b) :
    let x := toLocalCoords b.initPos b.θ₀ p 0; let y := toLocalCoords b.initPos b.θ₀ p 1
    latestArrival b p = pathLength x y b.θβ (depRadius x y b.θβ) / b.sα := by
  obtain ⟨hreach, hnot1, h2⟩ := mem_maxLinDom_iff.mp hp
  rw [latestArrival_eq_dMaxLeft_div hb hreach, dMaxLeft_def,
    ite_eq_right_iff.mpr fun h ↦ (hnot1 h).elim, ite_eq_left_iff.mpr fun h ↦ (h h2).elim]

/-- Exact evaluation of `latestArrival` on `maxTurnDom b` for strict left turns. -/
theorem latestArrival_eq_of_mem_maxTurnDom {b : TurnBounds} (hb : b.IsLeftTurn)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ maxTurnDom b) :
    let x := toLocalCoords b.initPos b.θ₀ p 0; let y := toLocalCoords b.initPos b.θ₀ p 1
    latestArrival b p = pathLength x y (thetaM x y) (radiusM x y) / b.sα := by
  obtain ⟨hreach, hnot1, hnot2, h3⟩ := mem_maxTurnDom_iff.mp hp
  rw [latestArrival_eq_dMaxLeft_div hb hreach, dMaxLeft_def,
    ite_eq_right_iff.mpr fun h ↦ (hnot1 h).elim, ite_eq_right_iff.mpr fun h ↦ (hnot2 h).elim,
    ite_eq_left_iff.mpr fun h ↦ (h h3).elim]

/-- Pairwise disjointness of `minCircDom b`, `minLinDom b`, and `minTurnDom b`. -/
theorem disjoint_minDoms (b : TurnBounds) :
    Disjoint (minCircDom b) (minLinDom b) ∧ Disjoint (minCircDom b) (minTurnDom b) ∧
      Disjoint (minLinDom b) (minTurnDom b) :=
  ⟨Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ h2.2.1 h1.2,
    Set.disjoint_iff.mpr fun _ ⟨h1, h3⟩ ↦ h3.2.1 h1.2,
    Set.disjoint_iff.mpr fun _ ⟨h2, h3⟩ ↦ h3.2.2.1 h2.2.2⟩

/-- Pairwise disjointness of `maxCircDom b`, `maxLinDom b`, and `maxTurnDom b`. -/
theorem disjoint_maxDoms (b : TurnBounds) :
    Disjoint (maxCircDom b) (maxLinDom b) ∧ Disjoint (maxCircDom b) (maxTurnDom b) ∧
      Disjoint (maxLinDom b) (maxTurnDom b) :=
  ⟨Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ h2.2.1 h1.2,
    Set.disjoint_iff.mpr fun _ ⟨h1, h3⟩ ↦ h3.2.1 h1.2,
    Set.disjoint_iff.mpr fun _ ⟨h2, h3⟩ ↦ h3.2.2.1 h2.2.2⟩

/-- Exhaustive decomposition of `reachableEnvelope b` into the three `dMinLeft` domains. -/
theorem minDom_union_eq_reachableEnvelope {b : TurnBounds} (hb : b.IsLeftTurn) :
    minCircDom b ∪ minLinDom b ∪ minTurnDom b = reachableEnvelope b := by
  refine Set.Subset.antisymm (Set.union_subset (Set.union_subset (fun _ h ↦ h.1) (fun _ h ↦ h.1))
    (fun _ h ↦ h.1)) fun p hp ↦ ?_
  have hpos := dMinLeft_pos hb ((mem_reachableEnvelope_iff_isReachableLeft hb).mp hp)
  set x := toLocalCoords b.initPos b.θ₀ p 0; set y := toLocalCoords b.initPos b.θ₀ p 1
  by_cases c1 : b.θα ≤ depAngle x y b.rα ∧ depAngle x y b.rα ≤ b.θβ
  · exact Or.inl (Or.inl ⟨hp, c1⟩)
  · by_cases c2 : (x ^ 2 + y ^ 2 > 2 * b.rα * y ∧ ((0 ≤ y ∧ (b.rα ≤ radiusM x y ∨ y = 0) ∧
        b.θα < thetaM x y) ∨ (y < 0 ∧ thetaM x y < 0))) ∧ depAngle x y b.rα < b.θα
    · exact Or.inl (Or.inr ⟨hp, c1, c2⟩)
    · by_cases c3 : 0 < y ∧ b.rα ≤ radiusM x y ∧ radiusM x y ≤ b.rβ ∧
          thetaM x y ≤ max b.θα (depAngle x y b.rα)
      · exact Or.inr ⟨hp, c1, c2, c3⟩
      · rw [dMinLeft_def, ite_eq_right_iff.mpr fun h ↦ (c1 h).elim,
          ite_eq_right_iff.mpr fun h ↦ (c2 h).elim,
          ite_eq_right_iff.mpr fun h ↦ (c3 h).elim] at hpos
        exact (lt_irrefl 0 hpos).elim

/-- Exhaustive decomposition of `reachableEnvelope b` into the three `dMaxLeft` domains. -/
theorem maxDom_union_eq_reachableEnvelope {b : TurnBounds} (hb : b.IsLeftTurn) :
    maxCircDom b ∪ maxLinDom b ∪ maxTurnDom b = reachableEnvelope b := by
  refine Set.Subset.antisymm (Set.union_subset (Set.union_subset (fun _ h ↦ h.1) (fun _ h ↦ h.1))
    (fun _ h ↦ h.1)) fun p hp ↦ ?_
  have hreach := (mem_reachableEnvelope_iff_isReachableLeft hb).mp hp
  have hpos := (dMinLeft_pos hb hreach).trans_le (dMinLeft_le_dMaxLeft hb hreach)
  set x := toLocalCoords b.initPos b.θ₀ p 0; set y := toLocalCoords b.initPos b.θ₀ p 1
  by_cases c1 : x ^ 2 + y ^ 2 > 2 * b.rβ * y ∧ depAngle x y b.rβ ≤ b.θβ
  · exact Or.inl (Or.inl ⟨hp, c1⟩)
  · by_cases c2 : (x ^ 2 + y ^ 2 > 2 * b.rβ * y ∧ b.θβ < depAngle x y b.rβ) ∨
        (0 < y ∧ b.rα ≤ radiusM x y ∧ radiusM x y ≤ b.rβ ∧ b.θβ < thetaM x y)
    · exact Or.inl (Or.inr ⟨hp, c1, c2⟩)
    · by_cases c3 : 0 < y ∧ b.rα ≤ radiusM x y ∧ radiusM x y ≤ b.rβ ∧ thetaM x y ≤ b.θβ
      · exact Or.inr ⟨hp, c1, c2, c3⟩
      · rw [dMaxLeft_def, ite_eq_right_iff.mpr fun h ↦ (c1 h).elim,
          ite_eq_right_iff.mpr fun h ↦ (c2 h).elim,
          ite_eq_right_iff.mpr fun h ↦ (c3 h).elim] at hpos
        exact (lt_irrefl 0 hpos).elim

private lemma reachableLeft_traj_dichotomy {b : TurnBounds} (hb : b.IsLeftTurn)
    {x y r θc d : ℝ} (hr1 : b.rα ≤ r) (hθ1 : b.θα ≤ θc) (hθ2 : θc ≤ b.θβ) (hd0 : 0 < d)
    (hpt : turnPath r 0 0 θc d = EuclideanGeometry.planarPoint x y) :
    (0 < y ∧ r = radiusM x y ∧ thetaM x y ≤ θc) ∨
      (ReachableByRadius x y r ∧ ReachableByAngle x y θc ∧
        depAngle x y r = θc ∧ depRadius x y θc = r) := by
  have hbd := (TurnBounds.isLeftTurn_def b).mp hb
  have hrpos : 0 < r := hbd.1.trans_le hr1
  have hθ0 : 0 < θc := hbd.2.2.1.trans_le hθ1
  have hθlt : θc < 2 * Real.pi := hθ2.trans_lt hbd.2.2.2.2.1
  by_cases hle : d ≤ r * θc
  · have hxy : x = r * Real.sin (d / r) ∧ y = r * (1 - Real.cos (d / r)) := by
      rcases (turnPath_zero_eq_point hd0.le).mp hpt with ⟨_, hx, hy⟩ | ⟨hstr, hx, hy⟩
      · exact ⟨hx, hy⟩
      · have hdr : d = r * θc := le_antisymm hle hstr
        rw [hdr, mul_div_cancel_left₀ θc hrpos.ne']
        rw [hdr, sub_self, zero_mul, add_zero] at hx hy; exact ⟨hx, hy⟩
    set θ := d / r
    have hθ_pos : 0 < θ := div_pos hd0 hrpos
    have hθ_le : θ ≤ θc := (div_le_iff₀ hrpos).mpr (by linarith)
    have hy_pos : 0 < y := by
      have hs : 0 < Real.sin (θ / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ_le.trans_lt hθlt])
      have hc : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
        conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul]
        linear_combination -2 * Real.sin_sq_add_cos_sq (θ / 2)
      rw [hxy.2, hc]; positivity
    have hr_eq : r = radiusM x y := by
      have hsq : x ^ 2 + y ^ 2 = 2 * r * y := by
        rw [hxy.1, hxy.2]; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
      rw [radiusM_def, hsq]; field_simp [(by positivity : (2 * y : ℝ) ≠ 0)]
    have htgt : tangentRayPoint r θ 0 = EuclideanGeometry.planarPoint x y := by
      ext i; fin_cases i <;> simp [hxy.1, hxy.2]
    have huniq := depAngle_unique (mul_pos hrpos hθ_pos)
      (by rw [abs_of_pos hrpos]; nlinarith [hθ_le.trans_lt hθlt]) le_rfl htgt
    have htm : thetaM x y = θ := by
      have heq := huniq.2; rw [hr_eq, depAngle_radiusM_eq_thetaM hy_pos.ne'] at heq; exact heq.symm
    exact Or.inl ⟨hy_pos, hr_eq, htm ▸ hθ_le⟩
  · have hdge : r * θc ≤ d := le_of_not_ge hle
    have hxy : x = r * Real.sin θc + (d - r * θc) * Real.cos θc ∧
        y = r * (1 - Real.cos θc) + (d - r * θc) * Real.sin θc := by
      rcases (turnPath_zero_eq_point hd0.le).mp hpt with ⟨hturn, hx, hy⟩ | ⟨_, hx, hy⟩
      · have hdr : d = r * θc := le_antisymm hturn.2 hdge
        rw [hdr, mul_div_cancel_left₀ θc hrpos.ne'] at hx hy; simp [hdr, hx, hy]
      · exact ⟨hx, hy⟩
    have htgt : tangentRayPoint r θc (d - r * θc) = EuclideanGeometry.planarPoint x y := by
      ext i; fin_cases i <;> simp [hxy.1, hxy.2]
    have hd_st : 0 ≤ d - r * θc := sub_nonneg.mpr hdge
    have ha := depAngle_unique (mul_pos hrpos hθ0) (by rw [abs_of_pos hrpos]; nlinarith) hd_st htgt
    have hr' := depRadius_unique (mul_pos hrpos hθ0) (by rw [abs_of_pos hrpos]; nlinarith)
      hd_st htgt
    exact Or.inr ⟨ha.1, hr'.2, ha.2.symm, hr'.1.symm⟩

private lemma reachableByRadius_of_pos_or_reach {b : TurnBounds} (hb : b.IsLeftTurn)
    {x y r : ℝ} (hreach : IsReachableLeft b x y) (hr : 0 < r)
    (hrm : 0 < y → r ≤ radiusM x y) : ReachableByRadius x y r := by
  refine ⟨hr.ne', ?_⟩
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · refine Or.inr (Or.inr ⟨hy_neg, le_trans ?_ hr.le⟩)
    rw [radiusM_def]; exact div_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
    obtain ⟨r', θc', d', hr1', _, hθ1', hθ2', hd', hpt'⟩ := (isReachableLeft_def b x 0).mp hreach
    rcases reachableLeft_traj_dichotomy hb hr1' hθ1' hθ2' hd' hpt' with ⟨hy0, _⟩ | ⟨hrad, _⟩
    · linarith
    · rcases hrad.2 with ⟨hy0, _⟩ | ⟨_, hx⟩ | ⟨hy0, _⟩ <;> [linarith; exact hx; linarith]
  · exact Or.inl ⟨hy_pos, hrm hy_pos⟩

private lemma reachableLeft_rα_le_θβ {b : TurnBounds} (hb : b.IsLeftTurn)
    {x y : ℝ} (hreach : IsReachableLeft b x y) :
    ReachableByRadius x y b.rα ∧ depAngle x y b.rα ≤ b.θβ := by
  have hbd := (TurnBounds.isLeftTurn_def b).mp hb
  obtain ⟨r, θc, d, hr1, _, hθ1, hθ2, hd, hpt⟩ := (isReachableLeft_def b x y).mp hreach
  rcases reachableLeft_traj_dichotomy hb hr1 hθ1 hθ2 hd hpt with
    ⟨hy, rfl, htm_le⟩ | ⟨hrad, _, hda, _⟩
  · exact ⟨⟨hbd.1.ne', Or.inl ⟨hy, hr1⟩⟩,
      (depAngle_le_thetaM_of_le_radiusM hbd.1 hy hr1).trans (htm_le.trans hθ2)⟩
  · have hradα := reachableByRadius_of_pos_or_reach hb hreach hbd.1 fun hy ↦ by
      rcases hrad.2 with ⟨_, hrm⟩ | ⟨hy0, _⟩ | ⟨hy0, _⟩
      · exact hr1.trans hrm
      · linarith
      · linarith
    exact ⟨hradα, (depAngle_mono hbd.1 hr1 hrad hradα).trans (hda.le.trans hθ2)⟩

/-- Every point of `minTurnDom b` belongs to `maxTurnDom b` under strict left-turn bounds. -/
theorem minTurnDom_subset_maxTurnDom {b : TurnBounds} (hb : b.IsLeftTurn) :
    minTurnDom b ⊆ maxTurnDom b := by
  intro p hp
  have hbd := (TurnBounds.isLeftTurn_def b).mp hb
  obtain ⟨hreach_env, hnot1, _, hy, hrα, hrβ, htm_max⟩ := mem_minTurnDom_iff.mp hp
  set x := toLocalCoords b.initPos b.θ₀ p 0; set y := toLocalCoords b.initPos b.θ₀ p 1
  have hda_β := (reachableLeft_rα_le_θβ hb
    ((mem_reachableEnvelope_iff_isReachableLeft hb).mp hreach_env)).2
  have hda_α : depAngle x y b.rα < b.θα := lt_of_not_ge fun hge ↦ hnot1 ⟨hge, hda_β⟩
  have htm_lt_β : thetaM x y < b.θβ :=
    ((max_eq_left hda_α.le) ▸ htm_max).trans_lt hbd.2.2.2.1
  have hnot_gt : ¬ x ^ 2 + y ^ 2 > 2 * b.rβ * y := by
    rw [radiusM_def, div_le_iff₀ (by positivity : 0 < 2 * y)] at hrβ; linarith
  exact ⟨hreach_env, fun h ↦ hnot_gt h.1,
    fun h ↦ h.elim (fun h1 ↦ hnot_gt h1.1) (fun h2 ↦ htm_lt_β.not_gt h2.2.2.2),
    hy, hrα, hrβ, htm_lt_β.le⟩

/-- Empty intersection of `minTurnDom b` and `maxLinDom b` under strict left-turn bounds. -/
theorem minTurnDom_inter_maxLinDom_eq_empty {b : TurnBounds} (hb : b.IsLeftTurn) :
    minTurnDom b ∩ maxLinDom b = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨h1, h2⟩ ↦
    Set.disjoint_iff.mp (disjoint_maxDoms b).2.2 ⟨h2, minTurnDom_subset_maxTurnDom hb h1⟩

/-- Empty intersection of `minTurnDom b` and `maxCircDom b` under strict left-turn bounds. -/
theorem minTurnDom_inter_maxCircDom_eq_empty {b : TurnBounds} (hb : b.IsLeftTurn) :
    minTurnDom b ∩ maxCircDom b = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨h1, h2⟩ ↦
    Set.disjoint_iff.mp (disjoint_maxDoms b).2.1 ⟨h2, minTurnDom_subset_maxTurnDom hb h1⟩

/-- Region A: pure circular-turn front edge and pure circular-turn back edge. -/
def regionA (b : TurnBounds) : Set (EuclideanSpace ℝ (Fin 2)) := minTurnDom b ∩ maxTurnDom b

/-- Definitional unfolding of `regionA`. -/
theorem regionA_def (b : TurnBounds) : regionA b = minTurnDom b ∩ maxTurnDom b := by rfl

/-- Membership characterization for `regionA`. -/
@[simp, grind =]
theorem mem_regionA_iff {b : TurnBounds} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ regionA b ↔ p ∈ minTurnDom b ∧ p ∈ maxTurnDom b := by rfl

/-- Under strict left-turn bounds, `regionA b` equals `minTurnDom b`. -/
theorem regionA_eq_minTurnDom {b : TurnBounds} (hb : b.IsLeftTurn) :
    regionA b = minTurnDom b :=
  Set.inter_eq_left.mpr (minTurnDom_subset_maxTurnDom hb)

/-- Region B: fixed-bearing linear front edge and pure circular-turn back edge. -/
def regionB (b : TurnBounds) : Set (EuclideanSpace ℝ (Fin 2)) := minLinDom b ∩ maxTurnDom b

/-- Definitional unfolding of `regionB`. -/
theorem regionB_def (b : TurnBounds) : regionB b = minLinDom b ∩ maxTurnDom b := by rfl

/-- Membership characterization for `regionB`. -/
@[simp, grind =]
theorem mem_regionB_iff {b : TurnBounds} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ regionB b ↔ p ∈ minLinDom b ∧ p ∈ maxTurnDom b := by rfl

/-- Region C: fixed-radius circular front edge and pure circular-turn back edge. -/
def regionC (b : TurnBounds) : Set (EuclideanSpace ℝ (Fin 2)) := minCircDom b ∩ maxTurnDom b

/-- Definitional unfolding of `regionC`. -/
theorem regionC_def (b : TurnBounds) : regionC b = minCircDom b ∩ maxTurnDom b := by rfl

/-- Membership characterization for `regionC`. -/
@[simp, grind =]
theorem mem_regionC_iff {b : TurnBounds} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ regionC b ↔ p ∈ minCircDom b ∧ p ∈ maxTurnDom b := by rfl

/-- Region D: fixed-bearing linear front edge and fixed-bearing linear back edge. -/
def regionD (b : TurnBounds) : Set (EuclideanSpace ℝ (Fin 2)) := minLinDom b ∩ maxLinDom b

/-- Definitional unfolding of `regionD`. -/
theorem regionD_def (b : TurnBounds) : regionD b = minLinDom b ∩ maxLinDom b := by rfl

/-- Membership characterization for `regionD`. -/
@[simp, grind =]
theorem mem_regionD_iff {b : TurnBounds} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ regionD b ↔ p ∈ minLinDom b ∧ p ∈ maxLinDom b := by rfl

/-- Region E: fixed-bearing linear front edge and fixed-radius circular back edge. -/
def regionE (b : TurnBounds) : Set (EuclideanSpace ℝ (Fin 2)) := minLinDom b ∩ maxCircDom b

/-- Definitional unfolding of `regionE`. -/
theorem regionE_def (b : TurnBounds) : regionE b = minLinDom b ∩ maxCircDom b := by rfl

/-- Membership characterization for `regionE`. -/
@[simp, grind =]
theorem mem_regionE_iff {b : TurnBounds} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ regionE b ↔ p ∈ minLinDom b ∧ p ∈ maxCircDom b := by rfl

/-- Region F: fixed-radius circular front edge and fixed-radius circular back edge. -/
def regionF (b : TurnBounds) : Set (EuclideanSpace ℝ (Fin 2)) := minCircDom b ∩ maxCircDom b

/-- Definitional unfolding of `regionF`. -/
theorem regionF_def (b : TurnBounds) : regionF b = minCircDom b ∩ maxCircDom b := by rfl

/-- Membership characterization for `regionF`. -/
@[simp, grind =]
theorem mem_regionF_iff {b : TurnBounds} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ regionF b ↔ p ∈ minCircDom b ∧ p ∈ maxCircDom b := by rfl

/-- Region G: fixed-radius circular front edge and fixed-bearing linear back edge. -/
def regionG (b : TurnBounds) : Set (EuclideanSpace ℝ (Fin 2)) := minCircDom b ∩ maxLinDom b

/-- Definitional unfolding of `regionG`. -/
theorem regionG_def (b : TurnBounds) : regionG b = minCircDom b ∩ maxLinDom b := by rfl

/-- Membership characterization for `regionG`. -/
@[simp, grind =]
theorem mem_regionG_iff {b : TurnBounds} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ regionG b ↔ p ∈ minCircDom b ∧ p ∈ maxLinDom b := by rfl

/-- Pairwise disjointness of `regionA b` through `regionG b`. -/
theorem pairwiseDisjoint_regions (b : TurnBounds) :
    Pairwise (Function.onFun Disjoint ![regionA b, regionB b, regionC b, regionD b, regionE b,
      regionF b, regionG b]) := by
  obtain ⟨hmin12, hmin13, hmin23⟩ := disjoint_minDoms b
  obtain ⟨hmax12, hmax13, hmax23⟩ := disjoint_maxDoms b
  intro i j hij
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  all_goals
    simp only [Function.onFun, regionA_def, regionB_def, regionC_def, regionD_def, regionE_def,
      regionF_def, regionG_def]
    first
    | exact Disjoint.mono Set.inter_subset_left Set.inter_subset_left hmin12
    | exact Disjoint.mono Set.inter_subset_left Set.inter_subset_left hmin12.symm
    | exact Disjoint.mono Set.inter_subset_left Set.inter_subset_left hmin13
    | exact Disjoint.mono Set.inter_subset_left Set.inter_subset_left hmin13.symm
    | exact Disjoint.mono Set.inter_subset_left Set.inter_subset_left hmin23
    | exact Disjoint.mono Set.inter_subset_left Set.inter_subset_left hmin23.symm
    | exact Disjoint.mono Set.inter_subset_right Set.inter_subset_right hmax12
    | exact Disjoint.mono Set.inter_subset_right Set.inter_subset_right hmax12.symm
    | exact Disjoint.mono Set.inter_subset_right Set.inter_subset_right hmax13
    | exact Disjoint.mono Set.inter_subset_right Set.inter_subset_right hmax13.symm
    | exact Disjoint.mono Set.inter_subset_right Set.inter_subset_right hmax23
    | exact Disjoint.mono Set.inter_subset_right Set.inter_subset_right hmax23.symm

/-- Exhaustive decomposition of `reachableEnvelope b` into `regionA b` through `regionG b`. -/
theorem regions_union_eq_reachableEnvelope {b : TurnBounds} (hb : b.IsLeftTurn) :
    regionA b ∪ regionB b ∪ regionC b ∪ regionD b ∪ regionE b ∪ regionF b ∪ regionG b =
      reachableEnvelope b := by
  ext p
  simp only [Set.mem_union, mem_regionA_iff, mem_regionB_iff, mem_regionC_iff, mem_regionD_iff,
    mem_regionE_iff, mem_regionF_iff, mem_regionG_iff]
  refine ⟨?_, fun hp ↦ ?_⟩
  · rintro ((((((h | h) | h) | h) | h) | h) | h) <;> exact h.1.1
  · have hmin : p ∈ minCircDom b ∪ minLinDom b ∪ minTurnDom b := by
      rwa [minDom_union_eq_reachableEnvelope hb]
    have hmax : p ∈ maxCircDom b ∪ maxLinDom b ∪ maxTurnDom b := by
      rwa [maxDom_union_eq_reachableEnvelope hb]
    rcases hmin with (hminC | hminL) | hminT
    · rcases hmax with (hmaxC | hmaxL) | hmaxT
      · exact Or.inl (Or.inr ⟨hminC, hmaxC⟩)
      · exact Or.inr ⟨hminC, hmaxL⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hminC, hmaxT⟩))))
    · rcases hmax with (hmaxC | hmaxL) | hmaxT
      · exact Or.inl (Or.inl (Or.inr ⟨hminL, hmaxC⟩))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hminL, hmaxL⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hminL, hmaxT⟩)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        ⟨hminT, minTurnDom_subset_maxTurnDom hb hminT⟩)))))

/-- Ordered family of the six piecewise strategy domains on `reachableEnvelope b`. -/
def strategyDomains (b : TurnBounds) : Fin 6 → Set (EuclideanSpace ℝ (Fin 2)) :=
  ![minCircDom b, minLinDom b, minTurnDom b, maxCircDom b, maxLinDom b, maxTurnDom b]

/-- Definitional unfolding of `strategyDomains`. -/
theorem strategyDomains_def (b : TurnBounds) :
    strategyDomains b =
      ![minCircDom b, minLinDom b, minTurnDom b, maxCircDom b, maxLinDom b, maxTurnDom b] := by rfl

/-- Index-wise evaluation of `strategyDomains`. -/
@[simp, grind =]
theorem strategyDomains_apply (b : TurnBounds) (j : Fin 6) :
    strategyDomains b j =
      ![minCircDom b, minLinDom b, minTurnDom b, maxCircDom b, maxLinDom b, maxTurnDom b] j := by
        rfl

/-- Partition of `reachableEnvelope b` refined by all six piecewise strategy domains. -/
def strategyPartition (b : TurnBounds) : Partition (reachableEnvelope b) :=
  domainRefinement (reachableEnvelope b) (strategyDomains b)

/-- Definitional unfolding of `strategyPartition`. -/
theorem strategyPartition_def (b : TurnBounds) :
    strategyPartition b = domainRefinement (reachableEnvelope b) (strategyDomains b) := by rfl

/-- Every part of `strategyPartition b` lies inside one of `regionA b` through `regionG b`. -/
theorem exists_region_subset_of_mem_strategyPartition {b : TurnBounds} (hb : b.IsLeftTurn)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : U ∈ strategyPartition b) :
    ∃ i : Fin 7,
      U ⊆ ![regionA b, regionB b, regionC b, regionD b, regionE b, regionF b, regionG b] i := by
  obtain ⟨p, hpU⟩ := Partition.nonempty_of_mem hU
  have hpEnv := Partition.subset_of_mem hU hpU; rw [strategyPartition_def] at hU
  have hsub : ∀ j : Fin 6, p ∈ strategyDomains b j → U ⊆ strategyDomains b j := fun j hpD ↦
    (subset_or_disjoint_of_mem_domainRefinement hU j).resolve_right
      fun hdisj ↦ (Set.disjoint_iff.mp hdisj) ⟨hpU, hpD⟩
  rw [← regions_union_eq_reachableEnvelope hb] at hpEnv
  rcases hpEnv with (((((hpA | hpB) | hpC) | hpD) | hpE) | hpF) | hpG
  · exact ⟨0, Set.subset_inter (hsub 2 hpA.1) (hsub 5 hpA.2)⟩
  · exact ⟨1, Set.subset_inter (hsub 1 hpB.1) (hsub 5 hpB.2)⟩
  · exact ⟨2, Set.subset_inter (hsub 0 hpC.1) (hsub 5 hpC.2)⟩
  · exact ⟨3, Set.subset_inter (hsub 1 hpD.1) (hsub 4 hpD.2)⟩
  · exact ⟨4, Set.subset_inter (hsub 1 hpE.1) (hsub 3 hpE.2)⟩
  · exact ⟨5, Set.subset_inter (hsub 0 hpF.1) (hsub 3 hpF.2)⟩
  · exact ⟨6, Set.subset_inter (hsub 0 hpG.1) (hsub 4 hpG.2)⟩

/-- Every part of `conflictRefinement (strategyPartition own) (strategyPartition intr)` lies in
the intersection of a pair of ownship and intruder strategy regions `regionA`--`regionG`. -/
theorem exists_region_inter_subset_of_mem_conflictRefinement {own intr : TurnBounds}
    (hown : own.IsLeftTurn) (hintr : intr.IsLeftTurn) {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : U ∈ conflictRefinement (strategyPartition own) (strategyPartition intr)) :
    ∃ i j : Fin 7,
      U ⊆ ![regionA own, regionB own, regionC own, regionD own, regionE own, regionF own,
          regionG own] i ∩
        ![regionA intr, regionB intr, regionC intr, regionD intr, regionE intr, regionF intr,
          regionG intr] j := by
  obtain ⟨⟨Vₒ, hVₒ, hUVₒ⟩, ⟨Vᵢ, hVᵢ, hUVᵢ⟩⟩ := exists_parts_of_mem_conflictRefinement hU
  obtain ⟨i, hi⟩ := exists_region_subset_of_mem_strategyPartition hown hVₒ
  obtain ⟨j, hj⟩ := exists_region_subset_of_mem_strategyPartition hintr hVᵢ
  exact ⟨i, j, Set.subset_inter (hUVₒ.trans hi) (hUVᵢ.trans hj)⟩

/-! ### Exact Affine Half-Space Characterizations and Convexity of Fixed-Bearing Domains -/

private lemma halfAngle_ray_props {x y θ : ℝ} (hθ0 : 0 < θ) (hθ2 : θ < 2 * Real.pi) :
    let r := depRadius x y θ
    let s := y * (Real.cos (θ / 2) / Real.sin (θ / 2)) - x
    tangentRayPoint r θ s = EuclideanGeometry.planarPoint x y ∧
      x ^ 2 + y ^ 2 - 2 * r * y = s ^ 2 ∧
      (ReachableByAngle x y θ → 0 ≤ s) ∧
      (0 < r → s = 0 → 0 < y ∧ radiusM x y = r ∧ thetaM x y = θ) ∧
      (0 < r → 0 < s → turnPath r 0 0 θ (r * θ + s) = EuclideanGeometry.planarPoint x y ∧
        ReachableByRadius x y r ∧ depAngle x y r = θ) := by
  intro r s
  have hs2 : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsc2 := Real.sin_sq_add_cos_sq (θ / 2)
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring]; exact Real.sin_two_mul (θ / 2)
  have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring]; exact Real.cos_two_mul' (θ / 2)
  have h1mc : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by linarith
  have hx : r * Real.sin θ + s * Real.cos θ = x := by
    dsimp only [r, s]; rw [depRadius_def, h1mc, hsin, hcos]
    field_simp [hs2.ne']
    linear_combination x * Real.sin (θ / 2) * hsc2
  have hy : r * (1 - Real.cos θ) + s * Real.sin θ = y := by
    dsimp only [r, s]; rw [depRadius_def, h1mc, hsin, hcos]
    field_simp [hs2.ne']
    linear_combination y * hsc2
  have htgt : tangentRayPoint r θ s = EuclideanGeometry.planarPoint x y := by
    ext i; fin_cases i <;> simp [hx, hy]
  have hsq : x ^ 2 + y ^ 2 - 2 * r * y = s ^ 2 := by
    rw [← hx, ← hy]; linear_combination (s ^ 2 + r ^ 2) * Real.sin_sq_add_cos_sq θ
  refine ⟨htgt, hsq, fun hrch ↦ ?_, fun hrpos hs0 ↦ ?_, fun hrpos hspos ↦ ?_⟩
  · have hspec := depRadius_spec hrch; dsimp only at hspec
    have hs_eq : (x - depRadius x y θ * Real.sin θ) * Real.cos θ +
        (y - depRadius x y θ * (1 - Real.cos θ)) * Real.sin θ = s := by
      have hx' : x - depRadius x y θ * Real.sin θ = s * Real.cos θ := by dsimp [r] at hx; linarith
      have hy' : y - depRadius x y θ * (1 - Real.cos θ) = s * Real.sin θ := by
        dsimp [r] at hy; linarith
      rw [hx', hy']; linear_combination s * Real.sin_sq_add_cos_sq θ
    linarith [hspec.2.2.1]
  · have hy_pos : 0 < y := by rw [← hy, hs0, zero_mul, add_zero, h1mc]; positivity
    have hrm : radiusM x y = r := by
      rw [radiusM_def, show x ^ 2 + y ^ 2 = 2 * r * y by nlinarith [hsq, hs0]]
      field_simp [(by positivity : (2 * y : ℝ) ≠ 0)]
    have hu := depAngle_unique (mul_pos hrpos hθ0) (by rw [abs_of_pos hrpos]; nlinarith)
      (by linarith) htgt
    rw [← hrm, depAngle_radiusM_eq_thetaM hy_pos.ne'] at hu
    exact ⟨hy_pos, hrm, hu.2.symm⟩
  · have hd_pos : 0 < r * θ + s := by positivity
    have hpt : turnPath r 0 0 θ (r * θ + s) = EuclideanGeometry.planarPoint x y := by
      rw [turnPath_zero_eq_point hd_pos.le]; right
      exact ⟨by rw [straightPhase_def]; linarith, by linarith [hx], by linarith [hy]⟩
    have hu := depAngle_unique (mul_pos hrpos hθ0) (by rw [abs_of_pos hrpos]; nlinarith)
      hspos.le htgt
    exact ⟨hpt, hu.1, hu.2.symm⟩

private lemma reachableByAngle_between_left {x y θ₁ θ₂ θ : ℝ} (hθ₁ : 0 < θ₁) (h₁ : θ₁ ≤ θ)
    (h₂ : θ ≤ θ₂) (hr₁ : ReachableByAngle x y θ₁) (hr₂ : ReachableByAngle x y θ₂) :
    ReachableByAngle x y θ := by
  have hθ₂_lt : θ₂ < 2 * Real.pi := (abs_lt.mp hr₂.1).2
  have habs : |θ| < 2 * Real.pi := abs_lt.mpr ⟨by linarith [Real.pi_pos], by linarith⟩
  have htm_le : thetaM x y ≤ 2 * Real.pi := by rw [thetaM_def]; linarith [Real.arctan2_le_pi y x]
  rcases hr₁.2 with ⟨htm_pos, h1 | h1⟩ | ⟨htm_neg, h1 | h1⟩
  · rcases hr₂.2 with ⟨_, h2 | h2⟩ | ⟨_, _⟩
    · exact ⟨habs, Or.inl ⟨htm_pos, Or.inl ⟨h1.1.trans_le h₁, h₂.trans h2.2⟩⟩⟩
    · linarith [h2.2]
    · linarith
  · linarith [h1.2]
  · linarith [h1.2]
  · rcases hr₂.2 with ⟨_, _⟩ | ⟨_, h2 | h2⟩
    · linarith
    · linarith [h2.2]
    · exact ⟨habs, Or.inr ⟨htm_neg, Or.inr ⟨h1.1.trans_le h₁, h₂.trans_lt h2.2⟩⟩⟩

/-- Exact affine half-space characterization of `minLinDom b` under strict left-turn bounds. -/
theorem mem_minLinDom_iff_halfSpaces {b : TurnBounds} (hb : b.IsLeftTurn)
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ minLinDom b ↔
      let x := toLocalCoords b.initPos b.θ₀ p 0; let y := toLocalCoords b.initPos b.θ₀ p 1
      b.rα < depRadius x y b.θα ∧ depRadius x y b.θα ≤ b.rβ ∧
        0 < y * (Real.cos (b.θα / 2) / Real.sin (b.θα / 2)) - x := by
  have hbd := (TurnBounds.isLeftTurn_def b).mp hb
  have hθ0 : 0 < b.θα := hbd.2.2.1; have hθ2 : b.θα < 2 * Real.pi := hbd.2.2.2.1.trans hbd.2.2.2.2.1
  set x := toLocalCoords b.initPos b.θ₀ p 0; set y := toLocalCoords b.initPos b.θ₀ p 1
  obtain ⟨_, hsq, hs_nn_of, hs0_of, hpos_of⟩ := halfAngle_ray_props (x := x) (y := y) hθ0 hθ2
  constructor
  · intro hp
    obtain ⟨hreach_env, _, ⟨_, hcases⟩, hda_lt⟩ := mem_minLinDom_iff.mp hp
    have hreach := (mem_reachableEnvelope_iff_isReachableLeft hb).mp hreach_env
    have hsα := depAngle_spec (reachableLeft_rα_le_θβ hb hreach).1; dsimp only at hsα
    have hθa0 : 0 < depAngle x y b.rα := pos_of_mul_pos_right hsα.1 hbd.1.le
    obtain ⟨r', θc', d', hr1', hr2', hθ1', hθ2', hd', hpt'⟩ :=
      (isReachableLeft_def b x y).mp hreach
    have h_bds : ReachableByAngle x y b.θα ∧ b.rα < depRadius x y b.θα ∧
        depRadius x y b.θα ≤ b.rβ := by
      rcases reachableLeft_traj_dichotomy hb hr1' hθ1' hθ2' hd' hpt' with
        ⟨hy, rfl, _⟩ | ⟨_, hrch', _, hrad_eq'⟩
      · have hgt_a : b.θα < thetaM x y := by
          rcases hcases with ⟨_, _, hgt⟩ | ⟨hy_neg, _⟩ <;> [exact hgt; linarith]
        have hsm := depAngle_spec (⟨(hbd.1.trans_le hr1').ne', Or.inl ⟨hy, le_rfl⟩⟩ :
          ReachableByRadius x y (radiusM x y))
        dsimp only at hsm; rw [depAngle_radiusM_eq_thetaM hy.ne'] at hsm
        have hrch := reachableByAngle_between_left hθa0 hda_lt.le hgt_a.le hsα.2.2.1 hsm.2.2.1
        have hlo := depRadius_strictMono hθa0 hda_lt hsα.2.2.1 hrch; rw [hsα.2.2.2.1] at hlo
        have hhi := depRadius_strictMono hθ0 hgt_a hrch hsm.2.2.1; rw [hsm.2.2.2.1] at hhi
        exact ⟨hrch, hlo, hhi.le.trans hr2'⟩
      · have hrch := reachableByAngle_between_left hθa0 hda_lt.le hθ1' hsα.2.2.1 hrch'
        have hlo := depRadius_strictMono hθa0 hda_lt hsα.2.2.1 hrch; rw [hsα.2.2.2.1] at hlo
        have hhi := depRadius_mono hθ0 hθ1' hrch hrch'; rw [hrad_eq'] at hhi
        exact ⟨hrch, hlo, hhi.trans hr2'⟩
    refine ⟨h_bds.2.1, h_bds.2.2, lt_of_le_of_ne (hs_nn_of h_bds.1) fun hs0 ↦ ?_⟩
    obtain ⟨hy_pos, _, htm_eq⟩ := hs0_of (hbd.1.trans h_bds.2.1) hs0.symm
    rcases hcases with ⟨_, _, hgt⟩ | ⟨hy_neg, _⟩ <;> linarith
  · rintro ⟨hr_gt, hr_le, hs_pos⟩
    have hrpos : 0 < depRadius x y b.θα := hbd.1.trans hr_gt
    obtain ⟨hpt, hrad, hda_eq⟩ := hpos_of hrpos hs_pos
    have hreach : IsReachableLeft b x y := (isReachableLeft_def b x y).mpr
      ⟨_, b.θα, _, hr_gt.le, hr_le, le_rfl, hbd.2.2.2.1.le, by positivity, hpt⟩
    have hradα := (reachableLeft_rα_le_θβ hb hreach).1
    have hda_lt : depAngle x y b.rα < b.θα :=
      hda_eq ▸ depAngle_strictMono hbd.1 hr_gt hrad hradα
    refine ⟨(mem_reachableEnvelope_iff_isReachableLeft hb).mpr hreach,
      fun h ↦ hda_lt.not_ge h.1, ⟨?_, ?_⟩, hda_lt⟩
    · rcases lt_trichotomy y 0 with hy_neg | hy0 | hy_pos
      · nlinarith [sq_nonneg x, sq_nonneg y,
          mul_neg_of_pos_of_neg (by linarith [hbd.1] : 0 < 2 * b.rα) hy_neg]
      · have hx_neg : x < 0 := by rw [hy0, zero_mul, zero_sub] at hs_pos; linarith
        change x ^ 2 + y ^ 2 > 2 * b.rα * y; rw [hy0]; nlinarith [sq_pos_of_neg hx_neg]
      · nlinarith [hsq, sq_pos_of_pos hs_pos]
    · rcases lt_trichotomy y 0 with hy_neg | hy0 | hy_pos
      · exact Or.inr ⟨hy_neg, (thetaM_mem_Ioo_of_neg hy_neg).2⟩
      · have hx_neg : x < 0 := by rw [hy0, zero_mul, zero_sub] at hs_pos; linarith
        have htm0 : thetaM x y = 2 * Real.pi := by
          rw [hy0, thetaM_def, Real.arctan2_eq_pi_iff.mpr ⟨hx_neg, rfl⟩]
        exact Or.inl ⟨hy0.ge, Or.inr hy0, htm0 ▸ hθ2⟩
      · have hr_lt_rm : depRadius x y b.θα < radiusM x y := by
          rw [radiusM_def, lt_div_iff₀ (by positivity : 0 < 2 * y)]
          nlinarith [hsq, sq_pos_of_pos hs_pos]
        have hgt_tm : b.θα < thetaM x y := by
          have h := depAngle_strictMono hrpos hr_lt_rm
            ⟨(hrpos.trans hr_lt_rm).ne', Or.inl ⟨hy_pos, le_rfl⟩⟩ hrad
          rwa [depAngle_radiusM_eq_thetaM hy_pos.ne', hda_eq] at h
        exact Or.inl ⟨hy_pos.le, Or.inl (hr_gt.le.trans hr_lt_rm.le), hgt_tm⟩

/-- Exact affine half-space characterization of `maxLinDom b` under strict left-turn bounds. -/
theorem mem_maxLinDom_iff_halfSpaces {b : TurnBounds} (hb : b.IsLeftTurn)
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ maxLinDom b ↔
      let x := toLocalCoords b.initPos b.θ₀ p 0; let y := toLocalCoords b.initPos b.θ₀ p 1
      b.rα ≤ depRadius x y b.θβ ∧ depRadius x y b.θβ < b.rβ ∧
        0 < y * (Real.cos (b.θβ / 2) / Real.sin (b.θβ / 2)) - x := by
  have hbd := (TurnBounds.isLeftTurn_def b).mp hb
  have hθ0 : 0 < b.θβ := hbd.2.2.1.trans hbd.2.2.2.1; have hθ2 : b.θβ < 2 * Real.pi := hbd.2.2.2.2.1
  set x := toLocalCoords b.initPos b.θ₀ p 0; set y := toLocalCoords b.initPos b.θ₀ p 1
  obtain ⟨_, hsq, hs_nn_of, hs0_of, hpos_of⟩ := halfAngle_ray_props (x := x) (y := y) hθ0 hθ2
  constructor
  · intro hp
    obtain ⟨hreach_env, _, hcases⟩ := mem_maxLinDom_iff.mp hp
    have hreach := (mem_reachableEnvelope_iff_isReachableLeft hb).mp hreach_env
    have hno_turn : ¬ (0 < y ∧ radiusM x y ≤ b.rβ ∧ thetaM x y ≤ b.θβ) := by
      rintro ⟨hy, hrm_le, _⟩
      rcases hcases with ⟨hgt, _⟩ | ⟨_, _, _, hgt⟩
      · rw [radiusM_def, div_le_iff₀ (by positivity : 0 < 2 * y)] at hrm_le; linarith
      · linarith
    have hend : ∃ θ_end r_end, ReachableByAngle x y θ_end ∧
        depRadius x y θ_end = r_end ∧ b.θβ < θ_end ∧ r_end ≤ b.rβ := by
      rcases hcases with ⟨hgt, hda_gt⟩ | ⟨hy, _, hrβ, htm_gt⟩
      · have hsβ := depAngle_spec (reachableByRadius_of_pos_or_reach hb hreach
          (hbd.1.trans_le hbd.2.1) fun hy ↦ by
            rw [radiusM_def, le_div_iff₀ (by positivity : 0 < 2 * y)]; linarith)
        dsimp only at hsβ
        exact ⟨depAngle x y b.rβ, b.rβ, hsβ.2.2.1, hsβ.2.2.2.1, hda_gt, le_rfl⟩
      · have hsm := depAngle_spec (⟨by rw [radiusM_def]; positivity, Or.inl ⟨hy, le_rfl⟩⟩ :
          ReachableByRadius x y (radiusM x y))
        dsimp only at hsm; rw [depAngle_radiusM_eq_thetaM hy.ne'] at hsm
        exact ⟨thetaM x y, radiusM x y, hsm.2.2.1, hsm.2.2.2.1, htm_gt, hrβ⟩
    obtain ⟨θ_end, r_end, hrch_end, hrad_end, hlt_end, hr_end_le⟩ := hend
    obtain ⟨r', θc', d', hr1', hr2', hθ1', hθ2', hd', hpt'⟩ :=
      (isReachableLeft_def b x y).mp hreach
    have h_bds : ReachableByAngle x y b.θβ ∧ b.rα ≤ depRadius x y b.θβ ∧
        depRadius x y b.θβ < b.rβ := by
      rcases reachableLeft_traj_dichotomy hb hr1' hθ1' hθ2' hd' hpt' with
        ⟨hy, rfl, htm_le⟩ | ⟨_, hrch', _, hrad_eq'⟩
      · exact (hno_turn ⟨hy, hr2', htm_le.trans hθ2'⟩).elim
      · have hrch := reachableByAngle_between_left (hbd.2.2.1.trans_le hθ1') hθ2' hlt_end.le
          hrch' hrch_end
        have hlo := depRadius_mono (hbd.2.2.1.trans_le hθ1') hθ2' hrch' hrch; rw [hrad_eq'] at hlo
        have hhi := depRadius_strictMono hθ0 hlt_end hrch hrch_end; rw [hrad_end] at hhi
        exact ⟨hrch, hr1'.trans hlo, hhi.trans_le hr_end_le⟩
    refine ⟨h_bds.2.1, h_bds.2.2, lt_of_le_of_ne (hs_nn_of h_bds.1) fun hs0 ↦ ?_⟩
    obtain ⟨hy_pos, hrm_eq, htm_eq⟩ := hs0_of (hbd.1.trans_le h_bds.2.1) hs0.symm
    exact hno_turn ⟨hy_pos, hrm_eq ▸ h_bds.2.2.le, htm_eq.le⟩
  · rintro ⟨hr_ge, hr_lt, hs_pos⟩
    have hrpos : 0 < depRadius x y b.θβ := hbd.1.trans_le hr_ge
    obtain ⟨hpt, hrad, hda_eq⟩ := hpos_of hrpos hs_pos
    have hreach : IsReachableLeft b x y := (isReachableLeft_def b x y).mpr
      ⟨_, b.θβ, _, hr_ge, hr_lt.le, hbd.2.2.2.1.le, le_rfl, by positivity, hpt⟩
    have hreach_env := (mem_reachableEnvelope_iff_isReachableLeft hb).mpr hreach
    by_cases hgt : x ^ 2 + y ^ 2 > 2 * b.rβ * y
    · have hradβ := reachableByRadius_of_pos_or_reach hb hreach (hrpos.trans hr_lt) fun hy ↦ by
        rw [radiusM_def, le_div_iff₀ (by positivity : 0 < 2 * y)]; linarith
      have hda_gt : b.θβ < depAngle x y b.rβ := hda_eq ▸ depAngle_strictMono hrpos hr_lt hradβ hrad
      exact ⟨hreach_env, fun h ↦ hda_gt.not_ge h.2, Or.inl ⟨hgt, hda_gt⟩⟩
    · have hy_pos : 0 < y := by nlinarith [hsq, sq_pos_of_pos hs_pos]
      have hr_lt_rm : depRadius x y b.θβ < radiusM x y := by
        rw [radiusM_def, lt_div_iff₀ (by positivity : 0 < 2 * y)]
        nlinarith [hsq, sq_pos_of_pos hs_pos]
      have hrm_le : radiusM x y ≤ b.rβ := by
        rw [radiusM_def, div_le_iff₀ (by positivity : 0 < 2 * y)]; linarith
      have hgt_tm : b.θβ < thetaM x y := by
        have h := depAngle_strictMono hrpos hr_lt_rm
          ⟨(hrpos.trans hr_lt_rm).ne', Or.inl ⟨hy_pos, le_rfl⟩⟩ hrad
        rwa [depAngle_radiusM_eq_thetaM hy_pos.ne', hda_eq] at h
      exact ⟨hreach_env, fun h ↦ hgt h.1, Or.inr ⟨hy_pos, hr_ge.trans hr_lt_rm.le, hrm_le, hgt_tm⟩⟩

private lemma toLocalCoords_affine_comb (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ)
    {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} {a c : ℝ} (hac : a + c = 1) :
    toLocalCoords p₀ θ₀ (a • p₁ + c • p₂) =
      a • toLocalCoords p₀ θ₀ p₁ + c • toLocalCoords p₀ θ₀ p₂ := by
  have hsub : a • p₁ + c • p₂ - p₀ = a • (p₁ - p₀) + c • (p₂ - p₀) := by
    calc a • p₁ + c • p₂ - p₀ = a • p₁ + c • p₂ - (a + c) • p₀ := by rw [hac, one_smul]
      _ = a • (p₁ - p₀) + c • (p₂ - p₀) := by rw [add_smul]; module
  rw [toLocalCoords_def, hsub, map_add, map_smul, map_smul, ← toLocalCoords_def,
    ← toLocalCoords_def]

private lemma depRadius_linear_comb (x₁ y₁ x₂ y₂ θ a c : ℝ) :
    depRadius (a * x₁ + c * x₂) (a * y₁ + c * y₂) θ =
      a * depRadius x₁ y₁ θ + c * depRadius x₂ y₂ θ := by
  simp only [depRadius_def]; ring

private lemma affine_lt_of_lt {u₁ u₂ bound a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c = 1)
    (h₁ : u₁ < bound) (h₂ : u₂ < bound) : a * u₁ + c * u₂ < bound := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hc1 : c = 1 := by linarith
    simpa [hc1] using h₂
  · have h1 : a * u₁ < a * bound := mul_lt_mul_of_pos_left h₁ ha_pos
    have h2 : c * u₂ ≤ c * bound := mul_le_mul_of_nonneg_left h₂.le hc
    calc a * u₁ + c * u₂ < a * bound + c * bound := add_lt_add_of_lt_of_le h1 h2
      _ = (a + c) * bound := by ring
      _ = bound := by rw [hac, one_mul]

private lemma affine_gt_of_gt {u₁ u₂ bound a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c = 1)
    (h₁ : bound < u₁) (h₂ : bound < u₂) : bound < a * u₁ + c * u₂ := by
  have h := affine_lt_of_lt ha hc hac (neg_lt_neg h₁) (neg_lt_neg h₂)
  linarith

private lemma affine_le_of_le {u₁ u₂ bound a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c = 1)
    (h₁ : u₁ ≤ bound) (h₂ : u₂ ≤ bound) : a * u₁ + c * u₂ ≤ bound := by
  calc a * u₁ + c * u₂ ≤ a * bound + c * bound :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hc)
    _ = (a + c) * bound := by ring
    _ = bound := by rw [hac, one_mul]

private lemma affine_ge_of_ge {u₁ u₂ bound a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c = 1)
    (h₁ : bound ≤ u₁) (h₂ : bound ≤ u₂) : bound ≤ a * u₁ + c * u₂ := by
  have h := affine_le_of_le ha hc hac (neg_le_neg h₁) (neg_le_neg h₂)
  linarith

/-- Convexity of `minLinDom b` for strict left turns. -/
theorem convex_minLinDom {b : TurnBounds} (hb : b.IsLeftTurn) : Convex ℝ (minLinDom b) := by
  intro p₁ hp₁ p₂ hp₂ a c ha hc hac
  rw [mem_minLinDom_iff_halfSpaces hb] at hp₁ hp₂ ⊢
  dsimp only at hp₁ hp₂ ⊢
  rw [toLocalCoords_affine_comb b.initPos b.θ₀ hac]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, depRadius_linear_comb]
  refine ⟨affine_gt_of_gt ha hc hac hp₁.1 hp₂.1, affine_le_of_le ha hc hac hp₁.2.1 hp₂.2.1, ?_⟩
  have hlin : (a * (toLocalCoords b.initPos b.θ₀ p₁) 1 +
        c * (toLocalCoords b.initPos b.θ₀ p₂) 1) * (Real.cos (b.θα / 2) / Real.sin (b.θα / 2)) -
      (a * (toLocalCoords b.initPos b.θ₀ p₁) 0 + c * (toLocalCoords b.initPos b.θ₀ p₂) 0) =
      a * ((toLocalCoords b.initPos b.θ₀ p₁) 1 * (Real.cos (b.θα / 2) / Real.sin (b.θα / 2)) -
        (toLocalCoords b.initPos b.θ₀ p₁) 0) +
      c * ((toLocalCoords b.initPos b.θ₀ p₂) 1 * (Real.cos (b.θα / 2) / Real.sin (b.θα / 2)) -
        (toLocalCoords b.initPos b.θ₀ p₂) 0) := by ring
  rw [hlin]
  exact affine_gt_of_gt ha hc hac hp₁.2.2 hp₂.2.2

/-- Convexity of `maxLinDom b` for strict left turns. -/
theorem convex_maxLinDom {b : TurnBounds} (hb : b.IsLeftTurn) : Convex ℝ (maxLinDom b) := by
  intro p₁ hp₁ p₂ hp₂ a c ha hc hac
  rw [mem_maxLinDom_iff_halfSpaces hb] at hp₁ hp₂ ⊢
  dsimp only at hp₁ hp₂ ⊢
  rw [toLocalCoords_affine_comb b.initPos b.θ₀ hac]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, depRadius_linear_comb]
  refine ⟨affine_ge_of_ge ha hc hac hp₁.1 hp₂.1, affine_lt_of_lt ha hc hac hp₁.2.1 hp₂.2.1, ?_⟩
  have hlin : (a * (toLocalCoords b.initPos b.θ₀ p₁) 1 +
        c * (toLocalCoords b.initPos b.θ₀ p₂) 1) * (Real.cos (b.θβ / 2) / Real.sin (b.θβ / 2)) -
      (a * (toLocalCoords b.initPos b.θ₀ p₁) 0 + c * (toLocalCoords b.initPos b.θ₀ p₂) 0) =
      a * ((toLocalCoords b.initPos b.θ₀ p₁) 1 * (Real.cos (b.θβ / 2) / Real.sin (b.θβ / 2)) -
        (toLocalCoords b.initPos b.θ₀ p₁) 0) +
      c * ((toLocalCoords b.initPos b.θ₀ p₂) 1 * (Real.cos (b.θβ / 2) / Real.sin (b.θβ / 2)) -
        (toLocalCoords b.initPos b.θ₀ p₂) 0) := by ring
  rw [hlin]
  exact affine_gt_of_gt ha hc hac hp₁.2.2 hp₂.2.2

/-- Convexity of `regionD b` (purely linear front and back wavefronts) for strict left turns. -/
theorem convex_regionD {b : TurnBounds} (hb : b.IsLeftTurn) : Convex ℝ (regionD b) := by
  rw [regionD_def]; exact (convex_minLinDom hb).inter (convex_maxLinDom hb)

/-! ### Shifted Fixed-Radius Wedge and Circular/Planar Wavefront Loci -/

/-- Shifted and rotated fixed-radius linear wedge with vertex at `(r sin φ₁, r (1 - cos φ₁))`. -/
noncomputable def shiftedFixedRadiusHalfSpace (r φ₁ φ₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  EuclideanGeometry.planarPoint (r * Real.sin φ₁) (r * (1 - Real.cos φ₁)) +ᵥ
    (EuclideanGeometry.planarRot φ₁ '' fixedRadiusHalfSpace (φ₂ - φ₁))

/-- Definitional unfolding of `shiftedFixedRadiusHalfSpace`. -/
theorem shiftedFixedRadiusHalfSpace_def (r φ₁ φ₂ : ℝ) :
    shiftedFixedRadiusHalfSpace r φ₁ φ₂ =
      EuclideanGeometry.planarPoint (r * Real.sin φ₁) (r * (1 - Real.cos φ₁)) +ᵥ
        (EuclideanGeometry.planarRot φ₁ '' fixedRadiusHalfSpace (φ₂ - φ₁)) := by rfl

/-- Membership characterization for `shiftedFixedRadiusHalfSpace` via `toLocalCoords`. -/
@[simp, grind =]
theorem mem_shiftedFixedRadiusHalfSpace_iff {r φ₁ φ₂ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ shiftedFixedRadiusHalfSpace r φ₁ φ₂ ↔
      toLocalCoords (EuclideanGeometry.planarPoint (r * Real.sin φ₁) (r * (1 - Real.cos φ₁)))
        φ₁ p ∈ fixedRadiusHalfSpace (φ₂ - φ₁) := by
  set v := EuclideanGeometry.planarPoint (r * Real.sin φ₁) (r * (1 - Real.cos φ₁))
  rw [shiftedFixedRadiusHalfSpace_def, Set.mem_vadd_set]
  refine ⟨?_, fun h ↦ ⟨EuclideanGeometry.planarRot φ₁ (toLocalCoords v φ₁ p), ⟨_, h, rfl⟩,
    add_planarRot_toLocalCoords v φ₁ p⟩⟩
  rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  change toLocalCoords v φ₁ (v + EuclideanGeometry.planarRot φ₁ q) ∈ _
  rwa [toLocalCoords_add_planarRot]

/-- Every `shiftedFixedRadiusHalfSpace r φ₁ φ₂` is a `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_shiftedFixedRadiusHalfSpace (r φ₁ φ₂ : ℝ) :
    TauCeti.IsConvexPolyhedron (shiftedFixedRadiusHalfSpace r φ₁ φ₂) := by
  set v := EuclideanGeometry.planarPoint (r * Real.sin φ₁) (r * (1 - Real.cos φ₁))
  let A : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanGeometry.planarRot (-φ₁)).toContinuousLinearMap.toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanGeometry.planarRot (-φ₁) v)
  have heq : shiftedFixedRadiusHalfSpace r φ₁ φ₂ = A ⁻¹' fixedRadiusHalfSpace (φ₂ - φ₁) := by
    ext p; rw [mem_shiftedFixedRadiusHalfSpace_iff, Set.mem_preimage]
    have hAp : A p = toLocalCoords v φ₁ p := by simp [A, toLocalCoords_def, map_sub]
    rw [hAp]
  rw [heq]; exact (isConvexPolyhedron_fixedRadiusHalfSpace (φ₂ - φ₁)).preimage A

/-- Soundness of the shifted fixed-radius half-wedge approximation in rotated local coordinates at
`(r sin φ₁, r (1 - cos φ₁))`: points in the shifted half-wedge with `0 < y'` and `r ≤ radiusM x' y'`
satisfy `ReachableByRadius x y r`, `depAngle x y r ≤ φ₂`, and the circular-extension upper bound. -/
theorem fixedRadius_upper_bound_of_shifted_half_wedge {x y r φ₁ φ₂ : ℝ}
    (hr : 0 < r) (hφ₁ : 0 ≤ φ₁) (hφ₁₂ : φ₁ < φ₂) (hφ₂ : φ₂ < 2 * Real.pi)
    (hy' : 0 < (toLocalCoords (EuclideanGeometry.planarPoint (r * Real.sin φ₁)
      (r * (1 - Real.cos φ₁))) φ₁ (EuclideanGeometry.planarPoint x y)) 1)
    (hrm' : r ≤ radiusM
      (toLocalCoords (EuclideanGeometry.planarPoint (r * Real.sin φ₁)
        (r * (1 - Real.cos φ₁))) φ₁ (EuclideanGeometry.planarPoint x y) 0)
      (toLocalCoords (EuclideanGeometry.planarPoint (r * Real.sin φ₁)
        (r * (1 - Real.cos φ₁))) φ₁ (EuclideanGeometry.planarPoint x y) 1))
    (hsh : EuclideanGeometry.planarPoint x y ∈
      shiftedFixedRadiusHalfSpace r φ₁ ((φ₁ + φ₂) / 2)) :
    ReachableByRadius x y r ∧ depAngle x y r ≤ φ₂ ∧
      pathLength x y (depAngle x y r) r ≤
        r * φ₂ + Real.sqrt ((x - r * Real.sin φ₂) ^ 2 + (y - r * (1 - Real.cos φ₂)) ^ 2) := by
  set V := EuclideanGeometry.planarPoint (r * Real.sin φ₁) (r * (1 - Real.cos φ₁))
  set p := EuclideanGeometry.planarPoint x y; set q := toLocalCoords V φ₁ p
  set x' := q 0; set y' := q 1
  rw [mem_shiftedFixedRadiusHalfSpace_iff, show (φ₁ + φ₂) / 2 - φ₁ = (φ₂ - φ₁) / 2 by ring,
    ← fixedRadiusWedge_eq_halfSpace (by linarith) (by linarith), mem_fixedRadiusWedge_iff] at hsh
  have hθ'_le : depAngle x' y' r ≤ φ₂ - φ₁ := (depAngle_le_thetaM_of_le_radiusM hr hy' hrm').trans
    (by rw [thetaM_def]; linarith [hsh.2])
  set θ' := depAngle x' y' r
  set d_st := (x' - r * Real.sin θ') * Real.cos θ' + (y' - r * (1 - Real.cos θ')) * Real.sin θ'
  have hspec := depAngle_spec (⟨hr.ne', Or.inl ⟨hy', hrm'⟩⟩ : ReachableByRadius x' y' r)
  dsimp only at hspec
  have htgt : tangentRayPoint r (φ₁ + θ') d_st = p := by
    rw [show tangentRayPoint r (φ₁ + θ') d_st = V + EuclideanGeometry.planarRot φ₁
        (tangentRayPoint r θ' d_st) by
      ext i; fin_cases i <;> simp [V, Real.sin_add, Real.cos_add] <;> ring,
      hspec.2.2.2.2.2, show EuclideanGeometry.planarPoint x' y' = q by
        ext i; fin_cases i <;> simp [x', y'], add_planarRot_toLocalCoords]
  obtain ⟨hreach, hda_eq⟩ := depAngle_unique
    (mul_pos hr (by linarith [pos_of_mul_pos_right hspec.1 hr.le]))
    (by rw [abs_of_pos hr]; nlinarith) hspec.2.2.2.2.1 htgt
  exact ⟨hreach, by linarith, fixedRadius_upper_bound hr (by linarith)⟩

/-- Circular wavefront locus `(x - x₀) ^ 2 + (y - y₀) ^ 2 = (s * t + c) ^ 2` at time `t`. -/
def circularWavefrontLocus (c₀_pt : EuclideanSpace ℝ (Fin 2)) (s c t : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | (p 0 - c₀_pt 0) ^ 2 + (p 1 - c₀_pt 1) ^ 2 = (s * t + c) ^ 2}

/-- Definitional unfolding of `circularWavefrontLocus`. -/
theorem circularWavefrontLocus_def (c₀_pt : EuclideanSpace ℝ (Fin 2)) (s c t : ℝ) :
    circularWavefrontLocus c₀_pt s c t =
      {p | (p 0 - c₀_pt 0) ^ 2 + (p 1 - c₀_pt 1) ^ 2 = (s * t + c) ^ 2} := by rfl

/-- Membership characterization for `circularWavefrontLocus`. -/
@[simp, grind =]
theorem mem_circularWavefrontLocus_iff {c₀_pt p : EuclideanSpace ℝ (Fin 2)} {s c t : ℝ} :
    p ∈ circularWavefrontLocus c₀_pt s c t ↔
      (p 0 - c₀_pt 0) ^ 2 + (p 1 - c₀_pt 1) ^ 2 = (s * t + c) ^ 2 := by rfl

/-- Planar wavefront locus `x cos φ + y sin φ = s * t + c` propagating in direction `φ`. -/
def planeWavefrontLocus (φ s c t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 * Real.cos φ + p 1 * Real.sin φ = s * t + c}

/-- Definitional unfolding of `planeWavefrontLocus`. -/
theorem planeWavefrontLocus_def (φ s c t : ℝ) :
    planeWavefrontLocus φ s c t = {p | p 0 * Real.cos φ + p 1 * Real.sin φ = s * t + c} := by rfl

/-- Membership characterization for `planeWavefrontLocus`. -/
@[simp, grind =]
theorem mem_planeWavefrontLocus_iff {φ s c t : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ planeWavefrontLocus φ s c t ↔ p 0 * Real.cos φ + p 1 * Real.sin φ = s * t + c := by rfl

/-! ### Planar Matrix Polyhedra and Covering Overapproximation Soundness -/

/-- Planar polyhedron `{x ∈ ℝ² | A x ≤ rhs}` in `EuclideanSpace ℝ (Fin 2)`. -/
def planarPolyhedron {k : Type*} (A : Matrix k (Fin 2) ℝ) (rhs : k → ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  WithLp.ofLp ⁻¹' Matrix.matrixPolyhedron A rhs

/-- Definitional unfolding of `planarPolyhedron`. -/
theorem planarPolyhedron_def {k : Type*} (A : Matrix k (Fin 2) ℝ) (rhs : k → ℝ) :
    planarPolyhedron A rhs = WithLp.ofLp ⁻¹' Matrix.matrixPolyhedron A rhs := by rfl

/-- Membership characterization for `planarPolyhedron`. -/
@[simp, grind =]
theorem mem_planarPolyhedron_iff {k : Type*} {A : Matrix k (Fin 2) ℝ} {rhs : k → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ planarPolyhedron A rhs ↔ A *ᵥ p.ofLp ≤ rhs := by
  rw [planarPolyhedron_def, Set.mem_preimage, Matrix.mem_matrixPolyhedron_iff]

/-- Every `planarPolyhedron A rhs` is a `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_planarPolyhedron {k : Type*} [Finite k] (A : Matrix k (Fin 2) ℝ)
    (rhs : k → ℝ) : TauCeti.IsConvexPolyhedron (planarPolyhedron A rhs) := by
  let f : k → EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ := fun i ↦
    (A i 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      A i 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) (rhs i)
  have hf (i : k) (p : EuclideanSpace ℝ (Fin 2)) : f i p = A i 0 * p 0 + A i 1 * p 1 - rhs i := by
    simp [f]
  have heq : planarPolyhedron A rhs = {p | ∀ i : k, f i p ≤ 0} := by
    ext p
    simp only [mem_planarPolyhedron_iff, Pi.le_def, Set.mem_ofPred_eq, hf, sub_nonpos,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [heq]; exact TauCeti.isConvexPolyhedron_setOf_forall f

/-- Every `planarPolyhedron A rhs` is convex in `EuclideanSpace ℝ (Fin 2)`. -/
theorem convex_planarPolyhedron {k : Type*} [Finite k] (A : Matrix k (Fin 2) ℝ) (rhs : k → ℝ) :
    Convex ℝ (planarPolyhedron A rhs) :=
  (isConvexPolyhedron_planarPolyhedron A rhs).convex

/-- Every `planarPolyhedron A rhs` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_planarPolyhedron {k : Type*} [Finite k] (A : Matrix k (Fin 2) ℝ) (rhs : k → ℝ) :
    IsClosed (planarPolyhedron A rhs) :=
  (isConvexPolyhedron_planarPolyhedron A rhs).isClosed

/-- Covering overapproximation inclusion: if `P` covers `activeConflictSet own intr` and `Wₒ`, `Wᵢ`
soundly overapproximate the position waves on each `P k`, every collision time yields an overlap. -/
theorem encounterCollisionTimes_subset_biUnion_approx {κ : Type*} {own intr : TurnBounds}
    (hown : own.IsOneSidedTurn) (hintr : intr.IsOneSidedTurn)
    {P : κ → Set (EuclideanSpace ℝ (Fin 2))}
    {Wₒ Wᵢ : κ → ℝ → Set (EuclideanSpace ℝ (Fin 2))}
    (hcov : activeConflictSet own intr ⊆ ⋃ k, P k)
    (hWₒ : ∀ k t, 0 < t → P k ∩ positionWave own t ⊆ Wₒ k t)
    (hWᵢ : ∀ k t, 0 < t → P k ∩ positionWave intr t ⊆ Wᵢ k t) :
    encounterCollisionTimes own intr ⊆
      ⋃ k, {t | 0 < t ∧ (P k ∩ Wₒ k t ∩ Wᵢ k t).Nonempty} := by
  intro t ht
  obtain ⟨p, hcol⟩ := mem_encounterCollisionTimes_iff.mp ht
  have ht_pos : 0 < t := hcol.pos
  have hact : p ∈ activeConflictSet own intr := mem_activeConflictSet_iff.mpr
    ((collisionPossibleAt_iff hown hintr).mp ((collisionPossibleAt_def _ _ _).mpr ⟨t, hcol⟩))
  obtain ⟨k, hpP⟩ := Set.mem_iUnion.mp (hcov hact)
  obtain ⟨_, ho, hi⟩ := (collisionAtTime_def own intr p t).mp hcol
  exact Set.mem_iUnion.mpr ⟨k, ht_pos, p,
    ⟨hpP, hWₒ k t ht_pos ⟨hpP, (mem_positionWave_iff_exists_traj hown ht_pos).mpr ho⟩⟩,
    hWᵢ k t ht_pos ⟨hpP, (mem_positionWave_iff_exists_traj hintr ht_pos).mpr hi⟩⟩

/-- Safety guarantee from disjoint approximated waves across a covering of `activeConflictSet`. -/
theorem collision_free_of_disjoint_approx_cover {κ : Type*} {own intr : TurnBounds}
    (hown : own.IsOneSidedTurn) (hintr : intr.IsOneSidedTurn)
    {P : κ → Set (EuclideanSpace ℝ (Fin 2))}
    {Wₒ Wᵢ : κ → ℝ → Set (EuclideanSpace ℝ (Fin 2))}
    (hcov : activeConflictSet own intr ⊆ ⋃ k, P k)
    (hWₒ : ∀ k t, 0 < t → P k ∩ positionWave own t ⊆ Wₒ k t)
    (hWᵢ : ∀ k t, 0 < t → P k ∩ positionWave intr t ⊆ Wᵢ k t)
    (hdisj : ∀ k t, 0 < t → P k ∩ Wₒ k t ∩ Wᵢ k t = ∅) :
    encounterCollisionTimes own intr = ∅ ∧ ∀ p t, ¬ CollisionAtTime own intr p t := by
  have hemp : encounterCollisionTimes own intr = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun t ht ↦ by
      obtain ⟨k, ht_pos, hne⟩ := Set.mem_iUnion.mp
        (encounterCollisionTimes_subset_biUnion_approx hown hintr hcov hWₒ hWᵢ ht)
      rw [hdisj k t ht_pos] at hne; exact Set.not_nonempty_empty hne
  exact ⟨hemp, fun p t hcol ↦ Set.eq_empty_iff_forall_notMem.mp hemp t
    (mem_encounterCollisionTimes_iff.mpr ⟨p, hcol⟩)⟩

/-- Lower-bound soundness: the infimum of positive overlap times across a sound covering is at
most `encounterEarliestTime own intr` whenever `activeConflictSet own intr` is nonempty. -/
theorem sInf_approx_le_encounterEarliestTime {κ : Type*} {own intr : TurnBounds}
    (hown : own.IsOneSidedTurn) (hintr : intr.IsOneSidedTurn)
    {P : κ → Set (EuclideanSpace ℝ (Fin 2))}
    {Wₒ Wᵢ : κ → ℝ → Set (EuclideanSpace ℝ (Fin 2))}
    (hcov : activeConflictSet own intr ⊆ ⋃ k, P k)
    (hWₒ : ∀ k t, 0 < t → P k ∩ positionWave own t ⊆ Wₒ k t)
    (hWᵢ : ∀ k t, 0 < t → P k ∩ positionWave intr t ⊆ Wᵢ k t)
    (hne : (activeConflictSet own intr).Nonempty) :
    sInf {t | ∃ k, 0 < t ∧ (P k ∩ Wₒ k t ∩ Wᵢ k t).Nonempty} ≤
      encounterEarliestTime own intr := by
  have hbdd : BddBelow {t | ∃ k, 0 < t ∧ (P k ∩ Wₒ k t ∩ Wᵢ k t).Nonempty} :=
    ⟨0, fun _ ⟨_, ht, _⟩ ↦ ht.le⟩
  have hsub := encounterCollisionTimes_subset_biUnion_approx hown hintr hcov hWₒ hWᵢ
  refine (isGLB_encounterEarliestTime hown hintr hne).2 fun t ht ↦ csInf_le hbdd ?_
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hsub ht); exact ⟨k, hk⟩

/-- Upper-bound soundness in `ℝ≥0∞`: `encounterLatestTime own intr` never exceeds the supremum of
approximated wave-overlap times across a sound covering. -/
theorem encounterLatestTime_le_iSup_approx {κ : Type*} {own intr : TurnBounds}
    (hown : own.IsOneSidedTurn) (hintr : intr.IsOneSidedTurn)
    {P : κ → Set (EuclideanSpace ℝ (Fin 2))}
    {Wₒ Wᵢ : κ → ℝ → Set (EuclideanSpace ℝ (Fin 2))}
    (hcov : activeConflictSet own intr ⊆ ⋃ k, P k)
    (hWₒ : ∀ k t, 0 < t → P k ∩ positionWave own t ⊆ Wₒ k t)
    (hWᵢ : ∀ k t, 0 < t → P k ∩ positionWave intr t ⊆ Wᵢ k t) :
    encounterLatestTime own intr ≤
      ⨆ k, ⨆ t ∈ {t | 0 < t ∧ (P k ∩ Wₒ k t ∩ Wᵢ k t).Nonempty}, ENNReal.ofReal t := by
  have hsub := encounterCollisionTimes_subset_biUnion_approx hown hintr hcov hWₒ hWᵢ
  rw [encounterLatestTime_def]; refine iSup₂_le fun p hp ↦ ?_
  obtain ⟨hpc, hW⟩ := mem_activeConflictSet_iff.mp hp
  set t := min (latestArrival intr p) (latestArrival own p)
  have hcol : CollisionAtTime own intr p t :=
    ((collision_timing hown hintr hpc hW).2 t).mpr ⟨(w_iff_max_le_min hown hintr hpc).mp hW, le_rfl⟩
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hsub (mem_encounterCollisionTimes_iff.mpr ⟨p, hcol⟩))
  exact le_iSup_of_le k (le_iSup₂_of_le t hk le_rfl)

/-- Complete non-vacuity witness: a genuine strict left-turn specification `b` for which all seven
strategy regions `regionA b` through `regionG b` are simultaneously nonempty. -/
theorem envelopeAllRegions_nonempty_witness :
    ∃ b : TurnBounds, b.IsLeftTurn ∧ (regionA b).Nonempty ∧ (regionB b).Nonempty ∧
      (regionC b).Nonempty ∧ (regionD b).Nonempty ∧ (regionE b).Nonempty ∧
      (regionF b).Nonempty ∧ (regionG b).Nonempty := by
  let b : TurnBounds := ⟨0, 0, 0, 1, 3, Real.pi / 2, 2 * Real.pi / 3, 1, 2⟩
  have hb : b.IsLeftTurn := (TurnBounds.isLeftTurn_def b).mpr ⟨by norm_num [b], by norm_num [b],
    by dsimp [b]; positivity, by dsimp [b]; linarith [Real.pi_pos],
    by dsimp [b]; linarith [Real.pi_pos], by norm_num [b], by norm_num [b]⟩
  have hloc (q : EuclideanSpace ℝ (Fin 2)) : toLocalCoords b.initPos b.θ₀ q = q := by
    simp [toLocalCoords_def, show b.initPos = 0 by ext i; fin_cases i <;> simp [b], b]
  have hrt3_gt : (3 / 2 : ℝ) < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hrt3_lt : Real.sqrt 3 < 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hsinb : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hcosb : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hat_32 := Real.arctan_sqrt_three ▸ Real.arctan_strictMono hrt3_gt
  have hminLin (x y : ℝ) (h1 : 1 < x) (h2 : x ≤ 3) (h3 : x < y) :
      EuclideanGeometry.planarPoint x y ∈ minLinDom b := by
    rw [mem_minLinDom_iff_halfSpaces hb]; dsimp only; rw [hloc]
    simp only [EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one,
      depRadius_def]
    dsimp [b]; rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_two,
      Real.cos_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four, div_self (by positivity)]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hmaxTurn (x y : ℝ) (hr : EuclideanGeometry.planarPoint x y ∈ reachableEnvelope b)
      (hy : 0 < y) (hr1 : 1 ≤ radiusM x y) (hr3 : radiusM x y ≤ 3)
      (htm : thetaM x y < b.θβ) : EuclideanGeometry.planarPoint x y ∈ maxTurnDom b := by
    have hnot : ¬ x ^ 2 + y ^ 2 > 2 * b.rβ * y := by
      rw [radiusM_def, div_le_iff₀ (by positivity)] at hr3; dsimp [b]; linarith
    rw [mem_maxTurnDom_iff]; dsimp only; rw [hloc]
    simp only [EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
    exact ⟨hr, fun h ↦ hnot h.1, fun h ↦ h.elim (fun h1 ↦ hnot h1.1) fun h2 ↦ htm.not_gt h2.2.2.2,
      hy, by dsimp [b]; exact hr1, by dsimp [b]; exact hr3, htm.le⟩
  have hreach_ray (r θ d x y : ℝ) (hr1 : 1 ≤ r) (hr2 : r ≤ 3) (hθ1 : b.θα ≤ θ) (hθ2 : θ ≤ b.θβ)
      (hd : 0 ≤ d) (hpt : tangentRayPoint r θ d = EuclideanGeometry.planarPoint x y) :
      IsReachableLeft b x y := by
    have hθ0 : 0 < θ := (by dsimp [b]; positivity : 0 < b.θα).trans_le hθ1
    refine (isReachableLeft_def b x y).mpr ⟨r, θ, r * θ + d, hr1, hr2, hθ1, hθ2, by positivity, ?_⟩
    rw [turnPath_zero_of_straightPhase (by rw [straightPhase_def]; linarith), add_sub_cancel_left,
      ← hpt]; ext i; fin_cases i <;> simp
  refine ⟨b, hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨EuclideanGeometry.planarPoint (Real.sqrt 3) 1, ?_⟩
    rw [regionA_eq_minTurnDom hb, mem_minTurnDom_iff]; dsimp only
    rw [hloc]; simp only [EuclideanGeometry.planarPoint_apply_zero,
      EuclideanGeometry.planarPoint_apply_one]
    have hrm : radiusM (Real.sqrt 3) 1 = 2 := by
      rw [radiusM_def, Real.sq_sqrt (by norm_num)]; norm_num
    have htm : thetaM (Real.sqrt 3) 1 = Real.pi / 3 := by
      rw [thetaM_def, Real.arctan2_of_pos (by positivity), one_div, Real.arctan_inv_sqrt_three]
      ring
    have hda := depAngle_le_thetaM_of_le_radiusM (r := 1) (x := Real.sqrt 3) (y := 1)
      one_pos one_pos (by rw [hrm]; norm_num)
    have hreach_env : EuclideanGeometry.planarPoint (Real.sqrt 3) 1 ∈ reachableEnvelope b := by
      rw [mem_reachableEnvelope_iff_isReachableLeft hb, hloc]
      simpa using (isReachableLeft_def b (Real.sqrt 3) 1).mpr ⟨2, Real.pi / 2, 2 * Real.pi / 3,
        by norm_num [b], by norm_num [b], le_rfl, by dsimp [b]; linarith [Real.pi_pos],
        by positivity, (turnPath_zero_eq_point (by positivity)).mpr (Or.inl
          ⟨(turningPhase_def _ _ _).mpr ⟨by positivity, by linarith [Real.pi_pos]⟩,
            by rw [show (2 * Real.pi / 3) / 2 = Real.pi / 3 by ring, Real.sin_pi_div_three]; ring,
            by rw [show (2 * Real.pi / 3) / 2 = Real.pi / 3 by ring, Real.cos_pi_div_three]
               norm_num⟩)⟩
    refine ⟨hreach_env, fun h ↦ by dsimp [b] at h; linarith [Real.pi_pos, hda, htm],
      fun h ↦ by dsimp [b] at h; rcases h.1.2 with ⟨_, _, _⟩ | ⟨_, _⟩ <;>
        linarith [Real.pi_pos, hda, htm],
      one_pos, by rw [hrm]; norm_num [b], by rw [hrm]; norm_num [b],
      by rw [htm]; exact le_trans (by dsimp [b]; linarith [Real.pi_pos]) (le_max_left _ _)⟩
  · have hpB_min := hminLin 2 3 (by norm_num) (by norm_num) (by norm_num)
    exact ⟨EuclideanGeometry.planarPoint 2 3, hpB_min, hmaxTurn 2 3 (mem_minLinDom_iff.mp hpB_min).1
      (by norm_num) (by rw [radiusM_def]; norm_num) (by rw [radiusM_def]; norm_num)
      (by rw [thetaM_def, Real.arctan2_of_pos (by norm_num)]; dsimp [b]; linarith [hat_32])⟩
  · have htgtC : tangentRayPoint 1 (Real.pi / 2) (1 / 2) =
        EuclideanGeometry.planarPoint 1 (3 / 2) := by
      ext i; fin_cases i <;> simp [Real.sin_pi_div_two, Real.cos_pi_div_two]; norm_num
    have huC := depAngle_unique (r := 1) (θ := Real.pi / 2) (d_st := 1 / 2) (by positivity)
      (by rw [abs_of_pos one_pos]; linarith [Real.pi_pos]) (by norm_num) htgtC
    have hreachC_env : EuclideanGeometry.planarPoint 1 (3 / 2) ∈ reachableEnvelope b := by
      rw [mem_reachableEnvelope_iff_isReachableLeft hb, hloc]; simpa using hreach_ray 1
        (Real.pi / 2) (1 / 2) 1 (3 / 2) le_rfl (by norm_num) le_rfl
        (by dsimp [b]; linarith [Real.pi_pos]) (by norm_num) htgtC
    refine ⟨EuclideanGeometry.planarPoint 1 (3 / 2), ?_, hmaxTurn 1 (3 / 2) hreachC_env
      (by norm_num) (by rw [radiusM_def]; norm_num) (by rw [radiusM_def]; norm_num)
      (by rw [thetaM_def, Real.arctan2_of_pos one_pos, div_one]; dsimp [b]; linarith [hat_32])⟩
    rw [mem_minCircDom_iff]; dsimp only; rw [hloc]
    simp only [EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
    exact ⟨hreachC_env, by dsimp [b]; linarith [huC.2], by dsimp [b]; linarith [huC.2, Real.pi_pos]⟩
  · refine ⟨EuclideanGeometry.planarPoint (3 / 2) 3, ?_⟩
    rw [mem_regionD_iff, mem_minLinDom_iff_halfSpaces hb, mem_maxLinDom_iff_halfSpaces hb]
    dsimp only; rw [hloc]
    simp only [EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one,
      depRadius_def]
    dsimp [b]; rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring,
      show (2 * Real.pi / 3 : ℝ) / 2 = Real.pi / 3 by ring, Real.cos_pi_div_four,
      Real.sin_pi_div_four, Real.cos_pi_div_three, Real.sin_pi_div_three, hsinb, hcosb,
      Real.sin_pi_div_two, Real.cos_pi_div_two]
    have hdiv3 : 3 * (1 / 2 / (Real.sqrt 3 / 2)) = Real.sqrt 3 := by
      have : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num); field_simp; linarith
    rw [show (3 / 2 * (Real.sqrt 3 / 2) - 3 * -(1 / 2)) / (1 - -(1 / 2)) =
      Real.sqrt 3 / 2 + 1 by ring, hdiv3]
    exact ⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨by linarith, by linarith, by linarith⟩⟩
  · have hpE_min := hminLin 3 6 (by norm_num) (by norm_num) (by norm_num)
    have htgtE : tangentRayPoint 3 (Real.pi / 2) 3 = EuclideanGeometry.planarPoint 3 6 := by
      ext i; fin_cases i <;> simp [Real.sin_pi_div_two, Real.cos_pi_div_two]; norm_num
    refine ⟨EuclideanGeometry.planarPoint 3 6, hpE_min, ?_⟩
    rw [mem_maxCircDom_iff]; dsimp only; rw [hloc]
    simp only [EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
    exact ⟨(mem_minLinDom_iff.mp hpE_min).1, by dsimp [b]; norm_num,
      by dsimp [b]; linarith [(depAngle_unique (r := 3) (θ := Real.pi / 2) (d_st := 3)
        (by positivity) (by rw [abs_of_pos (by norm_num)]; linarith [Real.pi_pos])
        (by norm_num) htgtE).2, Real.pi_pos]⟩
  · let pF := tangentRayPoint 3 (2 * Real.pi / 3) 6
    refine ⟨pF, ?_⟩
    rw [mem_regionF_iff, mem_minCircDom_iff, mem_maxCircDom_iff]; dsimp only; rw [hloc]
    set x := pF 0; set y := pF 1
    have hx_val : x = 3 * (Real.sqrt 3 / 2) - 3 := by simp [x, pF, hsinb, hcosb]; ring
    have hy_val : y = 9 / 2 + 3 * Real.sqrt 3 := by simp [y, pF, hsinb, hcosb]; ring
    have htgt : tangentRayPoint 3 (2 * Real.pi / 3) 6 = EuclideanGeometry.planarPoint x y := by
      ext i; fin_cases i <;> simp [x, y, pF]
    have hreach := hreach_ray 3 (2 * Real.pi / 3) 6 x y (by norm_num) le_rfl
      (by dsimp [b]; linarith [Real.pi_pos]) le_rfl (by norm_num) htgt
    have hreach_env : pF ∈ reachableEnvelope b := by
      rw [mem_reachableEnvelope_iff_isReachableLeft hb, hloc]; exact hreach
    have hda1_ge : b.θα ≤ depAngle x y b.rα := by
      by_contra hlt; push Not at hlt
      have hs1 := depAngle_spec (reachableLeft_rα_le_θβ hb hreach).1; dsimp only at hs1
      have hθ1 : 0 < depAngle x y b.rα := pos_of_mul_pos_right hs1.1 (by norm_num [b])
      have hsin1 := Real.sin_pos_of_pos_of_lt_pi hθ1 (by dsimp [b] at hlt; linarith [Real.pi_pos])
      have hcos1 : 0 < Real.cos (depAngle x y b.rα) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ1, Real.pi_pos], by dsimp [b] at hlt; exact hlt⟩
      have hx1 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hs1.2.2.2.2.2
      simp only [tangentRayPoint_apply_zero, EuclideanGeometry.planarPoint_apply_zero, b] at hx1
      nlinarith [hs1.2.2.2.2.1, hx_val]
    have hid : x ^ 2 + y ^ 2 - 2 * 3 * y = 36 := by
      rw [hx_val, hy_val]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    exact ⟨⟨hreach_env, hda1_ge, (reachableLeft_rα_le_θβ hb hreach).2⟩,
      ⟨hreach_env, by dsimp [b]; linarith [hid],
        by dsimp [b]; linarith [(depAngle_unique (r := 3) (θ := 2 * Real.pi / 3) (d_st := 6)
          (by positivity) (by rw [abs_of_pos (by norm_num)]; linarith [Real.pi_pos])
          (by norm_num) htgt).2]⟩⟩
  · have hpG_max : EuclideanGeometry.planarPoint 0 4 ∈ maxLinDom b := by
      rw [mem_maxLinDom_iff_halfSpaces hb]; dsimp only; rw [hloc]
      simp only [EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one,
        depRadius_def]
      dsimp [b]; rw [show (2 * Real.pi / 3 : ℝ) / 2 = Real.pi / 3 by ring, hsinb, hcosb,
        Real.cos_pi_div_three, Real.sin_pi_div_three]
      have hrG : (0 * (Real.sqrt 3 / 2) - 4 * -(1 / 2)) / (1 - -(1 / 2)) = 4 / 3 := by ring
      exact ⟨by linarith, by linarith, by simp only [sub_zero]; positivity⟩
    have hdaG : 2 * Real.arctan (Real.sqrt 2) = depAngle 0 4 1 := by
      set t := Real.sqrt 2
      have ht2 : t ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 3 := by
        rw [Real.sq_sqrt (by positivity), ht2]; norm_num
      have hs : Real.sin (2 * Real.arctan t) = 2 * t / 3 := by
        rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan, mul_assoc, div_mul_div_comm,
          mul_one, ← sq, hsq]; ring
      have hc : Real.cos (2 * Real.arctan t) = -(1 / 3) := by
        rw [Real.cos_two_mul', Real.cos_arctan, Real.sin_arctan, div_pow, div_pow, hsq, ht2]; ring
      have htgtG : tangentRayPoint 1 (2 * Real.arctan t) (2 * t) =
          EuclideanGeometry.planarPoint 0 4 := by
        ext i; fin_cases i <;> simp [hs, hc] <;> nlinarith [ht2]
      exact (depAngle_unique (mul_pos one_pos (mul_pos zero_lt_two (Real.arctan_pos.mpr
        (Real.sqrt_pos.mpr (by norm_num)))))
        (by rw [abs_of_pos one_pos]; linarith [Real.arctan_lt_pi_div_two t, Real.pi_pos])
        (by dsimp [t]; positivity) htgtG).2
    have hlt12 : (1 : ℝ) < Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    have hloG : Real.pi / 4 < Real.arctan (Real.sqrt 2) :=
      Real.arctan_one ▸ Real.arctan_strictMono hlt12
    have hlt23 : Real.sqrt 2 < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hhiG : Real.arctan (Real.sqrt 2) < Real.pi / 3 :=
      Real.arctan_sqrt_three ▸ Real.arctan_strictMono hlt23
    refine ⟨EuclideanGeometry.planarPoint 0 4, ?_, hpG_max⟩
    rw [mem_minCircDom_iff]; dsimp only; rw [hloc]
    simp only [EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
    exact ⟨(mem_maxLinDom_iff.mp hpG_max).1, by dsimp [b]; linarith [hdaG, hloG],
      by dsimp [b]; linarith [hdaG, hhiG]⟩

/-- Concrete non-vacuity witness: a genuine strict left-turn specification `b` for which
`regionA b`, `regionD b`, and `regionF b` are simultaneously nonempty. -/
theorem envelopeRegions_nonempty_witness :
    ∃ b : TurnBounds, b.IsLeftTurn ∧ (regionA b).Nonempty ∧ (regionD b).Nonempty ∧
      (regionF b).Nonempty :=
  let ⟨b, hb, hA, _, _, hD, _, hF, _⟩ := envelopeAllRegions_nonempty_witness
  ⟨b, hb, hA, hD, hF⟩

end Papers.arxiv_2205_04833
