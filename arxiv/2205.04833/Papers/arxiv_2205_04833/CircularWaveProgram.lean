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

public import Papers.arxiv_2205_04833.ConflictLoci
public import Papers.arxiv_2205_04833.EnvelopePartition
public import Papers.arxiv_2205_04833.LinearWaveProgram

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Circular and Mixed Wavefront Collision-Timing Constraints

Formalization under standard Lean axioms of the circular wavefront quadratic constraints and
annulus equivalences, generic two-vehicle wave-overlap feasibility (`waveFeasible`), Table 1 mixed
linear-circular predicates (`inMixedWaveB`, `inMixedWaveE`, `inMixedWaveG`), single-vehicle
soundness on Regions `A`, `C`, `F` (including half-wedge and shifted half-wedge bounds) and `B`,
`E`, `G`, `{A ∪ C, F} × {A ∪ C, F}` and mixed two-vehicle soundness, non-convexity, and two
compiled-source discrepancy witnesses from Section 7.2 (`ss:withcircwaves`) and Table 1 of
Kouskoulas et al. (`arXiv:2205.04833v1`).

## Main declarations

* **Circular/mixed predicates & quadratic equivalences**: `inCircularWaveAnnulus`,
  `inCircularWaveAnnulus_iff_circularArrivalTime`, `inCircularWaveQuadGuarded`,
  `inCircularWaveQuad`, `inCircularWaveQuadGuarded_iff_annulus`,
  `inCircularWaveQuad_iff_annulus_of_nonneg`, `inCircularWaveQuad_of_quadGuarded_of_nonneg`,
  `circularWaveGuardedFeasible`, `circularWaveQuadFeasible`, `circularWavePaperFeasible`,
  `waveFeasible`, `inMixedWaveB`, `inMixedWaveE`, `inMixedWaveG`.
* **Single-vehicle region soundness (`A`, `C`, `F`, `B`, `E`, `G`)**: `worldCircPixelPoly`,
  `isConvexPolyhedron_worldCircPixelPoly`, `fixedRadiusAnchor`,
  `positionWave_regionA_inCircularWaveQuad`, `positionWave_regionC_inCircularWaveQuad`,
  `positionWave_regionA_union_regionC_inCircularWaveQuad`,
  `positionWave_regionF_inCircularWaveQuadGuarded`, `_of_half_wedge`, `_of_shifted_half_wedge`,
  `positionWave_regionF_inCircularWaveQuad_of_ge`, `positionWave_regionB_bounds`,
  `positionWave_regionB_inMixedWaveB`, `positionWave_regionE_bounds`,
  `positionWave_regionE_inMixedWaveE`, `positionWave_regionG_bounds`, `_inMixedWaveG`.
* **Two-vehicle soundness, timing, witness & non-convexity**:
  `regionCollisionTimes_subset_waveFeasible`, `collision_free_of_waveFeasible_empty`,
  `sInf_waveFeasible_le_regionEarliestTime`, `regionLatestTime_le_iSup_waveFeasible`,
  `regionCollisionTimes_subset_circularWaveQuad_AA`, `_CC`, `_AC`, `_turnBack`,
  `regionCollisionTimes_subset_circularWaveGuarded_regionF`, `_of_half_wedge`,
  `_turnBack_regionF`, `_regionF_turnBack`, `regionCollisionTimes_subset_mixedWave_BE`, `_BG`,
  `_EG`, safety and `sInf`/`iSup` corollaries, `not_convex_circularWaveQuadFeasible`,
  `not_convex_circularWaveGuardedFeasible`, `circularWaveProgram_regionF_nonempty_witness`.
* **Formalization note witnesses**: `circularWavePaper_unscaled_speed_erratum_witness`,
  `circularWavePaper_neg_offset_erratum_witness`.

## Source correspondence

* `happrox-approx.tex` (`arXiv:2205.04833v1`): circular-wavefront QP
  across `{A ∪ C, F} × {A ∪ C, F}` (lines 362--396, Eqs. `eq:own-circfront`--`eq:int-circback`),
  non-convexity (lines 387--390).
* `happrox-approach.tex` (`arXiv:2205.04833v1`): Table 1
  (`wave-approx`, lines 89--103) for Regions `A`, `B`, `C`, `E`, `F`, `G`.

## Formalization Notes

* **Region A/C back-wave propagation speed** (`happrox-approx.tex`, lines 381--385, Eqs.
  `eq:own-circfront`--`eq:int-circback`): the stated inequalities use raw speed bounds `s_β`, `s_α`
  instead of `sinc`-scaled circular-wave speeds `s_β * sinc (θ₁ / 2)` (or `s_β`) and
  `s_α * sinc (θ₂ / 2)`. Since `sinc (θ₂ / 2) < 1`, turning collisions in Region A can violate
  `(x - x_b)^2 + (y - y_b)^2 ≥ (s_α * t)^2`; see `circularWavePaper_unscaled_speed_erratum_witness`.
* **Region F negative initiation offset under squaring** (`happrox-approx.tex`, lines 382 and 384):
  `c_b = -r_β * φ₂ < 0` gives `dist p c_b ≥ |s_α * t + c_b|` on squaring when `s_α * t + c_b < 0`.
  Repair via `(max (v_b * t + c_b) 0)^2 ≤ (x - x_b)^2 + (y - y_b)^2` in `inCircularWaveQuadGuarded`;
  see `circularWavePaper_neg_offset_erratum_witness`.
-/

public section

open Set
open scoped Real ENNReal EuclideanGeometry

namespace Papers.arxiv_2205_04833

/-! ### Circular Wavefront Annulus Predicates, Quadratic Equivalences, and Feasible Sets -/

section Predicates

/-- Distance-form circular wavefront annulus
`dist p cf ≤ vf * t + of_ ∧ vb * t + ob ≤ dist p cb`. -/
def inCircularWaveAnnulus (cf : EuclideanSpace ℝ (Fin 2)) (vf of_ : ℝ)
    (cb : EuclideanSpace ℝ (Fin 2)) (vb ob : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : Prop :=
  dist p cf ≤ vf * t + of_ ∧ vb * t + ob ≤ dist p cb
/-- Definitional unfolding of `inCircularWaveAnnulus`. -/
theorem inCircularWaveAnnulus_def (cf : EuclideanSpace ℝ (Fin 2)) (vf of_ : ℝ)
    (cb : EuclideanSpace ℝ (Fin 2)) (vb ob : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    inCircularWaveAnnulus cf vf of_ cb vb ob p t ↔
      dist p cf ≤ vf * t + of_ ∧ vb * t + ob ≤ dist p cb := by rfl
/-- Membership equivalence for `inCircularWaveAnnulus`. -/
@[simp, grind =] theorem inCircularWaveAnnulus_iff {cf : EuclideanSpace ℝ (Fin 2)} {vf of_ : ℝ}
    {cb : EuclideanSpace ℝ (Fin 2)} {vb ob : ℝ} {p : EuclideanSpace ℝ (Fin 2)} {t : ℝ} :
    inCircularWaveAnnulus cf vf of_ cb vb ob p t ↔
      dist p cf ≤ vf * t + of_ ∧ vb * t + ob ≤ dist p cb := by rfl

/-- Bridge between `inCircularWaveAnnulus` and `circularArrivalTime` for `vf, vb > 0`. -/
theorem inCircularWaveAnnulus_iff_circularArrivalTime {cf : EuclideanSpace ℝ (Fin 2)}
    {vf of_ : ℝ} {cb : EuclideanSpace ℝ (Fin 2)} {vb ob : ℝ} (hvf : 0 < vf) (hvb : 0 < vb)
    {p : EuclideanSpace ℝ (Fin 2)} {t : ℝ} :
    inCircularWaveAnnulus cf vf of_ cb vb ob p t ↔
      circularArrivalTime cf vf of_ p ≤ t ∧ t ≤ circularArrivalTime cb vb ob p := by
  rw [inCircularWaveAnnulus_iff, circularArrivalTime_apply, circularArrivalTime_apply,
    div_le_iff₀ hvf, le_div_iff₀ hvb]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Guarded quadratic circular wavefront annulus enforcing `0 ≤ vf * t + of_` and clamping negative
back radii via `max (vb * t + ob) 0`. -/
def inCircularWaveQuadGuarded (cf : EuclideanSpace ℝ (Fin 2)) (vf of_ : ℝ)
    (cb : EuclideanSpace ℝ (Fin 2)) (vb ob : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : Prop :=
  0 ≤ vf * t + of_ ∧ (p 0 - cf 0) ^ 2 + (p 1 - cf 1) ^ 2 ≤ (vf * t + of_) ^ 2 ∧
    (max (vb * t + ob) 0) ^ 2 ≤ (p 0 - cb 0) ^ 2 + (p 1 - cb 1) ^ 2
/-- Definitional unfolding of `inCircularWaveQuadGuarded`. -/
theorem inCircularWaveQuadGuarded_def (cf : EuclideanSpace ℝ (Fin 2)) (vf of_ : ℝ)
    (cb : EuclideanSpace ℝ (Fin 2)) (vb ob : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    inCircularWaveQuadGuarded cf vf of_ cb vb ob p t ↔ 0 ≤ vf * t + of_ ∧
      (p 0 - cf 0) ^ 2 + (p 1 - cf 1) ^ 2 ≤ (vf * t + of_) ^ 2 ∧
      (max (vb * t + ob) 0) ^ 2 ≤ (p 0 - cb 0) ^ 2 + (p 1 - cb 1) ^ 2 := by rfl
/-- Characterization of `inCircularWaveQuadGuarded`. -/
@[simp, grind =] theorem inCircularWaveQuadGuarded_iff {cf : EuclideanSpace ℝ (Fin 2)} {vf of_ : ℝ}
    {cb : EuclideanSpace ℝ (Fin 2)} {vb ob : ℝ} {p : EuclideanSpace ℝ (Fin 2)} {t : ℝ} :
    inCircularWaveQuadGuarded cf vf of_ cb vb ob p t ↔ 0 ≤ vf * t + of_ ∧
      (p 0 - cf 0) ^ 2 + (p 1 - cf 1) ^ 2 ≤ (vf * t + of_) ^ 2 ∧
      (max (vb * t + ob) 0) ^ 2 ≤ (p 0 - cb 0) ^ 2 + (p 1 - cb 1) ^ 2 := by rfl

/-- Unguarded squared circular wavefront annulus predicate with `0 ≤ vf * t + of_`. -/
def inCircularWaveQuad (cf : EuclideanSpace ℝ (Fin 2)) (vf of_ : ℝ)
    (cb : EuclideanSpace ℝ (Fin 2)) (vb ob : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : Prop :=
  0 ≤ vf * t + of_ ∧ (p 0 - cf 0) ^ 2 + (p 1 - cf 1) ^ 2 ≤ (vf * t + of_) ^ 2 ∧
    (vb * t + ob) ^ 2 ≤ (p 0 - cb 0) ^ 2 + (p 1 - cb 1) ^ 2
/-- Definitional unfolding of `inCircularWaveQuad`. -/
theorem inCircularWaveQuad_def (cf : EuclideanSpace ℝ (Fin 2)) (vf of_ : ℝ)
    (cb : EuclideanSpace ℝ (Fin 2)) (vb ob : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    inCircularWaveQuad cf vf of_ cb vb ob p t ↔ 0 ≤ vf * t + of_ ∧
      (p 0 - cf 0) ^ 2 + (p 1 - cf 1) ^ 2 ≤ (vf * t + of_) ^ 2 ∧
      (vb * t + ob) ^ 2 ≤ (p 0 - cb 0) ^ 2 + (p 1 - cb 1) ^ 2 := by rfl
/-- Characterization of `inCircularWaveQuad`. -/
@[simp, grind =] theorem inCircularWaveQuad_iff {cf : EuclideanSpace ℝ (Fin 2)} {vf of_ : ℝ}
    {cb : EuclideanSpace ℝ (Fin 2)} {vb ob : ℝ} {p : EuclideanSpace ℝ (Fin 2)} {t : ℝ} :
    inCircularWaveQuad cf vf of_ cb vb ob p t ↔ 0 ≤ vf * t + of_ ∧
      (p 0 - cf 0) ^ 2 + (p 1 - cf 1) ^ 2 ≤ (vf * t + of_) ^ 2 ∧
      (vb * t + ob) ^ 2 ≤ (p 0 - cb 0) ^ 2 + (p 1 - cb 1) ^ 2 := by rfl

private lemma dist_sq_eq_coord_sq (p c : EuclideanSpace ℝ (Fin 2)) :
    dist p c ^ 2 = (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

/-- Under `0 ≤ vf * t + of_`, `inCircularWaveQuadGuarded` is equivalent to
`inCircularWaveAnnulus`. -/
theorem inCircularWaveQuadGuarded_iff_annulus {cf : EuclideanSpace ℝ (Fin 2)} {vf of_ : ℝ}
    {cb : EuclideanSpace ℝ (Fin 2)} {vb ob : ℝ} {p : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hf : 0 ≤ vf * t + of_) :
    inCircularWaveQuadGuarded cf vf of_ cb vb ob p t ↔
      inCircularWaveAnnulus cf vf of_ cb vb ob p t := by
  rw [inCircularWaveQuadGuarded_iff, inCircularWaveAnnulus_iff, ← dist_sq_eq_coord_sq p cf,
    ← dist_sq_eq_coord_sq p cb]
  refine ⟨fun ⟨_, h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨hf, ?_, ?_⟩⟩
  · nlinarith [dist_nonneg (x := p) (y := cf)]
  · exact (le_max_left _ _).trans (by
      nlinarith [le_max_right (vb * t + ob) 0, dist_nonneg (x := p) (y := cb)])
  · simpa only [sq] using mul_self_le_mul_self dist_nonneg h1
  · simpa only [sq] using mul_self_le_mul_self (le_max_right _ _) (max_le h2 dist_nonneg)

/-- Under nonnegative front and back wave radii, `inCircularWaveQuad` equals
`inCircularWaveAnnulus`. -/
theorem inCircularWaveQuad_iff_annulus_of_nonneg {cf : EuclideanSpace ℝ (Fin 2)} {vf of_ : ℝ}
    {cb : EuclideanSpace ℝ (Fin 2)} {vb ob : ℝ} {p : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hf : 0 ≤ vf * t + of_) (hb : 0 ≤ vb * t + ob) :
    inCircularWaveQuad cf vf of_ cb vb ob p t ↔
      inCircularWaveAnnulus cf vf of_ cb vb ob p t := by
  rw [← inCircularWaveQuadGuarded_iff_annulus hf, inCircularWaveQuad_iff,
    inCircularWaveQuadGuarded_iff, max_eq_left hb]

/-- Whenever `0 ≤ vb * t + ob`, guarded quadratic membership yields unguarded
`inCircularWaveQuad`. -/
theorem inCircularWaveQuad_of_quadGuarded_of_nonneg {cf : EuclideanSpace ℝ (Fin 2)} {vf of_ : ℝ}
    {cb : EuclideanSpace ℝ (Fin 2)} {vb ob : ℝ} {p : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hb : 0 ≤ vb * t + ob) (h : inCircularWaveQuadGuarded cf vf of_ cb vb ob p t) :
    inCircularWaveQuad cf vf of_ cb vb ob p t := by
  rw [inCircularWaveQuadGuarded_iff, max_eq_left hb] at h; exact inCircularWaveQuad_iff.mpr h

/-- Generic two-vehicle feasible set over `P` for wave predicates `Wo` and `Wi`. -/
def waveFeasible (Wo Wi : EuclideanSpace ℝ (Fin 2) → ℝ → Prop)
    (P : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {pt | pt.1 ∈ P ∧ 0 ≤ pt.2 ∧ Wo pt.1 pt.2 ∧ Wi pt.1 pt.2}
/-- Definitional unfolding of `waveFeasible`. -/
theorem waveFeasible_def (Wo Wi : EuclideanSpace ℝ (Fin 2) → ℝ → Prop)
    (P : Set (EuclideanSpace ℝ (Fin 2))) :
    waveFeasible Wo Wi P = {pt | pt.1 ∈ P ∧ 0 ≤ pt.2 ∧ Wo pt.1 pt.2 ∧ Wi pt.1 pt.2} := by rfl
/-- Membership characterization for `waveFeasible`. -/
@[simp, grind =] theorem mem_waveFeasible_iff {Wo Wi : EuclideanSpace ℝ (Fin 2) → ℝ → Prop}
    {P : Set (EuclideanSpace ℝ (Fin 2))} {pt : EuclideanSpace ℝ (Fin 2) × ℝ} :
    pt ∈ waveFeasible Wo Wi P ↔ pt.1 ∈ P ∧ 0 ≤ pt.2 ∧ Wo pt.1 pt.2 ∧ Wi pt.1 pt.2 := by rfl

/-- Joint two-vehicle feasible set using guarded circular quadratic wavefront constraints. -/
def circularWaveGuardedFeasible (cfₒ : EuclideanSpace ℝ (Fin 2)) (vfₒ ofₒ : ℝ)
    (cbₒ : EuclideanSpace ℝ (Fin 2)) (vbₒ obₒ : ℝ) (cfᵢ : EuclideanSpace ℝ (Fin 2))
    (vfᵢ ofᵢ : ℝ) (cbᵢ : EuclideanSpace ℝ (Fin 2)) (vbᵢ obᵢ : ℝ)
    (P : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {pt | pt.1 ∈ P ∧ 0 ≤ pt.2 ∧ inCircularWaveQuadGuarded cfₒ vfₒ ofₒ cbₒ vbₒ obₒ pt.1 pt.2 ∧
    inCircularWaveQuadGuarded cfᵢ vfᵢ ofᵢ cbᵢ vbᵢ obᵢ pt.1 pt.2}
/-- Definitional unfolding of `circularWaveGuardedFeasible`. -/
theorem circularWaveGuardedFeasible_def (cfₒ : EuclideanSpace ℝ (Fin 2)) (vfₒ ofₒ : ℝ)
    (cbₒ : EuclideanSpace ℝ (Fin 2)) (vbₒ obₒ : ℝ) (cfᵢ : EuclideanSpace ℝ (Fin 2))
    (vfᵢ ofᵢ : ℝ) (cbᵢ : EuclideanSpace ℝ (Fin 2)) (vbᵢ obᵢ : ℝ)
    (P : Set (EuclideanSpace ℝ (Fin 2))) :
    circularWaveGuardedFeasible cfₒ vfₒ ofₒ cbₒ vbₒ obₒ cfᵢ vfᵢ ofᵢ cbᵢ vbᵢ obᵢ P =
      {pt | pt.1 ∈ P ∧ 0 ≤ pt.2 ∧ inCircularWaveQuadGuarded cfₒ vfₒ ofₒ cbₒ vbₒ obₒ pt.1 pt.2 ∧
        inCircularWaveQuadGuarded cfᵢ vfᵢ ofᵢ cbᵢ vbᵢ obᵢ pt.1 pt.2} := by rfl
/-- Membership characterization for `circularWaveGuardedFeasible`. -/
@[simp, grind =] theorem mem_circularWaveGuardedFeasible_iff
    {cfₒ : EuclideanSpace ℝ (Fin 2)} {vfₒ ofₒ : ℝ} {cbₒ : EuclideanSpace ℝ (Fin 2)}
    {vbₒ obₒ : ℝ} {cfᵢ : EuclideanSpace ℝ (Fin 2)} {vfᵢ ofᵢ : ℝ}
    {cbᵢ : EuclideanSpace ℝ (Fin 2)} {vbᵢ obᵢ : ℝ} {P : Set (EuclideanSpace ℝ (Fin 2))}
    {pt : EuclideanSpace ℝ (Fin 2) × ℝ} :
    pt ∈ circularWaveGuardedFeasible cfₒ vfₒ ofₒ cbₒ vbₒ obₒ cfᵢ vfᵢ ofᵢ cbᵢ vbᵢ obᵢ P ↔
      pt.1 ∈ P ∧ 0 ≤ pt.2 ∧ inCircularWaveQuadGuarded cfₒ vfₒ ofₒ cbₒ vbₒ obₒ pt.1 pt.2 ∧
        inCircularWaveQuadGuarded cfᵢ vfᵢ ofᵢ cbᵢ vbᵢ obᵢ pt.1 pt.2 := by rfl

/-- Joint two-vehicle feasible set using squared circular quadratic wavefront constraints. -/
def circularWaveQuadFeasible (cfₒ : EuclideanSpace ℝ (Fin 2)) (vfₒ ofₒ : ℝ)
    (cbₒ : EuclideanSpace ℝ (Fin 2)) (vbₒ obₒ : ℝ) (cfᵢ : EuclideanSpace ℝ (Fin 2))
    (vfᵢ ofᵢ : ℝ) (cbᵢ : EuclideanSpace ℝ (Fin 2)) (vbᵢ obᵢ : ℝ)
    (P : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {pt | pt.1 ∈ P ∧ 0 ≤ pt.2 ∧ inCircularWaveQuad cfₒ vfₒ ofₒ cbₒ vbₒ obₒ pt.1 pt.2 ∧
    inCircularWaveQuad cfᵢ vfᵢ ofᵢ cbᵢ vbᵢ obᵢ pt.1 pt.2}
/-- Definitional unfolding of `circularWaveQuadFeasible`. -/
theorem circularWaveQuadFeasible_def (cfₒ : EuclideanSpace ℝ (Fin 2)) (vfₒ ofₒ : ℝ)
    (cbₒ : EuclideanSpace ℝ (Fin 2)) (vbₒ obₒ : ℝ) (cfᵢ : EuclideanSpace ℝ (Fin 2))
    (vfᵢ ofᵢ : ℝ) (cbᵢ : EuclideanSpace ℝ (Fin 2)) (vbᵢ obᵢ : ℝ)
    (P : Set (EuclideanSpace ℝ (Fin 2))) :
    circularWaveQuadFeasible cfₒ vfₒ ofₒ cbₒ vbₒ obₒ cfᵢ vfᵢ ofᵢ cbᵢ vbᵢ obᵢ P =
      {pt | pt.1 ∈ P ∧ 0 ≤ pt.2 ∧ inCircularWaveQuad cfₒ vfₒ ofₒ cbₒ vbₒ obₒ pt.1 pt.2 ∧
        inCircularWaveQuad cfᵢ vfᵢ ofᵢ cbᵢ vbᵢ obᵢ pt.1 pt.2} := by rfl
/-- Membership characterization for `circularWaveQuadFeasible`. -/
@[simp, grind =] theorem mem_circularWaveQuadFeasible_iff
    {cfₒ : EuclideanSpace ℝ (Fin 2)} {vfₒ ofₒ : ℝ} {cbₒ : EuclideanSpace ℝ (Fin 2)}
    {vbₒ obₒ : ℝ} {cfᵢ : EuclideanSpace ℝ (Fin 2)} {vfᵢ ofᵢ : ℝ}
    {cbᵢ : EuclideanSpace ℝ (Fin 2)} {vbᵢ obᵢ : ℝ} {P : Set (EuclideanSpace ℝ (Fin 2))}
    {pt : EuclideanSpace ℝ (Fin 2) × ℝ} :
    pt ∈ circularWaveQuadFeasible cfₒ vfₒ ofₒ cbₒ vbₒ obₒ cfᵢ vfᵢ ofᵢ cbᵢ vbᵢ obᵢ P ↔
      pt.1 ∈ P ∧ 0 ≤ pt.2 ∧ inCircularWaveQuad cfₒ vfₒ ofₒ cbₒ vbₒ obₒ pt.1 pt.2 ∧
        inCircularWaveQuad cfᵢ vfᵢ ofᵢ cbᵢ vbᵢ obᵢ pt.1 pt.2 := by rfl

/-- Verbatim two-vehicle circular wavefront inequality system using raw speed bounds `sβ`, `sα`. -/
def circularWavePaperFeasible (own intr : TurnBounds)
    (cfₒ cbₒ cfᵢ cbᵢ : EuclideanSpace ℝ (Fin 2)) (ofₒ obₒ ofᵢ obᵢ : ℝ)
    (P : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {pt | pt.1 ∈ P ∧ 0 ≤ pt.2 ∧
    (pt.1 0 - cfₒ 0) ^ 2 + (pt.1 1 - cfₒ 1) ^ 2 ≤ (own.sβ * pt.2 + ofₒ) ^ 2 ∧
    (own.sα * pt.2 + obₒ) ^ 2 ≤ (pt.1 0 - cbₒ 0) ^ 2 + (pt.1 1 - cbₒ 1) ^ 2 ∧
    (pt.1 0 - cfᵢ 0) ^ 2 + (pt.1 1 - cfᵢ 1) ^ 2 ≤ (intr.sβ * pt.2 + ofᵢ) ^ 2 ∧
    (intr.sα * pt.2 + obᵢ) ^ 2 ≤ (pt.1 0 - cbᵢ 0) ^ 2 + (pt.1 1 - cbᵢ 1) ^ 2}
/-- Definitional unfolding of `circularWavePaperFeasible`. -/
theorem circularWavePaperFeasible_def (own intr : TurnBounds)
    (cfₒ cbₒ cfᵢ cbᵢ : EuclideanSpace ℝ (Fin 2)) (ofₒ obₒ ofᵢ obᵢ : ℝ)
    (P : Set (EuclideanSpace ℝ (Fin 2))) :
    circularWavePaperFeasible own intr cfₒ cbₒ cfᵢ cbᵢ ofₒ obₒ ofᵢ obᵢ P =
      {pt | pt.1 ∈ P ∧ 0 ≤ pt.2 ∧
        (pt.1 0 - cfₒ 0) ^ 2 + (pt.1 1 - cfₒ 1) ^ 2 ≤ (own.sβ * pt.2 + ofₒ) ^ 2 ∧
        (own.sα * pt.2 + obₒ) ^ 2 ≤ (pt.1 0 - cbₒ 0) ^ 2 + (pt.1 1 - cbₒ 1) ^ 2 ∧
        (pt.1 0 - cfᵢ 0) ^ 2 + (pt.1 1 - cfᵢ 1) ^ 2 ≤ (intr.sβ * pt.2 + ofᵢ) ^ 2 ∧
        (intr.sα * pt.2 + obᵢ) ^ 2 ≤ (pt.1 0 - cbᵢ 0) ^ 2 + (pt.1 1 - cbᵢ 1) ^ 2} := by rfl
/-- Membership characterization for `circularWavePaperFeasible`. -/
@[simp, grind =] theorem mem_circularWavePaperFeasible_iff {own intr : TurnBounds}
    {cfₒ cbₒ cfᵢ cbᵢ : EuclideanSpace ℝ (Fin 2)} {ofₒ obₒ ofᵢ obᵢ : ℝ}
    {P : Set (EuclideanSpace ℝ (Fin 2))} {pt : EuclideanSpace ℝ (Fin 2) × ℝ} :
    pt ∈ circularWavePaperFeasible own intr cfₒ cbₒ cfᵢ cbᵢ ofₒ obₒ ofᵢ obᵢ P ↔
      pt.1 ∈ P ∧ 0 ≤ pt.2 ∧
        (pt.1 0 - cfₒ 0) ^ 2 + (pt.1 1 - cfₒ 1) ^ 2 ≤ (own.sβ * pt.2 + ofₒ) ^ 2 ∧
        (own.sα * pt.2 + obₒ) ^ 2 ≤ (pt.1 0 - cbₒ 0) ^ 2 + (pt.1 1 - cbₒ 1) ^ 2 ∧
        (pt.1 0 - cfᵢ 0) ^ 2 + (pt.1 1 - cfᵢ 1) ^ 2 ≤ (intr.sβ * pt.2 + ofᵢ) ^ 2 ∧
        (intr.sα * pt.2 + obᵢ) ^ 2 ≤ (pt.1 0 - cbᵢ 0) ^ 2 + (pt.1 1 - cbᵢ 1) ^ 2 := by rfl

end Predicates

/-! ### Single-Vehicle Wavefront Soundness on Regions A, C, F and Mixed Regions B, E, G -/

section SingleVehicleRegions

/-- World-frame circular turning-pixel polyhedron pulled back via `toLocalCoords b.initPos b.θ₀`. -/
noncomputable def worldCircPixelPoly (b : TurnBounds) (r₁ r₂ θ₁ θ₂ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | toLocalCoords b.initPos b.θ₀ p ∈ circPixelPoly r₁ r₂ θ₁ θ₂}
/-- Definitional unfolding of `worldCircPixelPoly`. -/
theorem worldCircPixelPoly_def (b : TurnBounds) (r₁ r₂ θ₁ θ₂ : ℝ) :
    worldCircPixelPoly b r₁ r₂ θ₁ θ₂ =
      {p | toLocalCoords b.initPos b.θ₀ p ∈ circPixelPoly r₁ r₂ θ₁ θ₂} := by rfl
/-- Membership characterization for `worldCircPixelPoly`. -/
@[simp, grind =] theorem mem_worldCircPixelPoly_iff {b : TurnBounds} {r₁ r₂ θ₁ θ₂ : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ worldCircPixelPoly b r₁ r₂ θ₁ θ₂ ↔
      toLocalCoords b.initPos b.θ₀ p ∈ circPixelPoly r₁ r₂ θ₁ θ₂ := by rfl

/-- Every `worldCircPixelPoly b r₁ r₂ θ₁ θ₂` is a `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_worldCircPixelPoly (b : TurnBounds) (r₁ r₂ θ₁ θ₂ : ℝ) :
    TauCeti.IsConvexPolyhedron (worldCircPixelPoly b r₁ r₂ θ₁ θ₂) := by
  let A : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanGeometry.planarRot (-b.θ₀)).toContinuousLinearMap.toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanGeometry.planarRot (-b.θ₀) b.initPos)
  have heq : worldCircPixelPoly b r₁ r₂ θ₁ θ₂ = A ⁻¹' circPixelPoly r₁ r₂ θ₁ θ₂ := by
    ext p; rw [mem_worldCircPixelPoly_iff, Set.mem_preimage]; simp [A, toLocalCoords_def, map_sub]
  rw [heq]; exact (isConvexPolyhedron_circPixelPoly r₁ r₂ θ₁ θ₂).preimage A

/-- Every `worldCircPixelPoly b r₁ r₂ θ₁ θ₂` is convex in `EuclideanSpace ℝ (Fin 2)`. -/
theorem convex_worldCircPixelPoly (b : TurnBounds) (r₁ r₂ θ₁ θ₂ : ℝ) :
    Convex ℝ (worldCircPixelPoly b r₁ r₂ θ₁ θ₂) :=
  (isConvexPolyhedron_worldCircPixelPoly b r₁ r₂ θ₁ θ₂).convex

/-- Every `worldCircPixelPoly b r₁ r₂ θ₁ θ₂` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_worldCircPixelPoly (b : TurnBounds) (r₁ r₂ θ₁ θ₂ : ℝ) :
    IsClosed (worldCircPixelPoly b r₁ r₂ θ₁ θ₂) :=
  (isConvexPolyhedron_worldCircPixelPoly b r₁ r₂ θ₁ θ₂).isClosed

/-- World-frame fixed-radius anchor point
`b.initPos + planarRot b.θ₀ (r sin φ₂, r (1 - cos φ₂))`. -/
noncomputable def fixedRadiusAnchor (b : TurnBounds) (r φ₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  b.initPos + EuclideanGeometry.planarRot b.θ₀
    (EuclideanGeometry.planarPoint (r * Real.sin φ₂) (r * (1 - Real.cos φ₂)))
/-- Definitional unfolding of `fixedRadiusAnchor`. -/
theorem fixedRadiusAnchor_def (b : TurnBounds) (r φ₂ : ℝ) :
    fixedRadiusAnchor b r φ₂ = b.initPos + EuclideanGeometry.planarRot b.θ₀
      (EuclideanGeometry.planarPoint (r * Real.sin φ₂) (r * (1 - Real.cos φ₂))) := by rfl

private lemma dist_initPos_eq_sqrt_local (b : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) :
    dist p b.initPos = Real.sqrt
      (toLocalCoords b.initPos b.θ₀ p 0 ^ 2 + toLocalCoords b.initPos b.θ₀ p 1 ^ 2) := by
  rw [← norm_toLocalCoords b.initPos b.θ₀ p, ← Real.sqrt_sq (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]

private lemma dist_fixedRadiusAnchor_eq_sqrt_local (b : TurnBounds) (r φ₂ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    dist p (fixedRadiusAnchor b r φ₂) = Real.sqrt
      ((toLocalCoords b.initPos b.θ₀ p 0 - r * Real.sin φ₂) ^ 2 +
        (toLocalCoords b.initPos b.θ₀ p 1 - r * (1 - Real.cos φ₂)) ^ 2) := by
  set u := toLocalCoords b.initPos b.θ₀ p -
    EuclideanGeometry.planarPoint (r * Real.sin φ₂) (r * (1 - Real.cos φ₂))
  have hsub : p - fixedRadiusAnchor b r φ₂ = EuclideanGeometry.planarRot b.θ₀ u := by
    conv_lhs => rw [← add_planarRot_toLocalCoords b.initPos b.θ₀ p, fixedRadiusAnchor_def]
    rw [add_sub_add_left_eq_sub, ← map_sub]
  rw [dist_eq_norm, hsub, LinearIsometryEquiv.norm_map, ← Real.sqrt_sq (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [u, PiLp.sub_apply, EuclideanGeometry.planarPoint_apply_zero,
    EuclideanGeometry.planarPoint_apply_one, Real.norm_eq_abs, sq_abs]

private lemma turningArc_back_le_dist {b : TurnBounds} (hb : b.IsLeftTurn)
    {r₁ r₂ θ₁ θ₂ t : ℝ} (hr₁ : 0 < r₁) (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ < θ₂)
    (hθ₂ : θ₂ < 2 * Real.pi) (ht : 0 < t) {p : EuclideanSpace ℝ (Fin 2)}
    (hpw : p ∈ positionWave b t) (hmax : p ∈ maxTurnDom b)
    (hpix : p ∈ worldCircPixelPoly b r₁ r₂ θ₁ θ₂) :
    0 ≤ (b.sα * Real.sinc (θ₂ / 2)) * t ∧ (b.sα * Real.sinc (θ₂ / 2)) * t ≤ dist p b.initPos := by
  have hsinc : 0 < Real.sinc (θ₂ / 2) := Real.sinc_pos (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hsα : 0 < b.sα := ((TurnBounds.isLeftTurn_def b).mp hb).2.2.2.2.2.1
  have hle := (mem_positionWave_iff.mp hpw).2.2
  rw [latestArrival_eq_of_mem_maxTurnDom hb hmax] at hle
  have hpl : b.sα * t ≤ pathLength (toLocalCoords b.initPos b.θ₀ p 0)
      (toLocalCoords b.initPos b.θ₀ p 1)
      (thetaM (toLocalCoords b.initPos b.θ₀ p 0) (toLocalCoords b.initPos b.θ₀ p 1))
      (radiusM (toLocalCoords b.initPos b.θ₀ p 0) (toLocalCoords b.initPos b.θ₀ p 1)) := by
    have hmul := (le_div_iff₀ hsα).mp hle; linarith
  have hturn := (turningArcLength_bounds_of_mem_circPixelPoly hr₁ hθ₁ hθ₁₂ hθ₂
    (mem_worldCircPixelPoly_iff.mp hpix)).2
  rw [← dist_initPos_eq_sqrt_local] at hturn
  have hmul := (le_div_iff₀ hsinc).mp (hpl.trans hturn); exact ⟨by positivity, by linarith⟩

private lemma minCircDom_front_dist_le {b : TurnBounds} (hb : b.IsLeftTurn)
    {t : ℝ} (ht : 0 < t) {p : EuclideanSpace ℝ (Fin 2)}
    (hpw : p ∈ positionWave b t) (hmin : p ∈ minCircDom b) :
    0 ≤ b.sβ * t ∧ dist p b.initPos ≤ b.sβ * t := by
  have hbd := (TurnBounds.isLeftTurn_def b).mp hb
  have hsβ : 0 < b.sβ := hbd.2.2.2.2.2.1.trans_le hbd.2.2.2.2.2.2
  have hle := (mem_positionWave_iff.mp hpw).2.1
  rw [earliestArrival_eq_of_mem_minCircDom hb hmin] at hle
  have hlow := fixedRadius_lower_bound_of_nonneg (x := toLocalCoords b.initPos b.θ₀ p 0)
    (y := toLocalCoords b.initPos b.θ₀ p 1) hbd.1.le
    (hbd.2.2.1.le.trans (mem_minCircDom_iff.mp hmin).2.1)
  rw [← dist_initPos_eq_sqrt_local] at hlow
  have hmul := (div_le_iff₀ hsβ).mp hle; exact ⟨by positivity, hlow.trans (by linarith)⟩

private lemma pathLength_depRadius_eq_linearWavefront_of_halfSpace {x y θ : ℝ}
    (hθ0 : 0 < θ) (hθ2 : θ < 2 * Real.pi) (hr_pos : 0 < depRadius x y θ)
    (hs_pos : 0 < y * (Real.cos (θ / 2) / Real.sin (θ / 2)) - x) :
    pathLength x y θ (depRadius x y θ) = linearWavefront θ x y := by
  set r := depRadius x y θ; set s := y * (Real.cos (θ / 2) / Real.sin (θ / 2)) - x
  have hsin2 : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsc2 := Real.sin_sq_add_cos_sq (θ / 2)
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.sin_two_mul]
  have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul']
  have h1mc : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by linarith
  have hx : r * Real.sin θ + s * Real.cos θ = x := by
    dsimp only [r, s]; rw [depRadius_def, h1mc, hsin, hcos]; field_simp [hsin2.ne']
    linear_combination x * Real.sin (θ / 2) * hsc2
  have hy : r * (1 - Real.cos θ) + s * Real.sin θ = y := by
    dsimp only [r, s]; rw [depRadius_def, h1mc, hsin, hcos]; field_simp [hsin2.ne']
    linear_combination y * hsc2
  exact pathLength_depRadius_eq_linearWavefront hθ0 hθ2
    (depRadius_unique (mul_pos hr_pos hθ0) (by rw [abs_of_pos hr_pos]; nlinarith) hs_pos.le
      (by ext i; fin_cases i <;> simp [hx, hy])).2

private lemma minLinDom_front_le {b : TurnBounds} (hb : b.IsLeftTurn) {t : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hpw : p ∈ positionWave b t) (hmin : p ∈ minLinDom b) :
    linearWavefront b.θα (toLocalCoords b.initPos b.θ₀ p 0)
      (toLocalCoords b.initPos b.θ₀ p 1) ≤ b.sβ * t := by
  have hbd := (TurnBounds.isLeftTurn_def b).mp hb
  have hsβ : 0 < b.sβ := hbd.2.2.2.2.2.1.trans_le hbd.2.2.2.2.2.2
  have hle := (mem_positionWave_iff.mp hpw).2.1
  rw [earliestArrival_eq_of_mem_minLinDom hb hmin] at hle
  obtain ⟨hr_gt, _, hs_pos⟩ := (mem_minLinDom_iff_halfSpaces hb).mp hmin
  rw [pathLength_depRadius_eq_linearWavefront_of_halfSpace hbd.2.2.1
    (hbd.2.2.2.1.trans hbd.2.2.2.2.1) (hbd.1.trans hr_gt) hs_pos] at hle
  have hmul := (div_le_iff₀ hsβ).mp hle; linarith

private lemma maxLinDom_back_le {b : TurnBounds} (hb : b.IsLeftTurn) {t : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hpw : p ∈ positionWave b t) (hmax : p ∈ maxLinDom b) :
    b.sα * t ≤ linearWavefront b.θβ (toLocalCoords b.initPos b.θ₀ p 0)
      (toLocalCoords b.initPos b.θ₀ p 1) := by
  have hbd := (TurnBounds.isLeftTurn_def b).mp hb
  have hle := (mem_positionWave_iff.mp hpw).2.2
  rw [latestArrival_eq_of_mem_maxLinDom hb hmax] at hle
  obtain ⟨hr_ge, _, hs_pos⟩ := (mem_maxLinDom_iff_halfSpaces hb).mp hmax
  rw [pathLength_depRadius_eq_linearWavefront_of_halfSpace (hbd.2.2.1.trans hbd.2.2.2.1)
    hbd.2.2.2.2.1 (hbd.1.trans_le hr_ge) hs_pos] at hle
  have hmul := (le_div_iff₀ hbd.2.2.2.2.2.1).mp hle; linarith

/-- Concrete Region A circular quadratic wavefront soundness on `worldCircPixelPoly`. -/
theorem positionWave_regionA_inCircularWaveQuad {b : TurnBounds} (hb : b.IsLeftTurn)
    {r₁ r₂ θ₁ θ₂ t : ℝ} (hr₁ : 0 < r₁) (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ < θ₂)
    (hθ₂ : θ₂ < 2 * Real.pi) (ht : 0 < t) {p : EuclideanSpace ℝ (Fin 2)}
    (hpw : p ∈ positionWave b t) (hpA : p ∈ regionA b)
    (hpix : p ∈ worldCircPixelPoly b r₁ r₂ θ₁ θ₂) :
    inCircularWaveQuad b.initPos (b.sβ * Real.sinc (θ₁ / 2)) 0 b.initPos
      (b.sα * Real.sinc (θ₂ / 2)) 0 p t := by
  obtain ⟨hp_min, hp_max⟩ := mem_regionA_iff.mp hpA
  have hbd := (TurnBounds.isLeftTurn_def b).mp hb
  have hsβ : 0 < b.sβ := hbd.2.2.2.2.2.1.trans_le hbd.2.2.2.2.2.2
  have hs1 : 0 < Real.sinc (θ₁ / 2) := Real.sinc_pos (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hle := (mem_positionWave_iff.mp hpw).2.1
  rw [earliestArrival_eq_of_mem_minTurnDom hb hp_min] at hle
  have hturn1 := (turningArcLength_bounds_of_mem_circPixelPoly hr₁ hθ₁ hθ₁₂ hθ₂
    (mem_worldCircPixelPoly_iff.mp hpix)).1
  rw [← dist_initPos_eq_sqrt_local] at hturn1
  have hmul := (div_le_iff₀ hsβ).mp hle
  have h2 := (div_le_iff₀ hs1).mp (hturn1.trans (by linarith))
  obtain ⟨hback_nn, hback⟩ := turningArc_back_le_dist hb hr₁ hθ₁ hθ₁₂ hθ₂ ht hpw hp_max hpix
  rw [inCircularWaveQuad_iff_annulus_of_nonneg (by positivity) (by linarith)]
  exact ⟨by nlinarith [hs1.le], by linarith⟩

private lemma inCircularWaveQuadGuarded_of_quad {cf : EuclideanSpace ℝ (Fin 2)} {vf of_ : ℝ}
    {cb : EuclideanSpace ℝ (Fin 2)} {vb ob : ℝ} {p : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hb : 0 ≤ vb * t + ob) (h : inCircularWaveQuad cf vf of_ cb vb ob p t) :
    inCircularWaveQuadGuarded cf vf of_ cb vb ob p t := by
  rw [inCircularWaveQuad_iff] at h; rw [inCircularWaveQuadGuarded_iff, max_eq_left hb]; exact h

private lemma sinc_mul_t_nonneg {b : TurnBounds} (hb : b.IsLeftTurn) {θ t : ℝ}
    (hθ0 : 0 < θ) (hθ2 : θ < 2 * Real.pi) (ht : 0 < t) :
    0 ≤ (b.sα * Real.sinc (θ / 2)) * t + 0 := by
  have hsα := ((TurnBounds.isLeftTurn_def b).mp hb).2.2.2.2.2.1
  have hs : 0 < Real.sinc (θ / 2) :=
    Real.sinc_pos (abs_lt.mpr ⟨by linarith [Real.pi_pos], by linarith⟩)
  positivity

/-- Guarded Region A circular quadratic wavefront soundness corollary. -/
theorem positionWave_regionA_inCircularWaveQuadGuarded {b : TurnBounds} (hb : b.IsLeftTurn)
    {r₁ r₂ θ₁ θ₂ t : ℝ} (hr₁ : 0 < r₁) (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ < θ₂)
    (hθ₂ : θ₂ < 2 * Real.pi) (ht : 0 < t) {p : EuclideanSpace ℝ (Fin 2)}
    (hpw : p ∈ positionWave b t) (hpA : p ∈ regionA b)
    (hpix : p ∈ worldCircPixelPoly b r₁ r₂ θ₁ θ₂) :
    inCircularWaveQuadGuarded b.initPos (b.sβ * Real.sinc (θ₁ / 2)) 0 b.initPos
      (b.sα * Real.sinc (θ₂ / 2)) 0 p t :=
  inCircularWaveQuadGuarded_of_quad (sinc_mul_t_nonneg hb (hθ₁.trans hθ₁₂) hθ₂ ht)
    (positionWave_regionA_inCircularWaveQuad hb hr₁ hθ₁ hθ₁₂ hθ₂ ht hpw hpA hpix)

/-- Concrete Region C circular quadratic wavefront soundness on `worldCircPixelPoly`. -/
theorem positionWave_regionC_inCircularWaveQuad {b : TurnBounds} (hb : b.IsLeftTurn)
    {r₁ r₂ θ₁ θ₂ t : ℝ} (hr₁ : 0 < r₁) (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ < θ₂)
    (hθ₂ : θ₂ < 2 * Real.pi) (ht : 0 < t) {p : EuclideanSpace ℝ (Fin 2)}
    (hpw : p ∈ positionWave b t) (hpC : p ∈ regionC b)
    (hpix : p ∈ worldCircPixelPoly b r₁ r₂ θ₁ θ₂) :
    inCircularWaveQuad b.initPos b.sβ 0 b.initPos (b.sα * Real.sinc (θ₂ / 2)) 0 p t := by
  obtain ⟨hp_min, hp_max⟩ := mem_regionC_iff.mp hpC
  obtain ⟨_, hfront⟩ := minCircDom_front_dist_le hb ht hpw hp_min
  obtain ⟨hback_nn, hback⟩ := turningArc_back_le_dist hb hr₁ hθ₁ hθ₁₂ hθ₂ ht hpw hp_max hpix
  rw [inCircularWaveQuad_iff_annulus_of_nonneg (by positivity) (by linarith)]
  exact ⟨by linarith, by linarith⟩

/-- Guarded Region C circular quadratic wavefront soundness corollary. -/
theorem positionWave_regionC_inCircularWaveQuadGuarded {b : TurnBounds} (hb : b.IsLeftTurn)
    {r₁ r₂ θ₁ θ₂ t : ℝ} (hr₁ : 0 < r₁) (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ < θ₂)
    (hθ₂ : θ₂ < 2 * Real.pi) (ht : 0 < t) {p : EuclideanSpace ℝ (Fin 2)}
    (hpw : p ∈ positionWave b t) (hpC : p ∈ regionC b)
    (hpix : p ∈ worldCircPixelPoly b r₁ r₂ θ₁ θ₂) :
    inCircularWaveQuadGuarded b.initPos b.sβ 0 b.initPos (b.sα * Real.sinc (θ₂ / 2)) 0 p t :=
  inCircularWaveQuadGuarded_of_quad (sinc_mul_t_nonneg hb (hθ₁.trans hθ₁₂) hθ₂ ht)
    (positionWave_regionC_inCircularWaveQuad hb hr₁ hθ₁ hθ₁₂ hθ₂ ht hpw hpC hpix)

/-- Unified Region A/C circular quadratic wavefront soundness with uniform front speed `b.sβ`. -/
theorem positionWave_regionA_union_regionC_inCircularWaveQuad {b : TurnBounds}
    (hb : b.IsLeftTurn) {r₁ r₂ θ₁ θ₂ t : ℝ} (hr₁ : 0 < r₁) (hθ₁ : 0 < θ₁)
    (hθ₁₂ : θ₁ < θ₂) (hθ₂ : θ₂ < 2 * Real.pi) (ht : 0 < t) {p : EuclideanSpace ℝ (Fin 2)}
    (hpw : p ∈ positionWave b t) (hpAC : p ∈ regionA b ∪ regionC b)
    (hpix : p ∈ worldCircPixelPoly b r₁ r₂ θ₁ θ₂) :
    inCircularWaveQuad b.initPos b.sβ 0 b.initPos (b.sα * Real.sinc (θ₂ / 2)) 0 p t := by
  have hbd := (TurnBounds.isLeftTurn_def b).mp hb
  have hsβ : 0 < b.sβ := hbd.2.2.2.2.2.1.trans_le hbd.2.2.2.2.2.2
  have hsα := hbd.2.2.2.2.2.1
  have hs2 : 0 < Real.sinc (θ₂ / 2) := Real.sinc_pos (abs_lt.mpr ⟨by linarith, by linarith⟩)
  rcases hpAC with hpA | hpC
  · have hs1 : 0 < Real.sinc (θ₁ / 2) := Real.sinc_pos (abs_lt.mpr ⟨by linarith, by linarith⟩)
    have hann := (inCircularWaveQuad_iff_annulus_of_nonneg (by positivity) (by positivity)).mp
      (positionWave_regionA_inCircularWaveQuad hb hr₁ hθ₁ hθ₁₂ hθ₂ ht hpw hpA hpix)
    rw [inCircularWaveQuad_iff_annulus_of_nonneg (by positivity) (by positivity)]
    have hs_le : Real.sinc (θ₁ / 2) ≤ 1 := Real.sinc_le_one _
    exact ⟨hann.1.trans (by nlinarith [mul_nonneg hsβ.le ht.le]), hann.2⟩
  · exact positionWave_regionC_inCircularWaveQuad hb hr₁ hθ₁ hθ₁₂ hθ₂ ht hpw hpC hpix

private lemma positionWave_regionA_union_regionC_inCircularWaveQuadGuarded {b : TurnBounds}
    (hb : b.IsLeftTurn) {r₁ r₂ θ₁ θ₂ t : ℝ} (hr₁ : 0 < r₁) (hθ₁ : 0 < θ₁)
    (hθ₁₂ : θ₁ < θ₂) (hθ₂ : θ₂ < 2 * Real.pi) (ht : 0 < t) {p : EuclideanSpace ℝ (Fin 2)}
    (hpw : p ∈ positionWave b t) (hpAC : p ∈ regionA b ∪ regionC b)
    (hpix : p ∈ worldCircPixelPoly b r₁ r₂ θ₁ θ₂) :
    inCircularWaveQuadGuarded b.initPos b.sβ 0 b.initPos (b.sα * Real.sinc (θ₂ / 2)) 0 p t :=
  inCircularWaveQuadGuarded_of_quad (sinc_mul_t_nonneg hb (hθ₁.trans hθ₁₂) hθ₂ ht)
    (positionWave_regionA_union_regionC_inCircularWaveQuad hb hr₁ hθ₁ hθ₁₂ hθ₂ ht hpw hpAC hpix)

private lemma maxCircDom_back_bound {b : TurnBounds} (hb : b.IsLeftTurn) {φ₂ t : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hpw : p ∈ positionWave b t) (hmax : p ∈ maxCircDom b)
    (hda : depAngle (toLocalCoords b.initPos b.θ₀ p 0)
      (toLocalCoords b.initPos b.θ₀ p 1) b.rβ ≤ φ₂) :
    b.sα * t - b.rβ * φ₂ ≤ dist p (fixedRadiusAnchor b b.rβ φ₂) := by
  have hbd := (TurnBounds.isLeftTurn_def b).mp hb
  have hle := (mem_positionWave_iff.mp hpw).2.2
  rw [latestArrival_eq_of_mem_maxCircDom hb hmax] at hle
  have hupp := fixedRadius_upper_bound_of_le (x := toLocalCoords b.initPos b.θ₀ p 0)
    (y := toLocalCoords b.initPos b.θ₀ p 1) (hbd.1.trans_le hbd.2.1).le hda
  rw [← dist_fixedRadiusAnchor_eq_sqrt_local] at hupp
  have hmul := (le_div_iff₀ hbd.2.2.2.2.2.1).mp hle; linarith

private lemma depAngle_le_of_mem_maxCircDom_halfSpace {b : TurnBounds} (hb : b.IsLeftTurn)
    {φ₂ : ℝ} (hφ0 : 0 < φ₂) (hφ2 : φ₂ ≤ 2 * Real.pi) {p : EuclideanSpace ℝ (Fin 2)}
    (hmax : p ∈ maxCircDom b) (hy : 0 < toLocalCoords b.initPos b.θ₀ p 1)
    (hhs : toLocalCoords b.initPos b.θ₀ p ∈ fixedRadiusHalfSpace (φ₂ / 2)) :
    depAngle (toLocalCoords b.initPos b.θ₀ p 0) (toLocalCoords b.initPos b.θ₀ p 1) b.rβ ≤ φ₂ := by
  have hbd := (TurnBounds.isLeftTurn_def b).mp hb
  have hgt := (mem_maxCircDom_iff.mp hmax).2.1
  have hrm : b.rβ ≤ radiusM (toLocalCoords b.initPos b.θ₀ p 0)
      (toLocalCoords b.initPos b.θ₀ p 1) := by
        rw [radiusM_def, le_div_iff₀ (by positivity)]; linarith
  rw [← fixedRadiusWedge_eq_halfSpace (by linarith) (by linarith), mem_fixedRadiusWedge_iff] at hhs
  have hda := depAngle_le_thetaM_of_le_radiusM (hbd.1.trans_le hbd.2.1) hy hrm
  rw [thetaM_def] at hda; linarith [hhs.2]

private lemma depAngle_le_of_mem_regionF_halfSpace {b : TurnBounds} (hb : b.IsLeftTurn)
    {φ₂ : ℝ} (hφ0 : 0 < φ₂) (hφ2 : φ₂ ≤ 2 * Real.pi) {p : EuclideanSpace ℝ (Fin 2)}
    (hpF : p ∈ regionF b) (hy : 0 < toLocalCoords b.initPos b.θ₀ p 1)
    (hhs : toLocalCoords b.initPos b.θ₀ p ∈ fixedRadiusHalfSpace (φ₂ / 2)) :
    depAngle (toLocalCoords b.initPos b.θ₀ p 0) (toLocalCoords b.initPos b.θ₀ p 1) b.rβ ≤ φ₂ :=
  depAngle_le_of_mem_maxCircDom_halfSpace hb hφ0 hφ2 (mem_regionF_iff.mp hpF).2 hy hhs

/-- Concrete Region F guarded circular quadratic wavefront soundness via `depAngle ≤ φ₂`. -/
theorem positionWave_regionF_inCircularWaveQuadGuarded {b : TurnBounds} (hb : b.IsLeftTurn)
    {φ₂ t : ℝ} (ht : 0 < t) {p : EuclideanSpace ℝ (Fin 2)}
    (hpw : p ∈ positionWave b t) (hpF : p ∈ regionF b)
    (hda : depAngle (toLocalCoords b.initPos b.θ₀ p 0)
      (toLocalCoords b.initPos b.θ₀ p 1) b.rβ ≤ φ₂) :
    inCircularWaveQuadGuarded b.initPos b.sβ 0 (fixedRadiusAnchor b b.rβ φ₂)
      b.sα (-(b.rβ * φ₂)) p t := by
  obtain ⟨hp_min, hp_max⟩ := mem_regionF_iff.mp hpF
  obtain ⟨_, hfront⟩ := minCircDom_front_dist_le hb ht hpw hp_min
  have hback := maxCircDom_back_bound hb hpw hp_max hda
  rw [inCircularWaveQuadGuarded_iff_annulus (by linarith)]; exact ⟨by linarith, by linarith⟩

/-- Concrete Region F guarded circular quadratic wavefront soundness via `fixedRadiusHalfSpace`. -/
theorem positionWave_regionF_inCircularWaveQuadGuarded_of_half_wedge {b : TurnBounds}
    (hb : b.IsLeftTurn) {φ₂ t : ℝ} (hφ0 : 0 < φ₂) (hφ2 : φ₂ ≤ 2 * Real.pi) (ht : 0 < t)
    {p : EuclideanSpace ℝ (Fin 2)} (hpw : p ∈ positionWave b t) (hpF : p ∈ regionF b)
    (hy : 0 < toLocalCoords b.initPos b.θ₀ p 1)
    (hhs : toLocalCoords b.initPos b.θ₀ p ∈ fixedRadiusHalfSpace (φ₂ / 2)) :
    inCircularWaveQuadGuarded b.initPos b.sβ 0 (fixedRadiusAnchor b b.rβ φ₂)
      b.sα (-(b.rβ * φ₂)) p t :=
  positionWave_regionF_inCircularWaveQuadGuarded hb ht hpw hpF
    (depAngle_le_of_mem_regionF_halfSpace hb hφ0 hφ2 hpF hy hhs)

/-- Concrete Region F guarded circular quadratic wavefront soundness via shifted half-wedge. -/
theorem positionWave_regionF_inCircularWaveQuadGuarded_of_shifted_half_wedge
    {b : TurnBounds} (hb : b.IsLeftTurn) {φ₁ φ₂ t : ℝ} (hφ₁ : 0 ≤ φ₁) (hφ₁₂ : φ₁ < φ₂)
    (hφ₂ : φ₂ < 2 * Real.pi) (ht : 0 < t) {p : EuclideanSpace ℝ (Fin 2)}
    (hpw : p ∈ positionWave b t) (hpF : p ∈ regionF b)
    (hy' : 0 < (toLocalCoords
      (EuclideanGeometry.planarPoint (b.rβ * Real.sin φ₁) (b.rβ * (1 - Real.cos φ₁)))
      φ₁ (toLocalCoords b.initPos b.θ₀ p)) 1)
    (hsh : toLocalCoords b.initPos b.θ₀ p ∈
      shiftedFixedRadiusHalfSpace b.rβ φ₁ ((φ₁ + φ₂) / 2)) :
    inCircularWaveQuadGuarded b.initPos b.sβ 0 (fixedRadiusAnchor b b.rβ φ₂)
      b.sα (-(b.rβ * φ₂)) p t := by
  have hbd := (TurnBounds.isLeftTurn_def b).mp hb; set q := toLocalCoords b.initPos b.θ₀ p
  set q' := toLocalCoords (EuclideanGeometry.planarPoint (b.rβ * Real.sin φ₁)
    (b.rβ * (1 - Real.cos φ₁))) φ₁ q
  have hq_eq : EuclideanGeometry.planarPoint (q 0) (q 1) = q := by ext i; fin_cases i <;> simp
  have hq0 : q' 0 = q 0 * Real.cos φ₁ + (q 1 - b.rβ) * Real.sin φ₁ := by
    dsimp [q']; rw [toLocalCoords_apply_zero]; simp; ring
  have hq1 : q' 1 - b.rβ = -q 0 * Real.sin φ₁ + (q 1 - b.rβ) * Real.cos φ₁ := by
    dsimp [q']; rw [toLocalCoords_apply_one]; simp
    linear_combination b.rβ * Real.sin_sq_add_cos_sq φ₁
  have hsq : q' 0 ^ 2 + (q' 1 - b.rβ) ^ 2 = q 0 ^ 2 + (q 1 - b.rβ) ^ 2 := by
    rw [hq0, hq1]; linear_combination (q 0 ^ 2 + (q 1 - b.rβ) ^ 2) * Real.sin_sq_add_cos_sq φ₁
  have hgt := (mem_maxCircDom_iff.mp (mem_regionF_iff.mp hpF).2).2.1
  have hrm' : b.rβ ≤ radiusM (q' 0) (q' 1) := by
    rw [radiusM_def, le_div_iff₀ (by positivity)]; linarith
  exact positionWave_regionF_inCircularWaveQuadGuarded hb ht hpw hpF
    (fixedRadius_upper_bound_of_shifted_half_wedge (hbd.1.trans_le hbd.2.1) hφ₁ hφ₁₂ hφ₂
      (by rwa [hq_eq]) (by rwa [hq_eq]) (by rwa [hq_eq])).2.1

/-- Unguarded Region F circular quadratic wavefront soundness once `b.rβ * φ₂ / b.sα ≤ t`. -/
theorem positionWave_regionF_inCircularWaveQuad_of_ge {b : TurnBounds} (hb : b.IsLeftTurn)
    {φ₂ t : ℝ} (ht : 0 < t) {p : EuclideanSpace ℝ (Fin 2)}
    (hpw : p ∈ positionWave b t) (hpF : p ∈ regionF b)
    (hda : depAngle (toLocalCoords b.initPos b.θ₀ p 0)
      (toLocalCoords b.initPos b.θ₀ p 1) b.rβ ≤ φ₂) (ht_ge : b.rβ * φ₂ / b.sα ≤ t) :
    inCircularWaveQuad b.initPos b.sβ 0 (fixedRadiusAnchor b b.rβ φ₂)
      b.sα (-(b.rβ * φ₂)) p t := by
  have hmul := (div_le_iff₀ ((TurnBounds.isLeftTurn_def b).mp hb).2.2.2.2.2.1).mp ht_ge
  exact inCircularWaveQuad_of_quadGuarded_of_nonneg (by linarith)
    (positionWave_regionF_inCircularWaveQuadGuarded hb ht hpw hpF hda)

/-- Mixed Table 1 soundness for Region B (`θα` linear front, `sinc`-scaled circular back). -/
theorem positionWave_regionB_bounds {b : TurnBounds} (hb : b.IsLeftTurn)
    {r₁ r₂ θ₁ θ₂ t : ℝ} (hr₁ : 0 < r₁) (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ < θ₂)
    (hθ₂ : θ₂ < 2 * Real.pi) (ht : 0 < t) {p : EuclideanSpace ℝ (Fin 2)}
    (hpw : p ∈ positionWave b t) (hpB : p ∈ regionB b)
    (hpix : p ∈ worldCircPixelPoly b r₁ r₂ θ₁ θ₂) :
    linearWavefront b.θα (toLocalCoords b.initPos b.θ₀ p 0)
        (toLocalCoords b.initPos b.θ₀ p 1) ≤ b.sβ * t ∧ 0 ≤ (b.sα * Real.sinc (θ₂ / 2)) * t ∧
      ((b.sα * Real.sinc (θ₂ / 2)) * t) ^ 2 ≤
        (p 0 - b.initPos 0) ^ 2 + (p 1 - b.initPos 1) ^ 2 := by
  obtain ⟨hp_min, hp_max⟩ := mem_regionB_iff.mp hpB
  obtain ⟨hback_nn, hback⟩ := turningArc_back_le_dist hb hr₁ hθ₁ hθ₁₂ hθ₂ ht hpw hp_max hpix
  refine ⟨minLinDom_front_le hb hpw hp_min, hback_nn, ?_⟩
  rw [← dist_sq_eq_coord_sq]; simpa only [sq] using mul_self_le_mul_self hback_nn hback

/-- Mixed Table 1 soundness for Region E (`θα` linear front, guarded fixed-radius back). -/
theorem positionWave_regionE_bounds {b : TurnBounds} (hb : b.IsLeftTurn)
    {φ₂ t : ℝ} {p : EuclideanSpace ℝ (Fin 2)} (hpw : p ∈ positionWave b t) (hpE : p ∈ regionE b)
    (hda : depAngle (toLocalCoords b.initPos b.θ₀ p 0)
      (toLocalCoords b.initPos b.θ₀ p 1) b.rβ ≤ φ₂) :
    linearWavefront b.θα (toLocalCoords b.initPos b.θ₀ p 0)
        (toLocalCoords b.initPos b.θ₀ p 1) ≤ b.sβ * t ∧
      (max (b.sα * t - b.rβ * φ₂) 0) ^ 2 ≤ (p 0 - fixedRadiusAnchor b b.rβ φ₂ 0) ^ 2 +
        (p 1 - fixedRadiusAnchor b b.rβ φ₂ 1) ^ 2 := by
  obtain ⟨hp_min, hp_max⟩ := mem_regionE_iff.mp hpE
  refine ⟨minLinDom_front_le hb hpw hp_min, ?_⟩
  have hback := maxCircDom_back_bound hb hpw hp_max hda
  rw [← dist_sq_eq_coord_sq]
  simpa only [sq] using mul_self_le_mul_self (le_max_right _ _) (max_le hback dist_nonneg)

/-- Mixed Table 1 soundness for Region G (circular `sβ` front, linear `θβ` back). -/
theorem positionWave_regionG_bounds {b : TurnBounds} (hb : b.IsLeftTurn) {t : ℝ} (ht : 0 < t)
    {p : EuclideanSpace ℝ (Fin 2)} (hpw : p ∈ positionWave b t) (hpG : p ∈ regionG b) :
    0 ≤ b.sβ * t ∧ (p 0 - b.initPos 0) ^ 2 + (p 1 - b.initPos 1) ^ 2 ≤ (b.sβ * t) ^ 2 ∧
      b.sα * t ≤ linearWavefront b.θβ (toLocalCoords b.initPos b.θ₀ p 0)
        (toLocalCoords b.initPos b.θ₀ p 1) := by
  obtain ⟨hp_min, hp_max⟩ := mem_regionG_iff.mp hpG
  obtain ⟨hfront_nn, hfront⟩ := minCircDom_front_dist_le hb ht hpw hp_min
  refine ⟨hfront_nn, ?_, maxLinDom_back_le hb hpw hp_max⟩
  rw [← dist_sq_eq_coord_sq]; simpa only [sq] using mul_self_le_mul_self dist_nonneg hfront

/-- Table 1 Region B mixed predicate (linear `θα` front, `sinc`-scaled circular back). -/
noncomputable def inMixedWaveB (b : TurnBounds) (θ₂ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : Prop :=
  linearFrontDist b p ≤ b.sβ * t ∧ 0 ≤ (b.sα * Real.sinc (θ₂ / 2)) * t ∧
    ((b.sα * Real.sinc (θ₂ / 2)) * t) ^ 2 ≤ (p 0 - b.initPos 0) ^ 2 + (p 1 - b.initPos 1) ^ 2
/-- Definitional unfolding of `inMixedWaveB`. -/
theorem inMixedWaveB_def (b : TurnBounds) (θ₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    inMixedWaveB b θ₂ p t ↔ linearFrontDist b p ≤ b.sβ * t ∧ 0 ≤ (b.sα * Real.sinc (θ₂ / 2)) * t ∧
      ((b.sα * Real.sinc (θ₂ / 2)) * t) ^ 2 ≤
        (p 0 - b.initPos 0) ^ 2 + (p 1 - b.initPos 1) ^ 2 := by rfl
/-- Characterization of `inMixedWaveB`. -/
@[simp, grind =] theorem inMixedWaveB_iff {b : TurnBounds} {θ₂ : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    {t : ℝ} : inMixedWaveB b θ₂ p t ↔ linearFrontDist b p ≤ b.sβ * t ∧
      0 ≤ (b.sα * Real.sinc (θ₂ / 2)) * t ∧ ((b.sα * Real.sinc (θ₂ / 2)) * t) ^ 2 ≤
        (p 0 - b.initPos 0) ^ 2 + (p 1 - b.initPos 1) ^ 2 := by rfl

/-- World-frame Region B soundness in terms of `inMixedWaveB`. -/
theorem positionWave_regionB_inMixedWaveB {b : TurnBounds} (hb : b.IsLeftTurn)
    {r₁ r₂ θ₁ θ₂ t : ℝ} (hr₁ : 0 < r₁) (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ < θ₂)
    (hθ₂ : θ₂ < 2 * Real.pi) (ht : 0 < t) {p : EuclideanSpace ℝ (Fin 2)}
    (hpw : p ∈ positionWave b t) (hpB : p ∈ regionB b)
    (hpix : p ∈ worldCircPixelPoly b r₁ r₂ θ₁ θ₂) : inMixedWaveB b θ₂ p t := by
  rw [inMixedWaveB_iff, linearFrontDist_eq_localWavefront]
  exact positionWave_regionB_bounds hb hr₁ hθ₁ hθ₁₂ hθ₂ ht hpw hpB hpix

/-- Table 1 Region E mixed predicate (linear `θα` front, guarded fixed-radius back). -/
noncomputable def inMixedWaveE (b : TurnBounds) (φ₂ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : Prop :=
  linearFrontDist b p ≤ b.sβ * t ∧ (max (b.sα * t - b.rβ * φ₂) 0) ^ 2 ≤
    (p 0 - fixedRadiusAnchor b b.rβ φ₂ 0) ^ 2 + (p 1 - fixedRadiusAnchor b b.rβ φ₂ 1) ^ 2
/-- Definitional unfolding of `inMixedWaveE`. -/
theorem inMixedWaveE_def (b : TurnBounds) (φ₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    inMixedWaveE b φ₂ p t ↔ linearFrontDist b p ≤ b.sβ * t ∧ (max (b.sα * t - b.rβ * φ₂) 0) ^ 2 ≤
      (p 0 - fixedRadiusAnchor b b.rβ φ₂ 0) ^ 2 +
        (p 1 - fixedRadiusAnchor b b.rβ φ₂ 1) ^ 2 := by rfl
/-- Characterization of `inMixedWaveE`. -/
@[simp, grind =] theorem inMixedWaveE_iff {b : TurnBounds} {φ₂ : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    {t : ℝ} : inMixedWaveE b φ₂ p t ↔ linearFrontDist b p ≤ b.sβ * t ∧
      (max (b.sα * t - b.rβ * φ₂) 0) ^ 2 ≤ (p 0 - fixedRadiusAnchor b b.rβ φ₂ 0) ^ 2 +
        (p 1 - fixedRadiusAnchor b b.rβ φ₂ 1) ^ 2 := by rfl

/-- World-frame Region E soundness in terms of `inMixedWaveE`. -/
theorem positionWave_regionE_inMixedWaveE {b : TurnBounds} (hb : b.IsLeftTurn) {φ₂ t : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hpw : p ∈ positionWave b t) (hpE : p ∈ regionE b)
    (hda : depAngle (toLocalCoords b.initPos b.θ₀ p 0)
      (toLocalCoords b.initPos b.θ₀ p 1) b.rβ ≤ φ₂) : inMixedWaveE b φ₂ p t := by
  rw [inMixedWaveE_iff, linearFrontDist_eq_localWavefront]
  exact positionWave_regionE_bounds hb hpw hpE hda

/-- World-frame Region E soundness in terms of `inMixedWaveE` via `fixedRadiusHalfSpace`. -/
theorem positionWave_regionE_inMixedWaveE_of_half_wedge {b : TurnBounds} (hb : b.IsLeftTurn)
    {φ₂ t : ℝ} (hφ0 : 0 < φ₂) (hφ2 : φ₂ ≤ 2 * Real.pi) {p : EuclideanSpace ℝ (Fin 2)}
    (hpw : p ∈ positionWave b t) (hpE : p ∈ regionE b)
    (hy : 0 < toLocalCoords b.initPos b.θ₀ p 1)
    (hhs : toLocalCoords b.initPos b.θ₀ p ∈ fixedRadiusHalfSpace (φ₂ / 2)) :
    inMixedWaveE b φ₂ p t :=
  positionWave_regionE_inMixedWaveE hb hpw hpE
    (depAngle_le_of_mem_maxCircDom_halfSpace hb hφ0 hφ2 (mem_regionE_iff.mp hpE).2 hy hhs)

/-- Table 1 Region G mixed predicate (circular `sβ` front, linear `θβ` back). -/
noncomputable def inMixedWaveG (b : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : Prop :=
  0 ≤ b.sβ * t ∧ (p 0 - b.initPos 0) ^ 2 + (p 1 - b.initPos 1) ^ 2 ≤ (b.sβ * t) ^ 2 ∧
    b.sα * t ≤ linearBackDist b p
/-- Definitional unfolding of `inMixedWaveG`. -/
theorem inMixedWaveG_def (b : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    inMixedWaveG b p t ↔ 0 ≤ b.sβ * t ∧
      (p 0 - b.initPos 0) ^ 2 + (p 1 - b.initPos 1) ^ 2 ≤ (b.sβ * t) ^ 2 ∧
      b.sα * t ≤ linearBackDist b p := by rfl
/-- Characterization of `inMixedWaveG`. -/
@[simp, grind =] theorem inMixedWaveG_iff {b : TurnBounds} {p : EuclideanSpace ℝ (Fin 2)} {t : ℝ} :
    inMixedWaveG b p t ↔ 0 ≤ b.sβ * t ∧
      (p 0 - b.initPos 0) ^ 2 + (p 1 - b.initPos 1) ^ 2 ≤ (b.sβ * t) ^ 2 ∧
      b.sα * t ≤ linearBackDist b p := by rfl

/-- World-frame Region G soundness in terms of `inMixedWaveG`. -/
theorem positionWave_regionG_inMixedWaveG {b : TurnBounds} (hb : b.IsLeftTurn) {t : ℝ}
    (ht : 0 < t) {p : EuclideanSpace ℝ (Fin 2)} (hpw : p ∈ positionWave b t)
    (hpG : p ∈ regionG b) : inMixedWaveG b p t := by
  rw [inMixedWaveG_iff, linearBackDist_eq_localWavefront]
  exact positionWave_regionG_bounds hb ht hpw hpG

end SingleVehicleRegions

/-! ### Two-Vehicle Circular QP Soundness, Safety, Timing Bounds, and Non-Convexity -/

section TwoVehicleAndNonconvex

private lemma conflictWave_of_collisionAtTime {own intr : TurnBounds} (hown : own.IsLeftTurn)
    (hintr : intr.IsLeftTurn) {p : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hcol : CollisionAtTime own intr p t) :
    0 < t ∧ p ∈ positionWave own t ∧ p ∈ positionWave intr t := by
  have hcw := (mem_conflictWave_iff_collisionAtTime hown.isOneSidedTurn
    hintr.isOneSidedTurn hcol.pos).mpr hcol
  exact ⟨hcol.pos, (mem_conflictWave_iff.mp hcw).1, (mem_conflictWave_iff.mp hcw).2⟩

private lemma collision_free_of_subset {own intr : TurnBounds}
    {P : Set (EuclideanSpace ℝ (Fin 2))} {S : Set (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hsub : regionCollisionTimes own intr P ⊆ Prod.snd '' S) (hF : S = ∅) :
    regionCollisionTimes own intr P = ∅ ∧ ∀ p ∈ P, ∀ t, ¬ CollisionAtTime own intr p t := by
  have hemp : regionCollisionTimes own intr P = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun t ht ↦
    by obtain ⟨_, hpt, _⟩ := hsub ht; exact Set.notMem_empty _ (hF ▸ hpt)
  exact ⟨hemp, fun p hp t hc ↦
    Set.eq_empty_iff_forall_notMem.mp hemp t (mem_regionCollisionTimes_iff.mpr ⟨p, hp, hc⟩)⟩

private lemma sInf_subset_le_regionEarliestTime {own intr : TurnBounds}
    (hown : own.IsLeftTurn) (hintr : intr.IsLeftTurn)
    {P : Set (EuclideanSpace ℝ (Fin 2))} {S : Set (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hnn : ∀ pt ∈ S, 0 ≤ pt.2) (hsub : regionCollisionTimes own intr P ⊆ Prod.snd '' S)
    (hne : (P ∩ activeConflictSet own intr).Nonempty) :
    sInf (Prod.snd '' S) ≤ regionEarliestTime own intr P :=
  (isGLB_regionEarliestTime hown.isOneSidedTurn hintr.isOneSidedTurn hne).2
    fun _ ht ↦ csInf_le ⟨0, by rintro _ ⟨_, h, rfl⟩; exact hnn _ h⟩ (hsub ht)

private lemma regionLatestTime_le_iSup_of_subset {own intr : TurnBounds}
    (hown : own.IsLeftTurn) (hintr : intr.IsLeftTurn)
    {P : Set (EuclideanSpace ℝ (Fin 2))} {S : Set (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hsub : regionCollisionTimes own intr P ⊆ Prod.snd '' S) :
    regionLatestTime own intr P ≤ ⨆ pt ∈ S, ENNReal.ofReal pt.2 := by
  rw [regionLatestTime_def]; refine iSup₂_le fun p hp ↦ ?_
  obtain ⟨hpc, hW⟩ := mem_activeConflictSet_iff.mp hp.2
  obtain ⟨pt, hpt, hpt_eq⟩ := hsub (mem_regionCollisionTimes_iff.mpr ⟨p, hp.1,
    ((collision_timing hown.isOneSidedTurn hintr.isOneSidedTurn hpc hW).2 _).mpr
      ⟨(w_iff_max_le_min hown.isOneSidedTurn hintr.isOneSidedTurn hpc).mp hW, le_rfl⟩⟩)
  rw [← hpt_eq]; exact le_iSup₂ (f := fun q _ ↦ ENNReal.ofReal q.2) pt hpt

/-- Soundness of `waveFeasible` for single-vehicle wave overapproximations `Wo`, `Wi` on `P`. -/
theorem regionCollisionTimes_subset_waveFeasible {own intr : TurnBounds}
    (hown : own.IsLeftTurn) (hintr : intr.IsLeftTurn) {P : Set (EuclideanSpace ℝ (Fin 2))}
    {Wo Wi : EuclideanSpace ℝ (Fin 2) → ℝ → Prop}
    (hWo : ∀ p t, p ∈ P → 0 < t → p ∈ positionWave own t → Wo p t)
    (hWi : ∀ p t, p ∈ P → 0 < t → p ∈ positionWave intr t → Wi p t) :
    regionCollisionTimes own intr P ⊆ Prod.snd '' waveFeasible Wo Wi P := by
  intro t ht_mem
  obtain ⟨p, hpP, hcol⟩ := mem_regionCollisionTimes_iff.mp ht_mem
  obtain ⟨ht, hpo, hpi⟩ := conflictWave_of_collisionAtTime hown hintr hcol
  exact ⟨(p, t), ⟨hpP, ht.le, hWo p t hpP ht hpo, hWi p t hpP ht hpi⟩, rfl⟩

/-- Safety from infeasibility for any sound two-vehicle wave overapproximation `(Wo, Wi)`. -/
theorem collision_free_of_waveFeasible_empty {own intr : TurnBounds}
    (hown : own.IsLeftTurn) (hintr : intr.IsLeftTurn) {P : Set (EuclideanSpace ℝ (Fin 2))}
    {Wo Wi : EuclideanSpace ℝ (Fin 2) → ℝ → Prop}
    (hWo : ∀ p t, p ∈ P → 0 < t → p ∈ positionWave own t → Wo p t)
    (hWi : ∀ p t, p ∈ P → 0 < t → p ∈ positionWave intr t → Wi p t)
    (hF : waveFeasible Wo Wi P = ∅) :
    regionCollisionTimes own intr P = ∅ ∧ ∀ p ∈ P, ∀ t, ¬ CollisionAtTime own intr p t :=
  collision_free_of_subset (regionCollisionTimes_subset_waveFeasible hown hintr hWo hWi) hF

/-- Earliest collision-time lower bound for any sound two-vehicle wave overapproximation. -/
theorem sInf_waveFeasible_le_regionEarliestTime {own intr : TurnBounds}
    (hown : own.IsLeftTurn) (hintr : intr.IsLeftTurn) {P : Set (EuclideanSpace ℝ (Fin 2))}
    {Wo Wi : EuclideanSpace ℝ (Fin 2) → ℝ → Prop}
    (hWo : ∀ p t, p ∈ P → 0 < t → p ∈ positionWave own t → Wo p t)
    (hWi : ∀ p t, p ∈ P → 0 < t → p ∈ positionWave intr t → Wi p t)
    (hne : (P ∩ activeConflictSet own intr).Nonempty) :
    sInf (Prod.snd '' waveFeasible Wo Wi P) ≤ regionEarliestTime own intr P :=
  sInf_subset_le_regionEarliestTime hown hintr (fun _ h ↦ h.2.1)
    (regionCollisionTimes_subset_waveFeasible hown hintr hWo hWi) hne

/-- Latest collision-time upper bound in `ℝ≥0∞` for any sound wave overapproximation. -/
theorem regionLatestTime_le_iSup_waveFeasible {own intr : TurnBounds}
    (hown : own.IsLeftTurn) (hintr : intr.IsLeftTurn) {P : Set (EuclideanSpace ℝ (Fin 2))}
    {Wo Wi : EuclideanSpace ℝ (Fin 2) → ℝ → Prop}
    (hWo : ∀ p t, p ∈ P → 0 < t → p ∈ positionWave own t → Wo p t)
    (hWi : ∀ p t, p ∈ P → 0 < t → p ∈ positionWave intr t → Wi p t) :
    regionLatestTime own intr P ≤ ⨆ pt ∈ waveFeasible Wo Wi P, ENNReal.ofReal pt.2 :=
  regionLatestTime_le_iSup_of_subset hown hintr
    (regionCollisionTimes_subset_waveFeasible hown hintr hWo hWi)

/-- Soundness of the Region `A × A` circular quadratic feasibility relaxation. -/
theorem regionCollisionTimes_subset_circularWaveQuad_AA {own intr : TurnBounds}
    (hown : own.IsLeftTurn) (hintr : intr.IsLeftTurn)
    {P : Set (EuclideanSpace ℝ (Fin 2))} {r₁ₒ r₂ₒ θ₁ₒ θ₂ₒ r₁ᵢ r₂ᵢ θ₁ᵢ θ₂ᵢ : ℝ}
    (hr₁ₒ : 0 < r₁ₒ) (hθ₁ₒ : 0 < θ₁ₒ) (hθ₁₂ₒ : θ₁ₒ < θ₂ₒ) (hθ₂ₒ : θ₂ₒ < 2 * Real.pi)
    (hr₁ᵢ : 0 < r₁ᵢ) (hθ₁ᵢ : 0 < θ₁ᵢ) (hθ₁₂ᵢ : θ₁ᵢ < θ₂ᵢ) (hθ₂ᵢ : θ₂ᵢ < 2 * Real.pi)
    (hP : P ⊆ (regionA own ∩ worldCircPixelPoly own r₁ₒ r₂ₒ θ₁ₒ θ₂ₒ) ∩
      (regionA intr ∩ worldCircPixelPoly intr r₁ᵢ r₂ᵢ θ₁ᵢ θ₂ᵢ)) :
    regionCollisionTimes own intr P ⊆ Prod.snd '' circularWaveQuadFeasible own.initPos
      (own.sβ * Real.sinc (θ₁ₒ / 2)) 0 own.initPos (own.sα * Real.sinc (θ₂ₒ / 2)) 0
      intr.initPos (intr.sβ * Real.sinc (θ₁ᵢ / 2)) 0 intr.initPos
      (intr.sα * Real.sinc (θ₂ᵢ / 2)) 0 P :=
  regionCollisionTimes_subset_waveFeasible hown hintr
    (fun _ _ hp ht hpo ↦ positionWave_regionA_inCircularWaveQuad hown hr₁ₒ hθ₁ₒ hθ₁₂ₒ hθ₂ₒ ht hpo
      (hP hp).1.1 (hP hp).1.2)
    (fun _ _ hp ht hpi ↦ positionWave_regionA_inCircularWaveQuad hintr hr₁ᵢ hθ₁ᵢ hθ₁₂ᵢ hθ₂ᵢ ht hpi
      (hP hp).2.1 (hP hp).2.2)

/-- Soundness of the Region `C × C` circular quadratic feasibility relaxation. -/
theorem regionCollisionTimes_subset_circularWaveQuad_CC {own intr : TurnBounds}
    (hown : own.IsLeftTurn) (hintr : intr.IsLeftTurn)
    {P : Set (EuclideanSpace ℝ (Fin 2))} {r₁ₒ r₂ₒ θ₁ₒ θ₂ₒ r₁ᵢ r₂ᵢ θ₁ᵢ θ₂ᵢ : ℝ}
    (hr₁ₒ : 0 < r₁ₒ) (hθ₁ₒ : 0 < θ₁ₒ) (hθ₁₂ₒ : θ₁ₒ < θ₂ₒ) (hθ₂ₒ : θ₂ₒ < 2 * Real.pi)
    (hr₁ᵢ : 0 < r₁ᵢ) (hθ₁ᵢ : 0 < θ₁ᵢ) (hθ₁₂ᵢ : θ₁ᵢ < θ₂ᵢ) (hθ₂ᵢ : θ₂ᵢ < 2 * Real.pi)
    (hP : P ⊆ (regionC own ∩ worldCircPixelPoly own r₁ₒ r₂ₒ θ₁ₒ θ₂ₒ) ∩
      (regionC intr ∩ worldCircPixelPoly intr r₁ᵢ r₂ᵢ θ₁ᵢ θ₂ᵢ)) :
    regionCollisionTimes own intr P ⊆ Prod.snd '' circularWaveQuadFeasible own.initPos own.sβ 0
      own.initPos (own.sα * Real.sinc (θ₂ₒ / 2)) 0 intr.initPos intr.sβ 0 intr.initPos
      (intr.sα * Real.sinc (θ₂ᵢ / 2)) 0 P :=
  regionCollisionTimes_subset_waveFeasible hown hintr
    (fun _ _ hp ht hpo ↦ positionWave_regionC_inCircularWaveQuad hown hr₁ₒ hθ₁ₒ hθ₁₂ₒ hθ₂ₒ ht hpo
      (hP hp).1.1 (hP hp).1.2)
    (fun _ _ hp ht hpi ↦ positionWave_regionC_inCircularWaveQuad hintr hr₁ᵢ hθ₁ᵢ hθ₁₂ᵢ hθ₂ᵢ ht hpi
      (hP hp).2.1 (hP hp).2.2)

/-- Soundness of the Region `A × C` circular quadratic feasibility relaxation. -/
theorem regionCollisionTimes_subset_circularWaveQuad_AC {own intr : TurnBounds}
    (hown : own.IsLeftTurn) (hintr : intr.IsLeftTurn)
    {P : Set (EuclideanSpace ℝ (Fin 2))} {r₁ₒ r₂ₒ θ₁ₒ θ₂ₒ r₁ᵢ r₂ᵢ θ₁ᵢ θ₂ᵢ : ℝ}
    (hr₁ₒ : 0 < r₁ₒ) (hθ₁ₒ : 0 < θ₁ₒ) (hθ₁₂ₒ : θ₁ₒ < θ₂ₒ) (hθ₂ₒ : θ₂ₒ < 2 * Real.pi)
    (hr₁ᵢ : 0 < r₁ᵢ) (hθ₁ᵢ : 0 < θ₁ᵢ) (hθ₁₂ᵢ : θ₁ᵢ < θ₂ᵢ) (hθ₂ᵢ : θ₂ᵢ < 2 * Real.pi)
    (hP : P ⊆ (regionA own ∩ worldCircPixelPoly own r₁ₒ r₂ₒ θ₁ₒ θ₂ₒ) ∩
      (regionC intr ∩ worldCircPixelPoly intr r₁ᵢ r₂ᵢ θ₁ᵢ θ₂ᵢ)) :
    regionCollisionTimes own intr P ⊆ Prod.snd '' circularWaveQuadFeasible own.initPos
      (own.sβ * Real.sinc (θ₁ₒ / 2)) 0 own.initPos (own.sα * Real.sinc (θ₂ₒ / 2)) 0
      intr.initPos intr.sβ 0 intr.initPos (intr.sα * Real.sinc (θ₂ᵢ / 2)) 0 P :=
  regionCollisionTimes_subset_waveFeasible hown hintr
    (fun _ _ hp ht hpo ↦ positionWave_regionA_inCircularWaveQuad hown hr₁ₒ hθ₁ₒ hθ₁₂ₒ hθ₂ₒ ht hpo
      (hP hp).1.1 (hP hp).1.2)
    (fun _ _ hp ht hpi ↦ positionWave_regionC_inCircularWaveQuad hintr hr₁ᵢ hθ₁ᵢ hθ₁₂ᵢ hθ₂ᵢ ht hpi
      (hP hp).2.1 (hP hp).2.2)

/-- Unified soundness of the circular quadratic relaxation across `(regionA ∪ regionC) ×
(regionA ∪ regionC)` with front speeds `(own.sβ, intr.sβ)` and `sinc`-scaled back speeds. -/
theorem regionCollisionTimes_subset_circularWaveQuad_turnBack {own intr : TurnBounds}
    (hown : own.IsLeftTurn) (hintr : intr.IsLeftTurn)
    {P : Set (EuclideanSpace ℝ (Fin 2))} {r₁ₒ r₂ₒ θ₁ₒ θ₂ₒ r₁ᵢ r₂ᵢ θ₁ᵢ θ₂ᵢ : ℝ}
    (hr₁ₒ : 0 < r₁ₒ) (hθ₁ₒ : 0 < θ₁ₒ) (hθ₁₂ₒ : θ₁ₒ < θ₂ₒ) (hθ₂ₒ : θ₂ₒ < 2 * Real.pi)
    (hr₁ᵢ : 0 < r₁ᵢ) (hθ₁ᵢ : 0 < θ₁ᵢ) (hθ₁₂ᵢ : θ₁ᵢ < θ₂ᵢ) (hθ₂ᵢ : θ₂ᵢ < 2 * Real.pi)
    (hP : P ⊆ ((regionA own ∪ regionC own) ∩ worldCircPixelPoly own r₁ₒ r₂ₒ θ₁ₒ θ₂ₒ) ∩
      ((regionA intr ∪ regionC intr) ∩ worldCircPixelPoly intr r₁ᵢ r₂ᵢ θ₁ᵢ θ₂ᵢ)) :
    regionCollisionTimes own intr P ⊆ Prod.snd '' circularWaveQuadFeasible own.initPos own.sβ 0
      own.initPos (own.sα * Real.sinc (θ₂ₒ / 2)) 0 intr.initPos intr.sβ 0 intr.initPos
      (intr.sα * Real.sinc (θ₂ᵢ / 2)) 0 P :=
  regionCollisionTimes_subset_waveFeasible hown hintr
    (fun _ _ hp ht hpo ↦ positionWave_regionA_union_regionC_inCircularWaveQuad hown hr₁ₒ hθ₁ₒ
      hθ₁₂ₒ hθ₂ₒ ht hpo (hP hp).1.1 (hP hp).1.2)
    (fun _ _ hp ht hpi ↦ positionWave_regionA_union_regionC_inCircularWaveQuad hintr hr₁ᵢ hθ₁ᵢ
      hθ₁₂ᵢ hθ₂ᵢ ht hpi (hP hp).2.1 (hP hp).2.2)

/-- Soundness of the guarded circular quadratic relaxation on `regionF own ∩ regionF intr`. -/
theorem regionCollisionTimes_subset_circularWaveGuarded_regionF {own intr : TurnBounds}
    (hown : own.IsLeftTurn) (hintr : intr.IsLeftTurn) {P : Set (EuclideanSpace ℝ (Fin 2))}
    {φ₂ₒ φ₂ᵢ : ℝ} (hP : P ⊆ regionF own ∩ regionF intr)
    (hdepₒ : ∀ p ∈ P, depAngle (toLocalCoords own.initPos own.θ₀ p 0)
      (toLocalCoords own.initPos own.θ₀ p 1) own.rβ ≤ φ₂ₒ)
    (hdepᵢ : ∀ p ∈ P, depAngle (toLocalCoords intr.initPos intr.θ₀ p 0)
      (toLocalCoords intr.initPos intr.θ₀ p 1) intr.rβ ≤ φ₂ᵢ) :
    regionCollisionTimes own intr P ⊆ Prod.snd '' circularWaveGuardedFeasible own.initPos own.sβ 0
      (fixedRadiusAnchor own own.rβ φ₂ₒ) own.sα (-(own.rβ * φ₂ₒ)) intr.initPos intr.sβ 0
      (fixedRadiusAnchor intr intr.rβ φ₂ᵢ) intr.sα (-(intr.rβ * φ₂ᵢ)) P :=
  regionCollisionTimes_subset_waveFeasible hown hintr
    (fun p _ hp ht hpo ↦
      positionWave_regionF_inCircularWaveQuadGuarded hown ht hpo (hP hp).1 (hdepₒ p hp))
    (fun p _ hp ht hpi ↦
      positionWave_regionF_inCircularWaveQuadGuarded hintr ht hpi (hP hp).2 (hdepᵢ p hp))

/-- Polygonal half-wedge soundness of `circularWaveGuardedFeasible` on `regionF own ∩
regionF intr` without explicit `depAngle` hypotheses. -/
theorem regionCollisionTimes_subset_circularWaveGuarded_regionF_of_half_wedge
    {own intr : TurnBounds} (hown : own.IsLeftTurn) (hintr : intr.IsLeftTurn)
    {P : Set (EuclideanSpace ℝ (Fin 2))} {φ₂ₒ φ₂ᵢ : ℝ}
    (hφₒ0 : 0 < φ₂ₒ) (hφₒ2 : φ₂ₒ ≤ 2 * Real.pi) (hφᵢ0 : 0 < φ₂ᵢ) (hφᵢ2 : φ₂ᵢ ≤ 2 * Real.pi)
    (hP : P ⊆ regionF own ∩ regionF intr)
    (hyₒ : ∀ p ∈ P, 0 < toLocalCoords own.initPos own.θ₀ p 1)
    (hhsₒ : ∀ p ∈ P, toLocalCoords own.initPos own.θ₀ p ∈ fixedRadiusHalfSpace (φ₂ₒ / 2))
    (hyᵢ : ∀ p ∈ P, 0 < toLocalCoords intr.initPos intr.θ₀ p 1)
    (hhsᵢ : ∀ p ∈ P, toLocalCoords intr.initPos intr.θ₀ p ∈ fixedRadiusHalfSpace (φ₂ᵢ / 2)) :
    regionCollisionTimes own intr P ⊆ Prod.snd '' circularWaveGuardedFeasible own.initPos own.sβ 0
      (fixedRadiusAnchor own own.rβ φ₂ₒ) own.sα (-(own.rβ * φ₂ₒ)) intr.initPos intr.sβ 0
      (fixedRadiusAnchor intr intr.rβ φ₂ᵢ) intr.sα (-(intr.rβ * φ₂ᵢ)) P :=
  regionCollisionTimes_subset_circularWaveGuarded_regionF hown hintr hP
    (fun p hp ↦ depAngle_le_of_mem_regionF_halfSpace hown hφₒ0 hφₒ2 (hP hp).1
      (hyₒ p hp) (hhsₒ p hp))
    (fun p hp ↦ depAngle_le_of_mem_regionF_halfSpace hintr hφᵢ0 hφᵢ2 (hP hp).2
      (hyᵢ p hp) (hhsᵢ p hp))

/-- Cross-region Section 7.2 soundness on `(regionA own ∪ regionC own) × regionF intr`. -/
theorem regionCollisionTimes_subset_circularWaveGuarded_turnBack_regionF
    {own intr : TurnBounds} (hown : own.IsLeftTurn) (hintr : intr.IsLeftTurn)
    {P : Set (EuclideanSpace ℝ (Fin 2))} {r₁ₒ r₂ₒ θ₁ₒ θ₂ₒ φ₂ᵢ : ℝ}
    (hr₁ₒ : 0 < r₁ₒ) (hθ₁ₒ : 0 < θ₁ₒ) (hθ₁₂ₒ : θ₁ₒ < θ₂ₒ) (hθ₂ₒ : θ₂ₒ < 2 * Real.pi)
    (hφᵢ0 : 0 < φ₂ᵢ) (hφᵢ2 : φ₂ᵢ ≤ 2 * Real.pi)
    (hP : P ⊆ ((regionA own ∪ regionC own) ∩ worldCircPixelPoly own r₁ₒ r₂ₒ θ₁ₒ θ₂ₒ) ∩
      regionF intr) (hyᵢ : ∀ p ∈ P, 0 < toLocalCoords intr.initPos intr.θ₀ p 1)
    (hhsᵢ : ∀ p ∈ P, toLocalCoords intr.initPos intr.θ₀ p ∈ fixedRadiusHalfSpace (φ₂ᵢ / 2)) :
    regionCollisionTimes own intr P ⊆ Prod.snd '' circularWaveGuardedFeasible own.initPos own.sβ 0
      own.initPos (own.sα * Real.sinc (θ₂ₒ / 2)) 0 intr.initPos intr.sβ 0
      (fixedRadiusAnchor intr intr.rβ φ₂ᵢ) intr.sα (-(intr.rβ * φ₂ᵢ)) P :=
  regionCollisionTimes_subset_waveFeasible hown hintr
    (fun _ _ hp ht hpo ↦ positionWave_regionA_union_regionC_inCircularWaveQuadGuarded hown hr₁ₒ
      hθ₁ₒ hθ₁₂ₒ hθ₂ₒ ht hpo (hP hp).1.1 (hP hp).1.2)
    (fun p _ hp ht hpi ↦ positionWave_regionF_inCircularWaveQuadGuarded_of_half_wedge hintr hφᵢ0
      hφᵢ2 ht hpi (hP hp).2 (hyᵢ p hp) (hhsᵢ p hp))

/-- Cross-region Section 7.2 soundness on `regionF own × (regionA intr ∪ regionC intr)`. -/
theorem regionCollisionTimes_subset_circularWaveGuarded_regionF_turnBack
    {own intr : TurnBounds} (hown : own.IsLeftTurn) (hintr : intr.IsLeftTurn)
    {P : Set (EuclideanSpace ℝ (Fin 2))} {φ₂ₒ r₁ᵢ r₂ᵢ θ₁ᵢ θ₂ᵢ : ℝ}
    (hφₒ0 : 0 < φ₂ₒ) (hφₒ2 : φ₂ₒ ≤ 2 * Real.pi)
    (hr₁ᵢ : 0 < r₁ᵢ) (hθ₁ᵢ : 0 < θ₁ᵢ) (hθ₁₂ᵢ : θ₁ᵢ < θ₂ᵢ) (hθ₂ᵢ : θ₂ᵢ < 2 * Real.pi)
    (hP : P ⊆ regionF own ∩
      ((regionA intr ∪ regionC intr) ∩ worldCircPixelPoly intr r₁ᵢ r₂ᵢ θ₁ᵢ θ₂ᵢ))
    (hyₒ : ∀ p ∈ P, 0 < toLocalCoords own.initPos own.θ₀ p 1)
    (hhsₒ : ∀ p ∈ P, toLocalCoords own.initPos own.θ₀ p ∈ fixedRadiusHalfSpace (φ₂ₒ / 2)) :
    regionCollisionTimes own intr P ⊆ Prod.snd '' circularWaveGuardedFeasible own.initPos own.sβ 0
      (fixedRadiusAnchor own own.rβ φ₂ₒ) own.sα (-(own.rβ * φ₂ₒ)) intr.initPos intr.sβ 0
      intr.initPos (intr.sα * Real.sinc (θ₂ᵢ / 2)) 0 P :=
  regionCollisionTimes_subset_waveFeasible hown hintr
    (fun p _ hp ht hpo ↦ positionWave_regionF_inCircularWaveQuadGuarded_of_half_wedge hown hφₒ0
      hφₒ2 ht hpo (hP hp).1 (hyₒ p hp) (hhsₒ p hp))
    (fun _ _ hp ht hpi ↦ positionWave_regionA_union_regionC_inCircularWaveQuadGuarded hintr hr₁ᵢ
      hθ₁ᵢ hθ₁₂ᵢ hθ₂ᵢ ht hpi (hP hp).2.1 (hP hp).2.2)

/-- Safety from infeasibility for turning tiles in `(regionA ∪ regionC) × (regionA ∪ regionC)`. -/
theorem collision_free_of_circularWaveQuad_empty_turnBack {own intr : TurnBounds}
    (hown : own.IsLeftTurn) (hintr : intr.IsLeftTurn)
    {P : Set (EuclideanSpace ℝ (Fin 2))} {r₁ₒ r₂ₒ θ₁ₒ θ₂ₒ r₁ᵢ r₂ᵢ θ₁ᵢ θ₂ᵢ : ℝ}
    (hr₁ₒ : 0 < r₁ₒ) (hθ₁ₒ : 0 < θ₁ₒ) (hθ₁₂ₒ : θ₁ₒ < θ₂ₒ) (hθ₂ₒ : θ₂ₒ < 2 * Real.pi)
    (hr₁ᵢ : 0 < r₁ᵢ) (hθ₁ᵢ : 0 < θ₁ᵢ) (hθ₁₂ᵢ : θ₁ᵢ < θ₂ᵢ) (hθ₂ᵢ : θ₂ᵢ < 2 * Real.pi)
    (hP : P ⊆ ((regionA own ∪ regionC own) ∩ worldCircPixelPoly own r₁ₒ r₂ₒ θ₁ₒ θ₂ₒ) ∩
      ((regionA intr ∪ regionC intr) ∩ worldCircPixelPoly intr r₁ᵢ r₂ᵢ θ₁ᵢ θ₂ᵢ))
    (hF : circularWaveQuadFeasible own.initPos own.sβ 0 own.initPos (own.sα * Real.sinc (θ₂ₒ / 2))
      0 intr.initPos intr.sβ 0 intr.initPos (intr.sα * Real.sinc (θ₂ᵢ / 2)) 0 P = ∅) :
    regionCollisionTimes own intr P = ∅ ∧ ∀ p ∈ P, ∀ t, ¬ CollisionAtTime own intr p t :=
  collision_free_of_subset (regionCollisionTimes_subset_circularWaveQuad_turnBack hown hintr hr₁ₒ
    hθ₁ₒ hθ₁₂ₒ hθ₂ₒ hr₁ᵢ hθ₁ᵢ hθ₁₂ᵢ hθ₂ᵢ hP) hF

/-- Earliest collision-time lower bound for turning tiles in
`(regionA ∪ regionC) × (regionA ∪ regionC)`. -/
theorem sInf_circularWaveQuad_le_regionEarliestTime_turnBack {own intr : TurnBounds}
    (hown : own.IsLeftTurn) (hintr : intr.IsLeftTurn)
    {P : Set (EuclideanSpace ℝ (Fin 2))} {r₁ₒ r₂ₒ θ₁ₒ θ₂ₒ r₁ᵢ r₂ᵢ θ₁ᵢ θ₂ᵢ : ℝ}
    (hr₁ₒ : 0 < r₁ₒ) (hθ₁ₒ : 0 < θ₁ₒ) (hθ₁₂ₒ : θ₁ₒ < θ₂ₒ) (hθ₂ₒ : θ₂ₒ < 2 * Real.pi)
    (hr₁ᵢ : 0 < r₁ᵢ) (hθ₁ᵢ : 0 < θ₁ᵢ) (hθ₁₂ᵢ : θ₁ᵢ < θ₂ᵢ) (hθ₂ᵢ : θ₂ᵢ < 2 * Real.pi)
    (hP : P ⊆ ((regionA own ∪ regionC own) ∩ worldCircPixelPoly own r₁ₒ r₂ₒ θ₁ₒ θ₂ₒ) ∩
      ((regionA intr ∪ regionC intr) ∩ worldCircPixelPoly intr r₁ᵢ r₂ᵢ θ₁ᵢ θ₂ᵢ))
    (hne : (P ∩ activeConflictSet own intr).Nonempty) :
    sInf (Prod.snd '' circularWaveQuadFeasible own.initPos own.sβ 0 own.initPos
      (own.sα * Real.sinc (θ₂ₒ / 2)) 0 intr.initPos intr.sβ 0 intr.initPos
      (intr.sα * Real.sinc (θ₂ᵢ / 2)) 0 P) ≤ regionEarliestTime own intr P :=
  sInf_subset_le_regionEarliestTime hown hintr (fun _ h ↦ h.2.1)
    (regionCollisionTimes_subset_circularWaveQuad_turnBack hown hintr hr₁ₒ hθ₁ₒ hθ₁₂ₒ hθ₂ₒ hr₁ᵢ
      hθ₁ᵢ hθ₁₂ᵢ hθ₂ᵢ hP) hne

/-- Latest collision-time upper bound in `ℝ≥0∞` for turning tiles in
`(regionA ∪ regionC) × (regionA ∪ regionC)`. -/
theorem regionLatestTime_le_iSup_circularWaveQuad_turnBack {own intr : TurnBounds}
    (hown : own.IsLeftTurn) (hintr : intr.IsLeftTurn)
    {P : Set (EuclideanSpace ℝ (Fin 2))} {r₁ₒ r₂ₒ θ₁ₒ θ₂ₒ r₁ᵢ r₂ᵢ θ₁ᵢ θ₂ᵢ : ℝ}
    (hr₁ₒ : 0 < r₁ₒ) (hθ₁ₒ : 0 < θ₁ₒ) (hθ₁₂ₒ : θ₁ₒ < θ₂ₒ) (hθ₂ₒ : θ₂ₒ < 2 * Real.pi)
    (hr₁ᵢ : 0 < r₁ᵢ) (hθ₁ᵢ : 0 < θ₁ᵢ) (hθ₁₂ᵢ : θ₁ᵢ < θ₂ᵢ) (hθ₂ᵢ : θ₂ᵢ < 2 * Real.pi)
    (hP : P ⊆ ((regionA own ∪ regionC own) ∩ worldCircPixelPoly own r₁ₒ r₂ₒ θ₁ₒ θ₂ₒ) ∩
      ((regionA intr ∪ regionC intr) ∩ worldCircPixelPoly intr r₁ᵢ r₂ᵢ θ₁ᵢ θ₂ᵢ)) :
    regionLatestTime own intr P ≤
      ⨆ pt ∈ circularWaveQuadFeasible own.initPos own.sβ 0 own.initPos
        (own.sα * Real.sinc (θ₂ₒ / 2)) 0 intr.initPos intr.sβ 0 intr.initPos
        (intr.sα * Real.sinc (θ₂ᵢ / 2)) 0 P, ENNReal.ofReal pt.2 :=
  regionLatestTime_le_iSup_of_subset hown hintr
    (regionCollisionTimes_subset_circularWaveQuad_turnBack hown hintr hr₁ₒ hθ₁ₒ hθ₁₂ₒ hθ₂ₒ hr₁ᵢ
      hθ₁ᵢ hθ₁₂ᵢ hθ₂ᵢ hP)

/-- Safety from infeasibility for guarded circular quadratic constraints on
`regionF own ∩ regionF intr`. -/
theorem collision_free_of_circularWaveGuarded_empty_regionF {own intr : TurnBounds}
    (hown : own.IsLeftTurn) (hintr : intr.IsLeftTurn) {P : Set (EuclideanSpace ℝ (Fin 2))}
    {φ₂ₒ φ₂ᵢ : ℝ} (hP : P ⊆ regionF own ∩ regionF intr)
    (hdepₒ : ∀ p ∈ P, depAngle (toLocalCoords own.initPos own.θ₀ p 0)
      (toLocalCoords own.initPos own.θ₀ p 1) own.rβ ≤ φ₂ₒ)
    (hdepᵢ : ∀ p ∈ P, depAngle (toLocalCoords intr.initPos intr.θ₀ p 0)
      (toLocalCoords intr.initPos intr.θ₀ p 1) intr.rβ ≤ φ₂ᵢ)
    (hF : circularWaveGuardedFeasible own.initPos own.sβ 0 (fixedRadiusAnchor own own.rβ φ₂ₒ)
      own.sα (-(own.rβ * φ₂ₒ)) intr.initPos intr.sβ 0 (fixedRadiusAnchor intr intr.rβ φ₂ᵢ)
      intr.sα (-(intr.rβ * φ₂ᵢ)) P = ∅) :
    regionCollisionTimes own intr P = ∅ ∧ ∀ p ∈ P, ∀ t, ¬ CollisionAtTime own intr p t :=
  collision_free_of_subset
    (regionCollisionTimes_subset_circularWaveGuarded_regionF hown hintr hP hdepₒ hdepᵢ) hF

/-- Earliest collision-time lower bound for guarded circular quadratic constraints on
`regionF own ∩ regionF intr`. -/
theorem sInf_circularWaveGuarded_le_regionEarliestTime_regionF {own intr : TurnBounds}
    (hown : own.IsLeftTurn) (hintr : intr.IsLeftTurn) {P : Set (EuclideanSpace ℝ (Fin 2))}
    {φ₂ₒ φ₂ᵢ : ℝ} (hP : P ⊆ regionF own ∩ regionF intr)
    (hdepₒ : ∀ p ∈ P, depAngle (toLocalCoords own.initPos own.θ₀ p 0)
      (toLocalCoords own.initPos own.θ₀ p 1) own.rβ ≤ φ₂ₒ)
    (hdepᵢ : ∀ p ∈ P, depAngle (toLocalCoords intr.initPos intr.θ₀ p 0)
      (toLocalCoords intr.initPos intr.θ₀ p 1) intr.rβ ≤ φ₂ᵢ)
    (hne : (P ∩ activeConflictSet own intr).Nonempty) :
    sInf (Prod.snd '' circularWaveGuardedFeasible own.initPos own.sβ 0
      (fixedRadiusAnchor own own.rβ φ₂ₒ) own.sα (-(own.rβ * φ₂ₒ)) intr.initPos intr.sβ 0
      (fixedRadiusAnchor intr intr.rβ φ₂ᵢ) intr.sα (-(intr.rβ * φ₂ᵢ)) P) ≤
      regionEarliestTime own intr P :=
  sInf_subset_le_regionEarliestTime hown hintr (fun _ h ↦ h.2.1)
    (regionCollisionTimes_subset_circularWaveGuarded_regionF hown hintr hP hdepₒ hdepᵢ) hne

/-- Latest collision-time upper bound in `ℝ≥0∞` for guarded circular quadratic constraints on
`regionF own ∩ regionF intr`. -/
theorem regionLatestTime_le_iSup_circularWaveGuarded_regionF {own intr : TurnBounds}
    (hown : own.IsLeftTurn) (hintr : intr.IsLeftTurn) {P : Set (EuclideanSpace ℝ (Fin 2))}
    {φ₂ₒ φ₂ᵢ : ℝ} (hP : P ⊆ regionF own ∩ regionF intr)
    (hdepₒ : ∀ p ∈ P, depAngle (toLocalCoords own.initPos own.θ₀ p 0)
      (toLocalCoords own.initPos own.θ₀ p 1) own.rβ ≤ φ₂ₒ)
    (hdepᵢ : ∀ p ∈ P, depAngle (toLocalCoords intr.initPos intr.θ₀ p 0)
      (toLocalCoords intr.initPos intr.θ₀ p 1) intr.rβ ≤ φ₂ᵢ) :
    regionLatestTime own intr P ≤
      ⨆ pt ∈ circularWaveGuardedFeasible own.initPos own.sβ 0 (fixedRadiusAnchor own own.rβ φ₂ₒ)
        own.sα (-(own.rβ * φ₂ₒ)) intr.initPos intr.sβ 0 (fixedRadiusAnchor intr intr.rβ φ₂ᵢ)
        intr.sα (-(intr.rβ * φ₂ᵢ)) P, ENNReal.ofReal pt.2 :=
  regionLatestTime_le_iSup_of_subset hown hintr
    (regionCollisionTimes_subset_circularWaveGuarded_regionF hown hintr hP hdepₒ hdepᵢ)

/-- Table 1 mixed-region two-vehicle soundness on `regionB own × regionE intr`. -/
theorem regionCollisionTimes_subset_mixedWave_BE {own intr : TurnBounds}
    (hown : own.IsLeftTurn) (hintr : intr.IsLeftTurn)
    {P : Set (EuclideanSpace ℝ (Fin 2))} {r₁ₒ r₂ₒ θ₁ₒ θ₂ₒ φ₂ᵢ : ℝ}
    (hr₁ₒ : 0 < r₁ₒ) (hθ₁ₒ : 0 < θ₁ₒ) (hθ₁₂ₒ : θ₁ₒ < θ₂ₒ) (hθ₂ₒ : θ₂ₒ < 2 * Real.pi)
    (hP : P ⊆ (regionB own ∩ worldCircPixelPoly own r₁ₒ r₂ₒ θ₁ₒ θ₂ₒ) ∩ regionE intr)
    (hdepᵢ : ∀ p ∈ P, depAngle (toLocalCoords intr.initPos intr.θ₀ p 0)
      (toLocalCoords intr.initPos intr.θ₀ p 1) intr.rβ ≤ φ₂ᵢ) :
    regionCollisionTimes own intr P ⊆
      Prod.snd '' waveFeasible (inMixedWaveB own θ₂ₒ) (inMixedWaveE intr φ₂ᵢ) P :=
  regionCollisionTimes_subset_waveFeasible hown hintr
    (fun _ _ hp ht hpo ↦ positionWave_regionB_inMixedWaveB hown hr₁ₒ hθ₁ₒ hθ₁₂ₒ hθ₂ₒ ht hpo
      (hP hp).1.1 (hP hp).1.2)
    (fun p _ hp _ hpi ↦ positionWave_regionE_inMixedWaveE hintr hpi (hP hp).2 (hdepᵢ p hp))

/-- Safety from infeasibility for Table 1 mixed `regionB own × regionE intr` constraints. -/
theorem collision_free_of_mixedWave_BE_empty {own intr : TurnBounds}
    (hown : own.IsLeftTurn) (hintr : intr.IsLeftTurn)
    {P : Set (EuclideanSpace ℝ (Fin 2))} {r₁ₒ r₂ₒ θ₁ₒ θ₂ₒ φ₂ᵢ : ℝ}
    (hr₁ₒ : 0 < r₁ₒ) (hθ₁ₒ : 0 < θ₁ₒ) (hθ₁₂ₒ : θ₁ₒ < θ₂ₒ) (hθ₂ₒ : θ₂ₒ < 2 * Real.pi)
    (hP : P ⊆ (regionB own ∩ worldCircPixelPoly own r₁ₒ r₂ₒ θ₁ₒ θ₂ₒ) ∩ regionE intr)
    (hdepᵢ : ∀ p ∈ P, depAngle (toLocalCoords intr.initPos intr.θ₀ p 0)
      (toLocalCoords intr.initPos intr.θ₀ p 1) intr.rβ ≤ φ₂ᵢ)
    (hF : waveFeasible (inMixedWaveB own θ₂ₒ) (inMixedWaveE intr φ₂ᵢ) P = ∅) :
    regionCollisionTimes own intr P = ∅ ∧ ∀ p ∈ P, ∀ t, ¬ CollisionAtTime own intr p t :=
  collision_free_of_subset
    (regionCollisionTimes_subset_mixedWave_BE hown hintr hr₁ₒ hθ₁ₒ hθ₁₂ₒ hθ₂ₒ hP hdepᵢ) hF

/-- Earliest collision-time lower bound for Table 1 mixed `regionB own × regionE intr`. -/
theorem sInf_mixedWave_BE_le_regionEarliestTime {own intr : TurnBounds}
    (hown : own.IsLeftTurn) (hintr : intr.IsLeftTurn)
    {P : Set (EuclideanSpace ℝ (Fin 2))} {r₁ₒ r₂ₒ θ₁ₒ θ₂ₒ φ₂ᵢ : ℝ}
    (hr₁ₒ : 0 < r₁ₒ) (hθ₁ₒ : 0 < θ₁ₒ) (hθ₁₂ₒ : θ₁ₒ < θ₂ₒ) (hθ₂ₒ : θ₂ₒ < 2 * Real.pi)
    (hP : P ⊆ (regionB own ∩ worldCircPixelPoly own r₁ₒ r₂ₒ θ₁ₒ θ₂ₒ) ∩ regionE intr)
    (hdepᵢ : ∀ p ∈ P, depAngle (toLocalCoords intr.initPos intr.θ₀ p 0)
      (toLocalCoords intr.initPos intr.θ₀ p 1) intr.rβ ≤ φ₂ᵢ)
    (hne : (P ∩ activeConflictSet own intr).Nonempty) :
    sInf (Prod.snd '' waveFeasible (inMixedWaveB own θ₂ₒ) (inMixedWaveE intr φ₂ᵢ) P) ≤
      regionEarliestTime own intr P :=
  sInf_subset_le_regionEarliestTime hown hintr (fun _ h ↦ h.2.1)
    (regionCollisionTimes_subset_mixedWave_BE hown hintr hr₁ₒ hθ₁ₒ hθ₁₂ₒ hθ₂ₒ hP hdepᵢ) hne

/-- Latest collision-time upper bound in `ℝ≥0∞` for Table 1 mixed `regionB own × regionE intr`. -/
theorem regionLatestTime_le_iSup_mixedWave_BE {own intr : TurnBounds}
    (hown : own.IsLeftTurn) (hintr : intr.IsLeftTurn)
    {P : Set (EuclideanSpace ℝ (Fin 2))} {r₁ₒ r₂ₒ θ₁ₒ θ₂ₒ φ₂ᵢ : ℝ}
    (hr₁ₒ : 0 < r₁ₒ) (hθ₁ₒ : 0 < θ₁ₒ) (hθ₁₂ₒ : θ₁ₒ < θ₂ₒ) (hθ₂ₒ : θ₂ₒ < 2 * Real.pi)
    (hP : P ⊆ (regionB own ∩ worldCircPixelPoly own r₁ₒ r₂ₒ θ₁ₒ θ₂ₒ) ∩ regionE intr)
    (hdepᵢ : ∀ p ∈ P, depAngle (toLocalCoords intr.initPos intr.θ₀ p 0)
      (toLocalCoords intr.initPos intr.θ₀ p 1) intr.rβ ≤ φ₂ᵢ) :
    regionLatestTime own intr P ≤
      ⨆ pt ∈ waveFeasible (inMixedWaveB own θ₂ₒ) (inMixedWaveE intr φ₂ᵢ) P, ENNReal.ofReal pt.2 :=
  regionLatestTime_le_iSup_of_subset hown hintr
    (regionCollisionTimes_subset_mixedWave_BE hown hintr hr₁ₒ hθ₁ₒ hθ₁₂ₒ hθ₂ₒ hP hdepᵢ)

/-- Table 1 mixed-region two-vehicle soundness on `regionB own × regionG intr`. -/
theorem regionCollisionTimes_subset_mixedWave_BG {own intr : TurnBounds}
    (hown : own.IsLeftTurn) (hintr : intr.IsLeftTurn)
    {P : Set (EuclideanSpace ℝ (Fin 2))} {r₁ₒ r₂ₒ θ₁ₒ θ₂ₒ : ℝ}
    (hr₁ₒ : 0 < r₁ₒ) (hθ₁ₒ : 0 < θ₁ₒ) (hθ₁₂ₒ : θ₁ₒ < θ₂ₒ) (hθ₂ₒ : θ₂ₒ < 2 * Real.pi)
    (hP : P ⊆ (regionB own ∩ worldCircPixelPoly own r₁ₒ r₂ₒ θ₁ₒ θ₂ₒ) ∩ regionG intr) :
    regionCollisionTimes own intr P ⊆
      Prod.snd '' waveFeasible (inMixedWaveB own θ₂ₒ) (inMixedWaveG intr) P :=
  regionCollisionTimes_subset_waveFeasible hown hintr
    (fun _ _ hp ht hpo ↦ positionWave_regionB_inMixedWaveB hown hr₁ₒ hθ₁ₒ hθ₁₂ₒ hθ₂ₒ ht hpo
      (hP hp).1.1 (hP hp).1.2)
    (fun _ _ hp ht hpi ↦ positionWave_regionG_inMixedWaveG hintr ht hpi (hP hp).2)

/-- Table 1 mixed-region two-vehicle soundness on `regionE own × regionG intr`. -/
theorem regionCollisionTimes_subset_mixedWave_EG {own intr : TurnBounds}
    (hown : own.IsLeftTurn) (hintr : intr.IsLeftTurn) {P : Set (EuclideanSpace ℝ (Fin 2))}
    {φ₂ₒ : ℝ} (hP : P ⊆ regionE own ∩ regionG intr)
    (hdepₒ : ∀ p ∈ P, depAngle (toLocalCoords own.initPos own.θ₀ p 0)
      (toLocalCoords own.initPos own.θ₀ p 1) own.rβ ≤ φ₂ₒ) :
    regionCollisionTimes own intr P ⊆
      Prod.snd '' waveFeasible (inMixedWaveE own φ₂ₒ) (inMixedWaveG intr) P :=
  regionCollisionTimes_subset_waveFeasible hown hintr
    (fun p _ hp _ hpo ↦ positionWave_regionE_inMixedWaveE hown hpo (hP hp).1 (hdepₒ p hp))
    (fun _ _ hp ht hpi ↦ positionWave_regionG_inMixedWaveG hintr ht hpi (hP hp).2)

private lemma not_convex_wave_ball_aux {S : Set (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hx₁ : (EuclideanGeometry.planarPoint (-1) 0, (1 : ℝ)) ∈ S)
    (hx₂ : (EuclideanGeometry.planarPoint 1 0, (1 : ℝ)) ∈ S)
    (hmid : ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) ∉ S) : ¬ Convex ℝ S := fun hconv ↦ by
  have h := hconv hx₁ hx₂ (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have heq : (1 / 2 : ℝ) • (EuclideanGeometry.planarPoint (-1) 0, (1 : ℝ)) +
      (1 / 2 : ℝ) • (EuclideanGeometry.planarPoint 1 0, (1 : ℝ)) = (0, 1) :=
    Prod.ext (by ext i; fin_cases i <;> simp) (by simp; norm_num)
  exact hmid (heq ▸ h)

/-- Non-convexity of the circular quadratic feasible set: even over a convex polygon `P`
containing `(-1, 0)` and `(1, 0)`, the feasible set is not convex because the midpoint
`((0, 0), 1)` violates the outer circular annulus constraint. -/
theorem not_convex_circularWaveQuadFeasible {P : Set (EuclideanSpace ℝ (Fin 2))}
    (h1 : EuclideanGeometry.planarPoint (-1) 0 ∈ P) (h2 : EuclideanGeometry.planarPoint 1 0 ∈ P) :
    ¬ Convex ℝ (circularWaveQuadFeasible 0 2 0 0 1 0 0 2 0 0 1 0 P) :=
  not_convex_wave_ball_aux ⟨h1, zero_le_one, by simp, by simp⟩
    ⟨h2, zero_le_one, by simp, by simp⟩
    fun h ↦ by have hb := h.2.2.1.2.2; simp at hb; norm_num at hb

/-- Specialization of `not_convex_circularWaveQuadFeasible` to `P = Set.univ`. -/
theorem not_convex_circularWaveQuadFeasible_univ : ¬ Convex ℝ
    (circularWaveQuadFeasible 0 2 0 0 1 0 0 2 0 0 1 0
      (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))) :=
  not_convex_circularWaveQuadFeasible (Set.mem_univ _) (Set.mem_univ _)

/-- Non-convexity of the guarded circular quadratic feasible set over `P = Set.univ`. -/
theorem not_convex_circularWaveGuardedFeasible : ¬ Convex ℝ
    (circularWaveGuardedFeasible 0 2 0 0 1 0 0 2 0 0 1 0
      (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))) :=
  not_convex_wave_ball_aux ⟨Set.mem_univ _, zero_le_one, by simp, by simp⟩
    ⟨Set.mem_univ _, zero_le_one, by simp, by simp⟩
    fun h ↦ by have hb := h.2.2.1.2.2; simp at hb; norm_num at hb

end TwoVehicleAndNonconvex

/-! ### Compiled-Source Discrepancy Counterexamples and Region-F Witness -/

section Errata

private lemma witness_regionA_props {b : TurnBounds} (hb1 : b.rα = 1) (hb2 : b.rβ = 3)
    (hb3 : b.θα = Real.pi / 2) (hb4 : b.θβ = 2 * Real.pi / 3) (hb5 : b.sα = 1) (hb6 : b.sβ = 2)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hloc : toLocalCoords b.initPos b.θ₀ p = EuclideanGeometry.planarPoint (Real.sqrt 3) 1) :
    b.IsLeftTurn ∧ p ∈ regionA b ∧ p ∈ worldCircPixelPoly b 1 3 (Real.pi / 4) (Real.pi / 2) ∧
      ∃ r θc s, b.chi r θc s ∧ turnTraj r b.θ₀ b.initPos θc s (2 * Real.pi / 3) = p := by
  have hb : b.IsLeftTurn := (TurnBounds.isLeftTurn_def b).mpr ⟨by linarith, by linarith,
    by rw [hb3]; positivity, by rw [hb3, hb4]; linarith [Real.pi_pos],
    by rw [hb4]; linarith [Real.pi_pos], by linarith, by linarith⟩
  have hrm : radiusM (Real.sqrt 3) 1 = 2 := by
    rw [radiusM_def, Real.sq_sqrt (by norm_num)]; norm_num
  have hat : Real.arctan2 1 (Real.sqrt 3) = Real.pi / 6 := by
    have h := Real.arctan2_mul_sin_cos (r := 2) (θ := Real.pi / 6) (by norm_num)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [Real.sin_pi_div_six, Real.cos_pi_div_six] at h; convert h using 2 <;> ring
  have htm : thetaM (Real.sqrt 3) 1 = Real.pi / 3 := by rw [thetaM_def, hat]; ring
  have hchi : b.chi 2 (Real.pi / 2) (fun _ ↦ 1) := (TurnBounds.chi_def _ _ _ _).mpr
    ⟨⟨by rw [hb3], by rw [hb4]; linarith [Real.pi_pos]⟩, ⟨by linarith, by linarith⟩,
      continuous_const, fun _ ↦ ⟨by linarith, by linarith⟩⟩
  have htraj : turnTraj 2 b.θ₀ b.initPos (Real.pi / 2) (fun _ ↦ 1) (2 * Real.pi / 3) = p := by
    rw [turnTraj_def, distanceTraveled_const, one_mul, turnPath_eq_iff_toLocalCoords, hloc]
    exact (turnPath_zero_eq_point (by positivity)).mpr (Or.inl
      ⟨(turningPhase_def _ _ _).mpr ⟨by positivity, by linarith [Real.pi_pos]⟩,
        by rw [show (2 * Real.pi / 3) / 2 = Real.pi / 3 by ring, Real.sin_pi_div_three]; ring,
        by rw [show (2 * Real.pi / 3) / 2 = Real.pi / 3 by ring, Real.cos_pi_div_three]; norm_num⟩)
  have hda : depAngle (Real.sqrt 3) 1 b.rα ≤ Real.pi / 3 := by
    rw [hb1, ← htm]; exact depAngle_le_thetaM_of_le_radiusM one_pos one_pos (by rw [hrm]; norm_num)
  have hp_min : p ∈ minTurnDom b := by
    rw [mem_minTurnDom_iff]; dsimp only
    simp only [hloc, EuclideanGeometry.planarPoint_apply_zero,
      EuclideanGeometry.planarPoint_apply_one]
    refine ⟨mem_reachableEnvelope_iff.mpr ⟨Real.pi / 2, 2, fun _ ↦ 1, 2 * Real.pi / 3, hchi,
      by positivity, htraj⟩, fun _ ↦ by linarith [hda, Real.pi_pos], fun h ↦ ?_,
      one_pos, by rw [hb1, hrm]; norm_num, by rw [hb2, hrm]; norm_num,
      by rw [htm, hb3]; exact le_trans (by linarith [Real.pi_pos]) (le_max_left _ _)⟩
    rcases h.1.2 with ⟨_, _, hgt⟩ | ⟨hy0, _⟩
    · rw [hb3, htm] at hgt; linarith [Real.pi_pos]
    · linarith
  have hpix : p ∈ worldCircPixelPoly b 1 3 (Real.pi / 4) (Real.pi / 2) := by
    rw [mem_worldCircPixelPoly_iff, hloc]
    refine circPixelSet_subset_circPixelPoly one_pos (by positivity) (by linarith [Real.pi_pos])
      ⟨2, ⟨by norm_num, by norm_num⟩, Real.pi / 3, ⟨by linarith [Real.pi_pos],
        by linarith [Real.pi_pos]⟩, ?_⟩
    rw [Real.sin_pi_div_three, Real.cos_pi_div_three,
      show (2 : ℝ) * (Real.sqrt 3 / 2) = Real.sqrt 3 by ring,
      show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num]
  exact ⟨hb, (regionA_eq_minTurnDom hb).symm ▸ hp_min, hpix,
    ⟨2, Real.pi / 2, fun _ ↦ 1, hchi, htraj⟩⟩

/-- Discrepancy witness showing why the unscaled back-wave speeds `s_α` in Eqs.
`(eq:own-circfront)`--`(eq:int-circback)` fail for turning collisions in Region A: at
`p = (√3, 1)` and `t = 2π / 3`, both vehicles execute a valid radius-`2` circular turn at speed
`1` and collide at `p`, satisfying the `sinc`-scaled quadratic feasibility constraints, yet
`4 < (2π / 3) ^ 2` violates the paper's unscaled back-wave constraint `(x - x_b)^2 + (y - y_b)^2 ≥
(s_α * t)^2`. -/
theorem circularWavePaper_unscaled_speed_erratum_witness :
    let own : TurnBounds := ⟨0, 0, 0, 1, 3, Real.pi / 2, 2 * Real.pi / 3, 1, 2⟩
    let intr : TurnBounds :=
      ⟨2 * Real.sqrt 3, 2, Real.pi, 1, 3, Real.pi / 2, 2 * Real.pi / 3, 1, 2⟩
    let P : Set (EuclideanSpace ℝ (Fin 2)) :=
      worldCircPixelPoly own 1 3 (Real.pi / 4) (Real.pi / 2) ∩
        worldCircPixelPoly intr 1 3 (Real.pi / 4) (Real.pi / 2)
    let p : EuclideanSpace ℝ (Fin 2) := EuclideanGeometry.planarPoint (Real.sqrt 3) 1
    let t : ℝ := 2 * Real.pi / 3
    own.initPos ≠ intr.initPos ∧ own.IsLeftTurn ∧ intr.IsLeftTurn ∧
      p ∈ P ∧ p ∈ regionA own ∩ regionA intr ∧ CollisionAtTime own intr p t ∧
      (p, t) ∈ circularWaveQuadFeasible own.initPos (own.sβ * Real.sinc (Real.pi / 8)) 0
        own.initPos (own.sα * Real.sinc (Real.pi / 4)) 0 intr.initPos
        (intr.sβ * Real.sinc (Real.pi / 8)) 0 intr.initPos
        (intr.sα * Real.sinc (Real.pi / 4)) 0 P ∧
      (p, t) ∉ circularWavePaperFeasible own intr own.initPos own.initPos
        intr.initPos intr.initPos 0 0 0 0 P := by
  intro own intr P p t
  have hloco : toLocalCoords own.initPos own.θ₀ p =
      EuclideanGeometry.planarPoint (Real.sqrt 3) 1 := by ext i; fin_cases i <;> simp [own, p]
  have hloci : toLocalCoords intr.initPos intr.θ₀ p =
      EuclideanGeometry.planarPoint (Real.sqrt 3) 1 := by
    ext i; fin_cases i <;> simp [intr, p] <;> ring
  obtain ⟨hown, hpAo, hpixo, htrajo⟩ := witness_regionA_props rfl rfl rfl rfl rfl rfl hloco
  obtain ⟨hintr, hpAi, hpixi, htraji⟩ := witness_regionA_props rfl rfl rfl rfl rfl rfl hloci
  have hcol : CollisionAtTime own intr p t :=
    (collisionAtTime_def own intr p t).mpr ⟨by dsimp [t]; positivity, htrajo, htraji⟩
  obtain ⟨ht, hpo, hpi⟩ := conflictWave_of_collisionAtTime hown hintr hcol
  have hqo := positionWave_regionA_inCircularWaveQuad hown one_pos (by positivity)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) ht hpo hpAo hpixo
  have hqi := positionWave_regionA_inCircularWaveQuad hintr one_pos (by positivity)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) ht hpi hpAi hpixi
  rw [show (Real.pi / 4) / 2 = Real.pi / 8 by ring,
    show (Real.pi / 2) / 2 = Real.pi / 4 by ring] at hqo hqi
  refine ⟨(fun h ↦ by
    have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) h; simp [own, intr] at h1),
    hown, hintr, ⟨hpixo, hpixi⟩, ⟨hpAo, hpAi⟩, hcol,
    ⟨⟨hpixo, hpixi⟩, ht.le, hqo, hqi⟩, fun hmem ↦ ?_⟩
  have hback := hmem.2.2.2.1
  simp only [own, p, t, TurnBounds.initPos_apply_zero, TurnBounds.initPos_apply_one,
    EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one,
    sub_zero, one_mul, add_zero] at hback
  rw [Real.sq_sqrt (by norm_num)] at hback; nlinarith [Real.pi_gt_three]

private lemma witness_regionF_props {b : TurnBounds} (hb1 : b.rα = 1) (hb2 : b.rβ = 3)
    (hb3 : b.θα = Real.pi / 6) (hb4 : b.θβ = 2 * Real.pi / 3) (hb5 : b.sα = 1) (hb6 : b.sβ = 10)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hloc : toLocalCoords b.initPos b.θ₀ p = EuclideanGeometry.planarPoint 3 4) :
    b.IsLeftTurn ∧ p ∈ regionF b ∧
      Real.arctan2 (toLocalCoords b.initPos b.θ₀ p 1) (toLocalCoords b.initPos b.θ₀ p 0) ≤
        Real.pi / 2 ∧
      depAngle (toLocalCoords b.initPos b.θ₀ p 0) (toLocalCoords b.initPos b.θ₀ p 1) b.rβ ≤
        Real.pi ∧
      ∃ r θc s, b.chi r θc s ∧
        turnTraj r b.θ₀ b.initPos θc s ((3 * Real.pi / 2 + 1) / 6) = p := by
  have hb : b.IsLeftTurn := (TurnBounds.isLeftTurn_def b).mpr ⟨by linarith, by linarith,
    by rw [hb3]; positivity, by rw [hb3, hb4]; linarith [Real.pi_pos],
    by rw [hb4]; linarith [Real.pi_pos], by linarith, by linarith⟩
  have h0 : toLocalCoords b.initPos b.θ₀ p 0 = 3 := by rw [hloc]; simp
  have h1 : toLocalCoords b.initPos b.θ₀ p 1 = 4 := by rw [hloc]; simp
  have hchi : b.chi 3 (Real.pi / 2) (fun _ ↦ 6) := (TurnBounds.chi_def _ _ _ _).mpr
    ⟨⟨by rw [hb3]; linarith [Real.pi_pos], by rw [hb4]; linarith [Real.pi_pos]⟩,
      ⟨by linarith, by linarith⟩, continuous_const, fun _ ↦ ⟨by linarith, by linarith⟩⟩
  have htraj : turnTraj 3 b.θ₀ b.initPos (Real.pi / 2) (fun _ ↦ 6)
      ((3 * Real.pi / 2 + 1) / 6) = p := by
    rw [turnTraj_def, distanceTraveled_const,
      show 6 * ((3 * Real.pi / 2 + 1) / 6) = 3 * Real.pi / 2 + 1 by ring,
      turnPath_eq_iff_toLocalCoords, hloc, turnPath_of_gt (by linarith)]
    ext i; fin_cases i <;> simp; ring
  have hreach_env : p ∈ reachableEnvelope b := mem_reachableEnvelope_iff.mpr
    ⟨Real.pi / 2, 3, fun _ ↦ 6, (3 * Real.pi / 2 + 1) / 6, hchi, by positivity, htraj⟩
  have hu3 := depAngle_unique (x := 3) (y := 4) (r := 3) (θ := Real.pi / 2) (d_st := 1)
    (by positivity) (by rw [abs_of_pos (by norm_num)]; linarith [Real.pi_pos]) zero_le_one
    (by ext i; fin_cases i <;> simp; norm_num)
  have hda3 : depAngle 3 4 b.rβ = Real.pi / 2 := by rw [hb2, hu3.2]
  have hat_lt : Real.arctan2 4 3 < Real.pi / 2 := by
    rw [Real.arctan2_of_pos (by norm_num)]; exact Real.arctan_lt_pi_div_two _
  have hat_gt : Real.pi / 6 < Real.arctan2 4 3 := by
    have hnorm := Real.norm_mul_sin_arctan2 4 3
    rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hnorm
    have hpos : 0 < Real.arctan2 4 3 := by
      rw [Real.arctan2_of_pos (by norm_num)]; exact Real.arctan_pos.mpr (by norm_num)
    by_contra hle; push Not at hle
    linarith [Real.sin_pi_div_six,
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) hle]
  have hrad1 : ReachableByRadius 3 4 1 :=
    ⟨one_ne_zero, Or.inl ⟨by norm_num, by rw [radiusM_def]; norm_num⟩⟩
  have hspec1 := depAngle_spec hrad1; dsimp only at hspec1
  have htm2 : thetaM 3 4 / 2 = Real.arctan2 4 3 := by rw [thetaM_def]; ring
  have hda1_gt_tm : thetaM 3 4 / 2 < depAngle 3 4 1 := by
    have hθ1_pos : 0 < depAngle 3 4 1 := pos_of_mul_pos_right hspec1.1 zero_le_one
    rcases hspec1.2.2.1 with ⟨_, ⟨_, h1 | h1⟩ | ⟨_, _⟩⟩ <;>
      [exact h1.1; linarith [htm2, hat_lt, Real.pi_pos]; linarith [htm2, hat_gt, Real.pi_pos]]
  have hda1_lt : depAngle 3 4 b.rα < b.θβ := by
    have hlt := depAngle_strictMono one_pos (by norm_num : (1 : ℝ) < 3) hu3.1 hrad1
    rw [← hu3.2] at hlt; rw [hb1, hb4]; linarith [Real.pi_pos]
  refine ⟨hb, mem_regionF_iff.mpr ⟨?_, ?_⟩, by rw [h0, h1]; exact hat_lt.le,
    by rw [h0, h1, hda3]; linarith [Real.pi_pos], ⟨3, Real.pi / 2, fun _ ↦ 6, hchi, htraj⟩⟩
  · rw [mem_minCircDom_iff]; dsimp only; rw [h0, h1]
    exact ⟨hreach_env, by rw [hb1, hb3]; linarith, hda1_lt.le⟩
  · rw [mem_maxCircDom_iff]; dsimp only; rw [h0, h1]
    exact ⟨hreach_env, by rw [hb2]; norm_num, by rw [hda3, hb4]; linarith [Real.pi_pos]⟩

/-- Discrepancy witness showing why unguarded squaring of the back-wave inequality
`(x - x_b)^2 + (y - y_b)^2 ≥ (s_α * t + c_b)^2` in Eqs. `(eq:own-circback)`--`(eq:int-circback)`
fails in Region F when `c_b = -r_β * φ₂ < 0`: at `p = (3, 4)`, `φ₂ = π`, and
`t = (3π / 2 + 1) / 6`, both vehicles collide cleanly in Region F and satisfy the guarded
quadratic feasibility constraints `circularWaveGuardedFeasible`, yet `s_α * t - 3π < -8` makes
`13 < 64 < (s_α * t - 3π) ^ 2`. -/
theorem circularWavePaper_neg_offset_erratum_witness :
    let own : TurnBounds := ⟨0, 0, 0, 1, 3, Real.pi / 6, 2 * Real.pi / 3, 1, 10⟩
    let intr : TurnBounds := ⟨6, 8, Real.pi, 1, 3, Real.pi / 6, 2 * Real.pi / 3, 1, 10⟩
    let p : EuclideanSpace ℝ (Fin 2) := EuclideanGeometry.planarPoint 3 4
    let φ₂ : ℝ := Real.pi; let t : ℝ := (3 * Real.pi / 2 + 1) / 6
    own.initPos ≠ intr.initPos ∧ own.IsLeftTurn ∧ intr.IsLeftTurn ∧
      p ∈ regionF own ∩ regionF intr ∧
      Real.arctan2 (toLocalCoords own.initPos own.θ₀ p 1)
        (toLocalCoords own.initPos own.θ₀ p 0) ≤ φ₂ / 2 ∧
      depAngle (toLocalCoords own.initPos own.θ₀ p 0)
        (toLocalCoords own.initPos own.θ₀ p 1) own.rβ ≤ φ₂ ∧
      depAngle (toLocalCoords intr.initPos intr.θ₀ p 0)
        (toLocalCoords intr.initPos intr.θ₀ p 1) intr.rβ ≤ φ₂ ∧
      CollisionAtTime own intr p t ∧
      (p, t) ∈ circularWaveGuardedFeasible own.initPos own.sβ 0
        (fixedRadiusAnchor own own.rβ φ₂) own.sα (-(own.rβ * φ₂)) intr.initPos intr.sβ 0
        (fixedRadiusAnchor intr intr.rβ φ₂) intr.sα (-(intr.rβ * φ₂)) Set.univ ∧
      (p, t) ∉ circularWavePaperFeasible own intr own.initPos
        (fixedRadiusAnchor own own.rβ φ₂) intr.initPos (fixedRadiusAnchor intr intr.rβ φ₂)
        0 (-(3 * Real.pi)) 0 (-(3 * Real.pi)) Set.univ := by
  intro own intr p φ₂ t
  have hloco : toLocalCoords own.initPos own.θ₀ p = EuclideanGeometry.planarPoint 3 4 := by
    ext i; fin_cases i <;> simp [own, p]
  have hloci : toLocalCoords intr.initPos intr.θ₀ p = EuclideanGeometry.planarPoint 3 4 := by
    ext i; fin_cases i <;> simp [intr, p] <;> ring
  obtain ⟨hown, hpFo, hato, hdao, htrajo⟩ := witness_regionF_props rfl rfl rfl rfl rfl rfl hloco
  obtain ⟨hintr, hpFi, _, hdai, htraji⟩ := witness_regionF_props rfl rfl rfl rfl rfl rfl hloci
  have hcol : CollisionAtTime own intr p t :=
    (collisionAtTime_def own intr p t).mpr ⟨by dsimp [t]; positivity, htrajo, htraji⟩
  obtain ⟨ht, hpo, hpi⟩ := conflictWave_of_collisionAtTime hown hintr hcol
  refine ⟨(fun h ↦ by
    have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) h; simp [own, intr] at h0),
    hown, hintr, ⟨hpFo, hpFi⟩, hato, hdao, hdai, hcol,
    ⟨Set.mem_univ _, ht.le, positionWave_regionF_inCircularWaveQuadGuarded hown ht hpo hpFo hdao,
      positionWave_regionF_inCircularWaveQuadGuarded hintr ht hpi hpFi hdai⟩, fun hmem ↦ ?_⟩
  have hback := hmem.2.2.2.1
  have ha0 : fixedRadiusAnchor own own.rβ φ₂ 0 = 0 := by simp [fixedRadiusAnchor, own, φ₂]
  have ha1 : fixedRadiusAnchor own own.rβ φ₂ 1 = 6 := by simp [fixedRadiusAnchor, own, φ₂]; norm_num
  rw [ha0, ha1] at hback
  simp only [own, p, t, EuclideanGeometry.planarPoint_apply_zero,
    EuclideanGeometry.planarPoint_apply_one, one_mul] at hback
  have hlt8 : (3 * Real.pi / 2 + 1) / 6 + -(3 * Real.pi) < -8 := by linarith [Real.pi_gt_three]
  nlinarith

/-- Non-vacuous Region F collision and timing witness exhibiting distinct-origin left-turn
vehicles, a nonempty set `P ⊆ regionF own ∩ regionF intr` inside both vehicles' half-wedges,
nonempty collision times, and valid guarded quadratic `sInf`/`iSup` timing bounds. -/
theorem circularWaveProgram_regionF_nonempty_witness :
    ∃ (own intr : TurnBounds) (P : Set (EuclideanSpace ℝ (Fin 2))) (φ₂ : ℝ),
      own.initPos ≠ intr.initPos ∧ own.IsLeftTurn ∧ intr.IsLeftTurn ∧
        0 < φ₂ ∧ φ₂ ≤ 2 * Real.pi ∧ P ⊆ regionF own ∩ regionF intr ∧
        (P ∩ activeConflictSet own intr).Nonempty ∧
        (regionCollisionTimes own intr P).Nonempty ∧
        (∀ p ∈ P, 0 < toLocalCoords own.initPos own.θ₀ p 1 ∧
          toLocalCoords own.initPos own.θ₀ p ∈ fixedRadiusHalfSpace (φ₂ / 2)) ∧
        (∀ p ∈ P, 0 < toLocalCoords intr.initPos intr.θ₀ p 1 ∧
          toLocalCoords intr.initPos intr.θ₀ p ∈ fixedRadiusHalfSpace (φ₂ / 2)) ∧
        sInf (Prod.snd '' circularWaveGuardedFeasible own.initPos own.sβ 0
          (fixedRadiusAnchor own own.rβ φ₂) own.sα (-(own.rβ * φ₂)) intr.initPos intr.sβ 0
          (fixedRadiusAnchor intr intr.rβ φ₂) intr.sα (-(intr.rβ * φ₂)) P) ≤
          regionEarliestTime own intr P ∧
        regionLatestTime own intr P ≤
          ⨆ pt ∈ circularWaveGuardedFeasible own.initPos own.sβ 0
            (fixedRadiusAnchor own own.rβ φ₂) own.sα (-(own.rβ * φ₂)) intr.initPos intr.sβ 0
            (fixedRadiusAnchor intr intr.rβ φ₂) intr.sα (-(intr.rβ * φ₂)) P,
            ENNReal.ofReal pt.2 := by
  let own : TurnBounds := ⟨0, 0, 0, 1, 3, Real.pi / 6, 2 * Real.pi / 3, 1, 10⟩
  let intr : TurnBounds := ⟨6, 8, Real.pi, 1, 3, Real.pi / 6, 2 * Real.pi / 3, 1, 10⟩
  let p : EuclideanSpace ℝ (Fin 2) := EuclideanGeometry.planarPoint 3 4
  let P : Set (EuclideanSpace ℝ (Fin 2)) := {p}; let φ₂ : ℝ := Real.pi
  have hloco : toLocalCoords own.initPos own.θ₀ p = EuclideanGeometry.planarPoint 3 4 := by
    ext i; fin_cases i <;> simp [own, p]
  have hloci : toLocalCoords intr.initPos intr.θ₀ p = EuclideanGeometry.planarPoint 3 4 := by
    ext i; fin_cases i <;> simp [intr, p] <;> ring
  obtain ⟨hne, hown, hintr, ⟨hpFo, hpFi⟩, _, hdao, hdai, hcol, _, _⟩ :=
    circularWavePaper_neg_offset_erratum_witness
  have hact : p ∈ activeConflictSet own intr := mem_activeConflictSet_iff.mpr
    ((collisionPossibleAt_iff hown.isOneSidedTurn hintr.isOneSidedTurn).mp
      ((collisionPossibleAt_def own intr p).mpr ⟨_, hcol⟩))
  have hP : P ⊆ regionF own ∩ regionF intr := by rintro _ rfl; exact ⟨hpFo, hpFi⟩
  have hdep_o : ∀ q ∈ P, depAngle (toLocalCoords own.initPos own.θ₀ q 0)
      (toLocalCoords own.initPos own.θ₀ q 1) own.rβ ≤ φ₂ :=
    fun _ hq ↦ (Set.mem_singleton_iff.mp hq) ▸ hdao
  have hdep_i : ∀ q ∈ P, depAngle (toLocalCoords intr.initPos intr.θ₀ q 0)
      (toLocalCoords intr.initPos intr.θ₀ q 1) intr.rβ ≤ φ₂ :=
    fun _ hq ↦ (Set.mem_singleton_iff.mp hq) ▸ hdai
  refine ⟨own, intr, P, φ₂, hne, hown, hintr, Real.pi_pos, by linarith [Real.pi_pos], hP,
    ⟨p, Set.mem_singleton p, hact⟩,
    ⟨_, mem_regionCollisionTimes_iff.mpr ⟨p, Set.mem_singleton p, hcol⟩⟩, ?_, ?_,
    sInf_circularWaveGuarded_le_regionEarliestTime_regionF hown hintr hP hdep_o hdep_i
      ⟨p, Set.mem_singleton p, hact⟩,
    regionLatestTime_le_iSup_circularWaveGuarded_regionF hown hintr hP hdep_o hdep_i⟩
  · intro _ hq; rw [Set.mem_singleton_iff.mp hq, hloco]; simp [φ₂]
  · intro _ hq; rw [Set.mem_singleton_iff.mp hq, hloci]; simp [φ₂]

end Errata

end Papers.arxiv_2205_04833
