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

public import Mathlib.Basic.ENNReal.Basic
public import Papers.arxiv_2205_04833.PathOrdering

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.ENNReal.Real
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Pointwise Collision Timing, Propagating Position Waves, and Encounter Bounds

Formalization under standard Lean axioms of the reachable envelope, trajectory single-visit
injectivity, pointwise arrival-time intervals, leading/lagging collision predicates, pointwise
safety and collision-timing theorems, propagating position waves, and encounter-wide earliest
and latest collision times of Kouskoulas et al. (`arXiv:2205.04833v1`).

## Main declarations

* `TurnBounds.IsOneSidedTurn`, `reachableEnvelope`, `reachableEnvelopeEither`,
  `mem_reachableEnvelope_iff_isReachableLeft`, `mem_reachableEnvelope_iff_isReachableRight`,
  `mem_reachableEnvelopeEither_iff_isReachableEither`: one-sided turn validity, reachable
  envelopes, and local-coordinate equivalences.
* `injOn_turnPath_Ici`, `turnPath_ne_initPos_of_pos`, `initPos_notMem_reachableEnvelope`,
  `injOn_turnTraj_Ici`: single-visit path and trajectory injectivity and initial-point exclusion.
* `reachingTrajectories`, `arrivalTimes`, `earliestArrival`, `latestArrival`,
  `arrivalTimes_eq_Icc_of_isLeftTurn`, `arrivalTimes_eq_Icc_of_isRightTurn`,
  `arrivalTimesEither_eq_Icc`, `arrivalTimes_eq_Icc`: path-length-to-timing reduction and closed
  arrival-time intervals.
* `conflictArea`, `WeIntr`, `WlIntr`, `WeOwn`, `WlOwn`, `We`, `Wl`, `W`, `CollisionAtTime`,
  `CollisionPossibleAt`, `leading_lagging_equiv`, `w_iff_max_le_min`, `pointwise_safety`,
  `collisionPossibleAt_iff`, `collision_timing_set_eq`, `collision_timing`: pointwise safety and
  collision-timing interval characterization.
* `positionWave`, `mem_positionWave_iff_exists_traj`, `biUnion_positionWave_eq_reachableEnvelope`,
  `activeConflictSet`, `encounterCollisionTimes`, `encounterCollisionTimes_eq_biUnion`,
  `encounterEarliestTime`, `isGLB_encounterEarliestTime`, `encounterLatestTimeReal`,
  `isLUB_encounterLatestTimeReal`, `encounterLatestTime`,
  `encounterLatestTime_eq_top_of_not_bddAbove`, `encounterLatestTime_eq_ofReal_of_bddAbove`:
  propagating position waves and encounter-wide collision-timing bounds.
* `collisionTiming_nonempty_witness`: concrete two-aircraft collision witness.

## Source correspondence

* `horiz-analysis_of_horizontal_motion.tex` (`arXiv:2205.04833v1`):
  - Section "Pointwise Collision Timing" (lines 30--141, `eq:te_p`, `eq:tx_p`,
    `thm:collision_timing`): `reachableEnvelope`, `reachingTrajectories`, `arrivalTimes`,
    `earliestArrival`, `latestArrival`, `conflictArea`, `WeIntr`, `WlIntr`, `WeOwn`, `WlOwn`,
    `We`, `Wl`, `W`, `leading_lagging_equiv`, `pointwise_safety`, `collision_timing`,
    `earliestArrival_eq_dMinLeft_div`, `latestArrival_eq_dMaxLeft_div`.
  - Section "Exact Timing Wavefront" (lines 295--449): `positionWave`,
    `mem_positionWave_iff_exists_traj`.
* `happrox-introduction.tex` (`arXiv:2205.04833v1`):
  - Encounter-wide collision timing and instantaneous wave union (lines 69--83, 117--125,
    `eq:te1`, `eq:tx1`): `biUnion_positionWave_eq_reachableEnvelope`, `activeConflictSet`,
    `encounterCollisionTimes`, `encounterEarliestTime`, `encounterLatestTimeReal`,
    `encounterLatestTime`.

## Formalization Notes

None.
-/

public section

open Set
open scoped Real ENNReal EuclideanGeometry

namespace Papers.arxiv_2205_04833

/-! ### One-Sided Turn Validity, Reachable Envelopes, and Trajectory Injectivity -/

/-- One-sided strict turn parameter validity: either strict left-turn or strict right-turn. -/
def TurnBounds.IsOneSidedTurn (b : TurnBounds) : Prop := b.IsLeftTurn ∨ b.IsRightTurn

/-- Definitional unfolding of `TurnBounds.IsOneSidedTurn`. -/
theorem TurnBounds.isOneSidedTurn_def (b : TurnBounds) :
    b.IsOneSidedTurn ↔ b.IsLeftTurn ∨ b.IsRightTurn := by rfl

/-- Characterization of `TurnBounds.IsOneSidedTurn` as left-turn or right-turn validity. -/
@[simp, grind =]
theorem TurnBounds.isOneSidedTurn_iff {b : TurnBounds} :
    b.IsOneSidedTurn ↔ b.IsLeftTurn ∨ b.IsRightTurn := by rfl

/-- Every strict left-turn specification satisfies `TurnBounds.IsOneSidedTurn`. -/
theorem TurnBounds.IsLeftTurn.isOneSidedTurn {b : TurnBounds} (hb : b.IsLeftTurn) :
    b.IsOneSidedTurn := Or.inl hb

/-- Every strict right-turn specification satisfies `TurnBounds.IsOneSidedTurn`. -/
theorem TurnBounds.IsRightTurn.isOneSidedTurn {b : TurnBounds} (hb : b.IsRightTurn) :
    b.IsOneSidedTurn := Or.inr hb

private lemma oneSided_chi_props {b : TurnBounds} (hb : b.IsOneSidedTurn) {r θc : ℝ}
    {s : ℝ → ℝ} (hchi : b.chi r θc s) : ValidTurnParam r θc ∧ 0 < b.sα ∧ b.sα ≤ b.sβ := by
  rw [TurnBounds.chi_def] at hchi
  rcases hb with hL | hR
  · have hLd := (TurnBounds.isLeftTurn_def b).mp hL
    exact ⟨hL.validTurnParam hchi.2.1 hchi.1, hLd.2.2.2.2.2.1, hLd.2.2.2.2.2.2⟩
  · have hRd := (TurnBounds.isRightTurn_def b).mp hR
    exact ⟨hR.validTurnParam hchi.2.1 hchi.1, hRd.2.2.2.2.2.1, hRd.2.2.2.2.2.2⟩

/-- Reachable envelope of positions attained at positive future time along admissible one-turn
trajectories for `b`. -/
def reachableEnvelope (b : TurnBounds) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ θc r s u, b.chi r θc s ∧ 0 < u ∧ turnTraj r b.θ₀ b.initPos θc s u = p}

/-- Definitional unfolding of `reachableEnvelope`. -/
theorem reachableEnvelope_def (b : TurnBounds) : reachableEnvelope b =
    {p | ∃ θc r s u, b.chi r θc s ∧ 0 < u ∧ turnTraj r b.θ₀ b.initPos θc s u = p} := by rfl

/-- Membership characterization for `reachableEnvelope`. -/
@[simp, grind =]
theorem mem_reachableEnvelope_iff {b : TurnBounds} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ reachableEnvelope b ↔
      ∃ θc r s u, b.chi r θc s ∧ 0 < u ∧ turnTraj r b.θ₀ b.initPos θc s u = p := by rfl

/-- Bilateral reachable envelope of positions attained at positive future time under bilateral
turn admissibility `TurnBounds.chiEither`. -/
def reachableEnvelopeEither (b : TurnBounds) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ θc r s u, b.chiEither r θc s ∧ 0 < u ∧ turnTraj r b.θ₀ b.initPos θc s u = p}

/-- Definitional unfolding of `reachableEnvelopeEither`. -/
theorem reachableEnvelopeEither_def (b : TurnBounds) : reachableEnvelopeEither b =
    {p | ∃ θc r s u, b.chiEither r θc s ∧ 0 < u ∧ turnTraj r b.θ₀ b.initPos θc s u = p} := by rfl

/-- Membership characterization for `reachableEnvelopeEither`. -/
@[simp, grind =]
theorem mem_reachableEnvelopeEither_iff {b : TurnBounds} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ reachableEnvelopeEither b ↔
      ∃ θc r s u, b.chiEither r θc s ∧ 0 < u ∧ turnTraj r b.θ₀ b.initPos θc s u = p := by rfl

private lemma eq_planarPoint_coords (q : EuclideanSpace ℝ (Fin 2)) :
    q = EuclideanGeometry.planarPoint (q 0) (q 1) := by
  ext i; fin_cases i <;> simp

private lemma turnTraj_eq_iff_local_planarPoint (b : TurnBounds) (r θc : ℝ) (s : ℝ → ℝ) (u : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    turnTraj r b.θ₀ b.initPos θc s u = p ↔
      turnPath r 0 0 θc (distanceTraveled s u) =
        EuclideanGeometry.planarPoint
          (toLocalCoords b.initPos b.θ₀ p 0) (toLocalCoords b.initPos b.θ₀ p 1) := by
  rw [turnTraj_def, turnPath_eq_iff_toLocalCoords]
  exact ⟨fun h ↦ h.trans (eq_planarPoint_coords _),
    fun h ↦ h.trans (eq_planarPoint_coords _).symm⟩

/-- Under strict left-turn bounds, a world point `p` belongs to `reachableEnvelope b` if and only
if its vehicle-local coordinates satisfy `IsReachableLeft b`. -/
theorem mem_reachableEnvelope_iff_isReachableLeft {b : TurnBounds} (hb : b.IsLeftTurn)
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ reachableEnvelope b ↔
      IsReachableLeft b (toLocalCoords b.initPos b.θ₀ p 0) (toLocalCoords b.initPos b.θ₀ p 1) := by
  have hbd := (TurnBounds.isLeftTurn_def b).mp hb
  have hsα : 0 < b.sα := hbd.2.2.2.2.2.1; have hsαβ : b.sα ≤ b.sβ := hbd.2.2.2.2.2.2
  rw [mem_reachableEnvelope_iff, isReachableLeft_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨θc, r, s, u, hchi, hu, htraj⟩
    rw [TurnBounds.chi_def] at hchi
    have hd := (mul_pos hsα hu).trans_le (mul_le_distanceTraveled hchi.2.2.1 hchi.2.2.2 hu.le)
    exact ⟨r, θc, distanceTraveled s u, hchi.2.1.1, hchi.2.1.2, hchi.1.1, hchi.1.2, hd,
      (turnTraj_eq_iff_local_planarPoint b r θc s u p).mp htraj⟩
  · rintro ⟨r, θc, d, hr1, hr2, hθ1, hθ2, hd, hpt⟩
    refine ⟨θc, r, fun _ ↦ b.sα, d / b.sα, (TurnBounds.chi_def _ _ _ _).mpr ⟨⟨hθ1, hθ2⟩,
      ⟨hr1, hr2⟩, continuous_const, fun _ ↦ ⟨le_rfl, hsαβ⟩⟩, div_pos hd hsα, ?_⟩
    rw [turnTraj_eq_iff_local_planarPoint, distanceTraveled_const, mul_div_cancel₀ d hsα.ne']
    exact hpt

/-- Under strict right-turn bounds, a world point `p` belongs to `reachableEnvelope b` if and only
if its vehicle-local coordinates satisfy `IsReachableRight b`. -/
theorem mem_reachableEnvelope_iff_isReachableRight {b : TurnBounds} (hb : b.IsRightTurn)
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ reachableEnvelope b ↔
      IsReachableRight b (toLocalCoords b.initPos b.θ₀ p 0)
        (toLocalCoords b.initPos b.θ₀ p 1) := by
  have hbd := (TurnBounds.isRightTurn_def b).mp hb
  have hsα : 0 < b.sα := hbd.2.2.2.2.2.1; have hsαβ : b.sα ≤ b.sβ := hbd.2.2.2.2.2.2
  rw [mem_reachableEnvelope_iff, isReachableRight_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨θc, r, s, u, hchi, hu, htraj⟩
    rw [TurnBounds.chi_def] at hchi
    have hd := (mul_pos hsα hu).trans_le (mul_le_distanceTraveled hchi.2.2.1 hchi.2.2.2 hu.le)
    exact ⟨r, θc, distanceTraveled s u, hchi.2.1.1, hchi.2.1.2, hchi.1.1, hchi.1.2, hd,
      (turnTraj_eq_iff_local_planarPoint b r θc s u p).mp htraj⟩
  · rintro ⟨r, θc, d, hr1, hr2, hθ1, hθ2, hd, hpt⟩
    refine ⟨θc, r, fun _ ↦ b.sα, d / b.sα, (TurnBounds.chi_def _ _ _ _).mpr ⟨⟨hθ1, hθ2⟩,
      ⟨hr1, hr2⟩, continuous_const, fun _ ↦ ⟨le_rfl, hsαβ⟩⟩, div_pos hd hsα, ?_⟩
    rw [turnTraj_eq_iff_local_planarPoint, distanceTraveled_const, mul_div_cancel₀ d hsα.ne']
    exact hpt

/-- Under bilateral turn bounds, a world point `p` belongs to `reachableEnvelopeEither b` if and
only if its vehicle-local coordinates satisfy `IsReachableEither b`. -/
theorem mem_reachableEnvelopeEither_iff_isReachableEither {b : TurnBounds} (hb : b.IsEitherTurn)
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ reachableEnvelopeEither b ↔
      IsReachableEither b (toLocalCoords b.initPos b.θ₀ p 0)
        (toLocalCoords b.initPos b.θ₀ p 1) := by
  have hbd := (TurnBounds.isEitherTurn_def b).mp hb
  have hsα : 0 < b.sα := hbd.2.2.2.2.2.2.1; have hsαβ : b.sα ≤ b.sβ := hbd.2.2.2.2.2.2.2
  rw [mem_reachableEnvelopeEither_iff, isReachableEither_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨θc, r, s, u, hchi, hu, htraj⟩
    rw [TurnBounds.chiEither_def] at hchi
    have hd := (mul_pos hsα hu).trans_le (mul_le_distanceTraveled hchi.2.1 hchi.2.2 hu.le)
    refine ⟨r, θc, distanceTraveled s u, ?_, hd,
      (turnTraj_eq_iff_local_planarPoint b r θc s u p).mp htraj⟩
    rcases hchi.1 with ⟨⟨h1, h2⟩, hr⟩ | ⟨⟨h1, h2⟩, hr⟩ <;> [exact Or.inl ⟨h1, h2, hr⟩;
      exact Or.inr ⟨h1, h2, hr⟩]
  · rintro ⟨r, θc, d, hdir, hd, hpt⟩
    refine ⟨θc, r, fun _ ↦ b.sα, d / b.sα, (TurnBounds.chiEither_def _ _ _ _).mpr
      ⟨?_, continuous_const, fun _ ↦ ⟨le_rfl, hsαβ⟩⟩, div_pos hd hsα, ?_⟩
    · rcases hdir with ⟨h1, h2, hr⟩ | ⟨h1, h2, hr⟩ <;> [exact Or.inl ⟨⟨h1, h2⟩, hr⟩;
        exact Or.inr ⟨⟨h1, h2⟩, hr⟩]
    · rw [turnTraj_eq_iff_local_planarPoint, distanceTraveled_const, mul_div_cancel₀ d hsα.ne']
      exact hpt

private lemma angle_eq_of_sin_cos_eq_on_Ico {α β : ℝ}
    (hα : α ∈ Set.Ico 0 (2 * Real.pi)) (hβ : β ∈ Set.Ico 0 (2 * Real.pi))
    (hsin : Real.sin α = Real.sin β) (hcos : Real.cos α = Real.cos β) : α = β := by
  by_contra hne
  have hcos_diff : Real.cos |α - β| = 1 := by
    rw [Real.cos_abs, Real.cos_sub, hcos, hsin]; linear_combination Real.sin_sq_add_cos_sq β
  have habs_pos : 0 < |α - β| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have habs_lt : |α - β| < 2 * Real.pi := abs_sub_lt_iff.mpr
    ⟨by linarith [hα.2, hβ.1], by linarith [hβ.2, hα.1]⟩
  have hsin_half : 0 < Real.sin (|α - β| / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have htwo : Real.cos |α - β| = 1 - 2 * Real.sin (|α - β| / 2) ^ 2 := by
    conv_lhs => rw [show |α - β| = 2 * (|α - β| / 2) by ring, Real.cos_two_mul]
    linear_combination 2 * Real.sin_sq_add_cos_sq (|α - β| / 2)
  nlinarith [sq_pos_of_pos hsin_half]

private lemma sqDistCenter_straight {r θc d : ℝ} (hle : r * θc ≤ d) :
    turnPath r 0 0 θc d 0 ^ 2 + (turnPath r 0 0 θc d 1 - r) ^ 2 = r ^ 2 + (d - r * θc) ^ 2 := by
  rw [turnPath_zero_of_straightPhase ((straightPhase_def r θc d).mpr hle)]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one,
    EuclideanGeometry.unitDir_apply_zero, EuclideanGeometry.unitDir_apply_one]
  linear_combination (r ^ 2 + (d - r * θc) ^ 2) * Real.sin_sq_add_cos_sq θc

private lemma injOn_turnPath_zero_pos {r θc : ℝ} (hr : 0 < r) (hθ2 : θc < 2 * Real.pi) :
    Set.InjOn (turnPath r 0 0 θc) (Set.Ici 0) := by
  intro d₁ hd₁ d₂ hd₂ heq
  have hsq : turnPath r 0 0 θc d₁ 0 ^ 2 + (turnPath r 0 0 θc d₁ 1 - r) ^ 2 =
      turnPath r 0 0 θc d₂ 0 ^ 2 + (turnPath r 0 0 θc d₂ 1 - r) ^ 2 := by rw [heq]
  by_cases h1 : d₁ ≤ r * θc <;> by_cases h2 : d₂ ≤ r * θc
  · rw [turnPath_zero_of_turningPhase ((turningPhase_def r θc d₁).mpr ⟨hd₁, h1⟩),
      turnPath_zero_of_turningPhase ((turningPhase_def r θc d₂).mpr ⟨hd₂, h2⟩),
      EuclideanGeometry.planarPoint_inj] at heq
    have hsin : Real.sin (d₁ / r) = Real.sin (d₂ / r) := mul_left_cancel₀ hr.ne' heq.1
    have hcos : Real.cos (d₁ / r) = Real.cos (d₂ / r) := by
      have hc := mul_left_cancel₀ hr.ne' heq.2; linarith
    exact (div_left_inj₀ hr.ne').mp (angle_eq_of_sin_cos_eq_on_Ico
      ⟨div_nonneg hd₁ hr.le, ((div_le_iff₀ hr).mpr (by linarith)).trans_lt hθ2⟩
      ⟨div_nonneg hd₂ hr.le, ((div_le_iff₀ hr).mpr (by linarith)).trans_lt hθ2⟩ hsin hcos)
  · rw [turnPath_zero_turningPhase_circle h1, sqDistCenter_straight (le_of_not_ge h2)] at hsq
    exfalso; nlinarith [sq_pos_of_pos (sub_pos.mpr (lt_of_not_ge h2))]
  · rw [sqDistCenter_straight (le_of_not_ge h1), turnPath_zero_turningPhase_circle h2] at hsq
    exfalso; nlinarith [sq_pos_of_pos (sub_pos.mpr (lt_of_not_ge h1))]
  · rw [sqDistCenter_straight (le_of_not_ge h1), sqDistCenter_straight (le_of_not_ge h2)] at hsq
    nlinarith [sub_pos.mpr (lt_of_not_ge h1), sub_pos.mpr (lt_of_not_ge h2)]

/-- Single-visit injectivity of distance-parameterized turn-to-bearing paths on `[0, ∞)` for any
valid turn parameters `ValidTurnParam r θc`. -/
theorem injOn_turnPath_Ici {r θc : ℝ} (hv : ValidTurnParam r θc) (θ₀ : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) : Set.InjOn (turnPath r θ₀ p₀ θc) (Set.Ici 0) := by
  intro d₁ hd₁ d₂ hd₂ heq
  have hloc : turnPath r 0 0 θc d₁ = turnPath r 0 0 θc d₂ := by
    have h := (turnPath_eq_iff_toLocalCoords r θ₀ p₀ (turnPath r θ₀ p₀ θc d₂) θc d₁).mp heq
    rwa [turnPath_eq_add_planarRot r θ₀ p₀ θc d₂, toLocalCoords_add_planarRot] at h
  rcases ((validTurnParam_iff r θc).mp hv).2 with ⟨hr, _, hθ2⟩ | ⟨hr, hθ2, _⟩
  · exact injOn_turnPath_zero_pos hr hθ2 hd₁ hd₂ hloc
  · have href : turnPath (-r) 0 0 (-θc) d₁ = turnPath (-r) 0 0 (-θc) d₂ := by
      rw [turnPath_neg_eq_reflectY, turnPath_neg_eq_reflectY, hloc]
    exact injOn_turnPath_zero_pos (neg_pos.mpr hr) (by linarith) hd₁ hd₂ href

/-- At every strictly positive path length `0 < d`, a valid turn-to-bearing path does not return
to its initial position `p₀`. -/
theorem turnPath_ne_initPos_of_pos {r θc θ₀ d : ℝ} (hv : ValidTurnParam r θc) (hd : 0 < d)
    (p₀ : EuclideanSpace ℝ (Fin 2)) : turnPath r θ₀ p₀ θc d ≠ p₀ := fun heq ↦
  hd.ne' (injOn_turnPath_Ici hv θ₀ p₀ hd.le le_rfl
    (heq.trans (turnPath_zero_dist hv.mul_nonneg).symm))

/-- For any one-sided turn specification, the vehicle's initial position lies outside its positive-
time reachable envelope. -/
theorem initPos_notMem_reachableEnvelope {b : TurnBounds} (hb : b.IsOneSidedTurn) :
    b.initPos ∉ reachableEnvelope b := by
  rintro ⟨θc, r, s, u, hchi, hu, htraj⟩
  obtain ⟨hv, hsα, _⟩ := oneSided_chi_props hb hchi
  rw [TurnBounds.chi_def] at hchi; rw [turnTraj_def] at htraj
  exact turnPath_ne_initPos_of_pos hv
    ((mul_pos hsα hu).trans_le (mul_le_distanceTraveled hchi.2.2.1 hchi.2.2.2 hu.le))
    b.initPos htraj

/-- Single-visit injectivity on `[0, ∞)` of any time-parameterized turn-to-bearing trajectory with
valid turn parameters and continuous strictly positive ground speed. -/
theorem injOn_turnTraj_Ici {r θc : ℝ} (hv : ValidTurnParam r θc) (θ₀ : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) {s : ℝ → ℝ} (hs : Continuous s) (hpos : ∀ u, 0 < s u) :
    Set.InjOn (turnTraj r θ₀ p₀ θc s) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ heq
  rw [turnTraj_def, turnTraj_def] at heq
  exact (strictMono_distanceTraveled hs hpos).injective (injOn_turnPath_Ici hv θ₀ p₀
    (distanceTraveled_nonneg (fun u ↦ (hpos u).le) ht₁)
    (distanceTraveled_nonneg (fun u ↦ (hpos u).le) ht₂) heq)

/-! ### Reaching Trajectories, Arrival Times, and Path-Length-to-Timing Reduction -/

/-- Family of admissible vehicle trajectories that visit point `p` at some positive future time. -/
def reachingTrajectories (b : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) :
    Set (ℝ → EuclideanSpace ℝ (Fin 2)) :=
  {J | ∃ θc r s u, b.chi r θc s ∧ 0 < u ∧ J = turnTraj r b.θ₀ b.initPos θc s ∧ J u = p}

/-- Definitional unfolding of `reachingTrajectories`. -/
theorem reachingTrajectories_def (b : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) :
    reachingTrajectories b p =
      {J | ∃ θc r s u, b.chi r θc s ∧ 0 < u ∧ J = turnTraj r b.θ₀ b.initPos θc s ∧ J u = p} := by
  rfl

/-- Membership characterization for `reachingTrajectories`. -/
@[simp, grind =]
theorem mem_reachingTrajectories_iff {b : TurnBounds} {p : EuclideanSpace ℝ (Fin 2)}
    {J : ℝ → EuclideanSpace ℝ (Fin 2)} :
    J ∈ reachingTrajectories b p ↔
      ∃ θc r s u, b.chi r θc s ∧ 0 < u ∧ J = turnTraj r b.θ₀ b.initPos θc s ∧ J u = p := by rfl

/-- Set of positive arrival times at which some trajectory in `reachingTrajectories b p` arrives
at `p`. -/
def arrivalTimes (b : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) : Set ℝ :=
  {t | 0 < t ∧ ∃ J ∈ reachingTrajectories b p, J t = p}

/-- Definitional unfolding of `arrivalTimes`. -/
theorem arrivalTimes_def (b : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) :
    arrivalTimes b p = {t | 0 < t ∧ ∃ J ∈ reachingTrajectories b p, J t = p} := by rfl

/-- Characterization of `arrivalTimes` directly in terms of admissible trajectory parameters. -/
@[simp, grind =]
theorem mem_arrivalTimes_iff {b : TurnBounds} {p : EuclideanSpace ℝ (Fin 2)} {t : ℝ} :
    t ∈ arrivalTimes b p ↔
      0 < t ∧ ∃ r θc s, b.chi r θc s ∧ turnTraj r b.θ₀ b.initPos θc s t = p := by
  rw [arrivalTimes_def]
  simp only [Set.mem_ofPred_eq, mem_reachingTrajectories_iff]
  exact ⟨fun ⟨ht, _, ⟨θc, r, s, _, hchi, _, rfl, _⟩, hpt⟩ ↦ ⟨ht, r, θc, s, hchi, hpt⟩,
    fun ⟨ht, r, θc, s, hchi, hpt⟩ ↦
      ⟨ht, turnTraj r b.θ₀ b.initPos θc s, ⟨θc, r, s, t, hchi, ht, rfl, hpt⟩, hpt⟩⟩

/-- Every positive arrival time at `p` witnesses membership of `p` in `reachableEnvelope b`. -/
theorem mem_reachableEnvelope_of_mem_arrivalTimes {b : TurnBounds}
    {p : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (ht : t ∈ arrivalTimes b p) :
    p ∈ reachableEnvelope b := by
  obtain ⟨ht0, r, θc, s, hchi, hpt⟩ := mem_arrivalTimes_iff.mp ht
  exact ⟨θc, r, s, t, hchi, ht0, hpt⟩

/-- Earliest arrival time at `p`, defined as the greatest lower bound of `arrivalTimes b p`. -/
noncomputable def earliestArrival (b : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sInf (arrivalTimes b p)

/-- Definitional unfolding of `earliestArrival`. -/
theorem earliestArrival_def (b : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) :
    earliestArrival b p = sInf (arrivalTimes b p) := by rfl

/-- Latest arrival time at `p`, defined as the least upper bound of `arrivalTimes b p`. -/
noncomputable def latestArrival (b : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sSup (arrivalTimes b p)

/-- Definitional unfolding of `latestArrival`. -/
theorem latestArrival_def (b : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) :
    latestArrival b p = sSup (arrivalTimes b p) := by rfl

private lemma timing_interval_of_length_Icc {dmin dmax sα sβ : ℝ} (hd0 : 0 < dmin)
    (hd : dmin ≤ dmax) (hsα : 0 < sα) (hs : sα ≤ sβ) :
    {t : ℝ | 0 < t ∧ ∃ d ∈ Set.Icc dmin dmax, ∃ s : ℝ → ℝ,
      Continuous s ∧ (∀ u, s u ∈ Set.Icc sα sβ) ∧ distanceTraveled s t = d} =
      Set.Icc (dmin / sβ) (dmax / sα) := by
  have hsβ : 0 < sβ := hsα.trans_le hs
  ext t; simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  refine ⟨?_, ?_⟩
  · rintro ⟨ht, d, ⟨hd1, hd2⟩, s, hcont, hbd, rfl⟩
    refine ⟨(div_le_iff₀ hsβ).mpr ?_, (le_div_iff₀ hsα).mpr ?_⟩
    · linarith [distanceTraveled_le_mul hcont hbd ht.le]
    · linarith [mul_le_distanceTraveled hcont hbd ht.le]
  · rintro ⟨ht1, ht2⟩
    have ht_pos : 0 < t := (div_pos hd0 hsβ).trans_le ht1
    have hsαt : sα * t ≤ dmax := by linarith [(le_div_iff₀ hsα).mp ht2]
    have hdmin_sβ : dmin ≤ sβ * t := by linarith [(div_le_iff₀ hsβ).mp ht1]
    set d := max dmin (sα * t)
    refine ⟨ht_pos, d, ⟨le_max_left _ _, max_le hd hsαt⟩, fun _ ↦ d / t, continuous_const,
      fun _ ↦ ⟨(le_div_iff₀ ht_pos).mpr (le_max_right _ _), (div_le_iff₀ ht_pos).mpr ?_⟩, ?_⟩
    · linarith [max_le hdmin_sβ (mul_le_mul_of_nonneg_right hs ht_pos.le)]
    · rw [distanceTraveled_const, div_mul_cancel₀ d ht_pos.ne']

private lemma div_sβ_le_div_sα {dmin dmax sα sβ : ℝ} (hd0 : 0 < dmin) (hd : dmin ≤ dmax)
    (hsα : 0 < sα) (hs : sα ≤ sβ) : dmin / sβ ≤ dmax / sα :=
  (div_le_div_of_nonneg_right hd (hsα.trans_le hs).le).trans
    (div_le_div_of_nonneg_left (hd0.le.trans hd) hsα hs)

private lemma arrivalTimes_eq_length_timing {b : TurnBounds} (hsα : 0 < b.sα)
    (p : EuclideanSpace ℝ (Fin 2)) :
    arrivalTimes b p =
      {t : ℝ | 0 < t ∧ ∃ d ∈ leftReachableLengths b
          (toLocalCoords b.initPos b.θ₀ p 0) (toLocalCoords b.initPos b.θ₀ p 1),
        ∃ s : ℝ → ℝ, Continuous s ∧ (∀ u, s u ∈ Set.Icc b.sα b.sβ) ∧
          distanceTraveled s t = d} := by
  ext t; simp only [mem_arrivalTimes_iff, Set.mem_ofPred_eq, mem_leftReachableLengths_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨ht, r, θc, s, hchi, hpt⟩
    rw [TurnBounds.chi_def] at hchi
    have hd := (mul_pos hsα ht).trans_le (mul_le_distanceTraveled hchi.2.2.1 hchi.2.2.2 ht.le)
    exact ⟨ht, distanceTraveled s t, ⟨r, θc, hchi.2.1.1, hchi.2.1.2, hchi.1.1, hchi.1.2, hd,
      (turnTraj_eq_iff_local_planarPoint b r θc s t p).mp hpt⟩, s, hchi.2.2.1, hchi.2.2.2, rfl⟩
  · rintro ⟨ht, d, ⟨r, θc, hr1, hr2, hθ1, hθ2, _, hpt⟩, s, hcont, hbd, rfl⟩
    exact ⟨ht, r, θc, s, (TurnBounds.chi_def _ _ _ _).mpr ⟨⟨hθ1, hθ2⟩, ⟨hr1, hr2⟩, hcont, hbd⟩,
      (turnTraj_eq_iff_local_planarPoint b r θc s t p).mpr hpt⟩

/-- Exact closed arrival-time interval for a reachable point under strict left-turn bounds. -/
theorem arrivalTimes_eq_Icc_of_isLeftTurn {b : TurnBounds} (hb : b.IsLeftTurn)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ reachableEnvelope b) :
    arrivalTimes b p = Set.Icc
      (dMinLeft b (toLocalCoords b.initPos b.θ₀ p 0) (toLocalCoords b.initPos b.θ₀ p 1) / b.sβ)
      (dMaxLeft b (toLocalCoords b.initPos b.θ₀ p 0) (toLocalCoords b.initPos b.θ₀ p 1) /
        b.sα) := by
  have hbd := (TurnBounds.isLeftTurn_def b).mp hb
  have hreach := (mem_reachableEnvelope_iff_isReachableLeft hb).mp hp
  rw [arrivalTimes_eq_length_timing hbd.2.2.2.2.2.1 p, leftReachableLengths_eq_Icc hb hreach]
  exact timing_interval_of_length_Icc (dMinLeft_pos hb hreach) (dMinLeft_le_dMaxLeft hb hreach)
    hbd.2.2.2.2.2.1 hbd.2.2.2.2.2.2

/-- Under strict left-turn bounds, `earliestArrival` equals minimum path length divided by maximum
ground speed. -/
theorem earliestArrival_eq_dMinLeft_div {b : TurnBounds} (hb : b.IsLeftTurn)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ reachableEnvelope b) :
    earliestArrival b p =
      dMinLeft b (toLocalCoords b.initPos b.θ₀ p 0) (toLocalCoords b.initPos b.θ₀ p 1) / b.sβ := by
  have hbd := (TurnBounds.isLeftTurn_def b).mp hb
  have hreach := (mem_reachableEnvelope_iff_isReachableLeft hb).mp hp
  rw [earliestArrival_def, arrivalTimes_eq_Icc_of_isLeftTurn hb hp]
  exact csInf_Icc (div_sβ_le_div_sα (dMinLeft_pos hb hreach) (dMinLeft_le_dMaxLeft hb hreach)
    hbd.2.2.2.2.2.1 hbd.2.2.2.2.2.2)

/-- Under strict left-turn bounds, `latestArrival` equals maximum path length divided by minimum
ground speed. -/
theorem latestArrival_eq_dMaxLeft_div {b : TurnBounds} (hb : b.IsLeftTurn)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ reachableEnvelope b) :
    latestArrival b p =
      dMaxLeft b (toLocalCoords b.initPos b.θ₀ p 0) (toLocalCoords b.initPos b.θ₀ p 1) / b.sα := by
  have hbd := (TurnBounds.isLeftTurn_def b).mp hb
  have hreach := (mem_reachableEnvelope_iff_isReachableLeft hb).mp hp
  rw [latestArrival_def, arrivalTimes_eq_Icc_of_isLeftTurn hb hp]
  exact csSup_Icc (div_sβ_le_div_sα (dMinLeft_pos hb hreach) (dMinLeft_le_dMaxLeft hb hreach)
    hbd.2.2.2.2.2.1 hbd.2.2.2.2.2.2)

/-- Exact closed arrival-time interval for a reachable point under strict right-turn bounds. -/
theorem arrivalTimes_eq_Icc_of_isRightTurn {b : TurnBounds} (hb : b.IsRightTurn)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ reachableEnvelope b) :
    arrivalTimes b p = Set.Icc
      (dMinRight b (toLocalCoords b.initPos b.θ₀ p 0) (toLocalCoords b.initPos b.θ₀ p 1) / b.sβ)
      (dMaxRight b (toLocalCoords b.initPos b.θ₀ p 0) (toLocalCoords b.initPos b.θ₀ p 1) /
        b.sα) := by
  have hbd := (TurnBounds.isRightTurn_def b).mp hb
  have hreach := (mem_reachableEnvelope_iff_isReachableRight hb).mp hp
  have hsame : leftReachableLengths b (toLocalCoords b.initPos b.θ₀ p 0)
        (toLocalCoords b.initPos b.θ₀ p 1) =
      rightReachableLengths b (toLocalCoords b.initPos b.θ₀ p 0)
        (toLocalCoords b.initPos b.θ₀ p 1) := by rw [leftReachableLengths_def,
    rightReachableLengths_def]
  rw [arrivalTimes_eq_length_timing hbd.2.2.2.2.2.1 p, hsame,
    rightReachableLengths_eq_Icc hb hreach]
  exact timing_interval_of_length_Icc (dMinRight_pos hb hreach) (dMinRight_le_dMaxRight hb hreach)
    hbd.2.2.2.2.2.1 hbd.2.2.2.2.2.2

/-- Under strict right-turn bounds, `earliestArrival` equals minimum right-turn path length
divided by maximum ground speed. -/
theorem earliestArrival_eq_dMinRight_div {b : TurnBounds} (hb : b.IsRightTurn)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ reachableEnvelope b) :
    earliestArrival b p =
      dMinRight b (toLocalCoords b.initPos b.θ₀ p 0) (toLocalCoords b.initPos b.θ₀ p 1) /
        b.sβ := by
  have hbd := (TurnBounds.isRightTurn_def b).mp hb
  have hreach := (mem_reachableEnvelope_iff_isReachableRight hb).mp hp
  rw [earliestArrival_def, arrivalTimes_eq_Icc_of_isRightTurn hb hp]
  exact csInf_Icc (div_sβ_le_div_sα (dMinRight_pos hb hreach) (dMinRight_le_dMaxRight hb hreach)
    hbd.2.2.2.2.2.1 hbd.2.2.2.2.2.2)

/-- Under strict right-turn bounds, `latestArrival` equals maximum right-turn path length divided
by minimum ground speed. -/
theorem latestArrival_eq_dMaxRight_div {b : TurnBounds} (hb : b.IsRightTurn)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ reachableEnvelope b) :
    latestArrival b p =
      dMaxRight b (toLocalCoords b.initPos b.θ₀ p 0) (toLocalCoords b.initPos b.θ₀ p 1) /
        b.sα := by
  have hbd := (TurnBounds.isRightTurn_def b).mp hb
  have hreach := (mem_reachableEnvelope_iff_isReachableRight hb).mp hp
  rw [latestArrival_def, arrivalTimes_eq_Icc_of_isRightTurn hb hp]
  exact csSup_Icc (div_sβ_le_div_sα (dMinRight_pos hb hreach) (dMinRight_le_dMaxRight hb hreach)
    hbd.2.2.2.2.2.1 hbd.2.2.2.2.2.2)

/-- Set of positive arrival times at `p` under bilateral admissibility `TurnBounds.chiEither`. -/
def arrivalTimesEither (b : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) : Set ℝ :=
  {t | 0 < t ∧ ∃ r θc s, b.chiEither r θc s ∧ turnTraj r b.θ₀ b.initPos θc s t = p}

/-- Definitional unfolding of `arrivalTimesEither`. -/
theorem arrivalTimesEither_def (b : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) :
    arrivalTimesEither b p =
      {t | 0 < t ∧ ∃ r θc s, b.chiEither r θc s ∧ turnTraj r b.θ₀ b.initPos θc s t = p} := by rfl

/-- Membership characterization for `arrivalTimesEither`. -/
@[simp, grind =]
theorem mem_arrivalTimesEither_iff {b : TurnBounds} {p : EuclideanSpace ℝ (Fin 2)} {t : ℝ} :
    t ∈ arrivalTimesEither b p ↔
      0 < t ∧ ∃ r θc s, b.chiEither r θc s ∧ turnTraj r b.θ₀ b.initPos θc s t = p := by rfl

/-- Earliest arrival time at `p` under bilateral turn bounds. -/
noncomputable def earliestArrivalEither (b : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sInf (arrivalTimesEither b p)

/-- Definitional unfolding of `earliestArrivalEither`. -/
theorem earliestArrivalEither_def (b : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) :
    earliestArrivalEither b p = sInf (arrivalTimesEither b p) := by rfl

/-- Latest arrival time at `p` under bilateral turn bounds. -/
noncomputable def latestArrivalEither (b : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sSup (arrivalTimesEither b p)

/-- Definitional unfolding of `latestArrivalEither`. -/
theorem latestArrivalEither_def (b : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) :
    latestArrivalEither b p = sSup (arrivalTimesEither b p) := by rfl

/-- Exact closed arrival-time interval under bilateral half-plane turn bounds. -/
theorem arrivalTimesEither_eq_Icc {b : TurnBounds} (hb : b.IsEitherTurn)
    (hθα : -Real.pi ≤ b.θα) (hθβ : b.θβ ≤ Real.pi)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ reachableEnvelopeEither b) :
    arrivalTimesEither b p = Set.Icc
      (dMinEither b (toLocalCoords b.initPos b.θ₀ p 0) (toLocalCoords b.initPos b.θ₀ p 1) / b.sβ)
      (dMaxEither b (toLocalCoords b.initPos b.θ₀ p 0) (toLocalCoords b.initPos b.θ₀ p 1) /
        b.sα) := by
  have hbd := (TurnBounds.isEitherTurn_def b).mp hb
  have hsα : 0 < b.sα := hbd.2.2.2.2.2.2.1; have hsαβ : b.sα ≤ b.sβ := hbd.2.2.2.2.2.2.2
  have hreach := (mem_reachableEnvelopeEither_iff_isReachableEither hb).mp hp
  have heq : arrivalTimesEither b p =
      {t : ℝ | 0 < t ∧ ∃ d ∈ eitherReachableLengths b
          (toLocalCoords b.initPos b.θ₀ p 0) (toLocalCoords b.initPos b.θ₀ p 1),
        ∃ s : ℝ → ℝ, Continuous s ∧ (∀ u, s u ∈ Set.Icc b.sα b.sβ) ∧
          distanceTraveled s t = d} := by
    ext t; simp only [mem_arrivalTimesEither_iff, Set.mem_ofPred_eq, mem_eitherReachableLengths_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨ht, r, θc, s, hchi, hpt⟩
      rw [TurnBounds.chiEither_def] at hchi
      have hd := (mul_pos hsα ht).trans_le (mul_le_distanceTraveled hchi.2.1 hchi.2.2 ht.le)
      refine ⟨ht, distanceTraveled s t, ⟨r, θc, ?_, hd,
        (turnTraj_eq_iff_local_planarPoint b r θc s t p).mp hpt⟩, s, hchi.2.1, hchi.2.2, rfl⟩
      rcases hchi.1 with ⟨⟨h1, h2⟩, hr⟩ | ⟨⟨h1, h2⟩, hr⟩ <;> [exact Or.inl ⟨h1, h2, hr⟩;
        exact Or.inr ⟨h1, h2, hr⟩]
    · rintro ⟨ht, d, ⟨r, θc, hdir, _, hpt⟩, s, hcont, hdb, rfl⟩
      refine ⟨ht, r, θc, s, (TurnBounds.chiEither_def _ _ _ _).mpr ⟨?_, hcont, hdb⟩,
        (turnTraj_eq_iff_local_planarPoint b r θc s t p).mpr hpt⟩
      rcases hdir with ⟨h1, h2, hr⟩ | ⟨h1, h2, hr⟩ <;> [exact Or.inl ⟨⟨h1, h2⟩, hr⟩;
        exact Or.inr ⟨⟨h1, h2⟩, hr⟩]
  rw [heq, eitherReachableLengths_eq_Icc hb hθα hθβ hreach]
  exact timing_interval_of_length_Icc (dMinEither_pos hb hθα hθβ hreach)
    (dMinEither_le_dMaxEither hb hθα hθβ hreach) hsα hsαβ

/-- Under bilateral half-plane turn bounds, `earliestArrivalEither` equals `dMinEither` divided by
maximum ground speed. -/
theorem earliestArrivalEither_eq_dMinEither_div {b : TurnBounds} (hb : b.IsEitherTurn)
    (hθα : -Real.pi ≤ b.θα) (hθβ : b.θβ ≤ Real.pi)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ reachableEnvelopeEither b) :
    earliestArrivalEither b p =
      dMinEither b (toLocalCoords b.initPos b.θ₀ p 0) (toLocalCoords b.initPos b.θ₀ p 1) /
        b.sβ := by
  have hbd := (TurnBounds.isEitherTurn_def b).mp hb
  have hreach := (mem_reachableEnvelopeEither_iff_isReachableEither hb).mp hp
  rw [earliestArrivalEither_def, arrivalTimesEither_eq_Icc hb hθα hθβ hp]
  exact csInf_Icc (div_sβ_le_div_sα (dMinEither_pos hb hθα hθβ hreach)
    (dMinEither_le_dMaxEither hb hθα hθβ hreach) hbd.2.2.2.2.2.2.1 hbd.2.2.2.2.2.2.2)

/-- Under bilateral half-plane turn bounds, `latestArrivalEither` equals `dMaxEither` divided by
minimum ground speed. -/
theorem latestArrivalEither_eq_dMaxEither_div {b : TurnBounds} (hb : b.IsEitherTurn)
    (hθα : -Real.pi ≤ b.θα) (hθβ : b.θβ ≤ Real.pi)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ reachableEnvelopeEither b) :
    latestArrivalEither b p =
      dMaxEither b (toLocalCoords b.initPos b.θ₀ p 0) (toLocalCoords b.initPos b.θ₀ p 1) /
        b.sα := by
  have hbd := (TurnBounds.isEitherTurn_def b).mp hb
  have hreach := (mem_reachableEnvelopeEither_iff_isReachableEither hb).mp hp
  rw [latestArrivalEither_def, arrivalTimesEither_eq_Icc hb hθα hθβ hp]
  exact csSup_Icc (div_sβ_le_div_sα (dMinEither_pos hb hθα hθβ hreach)
    (dMinEither_le_dMaxEither hb hθα hθβ hreach) hbd.2.2.2.2.2.2.1 hbd.2.2.2.2.2.2.2)

/-- Strict positivity of `earliestArrival b p` for every reachable point of a one-sided turn. -/
theorem earliestArrival_pos {b : TurnBounds} (hb : b.IsOneSidedTurn)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ reachableEnvelope b) : 0 < earliestArrival b p := by
  rcases hb with hL | hR
  · have hbd := (TurnBounds.isLeftTurn_def b).mp hL
    rw [earliestArrival_eq_dMinLeft_div hL hp]
    exact div_pos (dMinLeft_pos hL ((mem_reachableEnvelope_iff_isReachableLeft hL).mp hp))
      (hbd.2.2.2.2.2.1.trans_le hbd.2.2.2.2.2.2)
  · have hbd := (TurnBounds.isRightTurn_def b).mp hR
    rw [earliestArrival_eq_dMinRight_div hR hp]
    exact div_pos (dMinRight_pos hR ((mem_reachableEnvelope_iff_isReachableRight hR).mp hp))
      (hbd.2.2.2.2.2.1.trans_le hbd.2.2.2.2.2.2)

/-- Ordering `earliestArrival b p ≤ latestArrival b p` for every reachable point of a one-sided
turn. -/
theorem earliestArrival_le_latestArrival {b : TurnBounds} (hb : b.IsOneSidedTurn)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ reachableEnvelope b) :
    earliestArrival b p ≤ latestArrival b p := by
  rcases hb with hL | hR
  · have hbd := (TurnBounds.isLeftTurn_def b).mp hL
    have hreach := (mem_reachableEnvelope_iff_isReachableLeft hL).mp hp
    rw [earliestArrival_eq_dMinLeft_div hL hp, latestArrival_eq_dMaxLeft_div hL hp]
    exact div_sβ_le_div_sα (dMinLeft_pos hL hreach) (dMinLeft_le_dMaxLeft hL hreach)
      hbd.2.2.2.2.2.1 hbd.2.2.2.2.2.2
  · have hbd := (TurnBounds.isRightTurn_def b).mp hR
    have hreach := (mem_reachableEnvelope_iff_isReachableRight hR).mp hp
    rw [earliestArrival_eq_dMinRight_div hR hp, latestArrival_eq_dMaxRight_div hR hp]
    exact div_sβ_le_div_sα (dMinRight_pos hR hreach) (dMinRight_le_dMaxRight hR hreach)
      hbd.2.2.2.2.2.1 hbd.2.2.2.2.2.2

/-- Unified closed-interval characterization of `arrivalTimes b p` for any one-sided turn. -/
theorem arrivalTimes_eq_Icc {b : TurnBounds} (hb : b.IsOneSidedTurn)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ reachableEnvelope b) :
    arrivalTimes b p = Set.Icc (earliestArrival b p) (latestArrival b p) := by
  rcases hb with hL | hR
  · rw [arrivalTimes_eq_Icc_of_isLeftTurn hL hp, earliestArrival_eq_dMinLeft_div hL hp,
      latestArrival_eq_dMaxLeft_div hL hp]
  · rw [arrivalTimes_eq_Icc_of_isRightTurn hR hp, earliestArrival_eq_dMinRight_div hR hp,
      latestArrival_eq_dMaxRight_div hR hp]

/-- Attainment of `earliestArrival b p` as the least element of `arrivalTimes b p`. -/
theorem isLeast_earliestArrival {b : TurnBounds} (hb : b.IsOneSidedTurn)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ reachableEnvelope b) :
    IsLeast (arrivalTimes b p) (earliestArrival b p) := by
  rw [arrivalTimes_eq_Icc hb hp]; exact isLeast_Icc (earliestArrival_le_latestArrival hb hp)

/-- Attainment of `latestArrival b p` as the greatest element of `arrivalTimes b p`. -/
theorem isGreatest_latestArrival {b : TurnBounds} (hb : b.IsOneSidedTurn)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ reachableEnvelope b) :
    IsGreatest (arrivalTimes b p) (latestArrival b p) := by
  rw [arrivalTimes_eq_Icc hb hp]; exact isGreatest_Icc (earliestArrival_le_latestArrival hb hp)

/-! ### Conflict Area, Leading/Lagging Predicates, Pointwise Safety, and Collision Timing -/

/-- Geometric conflict area between ownship `own` and intruder `intr`, defined as the intersection
of their reachable envelopes without timing constraints. -/
def conflictArea (own intr : TurnBounds) : Set (EuclideanSpace ℝ (Fin 2)) :=
  reachableEnvelope own ∩ reachableEnvelope intr

/-- Definitional unfolding of `conflictArea`. -/
theorem conflictArea_def (own intr : TurnBounds) :
    conflictArea own intr = reachableEnvelope own ∩ reachableEnvelope intr := by rfl

/-- Membership characterization for `conflictArea`. -/
@[simp, grind =]
theorem mem_conflictArea_iff {own intr : TurnBounds} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ conflictArea own intr ↔ p ∈ reachableEnvelope own ∧ p ∈ reachableEnvelope intr := by rfl

/-- Predicate stating that the intruder's earliest arrival falls in the ownship's window. -/
def WeIntr (own intr : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  earliestArrival own p ≤ earliestArrival intr p ∧ earliestArrival intr p ≤ latestArrival own p

/-- Definitional unfolding of `WeIntr`. -/
theorem weIntr_def (own intr : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) : WeIntr own intr p ↔
    earliestArrival own p ≤ earliestArrival intr p ∧
      earliestArrival intr p ≤ latestArrival own p := by rfl

/-- Simp characterization of `WeIntr`. -/
@[simp, grind =]
theorem weIntr_iff {own intr : TurnBounds} {p : EuclideanSpace ℝ (Fin 2)} : WeIntr own intr p ↔
    earliestArrival own p ≤ earliestArrival intr p ∧
      earliestArrival intr p ≤ latestArrival own p := by rfl

/-- Predicate stating that the intruder's latest arrival falls in the ownship's window. -/
def WlIntr (own intr : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  earliestArrival own p ≤ latestArrival intr p ∧ latestArrival intr p ≤ latestArrival own p

/-- Definitional unfolding of `WlIntr`. -/
theorem wlIntr_def (own intr : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) : WlIntr own intr p ↔
    earliestArrival own p ≤ latestArrival intr p ∧
      latestArrival intr p ≤ latestArrival own p := by rfl

/-- Simp characterization of `WlIntr`. -/
@[simp, grind =]
theorem wlIntr_iff {own intr : TurnBounds} {p : EuclideanSpace ℝ (Fin 2)} : WlIntr own intr p ↔
    earliestArrival own p ≤ latestArrival intr p ∧
      latestArrival intr p ≤ latestArrival own p := by rfl

/-- Predicate stating that the ownship's earliest arrival falls in the intruder's window. -/
def WeOwn (own intr : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  earliestArrival intr p ≤ earliestArrival own p ∧ earliestArrival own p ≤ latestArrival intr p

/-- Definitional unfolding of `WeOwn`. -/
theorem weOwn_def (own intr : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) : WeOwn own intr p ↔
    earliestArrival intr p ≤ earliestArrival own p ∧
      earliestArrival own p ≤ latestArrival intr p := by rfl

/-- Simp characterization of `WeOwn`. -/
@[simp, grind =]
theorem weOwn_iff {own intr : TurnBounds} {p : EuclideanSpace ℝ (Fin 2)} : WeOwn own intr p ↔
    earliestArrival intr p ≤ earliestArrival own p ∧
      earliestArrival own p ≤ latestArrival intr p := by rfl

/-- Predicate stating that the ownship's latest arrival falls in the intruder's window. -/
def WlOwn (own intr : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  earliestArrival intr p ≤ latestArrival own p ∧ latestArrival own p ≤ latestArrival intr p

/-- Definitional unfolding of `WlOwn`. -/
theorem wlOwn_def (own intr : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) : WlOwn own intr p ↔
    earliestArrival intr p ≤ latestArrival own p ∧
      latestArrival own p ≤ latestArrival intr p := by rfl

/-- Simp characterization of `WlOwn`. -/
@[simp, grind =]
theorem wlOwn_iff {own intr : TurnBounds} {p : EuclideanSpace ℝ (Fin 2)} : WlOwn own intr p ↔
    earliestArrival intr p ≤ latestArrival own p ∧
      latestArrival own p ≤ latestArrival intr p := by rfl

/-- Leading-edge timing overlap predicate `We(p) = WeIntr(p) ∨ WeOwn(p)`. -/
def We (own intr : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  WeIntr own intr p ∨ WeOwn own intr p

/-- Definitional unfolding of `We`. -/
theorem we_def (own intr : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) :
    We own intr p ↔ WeIntr own intr p ∨ WeOwn own intr p := by rfl

/-- Simp characterization of `We`. -/
@[simp, grind =]
theorem we_iff {own intr : TurnBounds} {p : EuclideanSpace ℝ (Fin 2)} :
    We own intr p ↔ WeIntr own intr p ∨ WeOwn own intr p := by rfl

/-- Lagging-edge timing overlap predicate `Wl(p) = WlIntr(p) ∨ WlOwn(p)`. -/
def Wl (own intr : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  WlIntr own intr p ∨ WlOwn own intr p

/-- Definitional unfolding of `Wl`. -/
theorem wl_def (own intr : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) :
    Wl own intr p ↔ WlIntr own intr p ∨ WlOwn own intr p := by rfl

/-- Simp characterization of `Wl`. -/
@[simp, grind =]
theorem wl_iff {own intr : TurnBounds} {p : EuclideanSpace ℝ (Fin 2)} :
    Wl own intr p ↔ WlIntr own intr p ∨ WlOwn own intr p := by rfl

/-- Pointwise timing conflict predicate `W(p)` for ownship `own` and intruder `intr`. -/
def W (own intr : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) : Prop := We own intr p

/-- Definitional unfolding of `W`. -/
theorem w_def (own intr : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) :
    W own intr p ↔ We own intr p := by rfl

/-- Simp characterization of `W`. -/
@[simp, grind =]
theorem w_iff {own intr : TurnBounds} {p : EuclideanSpace ℝ (Fin 2)} :
    W own intr p ↔ We own intr p := by rfl

/-- Simultaneous occupation of point `p` at positive time `t > 0` by admissible trajectories of
both `own` and `intr`. -/
def CollisionAtTime (own intr : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : Prop :=
  0 < t ∧
    (∃ rₒ θcₒ sₒ, own.chi rₒ θcₒ sₒ ∧ turnTraj rₒ own.θ₀ own.initPos θcₒ sₒ t = p) ∧
    (∃ rᵢ θcᵢ sᵢ, intr.chi rᵢ θcᵢ sᵢ ∧ turnTraj rᵢ intr.θ₀ intr.initPos θcᵢ sᵢ t = p)

/-- Definitional unfolding of `CollisionAtTime`. -/
theorem collisionAtTime_def (own intr : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    CollisionAtTime own intr p t ↔ 0 < t ∧
      (∃ rₒ θcₒ sₒ, own.chi rₒ θcₒ sₒ ∧ turnTraj rₒ own.θ₀ own.initPos θcₒ sₒ t = p) ∧
      (∃ rᵢ θcᵢ sᵢ, intr.chi rᵢ θcᵢ sᵢ ∧ turnTraj rᵢ intr.θ₀ intr.initPos θcᵢ sᵢ t = p) := by
  rfl

/-- A collision occurs at `(p, t)` if and only if `t` belongs to both `arrivalTimes own p` and
`arrivalTimes intr p`. -/
@[simp, grind =]
theorem collisionAtTime_iff_mem_arrivalTimes {own intr : TurnBounds}
    {p : EuclideanSpace ℝ (Fin 2)} {t : ℝ} :
    CollisionAtTime own intr p t ↔ t ∈ arrivalTimes own p ∧ t ∈ arrivalTimes intr p := by
  simp only [collisionAtTime_def, mem_arrivalTimes_iff]; tauto

/-- Every collision at `(p, t)` occurs at a strictly positive time `0 < t`. -/
theorem CollisionAtTime.pos {own intr : TurnBounds} {p : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (h : CollisionAtTime own intr p t) : 0 < t := ((collisionAtTime_def _ _ _ _).mp h).1

/-- Every point admitting a collision at some time belongs to `conflictArea own intr`. -/
theorem CollisionAtTime.mem_conflictArea {own intr : TurnBounds}
    {p : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (h : CollisionAtTime own intr p t) :
    p ∈ conflictArea own intr := by
  obtain ⟨ho, hi⟩ := collisionAtTime_iff_mem_arrivalTimes.mp h
  exact ⟨mem_reachableEnvelope_of_mem_arrivalTimes ho,
    mem_reachableEnvelope_of_mem_arrivalTimes hi⟩

/-- Existence of some positive future time `t` at which `own` and `intr` simultaneously occupy
point `p`. -/
def CollisionPossibleAt (own intr : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ t, CollisionAtTime own intr p t

/-- Definitional unfolding of `CollisionPossibleAt`. -/
theorem collisionPossibleAt_def (own intr : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)) :
    CollisionPossibleAt own intr p ↔ ∃ t, CollisionAtTime own intr p t := by rfl

/-- Equivalence of `W own intr p` on the conflict area with nonemptiness of the overlapped
arrival interval `[max(t_e^i, t_e^o), min(t_l^i, t_l^o)]`. -/
theorem w_iff_max_le_min {own intr : TurnBounds} (hown : own.IsOneSidedTurn)
    (hintr : intr.IsOneSidedTurn) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ conflictArea own intr) :
    W own intr p ↔
      max (earliestArrival intr p) (earliestArrival own p) ≤
        min (latestArrival intr p) (latestArrival own p) := by
  have heo := earliestArrival_le_latestArrival hown hp.1
  have hei := earliestArrival_le_latestArrival hintr hp.2
  simp only [w_iff, we_iff, weIntr_iff, weOwn_iff, le_min_iff, max_le_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨⟨hei, h1.trans hei⟩, ⟨h2, heo⟩⟩
    · exact ⟨⟨hei, h2⟩, ⟨h1.trans heo, heo⟩⟩
  · rintro ⟨⟨_, h2⟩, ⟨h1, _⟩⟩
    rcases le_total (earliestArrival own p) (earliestArrival intr p) with hle | hle
    · exact Or.inl ⟨hle, h1⟩
    · exact Or.inr ⟨hle, h2⟩

/-- Leading-lagging equivalence: at every point `p` in `conflictArea own intr`, the leading-edge
overlap predicate `We` and lagging-edge overlap predicate `Wl` coincide. -/
theorem leading_lagging_equiv {own intr : TurnBounds} (hown : own.IsOneSidedTurn)
    (hintr : intr.IsOneSidedTurn) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ conflictArea own intr) : We own intr p ↔ Wl own intr p := by
  have heo := earliestArrival_le_latestArrival hown hp.1
  have hei := earliestArrival_le_latestArrival hintr hp.2
  rw [← w_iff, w_iff_max_le_min hown hintr hp]
  simp only [wl_iff, wlIntr_iff, wlOwn_iff, le_min_iff, max_le_iff]
  constructor
  · rintro ⟨⟨_, h2⟩, ⟨h1, _⟩⟩
    rcases le_total (latestArrival intr p) (latestArrival own p) with hle | hle
    · exact Or.inl ⟨h2, hle⟩
    · exact Or.inr ⟨h1, hle⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨⟨hei, h1⟩, ⟨hei.trans h2, heo⟩⟩
    · exact ⟨⟨hei, heo.trans h2⟩, ⟨h1, heo⟩⟩

/-- Exact set of collision times at any point `p` in the conflict area. -/
theorem collision_timing_set_eq {own intr : TurnBounds} (hown : own.IsOneSidedTurn)
    (hintr : intr.IsOneSidedTurn) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ conflictArea own intr) :
    {t | CollisionAtTime own intr p t} =
      Set.Icc (max (earliestArrival intr p) (earliestArrival own p))
        (min (latestArrival intr p) (latestArrival own p)) := by
  have heq : {t | CollisionAtTime own intr p t} = arrivalTimes own p ∩ arrivalTimes intr p := by
    ext t; exact collisionAtTime_iff_mem_arrivalTimes
  rw [heq, arrivalTimes_eq_Icc hown hp.1, arrivalTimes_eq_Icc hintr hp.2, Set.Icc_inter_Icc,
    max_comm, min_comm]

/-- Pointwise safety characterization on the conflict area: `W own intr p` holds if and only if a
collision at `p` is possible at some positive future time. -/
theorem pointwise_safety {own intr : TurnBounds} (hown : own.IsOneSidedTurn)
    (hintr : intr.IsOneSidedTurn) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ conflictArea own intr) : W own intr p ↔ CollisionPossibleAt own intr p := by
  rw [w_iff_max_le_min hown hintr hp, ← Set.nonempty_Icc, ← collision_timing_set_eq hown hintr hp,
    collisionPossibleAt_def]
  rfl

/-- Unconditional characterization of `CollisionPossibleAt` across the entire plane: a collision
is possible at `p` if and only if `p ∈ conflictArea own intr` and `W own intr p`. -/
theorem collisionPossibleAt_iff {own intr : TurnBounds} (hown : own.IsOneSidedTurn)
    (hintr : intr.IsOneSidedTurn) {p : EuclideanSpace ℝ (Fin 2)} :
    CollisionPossibleAt own intr p ↔ p ∈ conflictArea own intr ∧ W own intr p := by
  refine ⟨fun hcol ↦ ?_, fun ⟨hp, hW⟩ ↦ (pointwise_safety hown hintr hp).mp hW⟩
  obtain ⟨t, ht⟩ := (collisionPossibleAt_def own intr p).mp hcol
  exact ⟨ht.mem_conflictArea, (pointwise_safety hown hintr ht.mem_conflictArea).mpr hcol⟩

/-- Pointwise collision-timing theorem: at every active conflict point `p ∈ conflictArea own intr`
satisfying `W own intr p`, the interval `[max(t_e^i, t_e^o), min(t_l^i, t_l^o)]` is nonempty and
equals the exact set of times at which a collision at `p` can occur. -/
theorem collision_timing {own intr : TurnBounds} (hown : own.IsOneSidedTurn)
    (hintr : intr.IsOneSidedTurn) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ conflictArea own intr) (hW : W own intr p) :
    max (earliestArrival intr p) (earliestArrival own p) ≤
        min (latestArrival intr p) (latestArrival own p) ∧
      ∀ t, CollisionAtTime own intr p t ↔
        t ∈ Set.Icc (max (earliestArrival intr p) (earliestArrival own p))
          (min (latestArrival intr p) (latestArrival own p)) :=
  ⟨(w_iff_max_le_min hown hintr hp).mp hW,
    fun t ↦ Set.ext_iff.mp (collision_timing_set_eq hown hintr hp) t⟩

/-! ### Propagating Position Wave and Encounter-Wide Collision Timing -/

/-- Instantaneous propagating position wave at time `t`, consisting of all points in
`reachableEnvelope b` whose arrival-time window contains `t`. -/
def positionWave (b : TurnBounds) (t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p ∈ reachableEnvelope b | t ∈ Set.Icc (earliestArrival b p) (latestArrival b p)}

/-- Definitional unfolding of `positionWave`. -/
theorem positionWave_def (b : TurnBounds) (t : ℝ) : positionWave b t =
    {p ∈ reachableEnvelope b | t ∈ Set.Icc (earliestArrival b p) (latestArrival b p)} := by rfl

/-- Membership characterization for `positionWave`. -/
@[simp, grind =]
theorem mem_positionWave_iff {b : TurnBounds} {t : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ positionWave b t ↔
      p ∈ reachableEnvelope b ∧ t ∈ Set.Icc (earliestArrival b p) (latestArrival b p) := by rfl

/-- At any positive time `t > 0`, the propagating wave `positionWave b t` of a one-sided turn is
precisely the set of positions occupied at time `t` by admissible trajectories of `b`. -/
theorem mem_positionWave_iff_exists_traj {b : TurnBounds} (hb : b.IsOneSidedTurn) {t : ℝ}
    (ht : 0 < t) {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ positionWave b t ↔ ∃ r θc s, b.chi r θc s ∧ turnTraj r b.θ₀ b.initPos θc s t = p := by
  rw [mem_positionWave_iff]
  refine ⟨fun ⟨hp, ht_icc⟩ ↦ ?_, fun ⟨r, θc, s, hchi, hpt⟩ ↦ ?_⟩
  · rw [← arrivalTimes_eq_Icc hb hp, mem_arrivalTimes_iff] at ht_icc; exact ht_icc.2
  · have hp : p ∈ reachableEnvelope b := mem_reachableEnvelope_iff.mpr ⟨θc, r, s, t, hchi, ht, hpt⟩
    refine ⟨hp, ?_⟩
    rw [← arrivalTimes_eq_Icc hb hp, mem_arrivalTimes_iff]
    exact ⟨ht, r, θc, s, hchi, hpt⟩

/-- The union of instantaneous propagating position waves over all positive future times `t > 0`
equals the reachable envelope `reachableEnvelope b`. -/
theorem biUnion_positionWave_eq_reachableEnvelope {b : TurnBounds} (hb : b.IsOneSidedTurn) :
    (⋃ (t : ℝ) (_ : 0 < t), positionWave b t) = reachableEnvelope b := by
  ext p; simp only [Set.mem_iUnion]
  refine ⟨fun ⟨_, _, hp⟩ ↦ (mem_positionWave_iff.mp hp).1, fun hp ↦ ?_⟩
  obtain ⟨θc, r, s, t, hchi, ht, hpt⟩ := mem_reachableEnvelope_iff.mp hp
  exact ⟨t, ht, (mem_positionWave_iff_exists_traj hb ht).mpr ⟨r, θc, s, hchi, hpt⟩⟩

/-- Active conflict locus consisting of all points `p` in `conflictArea own intr` where timing
overlap `W own intr p` holds. -/
def activeConflictSet (own intr : TurnBounds) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p ∈ conflictArea own intr | W own intr p}

/-- Definitional unfolding of `activeConflictSet`. -/
theorem activeConflictSet_def (own intr : TurnBounds) :
    activeConflictSet own intr = {p ∈ conflictArea own intr | W own intr p} := by rfl

/-- Membership characterization for `activeConflictSet`. -/
@[simp, grind =]
theorem mem_activeConflictSet_iff {own intr : TurnBounds} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ activeConflictSet own intr ↔ p ∈ conflictArea own intr ∧ W own intr p := by rfl

/-- Set of all times `t` at which a collision between `own` and `intr` can occur at some point. -/
def encounterCollisionTimes (own intr : TurnBounds) : Set ℝ :=
  {t | ∃ p, CollisionAtTime own intr p t}

/-- Definitional unfolding of `encounterCollisionTimes`. -/
theorem encounterCollisionTimes_def (own intr : TurnBounds) :
    encounterCollisionTimes own intr = {t | ∃ p, CollisionAtTime own intr p t} := by rfl

/-- Membership characterization for `encounterCollisionTimes`. -/
@[simp, grind =]
theorem mem_encounterCollisionTimes_iff {own intr : TurnBounds} {t : ℝ} :
    t ∈ encounterCollisionTimes own intr ↔ ∃ p, CollisionAtTime own intr p t := by rfl

/-- Decomposition of `encounterCollisionTimes` as the union over `activeConflictSet own intr` of
the pointwise collision-timing intervals. -/
theorem encounterCollisionTimes_eq_biUnion {own intr : TurnBounds} (hown : own.IsOneSidedTurn)
    (hintr : intr.IsOneSidedTurn) :
    encounterCollisionTimes own intr =
      ⋃ p ∈ activeConflictSet own intr,
        Set.Icc (max (earliestArrival intr p) (earliestArrival own p))
          (min (latestArrival intr p) (latestArrival own p)) := by
  ext t; simp only [mem_encounterCollisionTimes_iff, Set.mem_iUnion, mem_activeConflictSet_iff,
    exists_prop]
  refine ⟨fun ⟨p, hcol⟩ ↦ ?_, fun ⟨p, ⟨hp, hW⟩, ht⟩ ↦
    ⟨p, ((collision_timing hown hintr hp hW).2 t).mpr ht⟩⟩
  have hact := (collisionPossibleAt_iff hown hintr).mp ((collisionPossibleAt_def _ _ _).mpr
    ⟨t, hcol⟩)
  exact ⟨p, hact, ((collision_timing hown hintr hact.1 hact.2).2 t).mp hcol⟩

/-- Encounter-wide earliest possible collision time across `activeConflictSet own intr`. -/
noncomputable def encounterEarliestTime (own intr : TurnBounds) : ℝ :=
  sInf ((fun p ↦ max (earliestArrival intr p) (earliestArrival own p)) ''
    activeConflictSet own intr)

/-- Definitional unfolding of `encounterEarliestTime`. -/
theorem encounterEarliestTime_def (own intr : TurnBounds) : encounterEarliestTime own intr =
    sInf ((fun p ↦ max (earliestArrival intr p) (earliestArrival own p)) ''
      activeConflictSet own intr) := by rfl

private lemma leftEndpoint_mem_encounterCollisionTimes {own intr : TurnBounds}
    (hown : own.IsOneSidedTurn) (hintr : intr.IsOneSidedTurn)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ activeConflictSet own intr) :
    max (earliestArrival intr p) (earliestArrival own p) ∈ encounterCollisionTimes own intr := by
  obtain ⟨hpc, hW⟩ := mem_activeConflictSet_iff.mp hp
  rw [encounterCollisionTimes_eq_biUnion hown hintr]
  exact Set.mem_biUnion hp ⟨le_rfl, (w_iff_max_le_min hown hintr hpc).mp hW⟩

private lemma rightEndpoint_mem_encounterCollisionTimes {own intr : TurnBounds}
    (hown : own.IsOneSidedTurn) (hintr : intr.IsOneSidedTurn)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ activeConflictSet own intr) :
    min (latestArrival intr p) (latestArrival own p) ∈ encounterCollisionTimes own intr := by
  obtain ⟨hpc, hW⟩ := mem_activeConflictSet_iff.mp hp
  rw [encounterCollisionTimes_eq_biUnion hown hintr]
  exact Set.mem_biUnion hp ⟨(w_iff_max_le_min hown hintr hpc).mp hW, le_rfl⟩

/-- When `activeConflictSet own intr` is nonempty, `encounterEarliestTime own intr` is the
greatest lower bound of `encounterCollisionTimes own intr`. -/
theorem isGLB_encounterEarliestTime {own intr : TurnBounds} (hown : own.IsOneSidedTurn)
    (hintr : intr.IsOneSidedTurn) (hne : (activeConflictSet own intr).Nonempty) :
    IsGLB (encounterCollisionTimes own intr) (encounterEarliestTime own intr) := by
  set f : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p ↦ max (earliestArrival intr p) (earliestArrival own p)
  have hbdd : BddBelow (f '' activeConflictSet own intr) := ⟨0, by
    rintro _ ⟨p, hp, rfl⟩
    have hpc := (mem_activeConflictSet_iff.mp hp).1
    exact (earliestArrival_pos hown (mem_conflictArea_iff.mp hpc).1).le.trans (le_max_right _ _)⟩
  have hlb_eq : lowerBounds (encounterCollisionTimes own intr) =
      lowerBounds (f '' activeConflictSet own intr) := by
    ext x; simp only [mem_lowerBounds]
    refine ⟨fun hx y hy ↦ ?_, fun hx t ht ↦ ?_⟩
    · rcases hy with ⟨p, hp, rfl⟩
      exact hx (f p) (leftEndpoint_mem_encounterCollisionTimes hown hintr hp)
    · rw [encounterCollisionTimes_eq_biUnion hown hintr] at ht
      obtain ⟨p, hp, ht_icc⟩ := Set.mem_iUnion₂.mp ht
      exact (hx (f p) ⟨p, hp, rfl⟩).trans ht_icc.1
  rw [IsGLB, IsGreatest, hlb_eq, encounterEarliestTime_def]
  exact isGLB_csInf (hne.image f) hbdd

/-- Nonnegativity of `encounterEarliestTime own intr` whenever `activeConflictSet own intr` is
nonempty. -/
theorem encounterEarliestTime_nonneg {own intr : TurnBounds} (hown : own.IsOneSidedTurn)
    (hintr : intr.IsOneSidedTurn) (hne : (activeConflictSet own intr).Nonempty) :
    0 ≤ encounterEarliestTime own intr :=
  (isGLB_encounterEarliestTime hown hintr hne).2 fun _ ht ↦
    (mem_encounterCollisionTimes_iff.mp ht).choose_spec.pos.le

/-- Real-valued encounter-wide latest collision time across `activeConflictSet own intr` when
bounded above. -/
noncomputable def encounterLatestTimeReal (own intr : TurnBounds) : ℝ :=
  sSup ((fun p ↦ min (latestArrival intr p) (latestArrival own p)) ''
    activeConflictSet own intr)

/-- Definitional unfolding of `encounterLatestTimeReal`. -/
theorem encounterLatestTimeReal_def (own intr : TurnBounds) : encounterLatestTimeReal own intr =
    sSup ((fun p ↦ min (latestArrival intr p) (latestArrival own p)) ''
      activeConflictSet own intr) := by rfl

/-- When `activeConflictSet own intr` is nonempty and `encounterCollisionTimes own intr` is
bounded above, `encounterLatestTimeReal own intr` is the least upper bound of
`encounterCollisionTimes own intr`. -/
theorem isLUB_encounterLatestTimeReal {own intr : TurnBounds} (hown : own.IsOneSidedTurn)
    (hintr : intr.IsOneSidedTurn) (hne : (activeConflictSet own intr).Nonempty)
    (hbdd : BddAbove (encounterCollisionTimes own intr)) :
    IsLUB (encounterCollisionTimes own intr) (encounterLatestTimeReal own intr) := by
  set g : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p ↦ min (latestArrival intr p) (latestArrival own p)
  have hsub : g '' activeConflictSet own intr ⊆ encounterCollisionTimes own intr := by
    rintro _ ⟨p, hp, rfl⟩; exact rightEndpoint_mem_encounterCollisionTimes hown hintr hp
  have hub_eq : upperBounds (encounterCollisionTimes own intr) =
      upperBounds (g '' activeConflictSet own intr) := by
    ext x; simp only [mem_upperBounds]
    refine ⟨fun hx y hy ↦ hx y (hsub hy), fun hx t ht ↦ ?_⟩
    rw [encounterCollisionTimes_eq_biUnion hown hintr] at ht
    obtain ⟨p, hp, ht_icc⟩ := Set.mem_iUnion₂.mp ht
    exact ht_icc.2.trans (hx (g p) ⟨p, hp, rfl⟩)
  rw [IsLUB, IsLeast, hub_eq, encounterLatestTimeReal_def]
  exact isLUB_csSup (hne.image g) (hbdd.mono hsub)

/-- Extended-nonnegative-real encounter-wide latest collision time, naturally accommodating
unbounded open-ray conflict regions where `encounterLatestTime = ⊤`. -/
noncomputable def encounterLatestTime (own intr : TurnBounds) : ℝ≥0∞ :=
  ⨆ p ∈ activeConflictSet own intr,
    ENNReal.ofReal (min (latestArrival intr p) (latestArrival own p))

/-- Definitional unfolding of `encounterLatestTime`. -/
theorem encounterLatestTime_def (own intr : TurnBounds) : encounterLatestTime own intr =
    ⨆ p ∈ activeConflictSet own intr,
      ENNReal.ofReal (min (latestArrival intr p) (latestArrival own p)) := by rfl

/-- Whenever `encounterCollisionTimes own intr` is unbounded above, the extended latest collision
time `encounterLatestTime own intr` equals `⊤`. -/
theorem encounterLatestTime_eq_top_of_not_bddAbove {own intr : TurnBounds}
    (hown : own.IsOneSidedTurn) (hintr : intr.IsOneSidedTurn)
    (hunbdd : ¬ BddAbove (encounterCollisionTimes own intr)) :
    encounterLatestTime own intr = ⊤ := by
  by_contra hne_top
  refine hunbdd ⟨(encounterLatestTime own intr).toReal, fun t ht ↦ ?_⟩
  rw [encounterCollisionTimes_eq_biUnion hown hintr] at ht
  obtain ⟨p, hp, ht_icc⟩ := Set.mem_iUnion₂.mp ht
  have hle_sup : ENNReal.ofReal (min (latestArrival intr p) (latestArrival own p)) ≤
      encounterLatestTime own intr := by
    rw [encounterLatestTime_def]
    exact le_iSup₂ (f := fun q _ ↦ ENNReal.ofReal (min (latestArrival intr q)
      (latestArrival own q))) p hp
  exact ht_icc.2.trans ((ENNReal.ofReal_le_iff_le_toReal hne_top).mp hle_sup)

/-- When `activeConflictSet own intr` is nonempty and `encounterCollisionTimes own intr` is
bounded above, `encounterLatestTime own intr` coincides with
`ENNReal.ofReal (encounterLatestTimeReal own intr)`. -/
theorem encounterLatestTime_eq_ofReal_of_bddAbove {own intr : TurnBounds}
    (hown : own.IsOneSidedTurn) (hintr : intr.IsOneSidedTurn)
    (hne : (activeConflictSet own intr).Nonempty)
    (hbdd : BddAbove (encounterCollisionTimes own intr)) :
    encounterLatestTime own intr = ENNReal.ofReal (encounterLatestTimeReal own intr) := by
  have hlub := isLUB_encounterLatestTimeReal hown hintr hne hbdd
  refine le_antisymm ?_ ?_
  · rw [encounterLatestTime_def]
    exact iSup₂_le fun p hp ↦
      ENNReal.ofReal_le_ofReal (hlub.1 (rightEndpoint_mem_encounterCollisionTimes hown hintr hp))
  · obtain ⟨B, hB⟩ := hbdd
    have hle_B : encounterLatestTime own intr ≤ ENNReal.ofReal B := by
      rw [encounterLatestTime_def]
      exact iSup₂_le fun p hp ↦
        ENNReal.ofReal_le_ofReal (hB (rightEndpoint_mem_encounterCollisionTimes hown hintr hp))
    have hne_top : encounterLatestTime own intr ≠ ⊤ := (hle_B.trans_lt ENNReal.ofReal_lt_top).ne
    rw [← ENNReal.ofReal_toReal hne_top, encounterLatestTimeReal_def]
    refine ENNReal.ofReal_le_ofReal (csSup_le (hne.image _) ?_)
    rintro _ ⟨p, hp, rfl⟩
    have hle_sup : ENNReal.ofReal (min (latestArrival intr p) (latestArrival own p)) ≤
        encounterLatestTime own intr := by
      rw [encounterLatestTime_def]
      exact le_iSup₂ (f := fun q _ ↦ ENNReal.ofReal (min (latestArrival intr q)
        (latestArrival own q))) p hp
    exact (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hle_sup

/-! ### Concrete Two-Aircraft Collision Witness -/

/-- Concrete non-vacuity witness: two distinct-origin strict left-turn aircraft whose trajectories
collide at `(1, 2)` at positive time `π / 2 + 1`. -/
theorem collisionTiming_nonempty_witness :
    ∃ (own intr : TurnBounds) (p : EuclideanSpace ℝ (Fin 2)),
      own.initPos ≠ intr.initPos ∧ own.IsLeftTurn ∧ intr.IsLeftTurn ∧
        p ∈ conflictArea own intr ∧ W own intr p ∧ CollisionPossibleAt own intr p := by
  let own : TurnBounds := ⟨0, 0, 0, 1, 2, Real.pi / 4, 3 * Real.pi / 4, 1, 2⟩
  let intr : TurnBounds := ⟨3, 1, Real.pi / 2, 1, 2, Real.pi / 4, 3 * Real.pi / 4, 1, 2⟩
  let p : EuclideanSpace ℝ (Fin 2) := EuclideanGeometry.planarPoint 1 2
  let t : ℝ := Real.pi / 2 + 1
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
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have hgt : (1 : ℝ) * (Real.pi / 2) < t := by dsimp [t]; linarith
  have hcol : CollisionAtTime own intr p t := by
    rw [collisionAtTime_def]
    refine ⟨ht_pos, ⟨1, Real.pi / 2, fun _ ↦ 1, ?_, ?_⟩, ⟨1, Real.pi / 2, fun _ ↦ 1, ?_, ?_⟩⟩
    · rw [TurnBounds.chi_def]
      exact ⟨⟨by dsimp [own]; linarith [Real.pi_pos], by dsimp [own]; linarith [Real.pi_pos]⟩,
        ⟨by norm_num [own], by norm_num [own]⟩, continuous_const,
        fun _ ↦ ⟨by norm_num [own], by norm_num [own]⟩⟩
    · rw [turnTraj_def, distanceTraveled_const, one_mul, turnPath_of_gt hgt]
      ext i; (fin_cases i <;> simp [own, p, t]); norm_num
    · rw [TurnBounds.chi_def]
      exact ⟨⟨by dsimp [intr]; linarith [Real.pi_pos], by dsimp [intr]; linarith [Real.pi_pos]⟩,
        ⟨by norm_num [intr], by norm_num [intr]⟩, continuous_const,
        fun _ ↦ ⟨by norm_num [intr], by norm_num [intr]⟩⟩
    · rw [turnTraj_def, distanceTraveled_const, one_mul, turnPath_of_gt hgt]
      have hsum : Real.pi / 2 + Real.pi / 2 = Real.pi := by ring
      ext i; fin_cases i <;> simp [intr, p, t, hsum] <;> ring
  have hposs : CollisionPossibleAt own intr p := (collisionPossibleAt_def _ _ _).mpr ⟨t, hcol⟩
  obtain ⟨hp, hW⟩ :=
    (collisionPossibleAt_iff hown.isOneSidedTurn hintr.isOneSidedTurn).mp hposs
  exact ⟨own, intr, p, hne, hown, hintr, hp, hW, hposs⟩

end Papers.arxiv_2205_04833
