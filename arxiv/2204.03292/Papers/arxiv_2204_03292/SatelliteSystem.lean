module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thavamani Govindaraj, Jukka-Pekka Humaloja,
   Lassi Paunonen, "Robust Controllers for a Flexible Satellite Model", arXiv:2204.03292,
   https://arxiv.org/abs/2204.03292, DOI: https://doi.org/10.3934/mcrf.2023007. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSemigroup.BoundaryControl
public import Papers.arxiv_2204_03292.BeamCombined
public import TauCeti.Analysis.Semigroups.Generation.LumerPhillips

import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Normed.Operator.Resolvent.NeumannSeries
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generator.Uniqueness

/-!
# Boundary Control Nodes and Coupled Satellite PDE–ODE System

This module assembles the boundary control and observation nodes `leftBeamBCS`, `rightBeamBCS`,
and `beamBCS`, verifies impedance passivity of the beams (Lemma 2.4) and center rigid body,
exposes the Tucsnak–Weiss extrapolation control operators (Remark 2.5), constructs the coupled
flexible satellite PDE–ODE generator `A` (`satelliteA`), input/disturbance/output operators
`(B, B_d, C)`, establishes `0 ∈ ρ(A)`, `m`-dissipativity, density of `D(A)`, contraction
semigroup generation `T(t)` (`satelliteSemigroup`), and verifies impedance passivity of `(A, B, C)`
(Remark 2.6) of Govindaraj, Humaloja, and Paunonen (`arXiv:2204.03292`) under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2204_03292.rightBeamBCS`, `Papers.arxiv_2204_03292.leftBeamBCS`,
  `Papers.arxiv_2204_03292.beamBCS` — Curtain–Zwart / Tucsnak–Weiss boundary control nodes for
  the left, right, and combined solar-panel beams.
* `Papers.arxiv_2204_03292.beamBCS_isImpedancePassive` — Lemma 2.4 (`IsImpedancePassive`).
* `Papers.arxiv_2204_03292.leftBeam_extrapolationControlOp`,
  `Papers.arxiv_2204_03292.rightBeam_extrapolationControlOp`,
  `Papers.arxiv_2204_03292.beam_extrapolationControlOp` — Remark 2.5 extrapolation control
  operators and unique representation identities.
* `Papers.arxiv_2204_03292.rigidBody_isImpedancePassiveStateSpace` — impedance passivity of the
  center rigid body `(A_c, B_c, C_c)`.
* `Papers.arxiv_2204_03292.SatelliteSpace`, `Papers.arxiv_2204_03292.satelliteA`,
  `Papers.arxiv_2204_03292.satelliteB`, `Papers.arxiv_2204_03292.satelliteBd`,
  `Papers.arxiv_2204_03292.satelliteC`, `Papers.arxiv_2204_03292.satelliteSemigroup` — coupled
  satellite state space, operators, `m`-dissipativity, and contraction semigroup.
* `Papers.arxiv_2204_03292.satellite_isImpedancePassiveStateSpace` — Remark 2.6 impedance
  passivity of `(A, B, C)`.

## Source correspondence

* `GovHum22-updated.tex`:
  - Section 2.1, Lemma 2.4, Remark 2.5 — `beamBCS`,
    `beamBCS_isImpedancePassive`, extrapolation representation.
  - Section 2.2 —
    `rigidBody_isImpedancePassiveStateSpace`.
  - Section 2.3 (, Remark 2.6) — `SatelliteSpace`, `satelliteA`,
    `satelliteB`, `satelliteBd`, `satelliteC`, `satelliteSemigroup`,
    `satellite_isImpedancePassiveStateSpace`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory OperatorSemigroup Set TauCeti TauCeti.Semigroups WithLp
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2204_03292

/-! ### 1. Beam Boundary Control Nodes, Lemma 2.4, and Remark 2.5 -/

/-- Boundary control and observation node `(𝒜_r, ℬ_r, 𝒞_r)` of the right solar panel. -/
def rightBeamBCS (p : SatelliteConstants) :
    BoundaryControlNode (RightBeamSpace p) ControlSpace ControlSpace where
  sysOp := rightSysOp p
  bdryOp := rightBdryOp p
  domain_le := rightSysOp_domain_le_rightBdryOp p
  obsOp := rightObsOp p
  semigroup := (rightBeamSemigroup p).toStronglyContinuousSemigroup
  generator_eq := (rightBeamSemigroup_generator p).trans (by rw [rightClampedOp_def])
  rightInverse := rightH p
  rightInverse_mem_domain := rightH_mem_domain p
  sysRightInverse := rightSysRightInverse p
  sysRightInverse_apply := rightSysRightInverse_apply p
  bdryOp_rightInverse := rightBdryOp_rightH p

/-- Boundary control and observation node `(𝒜_l, ℬ_l, 𝒞_l)` of the left solar panel. -/
def leftBeamBCS (p : SatelliteConstants) :
    BoundaryControlNode (LeftBeamSpace p) ControlSpace ControlSpace where
  sysOp := leftSysOp p
  bdryOp := leftBdryOp p
  domain_le := leftSysOp_domain_le_leftBdryOp p
  obsOp := leftObsOp p
  semigroup := (leftBeamSemigroup p).toStronglyContinuousSemigroup
  generator_eq := (leftBeamSemigroup_generator p).trans (by rw [leftClampedOp_def])
  rightInverse := leftH p
  rightInverse_mem_domain := leftH_mem_domain p
  sysRightInverse := leftSysRightInverse p
  sysRightInverse_apply := leftSysRightInverse_apply p
  bdryOp_rightInverse := leftBdryOp_leftH p

/-- Combined two-beam boundary control and observation node `(𝒜_b, ℬ_b, 𝒞_b)`. -/
def beamBCS (p : SatelliteConstants) :
    BoundaryControlNode (BeamSpace p) ControlSpace ControlSpace where
  sysOp := beamSysOp p
  bdryOp := beamBdryOp p
  domain_le := beamSysOp_domain_le_beamBdryOp p
  obsOp := beamObsOp p
  semigroup := (beamSemigroup p).toStronglyContinuousSemigroup
  generator_eq := (beamSemigroup_generator p).trans (by rw [beamClampedOp_def])
  rightInverse := beamH p
  rightInverse_mem_domain := beamH_mem_domain p
  sysRightInverse := beamSysRightInverse p
  sysRightInverse_apply := beamSysRightInverse_apply p
  bdryOp_rightInverse := beamBdryOp_beamH p

@[simp]
theorem rightBeamBCS_clampedOp (p : SatelliteConstants) :
    (rightBeamBCS p).clampedOp = rightClampedOp p := by
  rw [BoundaryControlNode.clampedOp_def, rightClampedOp_def]; rfl

@[simp]
theorem leftBeamBCS_clampedOp (p : SatelliteConstants) :
    (leftBeamBCS p).clampedOp = leftClampedOp p := by
  rw [BoundaryControlNode.clampedOp_def, leftClampedOp_def]; rfl

@[simp]
theorem beamBCS_clampedOp (p : SatelliteConstants) :
    (beamBCS p).clampedOp = beamClampedOp p := by
  rw [BoundaryControlNode.clampedOp_def, beamClampedOp_def]; rfl

theorem rightBeamBCS_sysOp (p : SatelliteConstants) :
    (rightBeamBCS p).sysOp = rightSysOp p := by rfl
theorem rightBeamBCS_bdryOp (p : SatelliteConstants) :
    (rightBeamBCS p).bdryOp = rightBdryOp p := by rfl
theorem rightBeamBCS_semigroup (p : SatelliteConstants) :
    (rightBeamBCS p).semigroup = (rightBeamSemigroup p).toStronglyContinuousSemigroup := by rfl
theorem rightBeamBCS_rightInverse (p : SatelliteConstants) :
    (rightBeamBCS p).rightInverse = rightH p := by rfl
theorem rightBeamBCS_sysRightInverse (p : SatelliteConstants) :
    (rightBeamBCS p).sysRightInverse = rightSysRightInverse p := by rfl
@[simp] theorem rightBeamBCS_mem_sysOp_domain_iff {p : SatelliteConstants} (x : RightBeamSpace p) :
    x ∈ (rightBeamBCS p).sysOp.domain ↔ x ∈ (rightSysOp p).domain := by rfl
@[simp] theorem rightBeamBCS_mem_bdryOp_domain_iff {p : SatelliteConstants} (x : RightBeamSpace p) :
    x ∈ (rightBeamBCS p).bdryOp.domain ↔ x ∈ (rightBdryOp p).domain := by rfl
theorem rightBeamBCS_sysOp_apply {p : SatelliteConstants} (x : (rightBeamBCS p).sysOp.domain) :
    (rightBeamBCS p).sysOp x =
      rightSysOp p ⟨x.1, (rightBeamBCS_mem_sysOp_domain_iff _).mp x.2⟩ := by rfl
theorem rightBeamBCS_obsOp_apply {p : SatelliteConstants} (x : (rightBeamBCS p).sysOp.domain) :
    (rightBeamBCS p).obsOp x =
      rightObsOp p ⟨x.1, (rightBeamBCS_mem_sysOp_domain_iff _).mp x.2⟩ := by rfl
theorem rightBeamBCS_bdryOp_apply {p : SatelliteConstants} (x : (rightBeamBCS p).bdryOp.domain) :
    (rightBeamBCS p).bdryOp x =
      rightBdryOp p ⟨x.1, (rightBeamBCS_mem_bdryOp_domain_iff _).mp x.2⟩ := by rfl

theorem leftBeamBCS_sysOp (p : SatelliteConstants) :
    (leftBeamBCS p).sysOp = leftSysOp p := by rfl
theorem leftBeamBCS_bdryOp (p : SatelliteConstants) :
    (leftBeamBCS p).bdryOp = leftBdryOp p := by rfl
theorem leftBeamBCS_semigroup (p : SatelliteConstants) :
    (leftBeamBCS p).semigroup = (leftBeamSemigroup p).toStronglyContinuousSemigroup := by rfl
theorem leftBeamBCS_rightInverse (p : SatelliteConstants) :
    (leftBeamBCS p).rightInverse = leftH p := by rfl
theorem leftBeamBCS_sysRightInverse (p : SatelliteConstants) :
    (leftBeamBCS p).sysRightInverse = leftSysRightInverse p := by rfl
@[simp] theorem leftBeamBCS_mem_sysOp_domain_iff {p : SatelliteConstants} (x : LeftBeamSpace p) :
    x ∈ (leftBeamBCS p).sysOp.domain ↔ x ∈ (leftSysOp p).domain := by rfl
@[simp] theorem leftBeamBCS_mem_bdryOp_domain_iff {p : SatelliteConstants} (x : LeftBeamSpace p) :
    x ∈ (leftBeamBCS p).bdryOp.domain ↔ x ∈ (leftBdryOp p).domain := by rfl
theorem leftBeamBCS_sysOp_apply {p : SatelliteConstants} (x : (leftBeamBCS p).sysOp.domain) :
    (leftBeamBCS p).sysOp x =
      leftSysOp p ⟨x.1, (leftBeamBCS_mem_sysOp_domain_iff _).mp x.2⟩ := by rfl
theorem leftBeamBCS_obsOp_apply {p : SatelliteConstants} (x : (leftBeamBCS p).sysOp.domain) :
    (leftBeamBCS p).obsOp x =
      leftObsOp p ⟨x.1, (leftBeamBCS_mem_sysOp_domain_iff _).mp x.2⟩ := by rfl
theorem leftBeamBCS_bdryOp_apply {p : SatelliteConstants} (x : (leftBeamBCS p).bdryOp.domain) :
    (leftBeamBCS p).bdryOp x =
      leftBdryOp p ⟨x.1, (leftBeamBCS_mem_bdryOp_domain_iff _).mp x.2⟩ := by rfl

theorem beamBCS_sysOp (p : SatelliteConstants) : (beamBCS p).sysOp = beamSysOp p := by rfl
theorem beamBCS_bdryOp (p : SatelliteConstants) : (beamBCS p).bdryOp = beamBdryOp p := by rfl
theorem beamBCS_semigroup (p : SatelliteConstants) :
    (beamBCS p).semigroup = (beamSemigroup p).toStronglyContinuousSemigroup := by rfl
theorem beamBCS_rightInverse (p : SatelliteConstants) :
    (beamBCS p).rightInverse = beamH p := by rfl
theorem beamBCS_sysRightInverse (p : SatelliteConstants) :
    (beamBCS p).sysRightInverse = beamSysRightInverse p := by rfl
@[simp] theorem beamBCS_mem_sysOp_domain_iff {p : SatelliteConstants} (x : BeamSpace p) :
    x ∈ (beamBCS p).sysOp.domain ↔ x ∈ (beamSysOp p).domain := by rfl
@[simp] theorem beamBCS_mem_bdryOp_domain_iff {p : SatelliteConstants} (x : BeamSpace p) :
    x ∈ (beamBCS p).bdryOp.domain ↔ x ∈ (beamBdryOp p).domain := by rfl
theorem beamBCS_sysOp_apply {p : SatelliteConstants} (x : (beamBCS p).sysOp.domain) :
    (beamBCS p).sysOp x =
      beamSysOp p ⟨x.1, (beamBCS_mem_sysOp_domain_iff _).mp x.2⟩ := by rfl
theorem beamBCS_obsOp_apply {p : SatelliteConstants} (x : (beamBCS p).sysOp.domain) :
    (beamBCS p).obsOp x =
      beamObsOp p ⟨x.1, (beamBCS_mem_sysOp_domain_iff _).mp x.2⟩ := by rfl
theorem beamBCS_bdryOp_apply {p : SatelliteConstants} (x : (beamBCS p).bdryOp.domain) :
    (beamBCS p).bdryOp x =
      beamBdryOp p ⟨x.1, (beamBCS_mem_bdryOp_domain_iff _).mp x.2⟩ := by rfl

/-- Impedance passivity of the right beam boundary control node. -/
theorem rightBeamBCS_isImpedancePassive (p : SatelliteConstants) :
    (rightBeamBCS p).IsImpedancePassive :=
  (rightBeamBCS p).isImpedancePassive_of_inner_le (rightSysOp_inner_le p)

/-- Impedance passivity of the left beam boundary control node. -/
theorem leftBeamBCS_isImpedancePassive (p : SatelliteConstants) :
    (leftBeamBCS p).IsImpedancePassive :=
  (leftBeamBCS p).isImpedancePassive_of_inner_le (leftSysOp_inner_le p)

/-- **Lemma 2.4**: The combined two-beam boundary control and observation node `(𝒜_b, ℬ_b, 𝒞_b)`
is impedance passive. -/
theorem beamBCS_isImpedancePassive (p : SatelliteConstants) :
    (beamBCS p).IsImpedancePassive :=
  (beamBCS p).isImpedancePassive_of_inner_le (beamSysOp_inner_le p)

/-- Extrapolation control operator `B_r ∈ L(ℝ², (X_r)₋₁)` (Remark 2.5 ). -/
def rightBeam_extrapolationControlOp (p : SatelliteConstants) :
    ControlSpace →L[ℝ] ExtrapolationSpace (rightBeamBCS p).semigroup :=
  (rightBeamBCS p).extrapolationControlOp

/-- Extrapolation control operator `B_l ∈ L(ℝ², (X_l)₋₁)` (Remark 2.5 ). -/
def leftBeam_extrapolationControlOp (p : SatelliteConstants) :
    ControlSpace →L[ℝ] ExtrapolationSpace (leftBeamBCS p).semigroup :=
  (leftBeamBCS p).extrapolationControlOp

/-- Extrapolation control operator `B_b ∈ L(ℝ², (X_b)₋₁)` (Remark 2.5 ). -/
def beam_extrapolationControlOp (p : SatelliteConstants) :
    ControlSpace →L[ℝ] ExtrapolationSpace (beamBCS p).semigroup :=
  (beamBCS p).extrapolationControlOp

/-- **Remark 2.5**: Unique representation `ι(𝒜_b x) = (A_b)₋₁ x + B_b ℬ_b x`
on `D(𝒜_b)`. -/
theorem beam_existsUnique_extrapolationControlOp (p : SatelliteConstants) :
    ∃! B : ControlSpace →L[ℝ] ExtrapolationSpace (beamBCS p).semigroup,
      ∀ x : (beamSysOp p).domain,
        ExtrapolationSpace.embed (beamBCS p).semigroup (beamSysOp p x) =
          (beamBCS p).extrapolatedGenCLM (x : BeamSpace p) +
            B (beamBdryOp p ⟨(x : BeamSpace p), beamSysOp_domain_le_beamBdryOp p x.2⟩) :=
  (beamBCS p).existsUnique_extrapolationControlOp

theorem beam_embed_sysOp_eq_add_extrapolationControlOp (p : SatelliteConstants)
    (x : (beamSysOp p).domain) :
    ExtrapolationSpace.embed (beamBCS p).semigroup (beamSysOp p x) =
      (beamBCS p).extrapolatedGenCLM (x : BeamSpace p) +
        beam_extrapolationControlOp p
          (beamBdryOp p ⟨(x : BeamSpace p), beamSysOp_domain_le_beamBdryOp p x.2⟩) :=
  (beamBCS p).embed_sysOp_eq_add_extrapolationControlOp x

/-! ### 2. Rigid-Body Impedance Passivity and Coupled Satellite Space -/

/-- Impedance passivity of the center rigid-body finite-dimensional system `(A_c, B_c, C_c)`. -/
theorem rigidBody_isImpedancePassiveStateSpace (p : SatelliteConstants) :
    IsImpedancePassiveStateSpace
      ((rigidBodyA p).toLinearMap.toPMap ⊤) (rigidBodyB p) (rigidBodyC p) := by
  refine isImpedancePassiveStateSpace_of_dissipative_adjoint ?_ (adjoint_rigidBodyB p)
  rw [isDissipative_iff_real_inner_nonpos]
  intro x
  change ⟪rigidBodyA p x.1, x.1⟫_ℝ ≤ 0
  rw [rigidBodyA_apply, inner_zero_left]

/-- Coupled flexible satellite Hilbert state space `X = X_b × X_c` equipped with the L2 product
energy norm. -/
abbrev SatelliteSpace (p : SatelliteConstants) : Type :=
  WithLp 2 (BeamSpace p × RigidBodySpace p)

theorem satelliteSpace_norm_sq {p : SatelliteConstants} (x : SatelliteSpace p) :
    ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 x

theorem satelliteSpace_inner {p : SatelliteConstants} (x y : SatelliteSpace p) :
    ⟪x, y⟫_ℝ = ⟪x.fst, y.fst⟫_ℝ + ⟪x.snd, y.snd⟫_ℝ := WithLp.prod_inner_apply x y

/-- Domain `D(A) = {(x_b, x_c) ∈ D(𝒜_b) × X_c | ℬ_b x_b = C_c x_c}` of the coupled satellite
generator `A`. -/
def satelliteDomain (p : SatelliteConstants) : Submodule ℝ (SatelliteSpace p) where
  carrier := {x : SatelliteSpace p | ∃ hx : x.fst ∈ (beamSysOp p).domain,
    beamBdryOp p ⟨x.fst, beamSysOp_domain_le_beamBdryOp p hx⟩ = rigidBodyC p x.snd}
  zero_mem' := ⟨(beamSysOp p).domain.zero_mem, by
    change beamBdryOp p 0 = rigidBodyC p 0
    rw [LinearPMap.map_zero, map_zero]⟩
  add_mem' := by
    rintro x y ⟨hx, hbx⟩ ⟨hy, hby⟩
    refine ⟨(beamSysOp p).domain.add_mem hx hy, ?_⟩
    have hsum : (⟨(x + y).fst, beamSysOp_domain_le_beamBdryOp p
          ((beamSysOp p).domain.add_mem hx hy)⟩ : (beamBdryOp p).domain) =
        ⟨x.fst, beamSysOp_domain_le_beamBdryOp p hx⟩ +
          ⟨y.fst, beamSysOp_domain_le_beamBdryOp p hy⟩ := rfl
    change beamBdryOp p _ = rigidBodyC p (x.snd + y.snd)
    rw [hsum, LinearPMap.map_add, map_add, hbx, hby]
  smul_mem' := by
    rintro c x ⟨hx, hbx⟩
    refine ⟨(beamSysOp p).domain.smul_mem c hx, ?_⟩
    have hsm : (⟨(c • x).fst, beamSysOp_domain_le_beamBdryOp p
          ((beamSysOp p).domain.smul_mem c hx)⟩ : (beamBdryOp p).domain) =
        c • ⟨x.fst, beamSysOp_domain_le_beamBdryOp p hx⟩ := rfl
    change beamBdryOp p _ = rigidBodyC p (c • x.snd)
    rw [hsm, LinearPMap.map_smul, map_smul, hbx]

@[simp]
theorem mem_satelliteDomain_iff {p : SatelliteConstants} (x : SatelliteSpace p) :
    x ∈ satelliteDomain p ↔ ∃ hx : x.fst ∈ (beamSysOp p).domain,
      beamBdryOp p ⟨x.fst, beamSysOp_domain_le_beamBdryOp p hx⟩ = rigidBodyC p x.snd := by rfl

/-- Coupled satellite generator `A (x_b, x_c) = (𝒜_b x_b, -B_c 𝒞_b x_b)` on `D(A)`. -/
def satelliteA (p : SatelliteConstants) : SatelliteSpace p →ₗ.[ℝ] SatelliteSpace p where
  domain := satelliteDomain p
  toFun :=
    { toFun := fun x ↦ toLp 2
        (beamSysOp p ⟨x.1.fst, x.2.choose⟩, -(rigidBodyB p (beamObsOp p ⟨x.1.fst, x.2.choose⟩)))
      map_add' := fun x y ↦ by
        apply ofLp_injective 2; apply Prod.ext
        · have hx : (⟨(x + y).1.fst, (x + y).2.choose⟩ : (beamSysOp p).domain) =
              ⟨x.1.fst, x.2.choose⟩ + ⟨y.1.fst, y.2.choose⟩ := rfl
          change beamSysOp p _ = beamSysOp p _ + beamSysOp p _
          rw [hx, LinearPMap.map_add]
        · have hx : (⟨(x + y).1.fst, (x + y).2.choose⟩ : (beamSysOp p).domain) =
              ⟨x.1.fst, x.2.choose⟩ + ⟨y.1.fst, y.2.choose⟩ := rfl
          change -(rigidBodyB p (beamObsOp p _)) = _
          rw [hx, map_add, map_add, neg_add]; rfl
      map_smul' := fun c x ↦ by
        apply ofLp_injective 2; apply Prod.ext
        · have hx : (⟨(c • x).1.fst, (c • x).2.choose⟩ : (beamSysOp p).domain) =
              c • ⟨x.1.fst, x.2.choose⟩ := rfl
          change beamSysOp p _ = c • beamSysOp p _
          rw [hx, LinearPMap.map_smul]
        · have hx : (⟨(c • x).1.fst, (c • x).2.choose⟩ : (beamSysOp p).domain) =
              c • ⟨x.1.fst, x.2.choose⟩ := rfl
          change -(rigidBodyB p (beamObsOp p _)) = c • (-(rigidBodyB p (beamObsOp p _)))
          rw [hx, map_smul, map_smul, smul_neg] }

@[simp]
theorem mem_satelliteA_domain_iff {p : SatelliteConstants} (x : SatelliteSpace p) :
    x ∈ (satelliteA p).domain ↔ ∃ hx : x.fst ∈ (beamSysOp p).domain,
      beamBdryOp p ⟨x.fst, beamSysOp_domain_le_beamBdryOp p hx⟩ = rigidBodyC p x.snd := by rfl

theorem satelliteA_domain_eq (p : SatelliteConstants) :
    (satelliteA p).domain = satelliteDomain p :=
  Submodule.ext mem_satelliteA_domain_iff

@[simp]
theorem satelliteA_apply_fst (p : SatelliteConstants) (x : (satelliteA p).domain) :
    (satelliteA p x).fst = beamSysOp p ⟨x.1.fst, ((mem_satelliteA_domain_iff x.1).mp x.2).1⟩ := by
  rfl

@[simp]
theorem satelliteA_apply_snd (p : SatelliteConstants) (x : (satelliteA p).domain) :
    (satelliteA p x).snd =
      -(rigidBodyB p (beamObsOp p ⟨x.1.fst, ((mem_satelliteA_domain_iff x.1).mp x.2).1⟩)) := by
  rfl

/-- Coupled satellite control input operator `B u = (0, B_c u)` from `\eqref{eq:satellite}`. -/
def satelliteB (p : SatelliteConstants) : ControlSpace →L[ℝ] SatelliteSpace p :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (BeamSpace p) (RigidBodySpace p)).symm :
    BeamSpace p × RigidBodySpace p →L[ℝ] SatelliteSpace p).comp
    ((0 : ControlSpace →L[ℝ] BeamSpace p).prod (rigidBodyB p))

@[simp]
theorem satelliteB_apply_fst (p : SatelliteConstants) (u : ControlSpace) :
    (satelliteB p u).fst = 0 := by rfl

@[simp]
theorem satelliteB_apply_snd (p : SatelliteConstants) (u : ControlSpace) :
    (satelliteB p u).snd = rigidBodyB p u := by rfl

/-- Coupled satellite disturbance input operator
`B_d (w_{d1}, w_{d2}, w_{d3}, w_{d4}) =`
`(((b_{d1} w_{d1}, 0), (b_{d2} w_{d2}, 0)), B_c (w_{d3}, w_{d4}))` from `\eqref{eq:satellite}`. -/
def satelliteBd (p : SatelliteConstants) (b_d1 : LeftIntervalLp) (b_d2 : RightIntervalLp) :
    DisturbanceSpace →L[ℝ] SatelliteSpace p :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ toLp 2
        (toLp 2 (⟨w.ofLp 0 • b_d1, 0⟩, ⟨w.ofLp 1 • b_d2, 0⟩),
          rigidBodyB p (mkControl (w.ofLp 2) (w.ofLp 3)))
      map_add' := fun w₁ w₂ ↦ by
        apply ofLp_injective 2; apply Prod.ext
        · apply ofLp_injective 2; apply Prod.ext <;> apply BeamStateSpace.ext <;>
            simp [add_smul]
        · have hmk : mkControl ((w₁ + w₂).ofLp 2) ((w₁ + w₂).ofLp 3) =
              mkControl (w₁.ofLp 2) (w₁.ofLp 3) + mkControl (w₂.ofLp 2) (w₂.ofLp 3) := by
            apply ofLp_injective 2; ext i; fin_cases i <;> simp
          change rigidBodyB p (mkControl ((w₁ + w₂).ofLp 2) ((w₁ + w₂).ofLp 3)) =
            rigidBodyB p (mkControl (w₁.ofLp 2) (w₁.ofLp 3)) +
            rigidBodyB p (mkControl (w₂.ofLp 2) (w₂.ofLp 3))
          rw [hmk, map_add]
      map_smul' := fun c w ↦ by
        apply ofLp_injective 2; apply Prod.ext
        · apply ofLp_injective 2; apply Prod.ext <;> apply BeamStateSpace.ext <;>
            simp [mul_smul]
        · have hmk : mkControl ((c • w).ofLp 2) ((c • w).ofLp 3) =
              c • mkControl (w.ofLp 2) (w.ofLp 3) := by
            apply ofLp_injective 2; ext i; fin_cases i <;> simp
          change rigidBodyB p (mkControl ((c • w).ofLp 2) ((c • w).ofLp 3)) =
            c • rigidBodyB p (mkControl (w.ofLp 2) (w.ofLp 3))
          rw [hmk, map_smul] }

@[simp]
theorem satelliteBd_apply_fst_fst (p : SatelliteConstants) (b_d1 : LeftIntervalLp)
    (b_d2 : RightIntervalLp) (w : DisturbanceSpace) :
    (satelliteBd p b_d1 b_d2 w).fst.fst = ⟨w.ofLp 0 • b_d1, 0⟩ := by rfl

@[simp]
theorem satelliteBd_apply_fst_snd (p : SatelliteConstants) (b_d1 : LeftIntervalLp)
    (b_d2 : RightIntervalLp) (w : DisturbanceSpace) :
    (satelliteBd p b_d1 b_d2 w).fst.snd = ⟨w.ofLp 1 • b_d2, 0⟩ := by rfl

@[simp]
theorem satelliteBd_apply_snd (p : SatelliteConstants) (b_d1 : LeftIntervalLp)
    (b_d2 : RightIntervalLp) (w : DisturbanceSpace) :
    (satelliteBd p b_d1 b_d2 w).snd = rigidBodyB p (mkControl (w.ofLp 2) (w.ofLp 3)) := by rfl

/-- Coupled satellite velocity output operator `C (x_b, x_c) = C_c x_c` from
`\eqref{eq:satellite}`. -/
def satelliteC (p : SatelliteConstants) : SatelliteSpace p →L[ℝ] ControlSpace :=
  (rigidBodyC p).comp
    ((ContinuousLinearMap.snd ℝ (BeamSpace p) (RigidBodySpace p)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (BeamSpace p) (RigidBodySpace p)).toContinuousLinearMap)

@[simp]
theorem satelliteC_apply (p : SatelliteConstants) (x : SatelliteSpace p) :
    satelliteC p x = rigidBodyC p x.snd := by rfl

/-- Hilbert-space adjoint duality `B* = C` for the coupled satellite system. -/
@[simp]
theorem adjoint_satelliteB (p : SatelliteConstants) :
    ContinuousLinearMap.adjoint (satelliteB p) = satelliteC p := by
  ext x i
  have h : ∀ u : ControlSpace,
      ⟪(ContinuousLinearMap.adjoint (satelliteB p)) x, u⟫_ℝ = ⟪satelliteC p x, u⟫_ℝ := fun u ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, satelliteSpace_inner, satelliteB_apply_fst,
      satelliteB_apply_snd, inner_zero_right, zero_add, rigidBody_inner_B_eq_C, satelliteC_apply]
  have heq : ContinuousLinearMap.adjoint (satelliteB p) x = satelliteC p x := ext_inner_right ℝ h
  rw [heq]

/-! ### 3. `0 ∈ ρ(A)`, `m`-Dissipativity, Contraction Semigroup `T(t)`, and Remark 2.6 -/

/-- Dissipativity of the coupled satellite generator `A` on `D(A)`. -/
theorem isDissipative_satelliteA (p : SatelliteConstants) : IsDissipative (satelliteA p) := by
  rw [isDissipative_iff_real_inner_nonpos]
  intro x
  obtain ⟨hx, hbdry⟩ := (mem_satelliteA_domain_iff x.1).mp x.2
  rw [real_inner_comm, satelliteSpace_inner, satelliteA_apply_fst, satelliteA_apply_snd,
    inner_neg_right, rigidBody_inner_B_eq_C]
  have hle := beamSysOp_inner_le p ⟨x.1.fst, hx⟩
  have hsub : (⟨x.1.fst, beamSysOp_domain_le_beamBdryOp p hx⟩ : (beamBdryOp p).domain) =
      ⟨x.1.fst, beamSysOp_domain_le_beamBdryOp p ((mem_satelliteA_domain_iff x.1).mp x.2).1⟩ :=
    rfl
  rw [hsub, hbdry] at hle
  linarith only [hle]

private lemma rightH2_eq_poly (u : ControlSpace) :
    let g : ℝ → ℝ := fun t ↦ u.ofLp 0 + u.ofLp 1 * t
    have hgcd : ContDiff ℝ 2 g :=
      contDiff_const.add (contDiff_const.mul (contDiff_id : ContDiff ℝ 2 (fun t : ℝ ↦ t)))
    rightH2OfSecondDerivAt0 (u.ofLp 0) (u.ofLp 1) 0 = rightH2OfContDiffOn hgcd.contDiffOn := by
  intro g hgcd
  refine sub_eq_zero.mp (eq_zero_of_secondDerivLp_at0 (by
    rw [map_sub, secondDerivLp_rightH2OfSecondDerivAt0]
    apply Lp.ext
    filter_upwards [secondDerivLp_rightH2OfContDiffOn_ae hgcd.contDiffOn,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)),
      Lp.coeFn_sub (0 : RightIntervalLp)
        (secondDerivLp (rightH2OfContDiffOn hgcd.contDiffOn))] with ξ h1 h2 hs
    have hd2 : iteratedDeriv 2 g ξ = 0 := by
      have hd1 : deriv g = fun _ ↦ u.ofLp 1 := by
        ext t
        have hd := ((hasDerivAt_id' t).const_mul (u.ofLp 1)).const_add (u.ofLp 0)
        simp [g, hd.deriv]
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_const]
    change (0 - secondDerivLp (rightH2OfContDiffOn hgcd.contDiffOn) : RightIntervalLp) ξ =
      (0 : RightIntervalLp) ξ
    rw [hs, Pi.sub_apply, h1, h2, Pi.zero_apply, hd2, sub_zero])
    (by rw [map_sub, valAt0_rightH2OfSecondDerivAt0, valAt0_rightH2OfContDiffOn]; simp [g])
    (by
      rw [map_sub, derivAt0_rightH2OfSecondDerivAt0, derivAt0_rightH2OfContDiffOn hgcd]
      have hd1 : deriv g 0 = u.ofLp 1 := by
        have hd := ((hasDerivAt_id' (0 : ℝ)).const_mul (u.ofLp 1)).const_add (u.ofLp 0)
        simp [g, hd.deriv]
      rw [hd1, sub_self]))

private lemma rightBoundaryInvSolution_mem (p : SatelliteConstants) (f : RightBeamSpace p)
    (u : ControlSpace) :
    let w₁ := rightH2OfSecondDerivAt0 (u.ofLp 0) (u.ofLp 1) (-f.curv)
    let w₂ := rightH2OfSecondDerivAt1 0 0 (f.mom - p.γ • Wkp.value 2 w₁)
    (⟨p.ρa • Wkp.value 2 w₁, (p.EI)⁻¹ • Wkp.value 2 w₂⟩ : RightBeamSpace p) ∈
      (rightSysOp p).domain :=
  (mem_rightSysOp_domain_iff _).mpr (mkRightDom_mem _ _
    (valAt1_rightH2OfSecondDerivAt1 _ _ _) (derivAt1_rightH2OfSecondDerivAt1 _ _ _))

private lemma rightLiftZeroB_eq (p : SatelliteConstants) (u : ControlSpace) :
    let w₁ := rightH2OfSecondDerivAt0 (u.ofLp 0) (u.ofLp 1) 0
    let w₂ := rightH2OfSecondDerivAt1 0 0 (-p.γ • Wkp.value 2 w₁)
    let xr : (rightSysOp p).domain :=
      ⟨⟨p.ρa • Wkp.value 2 w₁, (p.EI)⁻¹ • Wkp.value 2 w₂⟩, by
        refine (mem_rightSysOp_domain_iff _).mpr (mkRightDom_mem _ _
          (valAt1_rightH2OfSecondDerivAt1 _ _ _) (derivAt1_rightH2OfSecondDerivAt1 _ _ _))⟩
    rightObsOp p xr =
      mkControl (p.γ * (u.ofLp 0 + u.ofLp 1 / 2)) (p.γ * (u.ofLp 0 / 2 + u.ofLp 1 / 3)) := by
  intro w₁ w₂ xr
  have hw2_eq : rightCurvH2 ⟨xr.1, (mem_rightSysOp_domain_iff _).mp xr.2⟩ = w₂ :=
    rightCurvH2_eq_of_value (by
      change p.EI • ((p.EI)⁻¹ • Wkp.value 2 w₂) = _
      rw [smul_smul, mul_inv_cancel₀ p.EI_ne_zero, one_smul])
  let phi : ℝ → ℝ := fun ξ ↦ -p.γ * (u.ofLp 0 * (ξ ^ 2 / 2) + u.ofLp 1 * (ξ ^ 3 / 6))
  have hphi_cd : ContDiff ℝ 2 phi := by
    have hp : phi = fun ξ : ℝ ↦
        (-p.γ * u.ofLp 0 / 2) * ξ ^ 2 + (-p.γ * u.ofLp 1 / 6) * ξ ^ 3 := by
      ext ξ; simp only [phi]; ring
    rw [hp]
    exact (contDiff_const.mul (contDiff_id.pow 2)).add (contDiff_const.mul (contDiff_id.pow 3))
  have hphi_d1 : ∀ ξ : ℝ,
      deriv phi ξ = -(p.γ * u.ofLp 0 * ξ + p.γ * u.ofLp 1 * (ξ ^ 2 / 2)) := fun ξ ↦ by
    have hd : HasDerivAt phi (-(p.γ * u.ofLp 0 * ξ + p.γ * u.ofLp 1 * (ξ ^ 2 / 2))) ξ := by
      have h1 : HasDerivAt (fun t : ℝ ↦ u.ofLp 0 * (t ^ 2 / 2) + u.ofLp 1 * (t ^ 3 / 6))
          (u.ofLp 0 * (2 * ξ / 2) + u.ofLp 1 * (3 * ξ ^ 2 / 6)) ξ := by
        convert (((hasDerivAt_pow 2 ξ).div_const 2).const_mul (u.ofLp 0)).add
          (((hasDerivAt_pow 3 ξ).div_const 6).const_mul (u.ofLp 1)) using 1
        simp
      exact (h1.const_mul (-p.γ)).congr_deriv (by ring)
    exact hd.deriv
  have hphi_d2 : ∀ ξ : ℝ,
      iteratedDeriv 2 phi ξ = -(p.γ * (u.ofLp 0 + u.ofLp 1 * ξ)) := fun ξ ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd : HasDerivAt (deriv phi) (-(p.γ * (u.ofLp 0 + u.ofLp 1 * ξ))) ξ := by
      have hfn : deriv phi = fun t : ℝ ↦ -(p.γ * u.ofLp 0 * t + p.γ * u.ofLp 1 * (t ^ 2 / 2)) :=
        funext hphi_d1
      rw [hfn]
      have h1 : HasDerivAt (fun t : ℝ ↦ p.γ * u.ofLp 0 * t + p.γ * u.ofLp 1 * (t ^ 2 / 2))
          (p.γ * u.ofLp 0 * 1 + p.γ * u.ofLp 1 * (2 * ξ / 2)) ξ := by
        convert ((hasDerivAt_id' ξ).const_mul (p.γ * u.ofLp 0)).add
          (((hasDerivAt_pow 2 ξ).div_const 2).const_mul (p.γ * u.ofLp 1)) using 1
        simp
      exact h1.neg.congr_deriv (by ring)
    exact hd.deriv
  let psi : ℝ → ℝ := fun ξ ↦ phi ξ - deriv phi 1 * (ξ - 1) - phi 1
  have hpsi_cd : ContDiff ℝ 2 psi :=
    (hphi_cd.sub (contDiff_const.mul (contDiff_id.sub contDiff_const))).sub contDiff_const
  have hpsi_d1 : ∀ ξ : ℝ, deriv psi ξ = deriv phi ξ - deriv phi 1 := fun ξ ↦ by
    have hd : HasDerivAt psi (deriv phi ξ - deriv phi 1) ξ := by
      have h1 := ((hphi_cd.differentiable (by norm_num)).differentiableAt.hasDerivAt).sub
        (((hasDerivAt_id' ξ).sub_const 1).const_mul (deriv phi 1))
      exact (h1.sub_const (phi 1)).congr_deriv (by ring)
    exact hd.deriv
  have hpsi_d2 : ∀ ξ : ℝ, iteratedDeriv 2 psi ξ = -(p.γ * (u.ofLp 0 + u.ofLp 1 * ξ)) := fun ξ ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hfn : deriv psi = fun t : ℝ ↦ deriv phi t - deriv phi 1 := funext hpsi_d1
    rw [hfn]
    have hd : HasDerivAt (fun t : ℝ ↦ deriv phi t - deriv phi 1)
        (-(p.γ * (u.ofLp 0 + u.ofLp 1 * ξ))) ξ := by
      have hfn' : deriv phi = fun t : ℝ ↦ -(p.γ * u.ofLp 0 * t + p.γ * u.ofLp 1 * (t ^ 2 / 2)) :=
        funext hphi_d1
      have h1 : HasDerivAt (deriv phi) (-(p.γ * (u.ofLp 0 + u.ofLp 1 * ξ))) ξ := by
        rw [hfn']
        have ha : HasDerivAt (fun t : ℝ ↦ p.γ * u.ofLp 0 * t + p.γ * u.ofLp 1 * (t ^ 2 / 2))
            (p.γ * (u.ofLp 0 + u.ofLp 1 * ξ)) ξ := by
          convert ((hasDerivAt_id' ξ).const_mul (p.γ * u.ofLp 0)).add
            (((hasDerivAt_pow 2 ξ).div_const 2).const_mul (p.γ * u.ofLp 1)) using 1
          simp; ring
        exact ha.neg
      simpa using h1.sub_const (deriv phi 1)
    exact hd.deriv
  have hw2_eq_psi : w₂ = rightH2OfContDiffOn hpsi_cd.contDiffOn := by
    refine sub_eq_zero.mp (eq_zero_of_secondDerivLp_at1 (by
      rw [map_sub, secondDerivLp_rightH2OfSecondDerivAt1, sub_eq_zero]
      have hw1_ae : (Wkp.value 2 w₁ : RightIntervalLp) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
          fun ξ : ℝ ↦ u.ofLp 0 + u.ofLp 1 * ξ := by
        have hw1_eq : w₁ = rightH2OfSecondDerivAt0 (u.ofLp 0) (u.ofLp 1) 0 := rfl
        rw [hw1_eq, rightH2_eq_poly u]
        exact value_rightH2OfContDiffOn_ae _
      apply Lp.ext
      filter_upwards [Lp.coeFn_smul (-p.γ) (Wkp.value 2 w₁ : RightIntervalLp), hw1_ae,
        secondDerivLp_rightH2OfContDiffOn_ae hpsi_cd.contDiffOn] with ξ hsm h1 h2
      rw [hsm, Pi.smul_apply, smul_eq_mul, h1, h2, hpsi_d2]; ring)
      (by rw [map_sub, valAt1_rightH2OfSecondDerivAt1, valAt1_rightH2OfContDiffOn]; simp [psi])
      (by rw [map_sub, derivAt1_rightH2OfSecondDerivAt1, derivAt1_rightH2OfContDiffOn hpsi_cd,
        hpsi_d1 1, sub_self, sub_self]))
  rw [rightObsOp_apply, hw2_eq, hw2_eq_psi, derivAt0_rightH2OfContDiffOn hpsi_cd,
    valAt0_rightH2OfContDiffOn, hpsi_d1 0, hphi_d1 0, hphi_d1 1]
  have hpsi0 : psi 0 = -p.γ * (u.ofLp 0 / 2 + u.ofLp 1 / 3) := by
    simp only [psi, phi, hphi_d1 1]; ring
  apply ofLp_injective 2; ext i; fin_cases i
  · simp only [Fin.zero_eta, mkControl_zero]; ring
  · simp only [Fin.mk_one, mkControl_one, hpsi0]; ring

private def rightLiftMap (p : SatelliteConstants) :
    RightBeamSpace p × ControlSpace →ₗ[ℝ] RightBeamSpace p where
  toFun fu :=
    let w₁ := rightH2OfSecondDerivAt0 (fu.2.ofLp 0) (fu.2.ofLp 1) (-fu.1.curv)
    let w₂ := rightH2OfSecondDerivAt1 0 0 (fu.1.mom - p.γ • Wkp.value 2 w₁)
    ⟨p.ρa • Wkp.value 2 w₁, (p.EI)⁻¹ • Wkp.value 2 w₂⟩
  map_add' fu gv := by
    have hsum1 : rightH2OfSecondDerivAt0 ((fu.2 + gv.2).ofLp 0) ((fu.2 + gv.2).ofLp 1)
          (-(fu.1 + gv.1).curv) =
        rightH2OfSecondDerivAt0 (fu.2.ofLp 0) (fu.2.ofLp 1) (-fu.1.curv) +
        rightH2OfSecondDerivAt0 (gv.2.ofLp 0) (gv.2.ofLp 1) (-gv.1.curv) := by
      refine sub_eq_zero.mp (eq_zero_of_secondDerivLp_at0 (by
        rw [map_sub, map_add, secondDerivLp_rightH2OfSecondDerivAt0,
          secondDerivLp_rightH2OfSecondDerivAt0, secondDerivLp_rightH2OfSecondDerivAt0,
          BeamStateSpace.add_curv, neg_add, sub_self])
        (by rw [map_sub, map_add, valAt0_rightH2OfSecondDerivAt0, valAt0_rightH2OfSecondDerivAt0,
          valAt0_rightH2OfSecondDerivAt0]; simp)
        (by rw [map_sub, map_add, derivAt0_rightH2OfSecondDerivAt0,
          derivAt0_rightH2OfSecondDerivAt0, derivAt0_rightH2OfSecondDerivAt0]; simp))
    have hsum2 : rightH2OfSecondDerivAt1 0 0 ((fu.1 + gv.1).mom - p.γ • Wkp.value 2
          (rightH2OfSecondDerivAt0 ((fu.2 + gv.2).ofLp 0) ((fu.2 + gv.2).ofLp 1)
            (-(fu.1 + gv.1).curv))) =
        rightH2OfSecondDerivAt1 0 0 (fu.1.mom - p.γ • Wkp.value 2
          (rightH2OfSecondDerivAt0 (fu.2.ofLp 0) (fu.2.ofLp 1) (-fu.1.curv))) +
        rightH2OfSecondDerivAt1 0 0 (gv.1.mom - p.γ • Wkp.value 2
          (rightH2OfSecondDerivAt0 (gv.2.ofLp 0) (gv.2.ofLp 1) (-gv.1.curv))) := by
      refine sub_eq_zero.mp (eq_zero_of_secondDerivLp_at1 (by
        rw [map_sub, map_add, secondDerivLp_rightH2OfSecondDerivAt1,
          secondDerivLp_rightH2OfSecondDerivAt1, secondDerivLp_rightH2OfSecondDerivAt1, hsum1,
          ← Wkp.valueL_apply, map_add, Wkp.valueL_apply, Wkp.valueL_apply, smul_add,
          BeamStateSpace.add_mom]
        abel)
        (by rw [map_sub, map_add, valAt1_rightH2OfSecondDerivAt1, valAt1_rightH2OfSecondDerivAt1,
          valAt1_rightH2OfSecondDerivAt1, add_zero, sub_self])
        (by rw [map_sub, map_add, derivAt1_rightH2OfSecondDerivAt1,
          derivAt1_rightH2OfSecondDerivAt1, derivAt1_rightH2OfSecondDerivAt1, add_zero, sub_self]))
    apply BeamStateSpace.ext <;> dsimp only
    · change p.ρa • Wkp.value 2 (rightH2OfSecondDerivAt0 ((fu.2 + gv.2).ofLp 0)
          ((fu.2 + gv.2).ofLp 1) (-(fu.1 + gv.1).curv)) =
        p.ρa • Wkp.value 2 (rightH2OfSecondDerivAt0 (fu.2.ofLp 0) (fu.2.ofLp 1) (-fu.1.curv)) +
        p.ρa • Wkp.value 2 (rightH2OfSecondDerivAt0 (gv.2.ofLp 0) (gv.2.ofLp 1) (-gv.1.curv))
      rw [hsum1, ← Wkp.valueL_apply, map_add, Wkp.valueL_apply, Wkp.valueL_apply, smul_add]
    · change (p.EI)⁻¹ • Wkp.value 2 (rightH2OfSecondDerivAt1 0 0 ((fu.1 + gv.1).mom -
          p.γ • Wkp.value 2 (rightH2OfSecondDerivAt0 ((fu.2 + gv.2).ofLp 0)
            ((fu.2 + gv.2).ofLp 1) (-(fu.1 + gv.1).curv)))) =
        (p.EI)⁻¹ • Wkp.value 2 (rightH2OfSecondDerivAt1 0 0 (fu.1.mom - p.γ • Wkp.value 2
          (rightH2OfSecondDerivAt0 (fu.2.ofLp 0) (fu.2.ofLp 1) (-fu.1.curv)))) +
        (p.EI)⁻¹ • Wkp.value 2 (rightH2OfSecondDerivAt1 0 0 (gv.1.mom - p.γ • Wkp.value 2
          (rightH2OfSecondDerivAt0 (gv.2.ofLp 0) (gv.2.ofLp 1) (-gv.1.curv))))
      rw [hsum2, ← Wkp.valueL_apply, map_add, Wkp.valueL_apply, Wkp.valueL_apply, smul_add]
  map_smul' c fu := by
    have hsm1 : rightH2OfSecondDerivAt0 ((c • fu.2).ofLp 0) ((c • fu.2).ofLp 1)
          (-(c • fu.1).curv) =
        c • rightH2OfSecondDerivAt0 (fu.2.ofLp 0) (fu.2.ofLp 1) (-fu.1.curv) := by
      refine sub_eq_zero.mp (eq_zero_of_secondDerivLp_at0 (by
        rw [map_sub, map_smul, secondDerivLp_rightH2OfSecondDerivAt0,
          secondDerivLp_rightH2OfSecondDerivAt0, BeamStateSpace.smul_curv, smul_neg, sub_self])
        (by rw [map_sub, map_smul, valAt0_rightH2OfSecondDerivAt0,
          valAt0_rightH2OfSecondDerivAt0]; simp)
        (by rw [map_sub, map_smul, derivAt0_rightH2OfSecondDerivAt0,
          derivAt0_rightH2OfSecondDerivAt0]; simp))
    have hsm2 : rightH2OfSecondDerivAt1 0 0 ((c • fu.1).mom - p.γ • Wkp.value 2
          (rightH2OfSecondDerivAt0 ((c • fu.2).ofLp 0) ((c • fu.2).ofLp 1)
            (-(c • fu.1).curv))) =
        c • rightH2OfSecondDerivAt1 0 0 (fu.1.mom - p.γ • Wkp.value 2
          (rightH2OfSecondDerivAt0 (fu.2.ofLp 0) (fu.2.ofLp 1) (-fu.1.curv))) := by
      refine sub_eq_zero.mp (eq_zero_of_secondDerivLp_at1 (by
        rw [map_sub, map_smul, secondDerivLp_rightH2OfSecondDerivAt1,
          secondDerivLp_rightH2OfSecondDerivAt1, hsm1, ← Wkp.valueL_apply, map_smul,
          Wkp.valueL_apply, smul_comm p.γ c, BeamStateSpace.smul_mom, ← smul_sub, sub_self])
        (by rw [map_sub, map_smul, valAt1_rightH2OfSecondDerivAt1, valAt1_rightH2OfSecondDerivAt1,
          smul_zero, sub_self])
        (by rw [map_sub, map_smul, derivAt1_rightH2OfSecondDerivAt1,
          derivAt1_rightH2OfSecondDerivAt1, smul_zero, sub_self]))
    apply BeamStateSpace.ext <;> dsimp only
    · rw [BeamStateSpace.smul_mom, show (c • fu).2 = c • fu.2 from rfl,
        show (c • fu).1 = c • fu.1 from rfl, hsm1, ← Wkp.valueL_apply, map_smul,
        Wkp.valueL_apply, smul_comm]; rfl
    · rw [BeamStateSpace.smul_curv, show (c • fu).2 = c • fu.2 from rfl,
        show (c • fu).1 = c • fu.1 from rfl, hsm2, ← Wkp.valueL_apply, map_smul,
        Wkp.valueL_apply, smul_comm]; rfl

private lemma rightLiftMap_split (p : SatelliteConstants) (f : RightBeamSpace p)
    (u : ControlSpace) :
    rightLiftMap p (f, u) = rightLiftMap p (f, 0) + rightLiftMap p (0, u) := by
  have hp : (f, u) = (f, (0 : ControlSpace)) + ((0 : RightBeamSpace p), u) := by ext <;> simp
  rw [hp, map_add]

private lemma rightLiftMap_mem (p : SatelliteConstants) (f : RightBeamSpace p)
    (u : ControlSpace) :
    rightLiftMap p (f, u) ∈ (rightSysOp p).domain :=
  rightBoundaryInvSolution_mem p f u

private lemma rightLiftMap_bdry (p : SatelliteConstants) (f : RightBeamSpace p)
    (u : ControlSpace) :
    rightBdryOp p ⟨rightLiftMap p (f, u),
      rightSysOp_domain_le_rightBdryOp p (rightLiftMap_mem p f u)⟩ = u := by
  have hw1 : rightMomH2 ⟨rightLiftMap p (f, u),
      (mem_rightSysOp_domain_iff _).mp (rightLiftMap_mem p f u)⟩ =
      rightH2OfSecondDerivAt0 (u.ofLp 0) (u.ofLp 1) (-f.curv) :=
    rightMomH2_eq_of_value (by
      change (p.ρa)⁻¹ • (p.ρa • _) = _
      rw [smul_smul, inv_mul_cancel₀ p.ρa_ne_zero, one_smul])
  rw [rightBdryOp_apply, hw1, valAt0_rightH2OfSecondDerivAt0, derivAt0_rightH2OfSecondDerivAt0,
    mkControl_eta]

private lemma neg_rightSysOp_rightLiftMap (p : SatelliteConstants) (f : RightBeamSpace p)
    (u : ControlSpace) :
    -rightSysOp p ⟨rightLiftMap p (f, u), rightLiftMap_mem p f u⟩ = f := by
  let w₁ := rightH2OfSecondDerivAt0 (u.ofLp 0) (u.ofLp 1) (-f.curv)
  let w₂ := rightH2OfSecondDerivAt1 0 0 (f.mom - p.γ • Wkp.value 2 w₁)
  have hw1 : rightMomH2 ⟨rightLiftMap p (f, u),
      (mem_rightSysOp_domain_iff _).mp (rightLiftMap_mem p f u)⟩ = w₁ :=
    rightMomH2_eq_of_value (by
      change (p.ρa)⁻¹ • (p.ρa • _) = _
      rw [smul_smul, inv_mul_cancel₀ p.ρa_ne_zero, one_smul])
  have hw2 : rightCurvH2 ⟨rightLiftMap p (f, u),
      (mem_rightSysOp_domain_iff _).mp (rightLiftMap_mem p f u)⟩ = w₂ :=
    rightCurvH2_eq_of_value (by
      change p.EI • ((p.EI)⁻¹ • _) = _
      rw [smul_smul, mul_inv_cancel₀ p.EI_ne_zero, one_smul])
  apply BeamStateSpace.ext
  · rw [BeamStateSpace.neg_mom, rightSysOp_apply_mom, hw2]
    change -((-p.γ) • ((p.ρa)⁻¹ • (p.ρa • Wkp.value 2 w₁)) -
      secondDerivLp (rightH2OfSecondDerivAt1 0 0 (f.mom - p.γ • Wkp.value 2 w₁))) = f.mom
    rw [smul_smul (p.ρa)⁻¹ p.ρa, inv_mul_cancel₀ p.ρa_ne_zero, one_smul,
      secondDerivLp_rightH2OfSecondDerivAt1, neg_smul, neg_sub, sub_neg_eq_add, sub_add_cancel]
  · rw [BeamStateSpace.neg_curv, rightSysOp_apply_curv, hw1]
    change -(secondDerivLp (rightH2OfSecondDerivAt0 (u.ofLp 0) (u.ofLp 1) (-f.curv))) = f.curv
    rw [secondDerivLp_rightH2OfSecondDerivAt0, neg_neg]

private lemma rightLiftMap_zero_hom_eq (p : SatelliteConstants) (f : RightBeamSpace p) :
    rightLiftMap p (f, 0) = LinearPMap.resolvent (rightClampedOp p) (0 : ℝ) f := by
  have hmem : rightLiftMap p (f, 0) ∈ (rightClampedOp p).domain :=
    (mem_rightClampedOp_domain_iff _).mpr
      ⟨rightLiftMap_mem p f 0, rightLiftMap_bdry p f 0⟩
  have heq : (0 : ℝ) • rightLiftMap p (f, 0) -
      rightClampedOp p ⟨rightLiftMap p (f, 0), hmem⟩ = f := by
    rw [zero_smul, zero_sub, rightClampedOp_apply]
    exact neg_rightSysOp_rightLiftMap p f 0
  have hres := LinearPMap.resolvent_smul_sub_apply (zero_mem_resolventSet_rightClampedOp p)
    ⟨rightLiftMap p (f, 0), hmem⟩
  change LinearPMap.resolvent (rightClampedOp p) (0 : ℝ) _ = _ at hres
  rw [heq] at hres
  exact hres.symm

private lemma rightLiftMap_zero_u_eq (p : SatelliteConstants) (u : ControlSpace) :
    rightLiftMap p (0, u) =
      rightH p u + LinearPMap.resolvent (rightClampedOp p) (0 : ℝ) (rightSysRightInverse p u) := by
  have hmemH := rightH_mem_domain p u
  have hmemR := LinearPMap.resolvent_mem_domain (zero_mem_resolventSet_rightClampedOp p)
    (rightSysRightInverse p u)
  obtain ⟨hR_sys, hR_bdry⟩ := (mem_rightClampedOp_domain_iff _).mp hmemR
  have hmemSum : rightH p u + LinearPMap.resolvent (rightClampedOp p) (0 : ℝ)
      (rightSysRightInverse p u) ∈ (rightSysOp p).domain :=
    (rightSysOp p).domain.add_mem hmemH hR_sys
  have hbdrySum : rightBdryOp p ⟨rightH p u + LinearPMap.resolvent (rightClampedOp p) (0 : ℝ)
      (rightSysRightInverse p u), rightSysOp_domain_le_rightBdryOp p hmemSum⟩ = u := by
    have hsum : (⟨rightH p u + LinearPMap.resolvent (rightClampedOp p) (0 : ℝ)
          (rightSysRightInverse p u), rightSysOp_domain_le_rightBdryOp p hmemSum⟩ :
          (rightBdryOp p).domain) =
        ⟨rightH p u, rightSysOp_domain_le_rightBdryOp p hmemH⟩ +
        ⟨LinearPMap.resolvent (rightClampedOp p) (0 : ℝ) (rightSysRightInverse p u),
          rightSysOp_domain_le_rightBdryOp p hR_sys⟩ := rfl
    rw [hsum, LinearPMap.map_add, rightBdryOp_rightH, hR_bdry, add_zero]
  have hsysSum : rightSysOp p ⟨rightH p u + LinearPMap.resolvent (rightClampedOp p) (0 : ℝ)
      (rightSysRightInverse p u), hmemSum⟩ = 0 := by
    have hsum : (⟨rightH p u + LinearPMap.resolvent (rightClampedOp p) (0 : ℝ)
          (rightSysRightInverse p u), hmemSum⟩ : (rightSysOp p).domain) =
        ⟨rightH p u, hmemH⟩ + ⟨LinearPMap.resolvent (rightClampedOp p) (0 : ℝ)
          (rightSysRightInverse p u), hR_sys⟩ := rfl
    rw [hsum, LinearPMap.map_add, ← rightSysRightInverse_apply,
      ← rightClampedOp_apply ⟨_, hmemR⟩]
    have hres := LinearPMap.apply_resolvent (zero_mem_resolventSet_rightClampedOp p)
      (rightSysRightInverse p u)
    rw [zero_smul, zero_sub] at hres
    have hres' : rightClampedOp p ⟨LinearPMap.resolvent (rightClampedOp p) (0 : ℝ)
        (rightSysRightInverse p u), hmemR⟩ = -rightSysRightInverse p u := by
      exact hres
    rw [hres', add_neg_cancel]
  have hdiff_mem : rightLiftMap p (0, u) - (rightH p u +
      LinearPMap.resolvent (rightClampedOp p) (0 : ℝ) (rightSysRightInverse p u)) ∈
      (rightClampedOp p).domain := by
    refine (mem_rightClampedOp_domain_iff _).mpr
      ⟨(rightSysOp p).domain.sub_mem (rightLiftMap_mem p 0 u) hmemSum, ?_⟩
    have hsub : (⟨rightLiftMap p (0, u) - _, rightSysOp_domain_le_rightBdryOp p
          ((rightSysOp p).domain.sub_mem (rightLiftMap_mem p 0 u) hmemSum)⟩ :
          (rightBdryOp p).domain) =
        ⟨rightLiftMap p (0, u), rightSysOp_domain_le_rightBdryOp p (rightLiftMap_mem p 0 u)⟩ -
        ⟨_, rightSysOp_domain_le_rightBdryOp p hmemSum⟩ := rfl
    rw [hsub, LinearPMap.map_sub, rightLiftMap_bdry, hbdrySum, sub_self]
  have hzero : rightClampedOp p ⟨_, hdiff_mem⟩ = (0 : ℝ) • (rightLiftMap p (0, u) -
      (rightH p u + LinearPMap.resolvent (rightClampedOp p) (0 : ℝ)
        (rightSysRightInverse p u))) := by
    rw [zero_smul, rightClampedOp_apply]
    have hsub : (⟨rightLiftMap p (0, u) - _, ((mem_rightClampedOp_domain_iff _).mp hdiff_mem).1⟩ :
          (rightSysOp p).domain) =
        ⟨rightLiftMap p (0, u), rightLiftMap_mem p 0 u⟩ - ⟨_, hmemSum⟩ := rfl
    rw [hsub, LinearPMap.map_sub, hsysSum, sub_zero]
    have hneg := neg_rightSysOp_rightLiftMap p 0 u
    exact neg_eq_zero.mp hneg
  exact sub_eq_zero.mp (congrArg Subtype.val
    (LinearPMap.eq_zero_of_apply_eq_smul (zero_mem_resolventSet_rightClampedOp p)
      ⟨_, hdiff_mem⟩ hzero))

private def rightLiftCLM (p : SatelliteConstants) :
    RightBeamSpace p × ControlSpace →L[ℝ] RightBeamSpace p :=
  ((LinearPMap.resolvent (rightClampedOp p) (0 : ℝ)).comp
      (ContinuousLinearMap.fst ℝ (RightBeamSpace p) ControlSpace)) +
    ((rightH p + (LinearPMap.resolvent (rightClampedOp p) (0 : ℝ)).comp
      (rightSysRightInverse p)).comp
      (ContinuousLinearMap.snd ℝ (RightBeamSpace p) ControlSpace))

private lemma rightLiftCLM_apply (p : SatelliteConstants) (f : RightBeamSpace p)
    (u : ControlSpace) :
    rightLiftCLM p (f, u) = rightLiftMap p (f, u) := by
  rw [rightLiftMap_split, rightLiftMap_zero_hom_eq, rightLiftMap_zero_u_eq]; rfl

private lemma norm_rightObsOp_le_of_curv_mem (p : SatelliteConstants)
    (x : (rightSysOp p).domain) (hx0 : x.1.curv = 0) : rightObsOp p x = 0 := by
  have hw2 : rightCurvH2 ⟨x.1, (mem_rightSysOp_domain_iff _).mp x.2⟩ = 0 :=
    rightCurvH2_eq_of_value (by rw [hx0, smul_zero, ← Wkp.valueL_apply, map_zero])
  rw [rightObsOp_apply, hw2, map_zero, map_zero, neg_zero]
  apply ofLp_injective 2; ext i; fin_cases i <;> simp

private lemma valAt0_and_derivAt0_rightH2OfSecondDerivAt1 (h : RightIntervalLp) :
    derivAt0 (rightH2OfSecondDerivAt1 0 0 h) = -(∫ t in (0 : ℝ)..1, h t) ∧
      valAt0 (rightH2OfSecondDerivAt1 0 0 h) = ∫ t in (0 : ℝ)..1, t * h t := by
  let w₂ := rightH2OfSecondDerivAt1 0 0 h
  have hd1 : derivAt1 w₂ = 0 := derivAt1_rightH2OfSecondDerivAt1 0 0 h
  have hv1 : valAt1 w₂ = 0 := valAt1_rightH2OfSecondDerivAt1 0 0 h
  have hd_sub := derivAt1_sub_derivAt0 w₂
  rw [hd1, zero_sub, secondDerivLp_rightH2OfSecondDerivAt1] at hd_sub
  have hd0 : derivAt0 w₂ = -(∫ t in (0 : ℝ)..1, h t) := by linarith
  have hgreen := rightH2_green_secondDeriv w₂ (rightH2OfContDiffOn
    (contDiff_id : ContDiff ℝ 2 (fun t : ℝ ↦ t)).contDiffOn)
  have hv_id0 : valAt0 (rightH2OfContDiffOn
      (contDiff_id : ContDiff ℝ 2 (fun t : ℝ ↦ t)).contDiffOn) = 0 := by
    rw [valAt0_rightH2OfContDiffOn]; rfl
  have hv_id1 : valAt1 (rightH2OfContDiffOn
      (contDiff_id : ContDiff ℝ 2 (fun t : ℝ ↦ t)).contDiffOn) = 1 := by
    rw [valAt1_rightH2OfContDiffOn]; rfl
  have hdv_id0 : derivAt0 (rightH2OfContDiffOn
      (contDiff_id : ContDiff ℝ 2 (fun t : ℝ ↦ t)).contDiffOn) = 1 := by
    rw [derivAt0_rightH2OfContDiffOn (contDiff_id : ContDiff ℝ 2 (fun t : ℝ ↦ t)), deriv_id']
  have hdv_id1 : derivAt1 (rightH2OfContDiffOn
      (contDiff_id : ContDiff ℝ 2 (fun t : ℝ ↦ t)).contDiffOn) = 1 := by
    rw [derivAt1_rightH2OfContDiffOn (contDiff_id : ContDiff ℝ 2 (fun t : ℝ ↦ t)), deriv_id']
  have hd2_id : secondDerivLp (rightH2OfContDiffOn
      (contDiff_id : ContDiff ℝ 2 (fun t : ℝ ↦ t)).contDiffOn) = 0 := by
    apply Lp.ext
    filter_upwards [secondDerivLp_rightH2OfContDiffOn_ae
        (contDiff_id : ContDiff ℝ 2 (fun t : ℝ ↦ t)).contDiffOn,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))] with t h1 h2
    rw [h1, h2, iteratedDeriv_succ, iteratedDeriv_one, deriv_id', deriv_const]; rfl
  rw [hv1, hd1, hv_id0, hv_id1, hdv_id0, hdv_id1, hd2_id, inner_zero_right, sub_zero,
    secondDerivLp_rightH2OfSecondDerivAt1] at hgreen
  have hint : ⟪h, Wkp.value 2 (rightH2OfContDiffOn
      (contDiff_id : ContDiff ℝ 2 (fun t : ℝ ↦ t)).contDiffOn)⟫_ℝ =
      ∫ t in (0 : ℝ)..1, t * h t := by
    rw [L2.inner_def, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [value_rightH2OfContDiffOn_ae
      (contDiff_id : ContDiff ℝ 2 (fun t : ℝ ↦ t)).contDiffOn] with t ht
    rw [RCLike.inner_apply, conj_trivial, ht, id_eq, mul_comm]
  rw [hint] at hgreen
  exact ⟨hd0, by linarith⟩

private lemma rightHomObs_bound_helper (p : SatelliteConstants) (f : RightBeamSpace p) :
    ‖rightObsOp p ⟨rightLiftMap p (f, 0), rightLiftMap_mem p f 0⟩‖ ≤
      (2 * (Real.sqrt p.ρa + p.γ * (Real.sqrt p.ρa)⁻¹ *
        ‖LinearPMap.resolvent (rightClampedOp p) (0 : ℝ)‖)) * ‖f‖ := by
  let R₀ : RightBeamSpace p →L[ℝ] RightBeamSpace p :=
    LinearPMap.resolvent (rightClampedOp p) (0 : ℝ)
  let xr : (rightSysOp p).domain := ⟨rightLiftMap p (f, 0), rightLiftMap_mem p f 0⟩
  let w₂ : RightH2 := rightCurvH2 ⟨xr.1, (mem_rightSysOp_domain_iff _).mp xr.2⟩
  let w₁ : RightH2 := rightMomH2 ⟨xr.1, (mem_rightSysOp_domain_iff _).mp xr.2⟩
  let h : RightIntervalLp := f.mom - p.γ • Wkp.value 2 w₁
  have hw1_def : w₁ = rightH2OfSecondDerivAt0 ((0 : ControlSpace).ofLp 0)
      ((0 : ControlSpace).ofLp 1) (-f.curv) := by
    apply rightMomH2_eq_of_value
    change (p.ρa)⁻¹ • (p.ρa • _) = _
    rw [smul_smul, inv_mul_cancel₀ p.ρa_ne_zero, one_smul]
  have hw2_def : w₂ = rightH2OfSecondDerivAt1 0 0 h := by
    apply rightCurvH2_eq_of_value
    change p.EI • ((p.EI)⁻¹ • _) = _
    rw [smul_smul, mul_inv_cancel₀ p.EI_ne_zero, one_smul]
    have h_eq : ((f, (0 : ControlSpace)).1.mom - p.γ • Wkp.value 2
        (rightH2OfSecondDerivAt0 ((f, (0 : ControlSpace)).2.ofLp 0)
          ((f, (0 : ControlSpace)).2.ofLp 1) (-(f, (0 : ControlSpace)).1.curv))) = h := by
      change f.mom - p.γ • Wkp.value 2 (rightH2OfSecondDerivAt0 ((0 : ControlSpace).ofLp 0)
        ((0 : ControlSpace).ofLp 1) (-f.curv)) = _
      rw [← hw1_def]
    rw [h_eq]
  have hres_eq : xr.1 = R₀ f := rightLiftMap_zero_hom_eq p f
  have hfmom : ‖f.mom‖ ≤ Real.sqrt p.ρa * ‖f‖ := by
    have hsq : (p.ρa)⁻¹ * ‖f.mom‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      have hnn : 0 ≤ p.EI * ‖f.curv‖ ^ 2 := mul_nonneg p.EI_pos.le (sq_nonneg _)
      linarith only [BeamStateSpace.norm_sq_eq f, hnn]
    have hsq' : ‖f.mom‖ ^ 2 ≤ p.ρa * ‖f‖ ^ 2 := by
      calc ‖f.mom‖ ^ 2 = p.ρa * ((p.ρa)⁻¹ * ‖f.mom‖ ^ 2) := by
            rw [← mul_assoc, mul_inv_cancel₀ p.ρa_ne_zero, one_mul]
        _ ≤ p.ρa * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_left hsq p.ρa_pos.le
    rw [← Real.sqrt_sq (norm_nonneg f.mom), ← Real.sqrt_sq (norm_nonneg f)]
    exact (Real.sqrt_le_sqrt hsq').trans_eq (Real.sqrt_mul p.ρa_pos.le _)
  have hw1_le : ‖(Wkp.value 2 w₁ : RightIntervalLp)‖ ≤ (Real.sqrt p.ρa)⁻¹ * ‖R₀‖ * ‖f‖ := by
    have h1 : Wkp.value 2 w₁ = (p.ρa)⁻¹ • (R₀ f).mom := by
      rw [← hres_eq, value_rightMomH2]
    have hsq : (p.ρa)⁻¹ * ‖(R₀ f).mom‖ ^ 2 ≤ ‖R₀ f‖ ^ 2 := by
      have hnn : 0 ≤ p.EI * ‖(R₀ f).curv‖ ^ 2 := mul_nonneg p.EI_pos.le (sq_nonneg _)
      linarith only [BeamStateSpace.norm_sq_eq (R₀ f), hnn]
    have hsq' : ‖(p.ρa)⁻¹ • (R₀ f).mom‖ ^ 2 ≤ (p.ρa)⁻¹ * ‖R₀ f‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr p.ρa_pos).le, mul_pow]
      calc (p.ρa)⁻¹ ^ 2 * ‖(R₀ f).mom‖ ^ 2 = (p.ρa)⁻¹ * ((p.ρa)⁻¹ * ‖(R₀ f).mom‖ ^ 2) := by ring
        _ ≤ (p.ρa)⁻¹ * ‖R₀ f‖ ^ 2 := mul_le_mul_of_nonneg_left hsq (inv_pos.mpr p.ρa_pos).le
    have hleR : ‖(Wkp.value 2 w₁ : RightIntervalLp)‖ ≤ (Real.sqrt p.ρa)⁻¹ * ‖R₀ f‖ := by
      rw [h1, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (R₀ f)), ← Real.sqrt_inv]
      exact (Real.sqrt_le_sqrt hsq').trans_eq (Real.sqrt_mul (inv_pos.mpr p.ρa_pos).le _)
    exact hleR.trans ((mul_le_mul_of_nonneg_left (R₀.le_opNorm f) (by positivity)).trans_eq
      (by ring))
  have hh_le : ‖h‖ ≤ (Real.sqrt p.ρa + p.γ * (Real.sqrt p.ρa)⁻¹ * ‖R₀‖) * ‖f‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg p.γ_pos.le]
    nlinarith [p.γ_pos]
  rcases valAt0_and_derivAt0_rightH2OfSecondDerivAt1 h with ⟨hd0, hv0⟩
  rw [← hw2_def] at hd0 hv0
  have hd0_le : |derivAt0 w₂| ≤ ‖h‖ := by
    rw [hd0, abs_neg]
    have heq : ∫ t in (0 : ℝ)..1, h t = ⟪Wkp.value 2 (rightH2OfContDiffOn
        (contDiff_const : ContDiff ℝ 2 (fun _ : ℝ ↦ (1 : ℝ))).contDiffOn), h⟫_ℝ := by
      rw [L2.inner_def, intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [value_rightH2OfContDiffOn_ae
        (contDiff_const : ContDiff ℝ 2 (fun _ : ℝ ↦ (1 : ℝ))).contDiffOn] with t ht
      rw [RCLike.inner_apply, conj_trivial, ht, mul_one]
    have h1_le : ‖(Wkp.value 2 (rightH2OfContDiffOn
        (contDiff_const : ContDiff ℝ 2 (fun _ : ℝ ↦ (1 : ℝ))).contDiffOn) : RightIntervalLp)‖ ≤
        1 := by
      have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      have hμ : measureUnivNNReal (volume.restrict (Ioo (0 : ℝ) 1)) = 1 := by
        simp [measureUnivNNReal, Real.volume_Ioo]
      have hb := Lp.norm_le_of_ae_bound (f := (Wkp.value 2 (rightH2OfContDiffOn
          (contDiff_const : ContDiff ℝ 2 (fun _ : ℝ ↦ (1 : ℝ))).contDiffOn) : RightIntervalLp))
        (C := 1) zero_le_one <| by
          filter_upwards [value_rightH2OfContDiffOn_ae
            (contDiff_const : ContDiff ℝ 2 (fun _ : ℝ ↦ (1 : ℝ))).contDiffOn] with t ht
          rw [ht, norm_one]
      simpa [hμ] using hb
    rw [heq]
    exact (abs_real_inner_le_norm _ h).trans
      ((mul_le_mul_of_nonneg_right h1_le (norm_nonneg _)).trans_eq (one_mul _))
  have hv0_le : |valAt0 w₂| ≤ ‖h‖ := by
    rw [hv0]
    have heq : ∫ t in (0 : ℝ)..1, t * h t = ⟪Wkp.value 2 (rightH2OfContDiffOn
        (contDiff_id : ContDiff ℝ 2 (fun t : ℝ ↦ t)).contDiffOn), h⟫_ℝ := by
      rw [L2.inner_def, intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [value_rightH2OfContDiffOn_ae
        (contDiff_id : ContDiff ℝ 2 (fun t : ℝ ↦ t)).contDiffOn] with t ht
      rw [RCLike.inner_apply, conj_trivial, ht, id_eq, mul_comm]
    have h1_le : ‖(Wkp.value 2 (rightH2OfContDiffOn
        (contDiff_id : ContDiff ℝ 2 (fun t : ℝ ↦ t)).contDiffOn) : RightIntervalLp)‖ ≤
        1 := by
      have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      have hμ : measureUnivNNReal (volume.restrict (Ioo (0 : ℝ) 1)) = 1 := by
        simp [measureUnivNNReal, Real.volume_Ioo]
      have hb := Lp.norm_le_of_ae_bound (f := (Wkp.value 2 (rightH2OfContDiffOn
          (contDiff_id : ContDiff ℝ 2 (fun t : ℝ ↦ t)).contDiffOn) : RightIntervalLp))
        (C := 1) zero_le_one <| by
          filter_upwards [value_rightH2OfContDiffOn_ae
            (contDiff_id : ContDiff ℝ 2 (fun t : ℝ ↦ t)).contDiffOn,
            ae_restrict_mem measurableSet_Ioo] with t ht htI
          rw [ht, Real.norm_eq_abs, id_eq, abs_of_pos htI.1]; exact htI.2.le
      simpa [hμ] using hb
    rw [heq]
    exact (abs_real_inner_le_norm _ h).trans
      ((mul_le_mul_of_nonneg_right h1_le (norm_nonneg _)).trans_eq (one_mul _))
  rw [rightObsOp_apply]
  change ‖mkControl (derivAt0 w₂) (-valAt0 w₂)‖ ≤ _
  have hsq : ‖mkControl (derivAt0 w₂) (-valAt0 w₂)‖ ^ 2 ≤ (2 * ‖h‖) ^ 2 := by
    rw [controlSpace_norm_sq, mkControl_zero, mkControl_one, neg_sq]
    have h1 : (derivAt0 w₂) ^ 2 ≤ ‖h‖ ^ 2 := by
      rw [← sq_abs (derivAt0 w₂)]; exact pow_le_pow_left₀ (abs_nonneg _) hd0_le 2
    have h2 : (valAt0 w₂) ^ 2 ≤ ‖h‖ ^ 2 := by
      rw [← sq_abs (valAt0 w₂)]; exact pow_le_pow_left₀ (abs_nonneg _) hv0_le 2
    nlinarith [sq_nonneg ‖h‖]
  have hn : ‖mkControl (derivAt0 w₂) (-valAt0 w₂)‖ ≤ 2 * ‖h‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  exact hn.trans (by linarith [hh_le])

private def rightHomObsCLM (p : SatelliteConstants) : RightBeamSpace p →L[ℝ] ControlSpace :=
  let obsLin : RightBeamSpace p →ₗ[ℝ] ControlSpace :=
    { toFun := fun f ↦ rightObsOp p ⟨rightLiftMap p (f, 0), rightLiftMap_mem p f 0⟩
      map_add' := fun f g ↦ by
        have h : (⟨rightLiftMap p (f + g, 0), rightLiftMap_mem p (f + g) 0⟩ :
            (rightSysOp p).domain) =
          ⟨rightLiftMap p (f, 0), rightLiftMap_mem p f 0⟩ +
          ⟨rightLiftMap p (g, 0), rightLiftMap_mem p g 0⟩ :=
          Subtype.ext (by
            change rightLiftMap p (f + g, (0 : ControlSpace)) =
              rightLiftMap p (f, (0 : ControlSpace)) + rightLiftMap p (g, (0 : ControlSpace))
            have hp : (f + g, (0 : ControlSpace)) =
                (f, (0 : ControlSpace)) + (g, (0 : ControlSpace)) := by ext <;> simp
            rw [hp, map_add])
        rw [h, map_add]
      map_smul' := fun c f ↦ by
        have h : (⟨rightLiftMap p (c • f, 0), rightLiftMap_mem p (c • f) 0⟩ :
            (rightSysOp p).domain) =
          c • ⟨rightLiftMap p (f, 0), rightLiftMap_mem p f 0⟩ :=
          Subtype.ext (by
            change rightLiftMap p (c • f, (0 : ControlSpace)) =
              c • rightLiftMap p (f, (0 : ControlSpace))
            have hp : (c • f, (0 : ControlSpace)) = c • (f, (0 : ControlSpace)) := by ext <;> simp
            rw [hp, map_smul])
        rw [h, map_smul]; rfl }
  obsLin.mkContinuous (2 * (Real.sqrt p.ρa + p.γ * (Real.sqrt p.ρa)⁻¹ *
      ‖LinearPMap.resolvent (rightClampedOp p) (0 : ℝ)‖)) (rightHomObs_bound_helper p)

private lemma rightHomObsCLM_apply (p : SatelliteConstants) (f : RightBeamSpace p) :
    rightHomObsCLM p f = rightObsOp p ⟨rightLiftMap p (f, 0), rightLiftMap_mem p f 0⟩ := rfl

private def beamP0InvCLM (p : SatelliteConstants) : ControlSpace →L[ℝ] ControlSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun rhs ↦ mkControl (rhs.ofLp 0 / (2 * p.γ)) (rhs.ofLp 1 / (2 * p.γ / 3))
      map_add' := fun a b ↦ by
        apply ofLp_injective 2; ext i; fin_cases i <;> simp [add_div]
      map_smul' := fun c a ↦ by
        apply ofLp_injective 2; ext i; fin_cases i <;> simp [mul_div_assoc] }

private lemma beamP0InvCLM_apply (p : SatelliteConstants) (rhs : ControlSpace) :
    beamP0InvCLM p rhs = mkControl (rhs.ofLp 0 / (2 * p.γ)) (rhs.ofLp 1 / (2 * p.γ / 3)) := rfl

private def zeroResU_CLM (p : SatelliteConstants) : SatelliteSpace p →L[ℝ] ControlSpace :=
  (beamP0InvCLM p).comp
    (((rigidBodyBEquiv p).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.snd ℝ (BeamSpace p) (RigidBodySpace p)).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ
          (BeamSpace p) (RigidBodySpace p)).toContinuousLinearMap)) -
    (paritySignCLM.comp ((rightHomObsCLM p).comp
      ((beamReflectionEquiv p).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((ContinuousLinearMap.fst ℝ (LeftBeamSpace p) (RightBeamSpace p)).comp
          ((WithLp.prodContinuousLinearEquiv 2 ℝ (LeftBeamSpace p)
              (RightBeamSpace p)).toContinuousLinearMap.comp
            ((ContinuousLinearMap.fst ℝ (BeamSpace p) (RigidBodySpace p)).comp
              (WithLp.prodContinuousLinearEquiv 2 ℝ (BeamSpace p)
                (RigidBodySpace p)).toContinuousLinearMap)))))) -
    ((rightHomObsCLM p).comp
      ((ContinuousLinearMap.snd ℝ (LeftBeamSpace p) (RightBeamSpace p)).comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ (LeftBeamSpace p)
            (RightBeamSpace p)).toContinuousLinearMap.comp
          ((ContinuousLinearMap.fst ℝ (BeamSpace p) (RigidBodySpace p)).comp
            (WithLp.prodContinuousLinearEquiv 2 ℝ (BeamSpace p)
              (RigidBodySpace p)).toContinuousLinearMap)))))

private def satelliteInvCLM (p : SatelliteConstants) :
    SatelliteSpace p →L[ℝ] SatelliteSpace p :=
  let toBeamProd := (WithLp.prodContinuousLinearEquiv 2 ℝ (LeftBeamSpace p)
    (RightBeamSpace p)).toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℝ (BeamSpace p) (RigidBodySpace p)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (BeamSpace p) (RigidBodySpace p)).toContinuousLinearMap)
  let fstL := (ContinuousLinearMap.fst ℝ (LeftBeamSpace p) (RightBeamSpace p)).comp toBeamProd
  let sndR := (ContinuousLinearMap.snd ℝ (LeftBeamSpace p) (RightBeamSpace p)).comp toBeamProd
  let xrCLM : SatelliteSpace p →L[ℝ] RightBeamSpace p :=
    (rightLiftCLM p).comp (sndR.prod (zeroResU_CLM p))
  let xlCLM : SatelliteSpace p →L[ℝ] LeftBeamSpace p :=
    (beamReflectionEquiv p).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((rightLiftCLM p).comp
        (((beamReflectionEquiv p).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp fstL).prod
          (paritySignCLM.comp (zeroResU_CLM p))))
  let xbCLM : SatelliteSpace p →L[ℝ] BeamSpace p :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (LeftBeamSpace p) (RightBeamSpace p)).symm :
      LeftBeamSpace p × RightBeamSpace p →L[ℝ] BeamSpace p).comp (xlCLM.prod xrCLM)
  let xcCLM : SatelliteSpace p →L[ℝ] RigidBodySpace p :=
    (rigidBodyCEquiv p).symm.toContinuousLinearMap.comp (zeroResU_CLM p)
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (BeamSpace p) (RigidBodySpace p)).symm :
    BeamSpace p × RigidBodySpace p →L[ℝ] SatelliteSpace p).comp (xbCLM.prod xcCLM)

private lemma satelliteInvCLM_mem_domain (p : SatelliteConstants) (f : SatelliteSpace p) :
    satelliteInvCLM p f ∈ (satelliteA p).domain := by
  let u := zeroResU_CLM p f
  let fl_refl : RightBeamSpace p := (beamReflectionEquiv p).symm f.fst.fst
  have hxr_mem : (satelliteInvCLM p f).fst.snd ∈ (rightSysOp p).domain := by
    change rightLiftCLM p (f.fst.snd, u) ∈ (rightSysOp p).domain
    rw [rightLiftCLM_apply]; exact rightLiftMap_mem p f.fst.snd u
  have hxl_refl_mem : rightLiftMap p (fl_refl, paritySignCLM u) ∈ (rightSysOp p).domain :=
    rightLiftMap_mem p fl_refl (paritySignCLM u)
  have hxl_mem : (satelliteInvCLM p f).fst.fst ∈ (leftSysOp p).domain := by
    change beamReflectionEquiv p (rightLiftCLM p (fl_refl, paritySignCLM u)) ∈ (leftSysOp p).domain
    rw [rightLiftCLM_apply]
    exact (mem_leftSysOp_domain_iff _).mpr
      ((beamReflectionEquiv_mem_leftSysDomain_iff _).mpr
        ((mem_rightSysOp_domain_iff _).mp hxl_refl_mem))
  have hxr_bdry : rightBdryOp p ⟨(satelliteInvCLM p f).fst.snd,
      rightSysOp_domain_le_rightBdryOp p hxr_mem⟩ = u := by
    have hsub : (⟨(satelliteInvCLM p f).fst.snd,
        rightSysOp_domain_le_rightBdryOp p hxr_mem⟩ : (rightBdryOp p).domain) =
        ⟨rightLiftMap p (f.fst.snd, u),
          rightSysOp_domain_le_rightBdryOp p (rightLiftMap_mem p f.fst.snd u)⟩ :=
      Subtype.ext (rightLiftCLM_apply p f.fst.snd u)
    rw [hsub, rightLiftMap_bdry]
  have hxl_bdry : leftBdryOp p ⟨(satelliteInvCLM p f).fst.fst,
      leftSysOp_domain_le_leftBdryOp p hxl_mem⟩ = u := by
    have hsub : (⟨(satelliteInvCLM p f).fst.fst,
        leftSysOp_domain_le_leftBdryOp p hxl_mem⟩ : (leftBdryOp p).domain) =
        ⟨beamReflectionEquiv p (rightLiftMap p (fl_refl, paritySignCLM u)),
          leftSysOp_domain_le_leftBdryOp p ((mem_leftSysOp_domain_iff _).mpr
            ((beamReflectionEquiv_mem_leftSysDomain_iff _).mpr
              ((mem_rightSysOp_domain_iff _).mp hxl_refl_mem)))⟩ :=
      Subtype.ext (congrArg (beamReflectionEquiv p)
        (rightLiftCLM_apply p fl_refl (paritySignCLM u)))
    rw [hsub, leftBdryOp_apply_refl ⟨_, hxl_refl_mem⟩, rightLiftMap_bdry, paritySignCLM_idem]
  have hxb_mem : (satelliteInvCLM p f).fst ∈ (beamSysOp p).domain := by
    rw [mem_beamSysOp_domain_iff, mem_beamSysDomain_iff]
    exact ⟨hxl_mem, hxr_mem, hxl_bdry.trans hxr_bdry.symm⟩
  refine (mem_satelliteA_domain_iff _).mpr ⟨hxb_mem, ?_⟩
  rw [beamBdryOp_eq_right]
  have hsub : (⟨(satelliteInvCLM p f).fst.snd,
      rightSysOp_domain_le_rightBdryOp p (beamSysDomain_right_mem
        ((mem_beamBdryOp_domain_iff _).mp (beamSysOp_domain_le_beamBdryOp p hxb_mem)))⟩ :
      (rightBdryOp p).domain) =
      ⟨(satelliteInvCLM p f).fst.snd, rightSysOp_domain_le_rightBdryOp p hxr_mem⟩ :=
    Subtype.ext rfl
  rw [hsub, hxr_bdry]
  change u = rigidBodyC p ((rigidBodyCEquiv p).symm u)
  rw [← rigidBodyCEquiv_apply p ((rigidBodyCEquiv p).symm u),
    ContinuousLinearEquiv.apply_symm_apply]

private lemma zeroResU_CLM_spec (p : SatelliteConstants) (f : SatelliteSpace p) :
    let u := zeroResU_CLM p f
    let fl_refl : RightBeamSpace p := (beamReflectionEquiv p).symm f.fst.fst
    paritySignCLM (rightObsOp p ⟨rightLiftMap p (fl_refl, paritySignCLM u),
        rightLiftMap_mem p fl_refl (paritySignCLM u)⟩) +
      rightObsOp p ⟨rightLiftMap p (f.fst.snd, u), rightLiftMap_mem p f.fst.snd u⟩ =
      (rigidBodyBEquiv p).symm f.snd := by
  intro u fl_refl
  have splitR : (⟨rightLiftMap p (f.fst.snd, u),
      rightLiftMap_mem p f.fst.snd u⟩ : (rightSysOp p).domain) =
      ⟨rightLiftMap p (f.fst.snd, 0), rightLiftMap_mem p f.fst.snd 0⟩ +
      ⟨rightLiftMap p (0, u), rightLiftMap_mem p 0 u⟩ :=
    Subtype.ext (rightLiftMap_split p f.fst.snd u)
  have splitL : (⟨rightLiftMap p (fl_refl, paritySignCLM u),
      rightLiftMap_mem p fl_refl (paritySignCLM u)⟩ : (rightSysOp p).domain) =
      ⟨rightLiftMap p (fl_refl, 0), rightLiftMap_mem p fl_refl 0⟩ +
      ⟨rightLiftMap p (0, paritySignCLM u), rightLiftMap_mem p 0 (paritySignCLM u)⟩ :=
    Subtype.ext (rightLiftMap_split p fl_refl (paritySignCLM u))
  have hobsR : rightObsOp p ⟨rightLiftMap p (0, u), rightLiftMap_mem p 0 u⟩ =
      mkControl (p.γ * (u.ofLp 0 + u.ofLp 1 / 2)) (p.γ * (u.ofLp 0 / 2 + u.ofLp 1 / 3)) := by
    have hsub : (⟨rightLiftMap p (0, u), rightLiftMap_mem p 0 u⟩ : (rightSysOp p).domain) =
        ⟨⟨p.ρa • Wkp.value 2 (rightH2OfSecondDerivAt0 (u.ofLp 0) (u.ofLp 1) 0),
          (p.EI)⁻¹ • Wkp.value 2 (rightH2OfSecondDerivAt1 0 0 (-p.γ • Wkp.value 2
            (rightH2OfSecondDerivAt0 (u.ofLp 0) (u.ofLp 1) 0)))⟩,
          (mem_rightSysOp_domain_iff _).mpr (mkRightDom_mem _ _
            (valAt1_rightH2OfSecondDerivAt1 _ _ _) (derivAt1_rightH2OfSecondDerivAt1 _ _ _))⟩ :=
      Subtype.ext (by
        have hzero : -(0 : RightBeamSpace p).curv = 0 := neg_zero
        have hmom0 : (0 : RightBeamSpace p).mom = 0 := rfl
        have hns : (0 : RightIntervalLp) - p.γ • Wkp.value 2
            (rightH2OfSecondDerivAt0 (u.ofLp 0) (u.ofLp 1) 0) =
            -p.γ • Wkp.value 2 (rightH2OfSecondDerivAt0 (u.ofLp 0) (u.ofLp 1) 0) := by
          rw [zero_sub, neg_smul]
        apply BeamStateSpace.ext
        · change p.ρa • Wkp.value 2 (rightH2OfSecondDerivAt0 (u.ofLp 0) (u.ofLp 1)
            (-(0 : RightBeamSpace p).curv)) = _
          rw [hzero]
        · change (p.EI)⁻¹ • Wkp.value 2 (rightH2OfSecondDerivAt1 0 0
            ((0 : RightBeamSpace p).mom - p.γ • Wkp.value 2
              (rightH2OfSecondDerivAt0 (u.ofLp 0) (u.ofLp 1) (-(0 : RightBeamSpace p).curv)))) = _
          rw [hzero, hmom0, hns])
    rw [hsub]; exact rightLiftZeroB_eq p u
  have hobsL : paritySignCLM (rightObsOp p ⟨rightLiftMap p (0, paritySignCLM u),
      rightLiftMap_mem p 0 (paritySignCLM u)⟩) =
      mkControl (p.γ * (u.ofLp 0 - u.ofLp 1 / 2)) (p.γ * (-u.ofLp 0 / 2 + u.ofLp 1 / 3)) := by
    have hsub : (⟨rightLiftMap p (0, paritySignCLM u),
          rightLiftMap_mem p 0 (paritySignCLM u)⟩ : (rightSysOp p).domain) =
        ⟨⟨p.ρa • Wkp.value 2 (rightH2OfSecondDerivAt0 ((paritySignCLM u).ofLp 0)
            ((paritySignCLM u).ofLp 1) 0),
          (p.EI)⁻¹ • Wkp.value 2 (rightH2OfSecondDerivAt1 0 0 (-p.γ • Wkp.value 2
            (rightH2OfSecondDerivAt0 ((paritySignCLM u).ofLp 0)
              ((paritySignCLM u).ofLp 1) 0)))⟩,
          (mem_rightSysOp_domain_iff _).mpr (mkRightDom_mem _ _
            (valAt1_rightH2OfSecondDerivAt1 _ _ _) (derivAt1_rightH2OfSecondDerivAt1 _ _ _))⟩ :=
      Subtype.ext (by
        have hzero : -(0 : RightBeamSpace p).curv = 0 := neg_zero
        have hmom0 : (0 : RightBeamSpace p).mom = 0 := rfl
        have hns : (0 : RightIntervalLp) - p.γ • Wkp.value 2
            (rightH2OfSecondDerivAt0 ((paritySignCLM u).ofLp 0) ((paritySignCLM u).ofLp 1) 0) =
            -p.γ • Wkp.value 2
              (rightH2OfSecondDerivAt0 ((paritySignCLM u).ofLp 0)
                ((paritySignCLM u).ofLp 1) 0) := by
          rw [zero_sub, neg_smul]
        apply BeamStateSpace.ext
        · change p.ρa • Wkp.value 2 (rightH2OfSecondDerivAt0 ((paritySignCLM u).ofLp 0)
            ((paritySignCLM u).ofLp 1) (-(0 : RightBeamSpace p).curv)) = _
          rw [hzero]
        · change (p.EI)⁻¹ • Wkp.value 2 (rightH2OfSecondDerivAt1 0 0
            ((0 : RightBeamSpace p).mom - p.γ • Wkp.value 2 (rightH2OfSecondDerivAt0
              ((paritySignCLM u).ofLp 0) ((paritySignCLM u).ofLp 1)
              (-(0 : RightBeamSpace p).curv)))) = _
          rw [hzero, hmom0, hns])
    have h0 : rightObsOp p ⟨rightLiftMap p (0, paritySignCLM u),
        rightLiftMap_mem p 0 (paritySignCLM u)⟩ =
        mkControl (p.γ * ((paritySignCLM u).ofLp 0 + (paritySignCLM u).ofLp 1 / 2))
          (p.γ * ((paritySignCLM u).ofLp 0 / 2 + (paritySignCLM u).ofLp 1 / 3)) := by
      rw [hsub]; exact rightLiftZeroB_eq p (paritySignCLM u)
    rw [h0]; apply ofLp_injective 2; ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, paritySignCLM_zero, paritySignCLM_one,
        mkControl_zero]; ring
    · simp only [Fin.mk_one, Fin.isValue, paritySignCLM_zero, paritySignCLM_one,
        mkControl_one]; ring
  rw [splitR, splitL, map_add, map_add, map_add, hobsR, hobsL]
  have hadd_p :
      mkControl (p.γ * (u.ofLp 0 - u.ofLp 1 / 2)) (p.γ * (-u.ofLp 0 / 2 + u.ofLp 1 / 3)) +
      mkControl (p.γ * (u.ofLp 0 + u.ofLp 1 / 2)) (p.γ * (u.ofLp 0 / 2 + u.ofLp 1 / 3)) =
      mkControl (2 * p.γ * u.ofLp 0) ((2 * p.γ / 3) * u.ofLp 1) := by
    apply ofLp_injective 2; ext i; fin_cases i <;> simp <;> ring
  have hlin :
      mkControl (p.γ * (u.ofLp 0 - u.ofLp 1 / 2)) (p.γ * (-u.ofLp 0 / 2 + u.ofLp 1 / 3)) +
      mkControl (p.γ * (u.ofLp 0 + u.ofLp 1 / 2)) (p.γ * (u.ofLp 0 / 2 + u.ofLp 1 / 3)) =
      (rigidBodyBEquiv p).symm f.snd -
      (paritySignCLM (rightObsOp p ⟨rightLiftMap p (fl_refl, 0), rightLiftMap_mem p fl_refl 0⟩) +
        rightObsOp p ⟨rightLiftMap p (f.fst.snd, 0), rightLiftMap_mem p f.fst.snd 0⟩) := by
    rw [hadd_p]
    have hγ := p.γ_ne_zero
    set rhs := (rigidBodyBEquiv p).symm f.snd -
      (paritySignCLM (rightObsOp p ⟨rightLiftMap p (fl_refl, 0), rightLiftMap_mem p fl_refl 0⟩) +
        rightObsOp p ⟨rightLiftMap p (f.fst.snd, 0), rightLiftMap_mem p f.fst.snd 0⟩)
    have hu_sum : u = beamP0InvCLM p rhs := by
      change beamP0InvCLM p (((rigidBodyBEquiv p).symm f.snd -
          paritySignCLM (rightHomObsCLM p fl_refl)) - rightHomObsCLM p f.fst.snd) =
        beamP0InvCLM p rhs
      rw [sub_sub, rightHomObsCLM_apply p fl_refl, rightHomObsCLM_apply p f.fst.snd]
    have hu0 : u.ofLp 0 = rhs.ofLp 0 / (2 * p.γ) := by
      rw [hu_sum, beamP0InvCLM_apply, mkControl_zero]
    have hu1 : u.ofLp 1 = rhs.ofLp 1 / (2 * p.γ / 3) := by
      rw [hu_sum, beamP0InvCLM_apply, mkControl_one]
    apply ofLp_injective 2; ext i; fin_cases i
    · simp only [Fin.zero_eta, mkControl_zero]
      rw [hu0, mul_div_cancel₀ _ (by positivity)]
    · simp only [Fin.mk_one, mkControl_one]
      rw [hu1, mul_div_cancel₀ _ (by positivity)]
  calc paritySignCLM (rightObsOp p ⟨rightLiftMap p (fl_refl, 0), rightLiftMap_mem p fl_refl 0⟩) +
        mkControl (p.γ * (u.ofLp 0 - u.ofLp 1 / 2)) (p.γ * (-u.ofLp 0 / 2 + u.ofLp 1 / 3)) +
        (rightObsOp p ⟨rightLiftMap p (f.fst.snd, 0), rightLiftMap_mem p f.fst.snd 0⟩ +
          mkControl (p.γ * (u.ofLp 0 + u.ofLp 1 / 2)) (p.γ * (u.ofLp 0 / 2 + u.ofLp 1 / 3)))
      = (paritySignCLM (rightObsOp p ⟨rightLiftMap p (fl_refl, 0),
            rightLiftMap_mem p fl_refl 0⟩) +
          rightObsOp p ⟨rightLiftMap p (f.fst.snd, 0), rightLiftMap_mem p f.fst.snd 0⟩) +
        (mkControl (p.γ * (u.ofLp 0 - u.ofLp 1 / 2)) (p.γ * (-u.ofLp 0 / 2 + u.ofLp 1 / 3)) +
          mkControl (p.γ * (u.ofLp 0 + u.ofLp 1 / 2)) (p.γ * (u.ofLp 0 / 2 + u.ofLp 1 / 3))) := by
        abel
    _ = (rigidBodyBEquiv p).symm f.snd := by rw [hlin]; abel

private lemma satelliteInvCLM_right_inv (p : SatelliteConstants) (f : SatelliteSpace p) :
    (0 : ℝ) • satelliteInvCLM p f -
      satelliteA p ⟨satelliteInvCLM p f, satelliteInvCLM_mem_domain p f⟩ = f := by
  have hmem := satelliteInvCLM_mem_domain p f
  obtain ⟨hxb, _⟩ := (mem_satelliteA_domain_iff _).mp hmem
  have hxb' : (satelliteInvCLM p f).fst ∈ beamSysDomain p := (mem_beamSysOp_domain_iff _).mp hxb
  have hxl := beamSysDomain_left_mem hxb'
  have hxr := beamSysDomain_right_mem hxb'
  let u := zeroResU_CLM p f
  let fl_refl : RightBeamSpace p := (beamReflectionEquiv p).symm f.fst.fst
  have hxr_eq : (satelliteInvCLM p f).fst.snd = rightLiftMap p (f.fst.snd, u) :=
    rightLiftCLM_apply p f.fst.snd u
  have hxl_eq : (satelliteInvCLM p f).fst.fst =
      beamReflectionEquiv p (rightLiftMap p (fl_refl, paritySignCLM u)) :=
    congrArg (beamReflectionEquiv p) (rightLiftCLM_apply p fl_refl (paritySignCLM u))
  have hxl_refl_mem := rightLiftMap_mem p fl_refl (paritySignCLM u)
  have hsub_r : (⟨(satelliteInvCLM p f).fst.snd, hxr⟩ : (rightSysOp p).domain) =
      ⟨rightLiftMap p (f.fst.snd, u), rightLiftMap_mem p f.fst.snd u⟩ := Subtype.ext hxr_eq
  have hsub_l : (⟨(satelliteInvCLM p f).fst.fst, hxl⟩ : (leftSysOp p).domain) =
      ⟨beamReflectionEquiv p (rightLiftMap p (fl_refl, paritySignCLM u)),
        (mem_leftSysOp_domain_iff _).mpr ((beamReflectionEquiv_mem_leftSysDomain_iff _).mpr
          ((mem_rightSysOp_domain_iff _).mp hxl_refl_mem))⟩ := Subtype.ext hxl_eq
  rw [zero_smul, zero_sub]
  apply ofLp_injective 2; apply Prod.ext
  · change -(satelliteA p ⟨satelliteInvCLM p f, hmem⟩).fst = f.fst
    rw [satelliteA_apply_fst]
    apply ofLp_injective 2; apply Prod.ext
    · change -(beamSysOp p ⟨(satelliteInvCLM p f).fst, hxb⟩).fst = f.fst.fst
      rw [beamSysOp_apply_fst, hsub_l]
      have hrefl := leftSysOp_apply_refl ⟨rightLiftMap p (fl_refl, paritySignCLM u), hxl_refl_mem⟩
      change -leftSysOp p _ = _
      rw [hrefl]
      have heq := congrArg (beamReflectionEquiv p)
        (neg_rightSysOp_rightLiftMap p fl_refl (paritySignCLM u))
      rw [map_neg, (beamReflectionEquiv p).apply_symm_apply] at heq
      exact heq
    · change -(beamSysOp p ⟨(satelliteInvCLM p f).fst, hxb⟩).snd = f.fst.snd
      rw [beamSysOp_apply_snd, hsub_r]
      exact neg_rightSysOp_rightLiftMap p f.fst.snd u
  · change -(satelliteA p ⟨satelliteInvCLM p f, hmem⟩).snd = f.snd
    rw [satelliteA_apply_snd, neg_neg]
    change rigidBodyB p (beamObsOp p ⟨(satelliteInvCLM p f).fst, hxb⟩) = f.snd
    have hobs : beamObsOp p ⟨(satelliteInvCLM p f).fst, hxb⟩ = (rigidBodyBEquiv p).symm f.snd := by
      rw [beamObsOp_apply]
      have hsub_l' : (⟨(satelliteInvCLM p f).fst.fst,
          beamSysDomain_left_mem ((mem_beamSysOp_domain_iff _).mp hxb)⟩ : (leftSysOp p).domain) =
          ⟨(satelliteInvCLM p f).fst.fst, hxl⟩ := rfl
      have hsub_r' : (⟨(satelliteInvCLM p f).fst.snd,
          beamSysDomain_right_mem ((mem_beamSysOp_domain_iff _).mp hxb)⟩ : (rightSysOp p).domain) =
          ⟨(satelliteInvCLM p f).fst.snd, hxr⟩ := rfl
      rw [hsub_l', hsub_r', hsub_l, hsub_r, leftObsOp_apply_refl ⟨_, hxl_refl_mem⟩]
      exact zeroResU_CLM_spec p f
    rw [hobs, ← rigidBodyBEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- `0` lies in the real resolvent set of the coupled satellite generator `A`. -/
theorem zero_mem_resolventSet_satelliteA (p : SatelliteConstants) :
    (0 : ℝ) ∈ (satelliteA p).resolventSet := by
  rw [LinearPMap.mem_resolventSet_iff]
  refine ⟨satelliteInvCLM p, ⟨satelliteInvCLM_mem_domain p,
    satelliteInvCLM_right_inv p, fun x ↦ ?_⟩⟩
  let f := (0 : ℝ) • (x : SatelliteSpace p) - satelliteA p x
  have hf_mem := satelliteInvCLM_mem_domain p f
  have hRf := satelliteInvCLM_right_inv p f
  let d : (satelliteA p).domain := ⟨satelliteInvCLM p f - x.1,
    (satelliteA p).domain.sub_mem hf_mem x.2⟩
  have hd_eq : satelliteA p d = 0 := by
    have hsub : d = ⟨satelliteInvCLM p f, hf_mem⟩ - x := rfl
    rw [hsub, LinearPMap.map_sub]
    have h1 : satelliteA p ⟨satelliteInvCLM p f, hf_mem⟩ = -f := by
      rw [zero_smul, zero_sub] at hRf
      exact neg_injective (by simpa using hRf)
    have h2 : satelliteA p x = -f := by simp only [f, zero_smul, zero_sub, neg_neg]
    rw [h1, h2, sub_self]
  obtain ⟨hd_xb, hd_bd⟩ := (mem_satelliteA_domain_iff d.1).mp d.2
  have hd_xb' : d.1.fst ∈ beamSysDomain p := (mem_beamSysOp_domain_iff _).mp hd_xb
  have hsys0 : beamSysOp p ⟨d.1.fst, hd_xb⟩ = 0 := by
    have := congrArg (fun z : SatelliteSpace p ↦ z.fst) hd_eq
    simpa [satelliteA_apply_fst] using this
  have hobs0 : beamObsOp p ⟨d.1.fst, hd_xb⟩ = 0 := by
    have hfst := congrArg (fun z : SatelliteSpace p ↦ z.snd) hd_eq
    change -(rigidBodyB p (beamObsOp p ⟨d.1.fst, ((mem_satelliteA_domain_iff d.1).mp d.2).1⟩)) = 0
      at hfst
    have hsub : (⟨d.1.fst, ((mem_satelliteA_domain_iff d.1).mp d.2).1⟩ : (beamSysOp p).domain) =
        ⟨d.1.fst, hd_xb⟩ := rfl
    rw [hsub, neg_eq_zero] at hfst
    exact (rigidBodyB_bijective p).injective (hfst.trans (map_zero _).symm)
  have hl0 : leftSysOp p ⟨d.1.fst.fst, beamSysDomain_left_mem hd_xb'⟩ = 0 := by
    have := congrArg (fun z : BeamSpace p ↦ z.fst) hsys0
    simpa [beamSysOp_apply_fst] using this
  have hr0 : rightSysOp p ⟨d.1.fst.snd, beamSysDomain_right_mem hd_xb'⟩ = 0 := by
    have := congrArg (fun z : BeamSpace p ↦ z.snd) hsys0
    simpa [beamSysOp_apply_snd] using this
  have hpow := beamSysOp_inner_eq p ⟨d.1.fst, hd_xb⟩
  rw [hsys0, inner_zero_right, hobs0, inner_zero_right, add_zero] at hpow
  have hmom_l_zero : d.1.fst.fst.mom = 0 := by
    have hnonneg_l : 0 ≤ ‖(p.ρa)⁻¹ • d.1.fst.fst.mom‖ ^ 2 := sq_nonneg _
    have hnonneg_r : 0 ≤ ‖(p.ρa)⁻¹ • d.1.fst.snd.mom‖ ^ 2 := sq_nonneg _
    have hsq : ‖(p.ρa)⁻¹ • d.1.fst.fst.mom‖ ^ 2 = 0 := by nlinarith [p.γ_pos]
    have hz := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hsm := congrArg (p.ρa • ·) hz
    rwa [smul_smul, mul_inv_cancel₀ p.ρa_ne_zero, one_smul, smul_zero] at hsm
  have hmom_r_zero : d.1.fst.snd.mom = 0 := by
    have hnonneg_l : 0 ≤ ‖(p.ρa)⁻¹ • d.1.fst.fst.mom‖ ^ 2 := sq_nonneg _
    have hnonneg_r : 0 ≤ ‖(p.ρa)⁻¹ • d.1.fst.snd.mom‖ ^ 2 := sq_nonneg _
    have hsq : ‖(p.ρa)⁻¹ • d.1.fst.snd.mom‖ ^ 2 = 0 := by nlinarith [p.γ_pos]
    have hz := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hsm := congrArg (p.ρa • ·) hz
    rwa [smul_smul, mul_inv_cancel₀ p.ρa_ne_zero, one_smul, smul_zero] at hsm
  have hw1_r : rightMomH2 ⟨d.1.fst.snd, (mem_rightSysOp_domain_iff _).mp
      (beamSysDomain_right_mem hd_xb')⟩ = 0 :=
    rightMomH2_eq_of_value (by rw [hmom_r_zero, smul_zero, ← Wkp.valueL_apply, map_zero])
  have hdr_bdry : rightBdryOp p ⟨d.1.fst.snd, rightSysOp_domain_le_rightBdryOp p
      (beamSysDomain_right_mem hd_xb')⟩ = 0 := by
    rw [rightBdryOp_apply, hw1_r, map_zero, map_zero]
    apply ofLp_injective 2; ext i; fin_cases i <;> simp
  have hdr_0 : d.1.fst.snd = 0 := by
    have hcl : d.1.fst.snd ∈ (rightClampedOp p).domain :=
      (mem_rightClampedOp_domain_iff _).mpr ⟨beamSysDomain_right_mem hd_xb', hdr_bdry⟩
    have hres := LinearPMap.eq_zero_of_apply_eq_smul (zero_mem_resolventSet_rightClampedOp p)
      ⟨d.1.fst.snd, hcl⟩ (by rw [zero_smul, rightClampedOp_apply]; exact hr0)
    exact congrArg Subtype.val hres
  have hw1_l : leftMomH2 ⟨d.1.fst.fst, (mem_leftSysOp_domain_iff _).mp
      (beamSysDomain_left_mem hd_xb')⟩ = 0 :=
    leftMomH2_eq_of_value (by rw [hmom_l_zero, smul_zero, ← Wkp.valueL_apply, map_zero])
  have hdl_bdry : leftBdryOp p ⟨d.1.fst.fst, leftSysOp_domain_le_leftBdryOp p
      (beamSysDomain_left_mem hd_xb')⟩ = 0 := by
    rw [leftBdryOp_apply, hw1_l, map_zero, map_zero]
    apply ofLp_injective 2; ext i; fin_cases i <;> simp
  have hdl_0 : d.1.fst.fst = 0 := by
    have hcl : d.1.fst.fst ∈ (leftClampedOp p).domain :=
      (mem_leftClampedOp_domain_iff _).mpr ⟨beamSysDomain_left_mem hd_xb', hdl_bdry⟩
    have heq_r : (beamReflectionEquiv p).symm d.1.fst.fst ∈ (rightClampedOp p).domain :=
      (mem_leftClampedOp_domain_iff_refl _).mp hcl
    have hcl_sys := ((mem_rightClampedOp_domain_iff _).mp heq_r).1
    have hr_zero : rightSysOp p ⟨(beamReflectionEquiv p).symm d.1.fst.fst, hcl_sys⟩ = 0 := by
      apply (beamReflectionEquiv p).injective; rw [map_zero]
      have hrefl := leftSysOp_apply_refl ⟨(beamReflectionEquiv p).symm d.1.fst.fst, hcl_sys⟩
      have hsub_l : (⟨beamReflectionEquiv p ((beamReflectionEquiv p).symm d.1.fst.fst),
          (mem_leftSysOp_domain_iff _).mpr ((beamReflectionEquiv_mem_leftSysDomain_iff _).mpr
            ((mem_rightSysOp_domain_iff _).mp hcl_sys))⟩ : (leftSysOp p).domain) =
          ⟨d.1.fst.fst, beamSysDomain_left_mem hd_xb'⟩ :=
        Subtype.ext ((beamReflectionEquiv p).apply_symm_apply _)
      rw [hsub_l, hl0] at hrefl
      exact hrefl.symm
    have hres := LinearPMap.eq_zero_of_apply_eq_smul (zero_mem_resolventSet_rightClampedOp p)
      ⟨(beamReflectionEquiv p).symm d.1.fst.fst, heq_r⟩
      (by rw [zero_smul, rightClampedOp_apply]; exact hr_zero)
    simpa using congrArg (beamReflectionEquiv p) (congrArg Subtype.val hres)
  have hdx_c : d.1.snd = 0 := by
    have hbd : beamBdryOp p ⟨d.1.fst, beamSysOp_domain_le_beamBdryOp p hd_xb⟩ = 0 := by
      rw [beamBdryOp_eq_right]; exact hdr_bdry
    rw [hbd] at hd_bd
    exact (rigidBodyC_bijective p).injective (by rw [← hd_bd, map_zero])
  have hd0 : d.1 = 0 := by
    apply ofLp_injective 2; apply Prod.ext
    · apply ofLp_injective 2; apply Prod.ext <;> assumption
    · exact hdx_c
  exact sub_eq_zero.mp hd0

/-- `m`-dissipativity of the coupled satellite generator `A`. -/
theorem isMDissipative_satelliteA (p : SatelliteConstants) :
    IsMDissipative (satelliteA p) := by
  have hdiss := isDissipative_satelliteA p
  have h0 := zero_mem_resolventSet_satelliteA p
  set lam : ℝ := 1 / (2 * (‖LinearPMap.resolvent (satelliteA p) (0 : ℝ)‖ + 1))
  have hlam_pos : 0 < lam := by positivity
  have hsmall : ‖lam - (0 : ℝ)‖ * ‖LinearPMap.resolvent (satelliteA p) (0 : ℝ)‖ < 1 := by
    rw [sub_zero, Real.norm_of_nonneg hlam_pos.le]
    have hden : 0 < ‖LinearPMap.resolvent (satelliteA p) (0 : ℝ)‖ + 1 := by positivity
    calc lam * ‖LinearPMap.resolvent (satelliteA p) (0 : ℝ)‖
        ≤ 1 / (2 * (‖LinearPMap.resolvent (satelliteA p) (0 : ℝ)‖ + 1)) *
            (‖LinearPMap.resolvent (satelliteA p) (0 : ℝ)‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hlam_pos.le
      _ = 1 / 2 := by field_simp [hden.ne']
      _ < 1 := by norm_num
  exact hdiss.isMDissipative hlam_pos
    (LinearPMap.smul_sub_bijective
      (TauCeti.LinearPMap.mem_resolventSet_of_norm_mul_lt_one h0 hsmall)).surjective

/-- Density of `D(A)` in `SatelliteSpace p` via perturbation by `beamH`. -/
theorem dense_satelliteA_domain (p : SatelliteConstants) :
    Dense ((satelliteA p).domain : Set (SatelliteSpace p)) := by
  rw [Metric.dense_iff]
  intro x ε hε
  have hdom : Dense ((beamClampedOp p).domain : Set (BeamSpace p)) := by
    rw [← beamSemigroup_generator p, StronglyContinuousSemigroup.generator_domain]
    exact (beamSemigroup p).toStronglyContinuousSemigroup.dense_domain
  have happrox := Metric.dense_iff.mp hdom (x.fst - beamH p (rigidBodyC p x.snd)) ε hε
  rcases happrox with ⟨v_b, hv_dist, hv_mem⟩
  let w_b : BeamSpace p := v_b + beamH p (rigidBodyC p x.snd)
  obtain ⟨hv_sys, hv_bdry⟩ := (mem_beamClampedOp_domain_iff v_b).mp hv_mem
  have hw_sys : w_b ∈ (beamSysOp p).domain :=
    (beamSysOp p).domain.add_mem hv_sys (beamH_mem_domain p (rigidBodyC p x.snd))
  have hw_bdry : beamBdryOp p ⟨w_b, beamSysOp_domain_le_beamBdryOp p hw_sys⟩ =
      rigidBodyC p x.snd := by
    have hsum : (⟨w_b, beamSysOp_domain_le_beamBdryOp p hw_sys⟩ : (beamBdryOp p).domain) =
        ⟨v_b, beamSysOp_domain_le_beamBdryOp p hv_sys⟩ +
          ⟨beamH p (rigidBodyC p x.snd),
            beamSysOp_domain_le_beamBdryOp p (beamH_mem_domain p (rigidBodyC p x.snd))⟩ := rfl
    rw [hsum, LinearPMap.map_add, hv_bdry, beamBdryOp_beamH, zero_add]
  refine ⟨toLp 2 (w_b, x.snd), ?_, (mem_satelliteA_domain_iff _).mpr ⟨hw_sys, hw_bdry⟩⟩
  change dist (toLp 2 (w_b, x.snd)) x < ε
  have hdiff : dist (toLp 2 (w_b, x.snd)) x = dist v_b (x.fst - beamH p (rigidBodyC p x.snd)) := by
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖toLp 2 (w_b, x.snd) - x‖ ^ 2 =
        ‖v_b - (x.fst - beamH p (rigidBodyC p x.snd))‖ ^ 2 := by
      rw [satelliteSpace_norm_sq]
      change ‖w_b - x.fst‖ ^ 2 + ‖x.snd - x.snd‖ ^ 2 = _
      rw [sub_self, norm_zero, zero_pow two_ne_zero, add_zero]
      congr 1; dsimp only [w_b]; abel
    exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq
  rw [hdiff]; exact hv_dist

/-- Coupled flexible satellite contraction semigroup `T(t)` on `X = X_b × X_c` generated by
`A = satelliteA p`. -/
def satelliteSemigroup (p : SatelliteConstants) : ContractionSemigroup (SatelliteSpace p) :=
  (isMDissipative_satelliteA p).yosidaLimitSemigroup (dense_satelliteA_domain p)

@[simp]
theorem satelliteSemigroup_generator (p : SatelliteConstants) :
    (satelliteSemigroup p).toStronglyContinuousSemigroup.generator = satelliteA p :=
  (isMDissipative_satelliteA p).yosidaLimitSemigroup_generator _

/-- **Remark 2.6**: The coupled flexible satellite system `(A, B, C)` is impedance passive along
all classical trajectories. -/
theorem satellite_isImpedancePassiveStateSpace (p : SatelliteConstants) :
    IsImpedancePassiveStateSpace (satelliteA p) (satelliteB p) (satelliteC p) :=
  isImpedancePassiveStateSpace_of_dissipative_adjoint
    (isDissipative_satelliteA p) (adjoint_satelliteB p)

end Papers.arxiv_2204_03292
end
