module

/- Source paper attribution (adapted work):
   Adapted from: Liqun Qi, "Motion, Unit Dual Quaternion and Motion Optimization",
   arXiv:2212.11593 (v1), https://arxiv.org/abs/2212.11593. Copyright (c) 2022 Liqun Qi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original author is implied.
-/

public import PaperLib.Algebra.Quaternion.AxisAngle
public import PaperLib.Algebra.Quaternion.DualQuaternion
public import PaperLib.Algebra.Quaternion.SpatialRotation

/-!
# Core Definitions for Motions, Unit Quaternions, and Unit Dual Quaternions

Shared definitions and `@[simp]` / `*_def` lemmas for Liqun Qi, *Motion, Unit Dual Quaternion
and Motion Optimization* (`arXiv:2212.11593v1`, `main.tex`,
Section 2), inside `namespace Papers.arxiv_2212_11593`.
-/

public section

namespace Papers.arxiv_2212_11593

open DualNumber TrivSqZeroExt
open scoped Quaternion RealInnerProductSpace

/-- Symmetric real inner product `⟨p, q⟩ = Re(p * q* + q * p*)` on `ℍ[ℝ]`. -/
@[nolint defsWithUnderscore]
def quatInner (p q : ℍ[ℝ]) : ℝ :=
  (p * star q + q * star p).re

theorem quatInner_def (p q : ℍ[ℝ]) : quatInner p q = (p * star q + q * star p).re := by rfl

/-- The exceptional scalar unit quaternion `-1 : unitary ℍ[ℝ]`. -/
@[nolint defsWithUnderscore]
def negOneUnitary : unitary ℍ[ℝ] :=
  ⟨-1, by rw [Quaternion.mem_unitary_iff_normSq_eq_one, Quaternion.normSq_neg, map_one]⟩

@[simp, grind =] theorem coe_negOneUnitary : (negOneUnitary : ℍ[ℝ]) = -1 := by rfl

/-- Underlying quaternion of the UQ operator `U : ℝ³ → unitary ℍ[ℝ]`. -/
@[nolint defsWithUnderscore]
noncomputable def uqOpRaw (r : EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ] :=
  if r ≠ 0 then
    Quaternion.mkVec (Real.cos (‖r‖ / 2)) (Real.sin (‖r‖ / 2) • (‖r‖⁻¹ • r))
  else 1

theorem uqOpRaw_def (r : EuclideanSpace ℝ (Fin 3)) :
    uqOpRaw r =
      if r ≠ 0 then
        Quaternion.mkVec (Real.cos (‖r‖ / 2)) (Real.sin (‖r‖ / 2) • (‖r‖⁻¹ • r))
      else 1 := by rfl

/-- For every rotation vector `r`, `uqOpRaw r` is a unit quaternion. -/
theorem uqOpRaw_mem_unitary (r : EuclideanSpace ℝ (Fin 3)) :
    uqOpRaw r ∈ unitary ℍ[ℝ] := by
  by_cases hr : r = 0
  · simp [uqOpRaw_def, hr]
  · have hnorm : 0 < ‖r‖ := norm_pos_iff.mpr hr
    have hunit : ‖‖r‖⁻¹ • r‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne']
    rw [uqOpRaw_def, ite_eq_left hr, ← Quaternion.axisAngleQuat_def,
      Quaternion.mem_unitary_iff_normSq_eq_one]
    exact Quaternion.normSq_axisAngleQuat hunit (‖r‖ / 2)

/-- The UQ operator `U : EuclideanSpace ℝ (Fin 3) → unitary ℍ[ℝ]`. -/
@[nolint defsWithUnderscore]
noncomputable def uqOp (r : EuclideanSpace ℝ (Fin 3)) : unitary ℍ[ℝ] :=
  ⟨uqOpRaw r, uqOpRaw_mem_unitary r⟩

theorem uqOp_def (r : EuclideanSpace ℝ (Fin 3)) :
    uqOp r = ⟨uqOpRaw r, uqOpRaw_mem_unitary r⟩ := by rfl

@[simp, grind =]
theorem coe_uqOp (r : EuclideanSpace ℝ (Fin 3)) : ((uqOp r : unitary ℍ[ℝ]) : ℍ[ℝ]) = uqOpRaw r := by
  rfl

/-- The rotation operator `R : unitary ℍ[ℝ] → EuclideanSpace ℝ (Fin 3)`. -/
@[nolint defsWithUnderscore]
noncomputable def rotOp (q : unitary ℍ[ℝ]) : EuclideanSpace ℝ (Fin 3) :=
  if (q : ℍ[ℝ]).re ^ 2 ≠ 1 then
    ((2 * Real.arccos (q : ℍ[ℝ]).re) /
      Real.sqrt ((q : ℍ[ℝ]).imI ^ 2 + (q : ℍ[ℝ]).imJ ^ 2 + (q : ℍ[ℝ]).imK ^ 2)) •
      (q : ℍ[ℝ]).vecPart
  else 0

theorem rotOp_def (q : unitary ℍ[ℝ]) :
    rotOp q =
      if (q : ℍ[ℝ]).re ^ 2 ≠ 1 then
        ((2 * Real.arccos (q : ℍ[ℝ]).re) /
          Real.sqrt ((q : ℍ[ℝ]).imI ^ 2 + (q : ℍ[ℝ]).imJ ^ 2 + (q : ℍ[ℝ]).imK ^ 2)) •
          (q : ℍ[ℝ]).vecPart
      else 0 := by rfl

/-- The set `𝕊 = {r ∈ ℝ³ | ‖r‖² < 4π²}` of basic rotation vectors. -/
@[nolint defsWithUnderscore]
def basicRotationSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {r | ‖r‖ ^ 2 < 4 * Real.pi ^ 2}

theorem basicRotationSet_def : basicRotationSet = {r | ‖r‖ ^ 2 < 4 * Real.pi ^ 2} := by rfl

@[simp, grind =]
theorem mem_basicRotationSet_iff {r : EuclideanSpace ℝ (Fin 3)} :
    r ∈ basicRotationSet ↔ ‖r‖ ^ 2 < 4 * Real.pi ^ 2 := by rfl

/-- Construct `q + qd ε : ℍ[ℝ[ε]]` from standard part `q` and dual part `qd`. -/
@[nolint defsWithUnderscore]
def mkDualQuat (q qd : ℍ[ℝ]) : ℍ[ℝ[ε]] :=
  Quaternion.dualNumberEquiv.symm (inl q + inr qd)

theorem mkDualQuat_def (q qd : ℍ[ℝ]) :
    mkDualQuat q qd = Quaternion.dualNumberEquiv.symm (inl q + inr qd) := by rfl

/-- Standard quaternion part of `q : ℍ[ℝ[ε]]`. -/
@[nolint defsWithUnderscore]
def stdPart (q : ℍ[ℝ[ε]]) : ℍ[ℝ] := (Quaternion.dualNumberEquiv q).fst

theorem stdPart_def (q : ℍ[ℝ[ε]]) : stdPart q = (Quaternion.dualNumberEquiv q).fst := by rfl

/-- Dual quaternion part of `q : ℍ[ℝ[ε]]`. -/
@[nolint defsWithUnderscore]
def dualPart (q : ℍ[ℝ[ε]]) : ℍ[ℝ] := (Quaternion.dualNumberEquiv q).snd

theorem dualPart_def (q : ℍ[ℝ[ε]]) : dualPart q = (Quaternion.dualNumberEquiv q).snd := by rfl

@[simp, grind =] theorem stdPart_mkDualQuat (q qd : ℍ[ℝ]) : stdPart (mkDualQuat q qd) = q := by
  rw [stdPart_def, mkDualQuat_def, AlgEquiv.apply_symm_apply]; simp

@[simp, grind =] theorem dualPart_mkDualQuat (q qd : ℍ[ℝ]) : dualPart (mkDualQuat q qd) = qd := by
  rw [dualPart_def, mkDualQuat_def, AlgEquiv.apply_symm_apply]; simp

@[simp, grind =] theorem mkDualQuat_stdPart_dualPart (q : ℍ[ℝ[ε]]) :
    mkDualQuat (stdPart q) (dualPart q) = q := by
  apply Quaternion.dualNumberEquiv.injective
  rw [mkDualQuat_def, AlgEquiv.apply_symm_apply]
  ext1 <;> simp [stdPart_def, dualPart_def]

/-- Dual-number magnitude `|q̂| : ℝ[ε]` of `q : ℍ[ℝ[ε]]`. -/
@[nolint defsWithUnderscore]
noncomputable def dualQuatMagnitude (q : ℍ[ℝ[ε]]) : DualNumber ℝ :=
  if stdPart q ≠ 0 then
    inl ‖stdPart q‖ + inr (quatInner (stdPart q) (dualPart q) / (2 * ‖stdPart q‖))
  else
    inr ‖dualPart q‖

theorem dualQuatMagnitude_def (q : ℍ[ℝ[ε]]) :
    dualQuatMagnitude q =
      if stdPart q ≠ 0 then
        inl ‖stdPart q‖ + inr (quatInner (stdPart q) (dualPart q) / (2 * ‖stdPart q‖))
      else
        inr ‖dualPart q‖ := by rfl

/-- The scalar unit dual quaternion `-1 : unitary ℍ[ℝ[ε]]`. -/
@[nolint defsWithUnderscore]
def negOneUnitaryDual : unitary ℍ[ℝ[ε]] :=
  ⟨-1, by rw [Quaternion.mem_unitary_iff_normSq_eq_one, Quaternion.normSq_neg, map_one]⟩

@[simp, grind =] theorem coe_negOneUnitaryDual : (negOneUnitaryDual : ℍ[ℝ[ε]]) = -1 := by rfl

/-- A six-dimensional rigid motion `x = (r, t)`, pairing a rotation and translation vector. -/
@[nolint defsWithUnderscore]
abbrev Motion : Type := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)

/-- Dual quaternion operator `U_d : Motion → ℍ[ℝ]`, `U_d(r, t) = (1/2) • (U(r) * ofVec t)`. -/
@[nolint defsWithUnderscore]
noncomputable def dualQuatOp (x : Motion) : ℍ[ℝ] :=
  (1 / 2 : ℝ) • ((uqOp x.1 : ℍ[ℝ]) * Quaternion.ofVec x.2)

theorem dualQuatOp_def (x : Motion) :
    dualQuatOp x = (1 / 2 : ℝ) • ((uqOp x.1 : ℍ[ℝ]) * Quaternion.ofVec x.2) := by rfl

/-- Underlying dual quaternion `U(r) + U_d(x) ε : ℍ[ℝ[ε]]` of `x : Motion`. -/
@[nolint defsWithUnderscore]
noncomputable def udqOpRaw (x : Motion) : ℍ[ℝ[ε]] :=
  mkDualQuat (uqOp x.1 : ℍ[ℝ]) (dualQuatOp x)

theorem udqOpRaw_def (x : Motion) :
    udqOpRaw x = mkDualQuat (uqOp x.1 : ℍ[ℝ]) (dualQuatOp x) := by rfl

/-- For every motion `x : Motion`, `udqOpRaw x` is a unit dual quaternion. -/
theorem udqOpRaw_mem_unitary (x : Motion) : udqOpRaw x ∈ unitary ℍ[ℝ[ε]] := by
  rw [Quaternion.mem_unitary_dualNumber_iff, ← stdPart_def, ← dualPart_def, udqOpRaw_def,
    stdPart_mkDualQuat, dualPart_mkDualQuat, dualQuatOp_def,
    ← Quaternion.mem_unitary_iff_normSq_eq_one]
  refine ⟨(uqOp x.1).2, ?_⟩
  rw [Quaternion.star_smul, star_mul, Quaternion.star_ofVec, mul_smul_comm, ← mul_assoc,
    mul_neg, neg_mul, smul_neg, ← Quaternion.ofVec_rotateVec, Quaternion.re_neg,
    Quaternion.re_smul, Quaternion.re_ofVec, smul_zero, neg_zero, mul_zero]

/-- The UDQ operator `Û : Motion → unitary ℍ[ℝ[ε]]`. -/
@[nolint defsWithUnderscore]
noncomputable def udqOp (x : Motion) : unitary ℍ[ℝ[ε]] :=
  ⟨udqOpRaw x, udqOpRaw_mem_unitary x⟩

theorem udqOp_def (x : Motion) : udqOp x = ⟨udqOpRaw x, udqOpRaw_mem_unitary x⟩ := by rfl

@[simp, grind =]
theorem coe_udqOp (x : Motion) : ((udqOp x : unitary ℍ[ℝ[ε]]) : ℍ[ℝ[ε]]) = udqOpRaw x := by rfl

/-- Projection extracting the standard unit quaternion `stdPart q ∈ unitary ℍ[ℝ]`. -/
@[nolint defsWithUnderscore]
def stdUnit (q : unitary ℍ[ℝ[ε]]) : unitary ℍ[ℝ] :=
  ⟨stdPart (q : ℍ[ℝ[ε]]), by
    rw [stdPart_def]
    exact (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr
      ((Quaternion.mem_unitary_dualNumber_iff (q : ℍ[ℝ[ε]])).mp q.2).1⟩

theorem stdUnit_def (q : unitary ℍ[ℝ[ε]]) :
    stdUnit q =
      ⟨stdPart (q : ℍ[ℝ[ε]]), by
        rw [stdPart_def]
        exact (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr
          ((Quaternion.mem_unitary_dualNumber_iff (q : ℍ[ℝ[ε]])).mp q.2).1⟩ := by rfl

@[simp, grind =]
theorem coe_stdUnit (q : unitary ℍ[ℝ[ε]]) : (stdUnit q : ℍ[ℝ]) = stdPart (q : ℍ[ℝ[ε]]) := by rfl

/-- Vector-quaternion translation operator `T̃(q̂) = 2 • ((stdUnit q)⁻¹ * dualPart q)`. -/
@[nolint defsWithUnderscore]
noncomputable def transQuatOp (q : unitary ℍ[ℝ[ε]]) : ℍ[ℝ] :=
  (2 : ℝ) • ((stdUnit q : ℍ[ℝ])⁻¹ * dualPart (q : ℍ[ℝ[ε]]))

theorem transQuatOp_def (q : unitary ℍ[ℝ[ε]]) :
    transQuatOp q = (2 : ℝ) • ((stdUnit q : ℍ[ℝ])⁻¹ * dualPart (q : ℍ[ℝ[ε]])) := by rfl

/-- Translation operator `T : unitary ℍ[ℝ[ε]] → EuclideanSpace ℝ (Fin 3)`. -/
@[nolint defsWithUnderscore]
noncomputable def transOp (q : unitary ℍ[ℝ[ε]]) : EuclideanSpace ℝ (Fin 3) :=
  (transQuatOp q).vecPart

theorem transOp_def (q : unitary ℍ[ℝ[ε]]) : transOp q = (transQuatOp q).vecPart := by rfl

/-- Motion operator `M : unitary ℍ[ℝ[ε]] → Motion`. -/
@[nolint defsWithUnderscore]
noncomputable def motionOp (q : unitary ℍ[ℝ[ε]]) : Motion :=
  (rotOp (stdUnit q), transOp q)

theorem motionOp_def (q : unitary ℍ[ℝ[ε]]) :
    motionOp q = (rotOp (stdUnit q), transOp q) := by rfl

@[simp, grind =]
theorem fst_motionOp (q : unitary ℍ[ℝ[ε]]) : (motionOp q).1 = rotOp (stdUnit q) := by rfl

@[simp, grind =]
theorem snd_motionOp (q : unitary ℍ[ℝ[ε]]) : (motionOp q).2 = transOp q := by rfl

end Papers.arxiv_2212_11593
