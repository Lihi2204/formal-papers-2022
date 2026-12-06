module

/- Source paper attribution (adapted work):
   Adapted from: Liqun Qi, "Motion, Unit Dual Quaternion and Motion Optimization",
   arXiv:2212.11593 (v1), https://arxiv.org/abs/2212.11593. Copyright (c) 2022 Liqun Qi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original author is implied.
-/

public import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
public import Papers.arxiv_2212_11593.UnitDualQuaternion

/-!
# Exponential Bridge, Idle/Inverse Rotations, and Inverse Motions

This module formalizes Section 4 (lines 357–406) of Liqun Qi, *Motion, Unit Dual Quaternion and
Motion Optimization* (`arXiv:2212.11593v1`), inside `namespace Papers.arxiv_2212_11593`,
analyzing the exponential/logarithmic bridge and the algebraic properties of `rotOp`, `uqOp`,
`transOp`, `dualQuatOp`, `motionOp`, and `udqOp` under identity and inversion:

1. **Quaternion exponential bridge and non-additivity**: exponential formulas
   `NormedSpace.exp ((1 / 2 : ℝ) • Quaternion.ofVec r) = (uqOp r : ℍ[ℝ])` and
   `NormedSpace.exp (Quaternion.mkVec 0 ((1 / 2 : ℝ) • rotOp q)) = (q : ℍ[ℝ])`
   (`q ≠ negOneUnitary`), plus non-commuting witnesses for failure of exponential additivity and
   additivity of `rotOp` and `motionOp`.
2. **Idle and inverse rotations (Theorem 4.1(a)–(b))**: evaluation of `rotOp`, `uqOp`,
   `motionOp`, and `udqOp` at identity / zero elements, and global inversion identities
   `uqOp (-r) = (uqOp r)⁻¹` and `rotOp q⁻¹ = -rotOp q`.
3. **Inverse motions and unit dual quaternions (Theorem 4.1(c))**: commutator product formula for
   `udqOp x * udqOp (-x)`, universal twisted inversion formulas `udqOp_inv_eq`,
   `udqOp_neg_eq_inv_twisted`, `transOp_mul`, `transOp_inv`, and `motionOp_inv_eq`, fixed-axis and
   commutativity criteria for `udqOp (-x) = (udqOp x)⁻¹` and `motionOp q⁻¹ = -motionOp q`,
   collinear screw-motion specialization and non-vacuity witness
   `exists_nontrivial_udqOp_neg_eq_inv`, and concrete counterexamples
   `inverseMotionCounterexample` and `inverseUDQCounterexample`.
-/

public section

namespace Papers.arxiv_2212_11593

open DualNumber TrivSqZeroExt
open scoped Quaternion RealInnerProductSpace

/-! ### Private Euclidean and quaternion helpers -/

section Helpers

private lemma norm_toLp_fin3_sq (x y z : ℝ) :
    ‖(WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    RCLike.inner_apply, starRingEnd_apply, star_trivial]
  ring

private lemma norm_toLp_fin3_eq_one {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    ‖(WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [norm_toLp_fin3_sq, h]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3))]

private lemma norm_ofVec (v : EuclideanSpace ℝ (Fin 3)) : ‖Quaternion.ofVec v‖ = ‖v‖ := by
  have hsq : ‖Quaternion.ofVec v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_ofVec]
  nlinarith [norm_nonneg (Quaternion.ofVec v), norm_nonneg v]

private lemma ofVec_neg (v : EuclideanSpace ℝ (Fin 3)) :
    Quaternion.ofVec (-v) = -Quaternion.ofVec v := by
  calc Quaternion.ofVec (-v) = Quaternion.ofVec ((-1 : ℝ) • v) := by rw [neg_one_smul]
    _ = (-1 : ℝ) • Quaternion.ofVec v := Quaternion.ofVec_smul (-1) v
    _ = -Quaternion.ofVec v := neg_one_smul ℝ (Quaternion.ofVec v)

private lemma ofVec_sub (u v : EuclideanSpace ℝ (Fin 3)) :
    Quaternion.ofVec (u - v) = Quaternion.ofVec u - Quaternion.ofVec v := by
  rw [sub_eq_add_neg, Quaternion.ofVec_add, ofVec_neg, ← sub_eq_add_neg]

private lemma coe_add_ofVec_eq_mkVec (u : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (u : ℍ[ℝ]) + Quaternion.ofVec v = Quaternion.mkVec u v := by
  rw [Quaternion.ofVec_def]
  ext <;> simp

private lemma coe_inv_eq_inv_coe (u : unitary ℍ[ℝ]) :
    ((u⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) = (u : ℍ[ℝ])⁻¹ := by
  rw [coe_inv_unitary, inv_coe_unitary]

private lemma mul_star_coe_unitary (u : unitary ℍ[ℝ]) :
    (u : ℍ[ℝ]) * star (u : ℍ[ℝ]) = 1 := by
  rw [Quaternion.self_mul_star, normSq_coe_unitary, Quaternion.coe_one]

private lemma star_mul_coe_unitary (u : unitary ℍ[ℝ]) :
    star (u : ℍ[ℝ]) * (u : ℍ[ℝ]) = 1 := by
  rw [Quaternion.star_mul_self, normSq_coe_unitary, Quaternion.coe_one]

private lemma rotateVec_coe_unitary_eq_self_iff_commute (u : unitary ℍ[ℝ])
    (v : EuclideanSpace ℝ (Fin 3)) :
    Quaternion.rotateVec (u : ℍ[ℝ]) v = v ↔
      (u : ℍ[ℝ]) * Quaternion.ofVec v = Quaternion.ofVec v * (u : ℍ[ℝ]) := by
  rw [← Quaternion.ofVec_inj, Quaternion.ofVec_rotateVec]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc (u : ℍ[ℝ]) * Quaternion.ofVec v
        = ((u : ℍ[ℝ]) * Quaternion.ofVec v * star (u : ℍ[ℝ])) * (u : ℍ[ℝ]) := by
          rw [mul_assoc, mul_assoc, star_mul_coe_unitary, mul_one]
      _ = Quaternion.ofVec v * (u : ℍ[ℝ]) := by rw [h]
  · rw [h, mul_assoc, mul_star_coe_unitary, mul_one]

end Helpers

/-! ### 1. Quaternion exponential bridge and non-additivity -/

section ExponentialAndNonAdditivity

/-- Exponential representation of the unit-quaternion operator `uqOp`: for every
three-dimensional rotation vector `r : EuclideanSpace ℝ (Fin 3)`,
`NormedSpace.exp ((1 / 2 : ℝ) • Quaternion.ofVec r) = (uqOp r : ℍ[ℝ])`. -/
theorem exp_half_ofVec_eq_uqOp (r : EuclideanSpace ℝ (Fin 3)) :
    NormedSpace.exp ((1 / 2 : ℝ) • Quaternion.ofVec r) = (uqOp r : ℍ[ℝ]) := by
  by_cases hr : r = 0
  · rw [hr, Quaternion.ofVec_zero, smul_zero, NormedSpace.exp_zero, uqOp_zero, OneMemClass.coe_one]
  · have hnorm_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
    have hre : ((1 / 2 : ℝ) • Quaternion.ofVec r).re = 0 := by
      rw [Quaternion.re_smul, Quaternion.re_ofVec, smul_zero]
    have hnorm_half : ‖(1 / 2 : ℝ) • Quaternion.ofVec r‖ = ‖r‖ / 2 := by
      rw [norm_smul, norm_ofVec, Real.norm_of_nonneg (by positivity)]
      ring
    rw [Quaternion.exp_of_re_eq_zero _ hre, hnorm_half, smul_smul]
    have hcoeff : Real.sin (‖r‖ / 2) / (‖r‖ / 2) * (1 / 2) = Real.sin (‖r‖ / 2) * ‖r‖⁻¹ := by
      field_simp [hnorm_pos.ne']
    rw [hcoeff, mul_smul, ← Quaternion.ofVec_smul, ← Quaternion.ofVec_smul,
      coe_add_ofVec_eq_mkVec, coe_uqOp, uqOpRaw_of_ne_zero hr]

/-- Exponential-logarithm identity for `rotOp`: for every unit quaternion `q : unitary ℍ[ℝ]` with
`q ≠ negOneUnitary`, `NormedSpace.exp (Quaternion.mkVec 0 ((1 / 2 : ℝ) • rotOp q)) = (q : ℍ[ℝ])`. -/
theorem exp_half_ofVec_rotOp {q : unitary ℍ[ℝ]} (hq : q ≠ negOneUnitary) :
    NormedSpace.exp (Quaternion.mkVec 0 ((1 / 2 : ℝ) • rotOp q)) = (q : ℍ[ℝ]) := by
  rw [← Quaternion.ofVec_def, Quaternion.ofVec_smul, exp_half_ofVec_eq_uqOp, uqOp_rotOp hq]

/-- Sharpness of `q ≠ negOneUnitary` in `exp_half_ofVec_rotOp`: at `negOneUnitary`,
`rotOp negOneUnitary = 0`, so `NormedSpace.exp (Quaternion.mkVec 0 ((1 / 2 : ℝ) • rotOp (-1)))`
evaluates to `1` rather than `-1`. -/
theorem exp_half_ofVec_rotOp_negOneUnitary_ne :
    NormedSpace.exp (Quaternion.mkVec 0 ((1 / 2 : ℝ) • rotOp negOneUnitary)) ≠
      (negOneUnitary : ℍ[ℝ]) := by
  rw [rotOp_negOneUnitary, smul_zero, Quaternion.mkVec_zero, NormedSpace.exp_zero,
    coe_negOneUnitary]
  intro h
  have hre := congrArg QuaternionAlgebra.re h
  norm_num at hre

/-- There exist pure quaternions `u, v : ℍ[ℝ]` such that
`NormedSpace.exp (u + v) ≠ NormedSpace.exp u * NormedSpace.exp v`. -/
theorem exists_pure_exp_add_ne_mul :
    ∃ u v : ℍ[ℝ], u.IsPure ∧ v.IsPure ∧
      NormedSpace.exp (u + v) ≠ NormedSpace.exp u * NormedSpace.exp v := by
  let u : ℍ[ℝ] := (Real.pi / 2) • Quaternion.basisI ℝ
  let v : ℍ[ℝ] := (Real.pi / 2) • Quaternion.basisJ ℝ
  have hu_pure : u.IsPure := Quaternion.isPure_basisI.smul (Real.pi / 2)
  have hv_pure : v.IsPure := Quaternion.isPure_basisJ.smul (Real.pi / 2)
  have hpi2 : 0 < Real.pi / 2 := by positivity
  have hnorm_I : ‖(Quaternion.basisI ℝ : ℍ[ℝ])‖ = 1 := by
    have hsq : ‖(Quaternion.basisI ℝ : ℍ[ℝ])‖ ^ 2 = 1 := by
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_basisI]
    nlinarith [norm_nonneg (Quaternion.basisI ℝ : ℍ[ℝ])]
  have hnorm_J : ‖(Quaternion.basisJ ℝ : ℍ[ℝ])‖ = 1 := by
    have hsq : ‖(Quaternion.basisJ ℝ : ℍ[ℝ])‖ ^ 2 = 1 := by
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_basisJ]
    nlinarith [norm_nonneg (Quaternion.basisJ ℝ : ℍ[ℝ])]
  have hexp_u : NormedSpace.exp u = Quaternion.basisI ℝ := by
    have hnu : ‖u‖ = Real.pi / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hpi2.le, hnorm_I, mul_one]
    rw [Quaternion.exp_of_re_eq_zero u hu_pure.re_eq_zero, hnu, Real.cos_pi_div_two,
      Real.sin_pi_div_two, Quaternion.coe_zero, zero_add,
      show u = (Real.pi / 2) • Quaternion.basisI ℝ from rfl,
      smul_smul, div_mul_cancel₀ _ hpi2.ne', one_smul]
  have hexp_v : NormedSpace.exp v = Quaternion.basisJ ℝ := by
    have hnv : ‖v‖ = Real.pi / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hpi2.le, hnorm_J, mul_one]
    rw [Quaternion.exp_of_re_eq_zero v hv_pure.re_eq_zero, hnv, Real.cos_pi_div_two,
      Real.sin_pi_div_two, Quaternion.coe_zero, zero_add,
      show v = (Real.pi / 2) • Quaternion.basisJ ℝ from rfl,
      smul_smul, div_mul_cancel₀ _ hpi2.ne', one_smul]
  refine ⟨u, v, hu_pure, hv_pure, fun h ↦ ?_⟩
  have huv_pure : (u + v).IsPure := hu_pure.add hv_pure
  have himK_lhs : (NormedSpace.exp (u + v)).imK = 0 := by
    rw [Quaternion.exp_of_re_eq_zero (u + v) huv_pure.re_eq_zero]
    simp [u, v]
  have himK_rhs : (NormedSpace.exp u * NormedSpace.exp v).imK = 1 := by
    rw [hexp_u, hexp_v]
    simp
  rw [h, himK_rhs] at himK_lhs
  norm_num at himK_lhs

/-- There exist unit quaternions `p, q : unitary ℍ[ℝ]` such that
`rotOp (p * q) ≠ rotOp p + rotOp q`. -/
theorem exists_rotOp_mul_ne_add :
    ∃ p q : unitary ℍ[ℝ], rotOp (p * q) ≠ rotOp p + rotOp q := by
  let p : unitary ℍ[ℝ] :=
    ⟨Quaternion.basisI ℝ, by rw [Quaternion.mem_unitary_iff_normSq_eq_one,
      Quaternion.normSq_basisI]⟩
  let q : unitary ℍ[ℝ] :=
    ⟨Quaternion.basisJ ℝ, by rw [Quaternion.mem_unitary_iff_normSq_eq_one,
      Quaternion.normSq_basisJ]⟩
  refine ⟨p, q, fun h ↦ ?_⟩
  have hp_re : (p : ℍ[ℝ]).re ^ 2 ≠ 1 := by simp [p]
  have hq_re : (q : ℍ[ℝ]).re ^ 2 ≠ 1 := by simp [q]
  have hpq_coe : ((p * q : unitary ℍ[ℝ]) : ℍ[ℝ]) = Quaternion.basisK ℝ := by
    rw [MulMemClass.coe_mul]
    ext <;> simp [p, q]
  have hpq_re : ((p * q : unitary ℍ[ℝ]) : ℍ[ℝ]).re ^ 2 ≠ 1 := by
    rw [hpq_coe]
    simp
  have hp2 : (rotOp p) 2 = 0 := by
    rw [rotOp_of_re_sq_ne_one hp_re, PiLp.smul_apply, Quaternion.vecPart_def]
    simp [p]
  have hq2 : (rotOp q) 2 = 0 := by
    rw [rotOp_of_re_sq_ne_one hq_re, PiLp.smul_apply, Quaternion.vecPart_def]
    simp [q]
  have hpq2 : (rotOp (p * q)) 2 = Real.pi := by
    rw [rotOp_of_re_sq_ne_one hpq_re, hpq_coe, PiLp.smul_apply, Quaternion.vecPart_def]
    simp only [Quaternion.re_basisK, Quaternion.imI_basisK, Quaternion.imJ_basisK,
      Quaternion.imK_basisK, Real.arccos_zero, Matrix.cons_val, smul_eq_mul]
    norm_num
    ring
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
  rw [hpq2, PiLp.add_apply, hp2, hq2, add_zero] at h2
  exact Real.pi_ne_zero h2

/-- There exist unit dual quaternions `p, q : unitary ℍ[ℝ[ε]]` such that
`motionOp (p * q) ≠ motionOp p + motionOp q`. -/
theorem exists_motionOp_mul_ne_add :
    ∃ p q : unitary ℍ[ℝ[ε]], motionOp (p * q) ≠ motionOp p + motionOp q := by
  obtain ⟨p, q, hpq⟩ := exists_rotOp_mul_ne_add
  let P : unitary ℍ[ℝ[ε]] :=
    ⟨mkDualQuat (p : ℍ[ℝ]) 0,
      mkDualQuat_mem_unitary_iff_exists_isPure.mpr ⟨p.2, 0, Quaternion.isPure_zero, by simp⟩⟩
  let Q : unitary ℍ[ℝ[ε]] :=
    ⟨mkDualQuat (q : ℍ[ℝ]) 0,
      mkDualQuat_mem_unitary_iff_exists_isPure.mpr ⟨q.2, 0, Quaternion.isPure_zero, by simp⟩⟩
  have hP : stdUnit P = p := by
    apply Subtype.ext
    simp [P]
  have hQ : stdUnit Q = q := by
    apply Subtype.ext
    simp [Q]
  refine ⟨P, Q, fun h ↦ hpq ?_⟩
  have h1 := congrArg Prod.fst h
  simpa [fst_motionOp, stdUnit_mul, hP, hQ] using h1

end ExponentialAndNonAdditivity

/-! ### 2. Idle and inverse rotations (Theorem 4.1(a)–(b)) -/

section IdleAndInverseRotations

/-- Evaluation of the rotation, UQ, motion, and UDQ operators on idle rotations and motions:
`rotOp 1 = 0`, `uqOp 0 = 1`, `motionOp 1 = 0`, and `udqOp 0 = 1`. -/
theorem idle_rotation_and_motion :
    rotOp 1 = 0 ∧ uqOp 0 = 1 ∧ motionOp 1 = 0 ∧ udqOp 0 = 1 :=
  ⟨rotOp_one, uqOp_zero, motionOp_one, udqOp_zero⟩

/-- Negating a rotation vector inverts its image under `uqOp`:
`uqOp (-r) = (uqOp r)⁻¹` for every `r : EuclideanSpace ℝ (Fin 3)`. -/
@[simp, grind =]
theorem uqOp_neg (r : EuclideanSpace ℝ (Fin 3)) :
    uqOp (-r) = (uqOp r)⁻¹ := by
  apply Subtype.ext
  rw [coe_uqOp, coe_inv_unitary, coe_uqOp]
  by_cases hr : r = 0
  · rw [hr, neg_zero, uqOpRaw_zero, star_one]
  · have hnr : -r ≠ 0 := neg_ne_zero.mpr hr
    rw [uqOpRaw_of_ne_zero hnr, uqOpRaw_of_ne_zero hr, norm_neg, smul_neg, smul_neg,
      Quaternion.star_mkVec]

/-- Inverting any unit quaternion negates its image under `rotOp`:
`rotOp q⁻¹ = -rotOp q` for every `q : unitary ℍ[ℝ]` (including `1` and `negOneUnitary`). -/
@[simp, grind =]
theorem rotOp_inv (q : unitary ℍ[ℝ]) :
    rotOp q⁻¹ = -rotOp q := by
  have hre_inv : ((q⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]).re = (q : ℍ[ℝ]).re := by
    rw [coe_inv_unitary, Quaternion.re_star]
  have him_sq :
      ((q⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]).imI ^ 2 +
          ((q⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]).imJ ^ 2 +
          ((q⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]).imK ^ 2 =
        (q : ℍ[ℝ]).imI ^ 2 + (q : ℍ[ℝ]).imJ ^ 2 + (q : ℍ[ℝ]).imK ^ 2 := by
    simp [coe_inv_unitary]
  by_cases hre : (q : ℍ[ℝ]).re ^ 2 = 1
  · have hre' : ((q⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]).re ^ 2 = 1 := by rw [hre_inv, hre]
    rw [rotOp_of_re_sq_eq_one hre', rotOp_of_re_sq_eq_one hre, neg_zero]
  · have hre' : ((q⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]).re ^ 2 ≠ 1 := by rw [hre_inv]; exact hre
    rw [rotOp_of_re_sq_ne_one hre', rotOp_of_re_sq_ne_one hre, hre_inv, him_sq,
      coe_inv_unitary, Quaternion.vecPart_star, smul_neg]

/-- Combined global inversion laws for `uqOp` and `rotOp`. -/
theorem uqOp_neg_and_rotOp_inv :
    (∀ r : EuclideanSpace ℝ (Fin 3), uqOp (-r) = (uqOp r)⁻¹) ∧
      (∀ q : unitary ℍ[ℝ], rotOp q⁻¹ = -rotOp q) :=
  ⟨uqOp_neg, rotOp_inv⟩

end IdleAndInverseRotations

/-! ### 3. Inverse motions and unit dual quaternions (Theorem 4.1(c)) -/

section InverseMotions

/-- Formula for `dualQuatOp` on a negated motion `-x`:
`dualQuatOp (-x) = -(1 / 2 : ℝ) • (((uqOp x.1)⁻¹ : ℍ[ℝ]) * Quaternion.ofVec x.2)`. -/
theorem dualQuatOp_neg (x : Motion) :
    dualQuatOp (-x) = -(1 / 2 : ℝ) • (((uqOp x.1)⁻¹ : ℍ[ℝ]) * Quaternion.ofVec x.2) := by
  rw [dualQuatOp_def, Prod.fst_neg, Prod.snd_neg, uqOp_neg, coe_inv_eq_inv_coe, ofVec_neg,
    mul_neg, smul_neg, ← neg_smul]

/-- Explicit standard/dual expansion of `udqOp (-x)` in `ℍ[ℝ[ε]]`:
`((udqOp (-x) : unitary ℍ[ℝ[ε]]) : ℍ[ℝ[ε]]) =
  mkDualQuat ((uqOp x.1)⁻¹ : ℍ[ℝ])
    (-(1 / 2 : ℝ) • (((uqOp x.1)⁻¹ : ℍ[ℝ]) * Quaternion.ofVec x.2))`. -/
theorem coe_udqOp_neg (x : Motion) :
    ((udqOp (-x) : unitary ℍ[ℝ[ε]]) : ℍ[ℝ[ε]]) =
      mkDualQuat ((uqOp x.1)⁻¹ : ℍ[ℝ])
        (-(1 / 2 : ℝ) • (((uqOp x.1)⁻¹ : ℍ[ℝ]) * Quaternion.ofVec x.2)) := by
  rw [coe_udqOp, udqOpRaw_def, Prod.fst_neg, uqOp_neg, coe_inv_eq_inv_coe, dualQuatOp_neg]

/-- Explicit standard/dual expansion of `(udqOp x)⁻¹` in `ℍ[ℝ[ε]]`, showing the reversed
multiplication order `Quaternion.ofVec x.2 * ((uqOp x.1)⁻¹ : ℍ[ℝ])` in the dual part. -/
theorem coe_inv_udqOp (x : Motion) :
    (((udqOp x)⁻¹ : unitary ℍ[ℝ[ε]]) : ℍ[ℝ[ε]]) =
      mkDualQuat ((uqOp x.1)⁻¹ : ℍ[ℝ])
        (-(1 / 2 : ℝ) • (Quaternion.ofVec x.2 * ((uqOp x.1)⁻¹ : ℍ[ℝ]))) := by
  rw [coe_inv_unitary_dualNumber, coe_udqOp, udqOpRaw_def, star_mkDualQuat, dualQuatOp_def,
    Quaternion.star_smul, star_mul, Quaternion.star_ofVec, ← inv_coe_unitary, neg_mul, smul_neg,
    ← neg_smul]

/-- Universal product formula for `udqOp x * udqOp (-x)` in `ℍ[ℝ[ε]]`: the dual part measures the
failure of `uqOp x.1` to fix `x.2` under `Quaternion.rotateVec`. -/
theorem coe_udqOp_mul_udqOp_neg (x : Motion) :
    ((udqOp x * udqOp (-x) : unitary ℍ[ℝ[ε]]) : ℍ[ℝ[ε]]) =
      mkDualQuat 1
        ((1 / 2 : ℝ) • Quaternion.ofVec (Quaternion.rotateVec (uqOp x.1 : ℍ[ℝ]) x.2 - x.2)) := by
  rw [MulMemClass.coe_mul, coe_udqOp_neg, coe_udqOp, udqOpRaw_def, dualQuatOp_def,
    mkDualQuat_mul_mkDualQuat, inv_coe_unitary, mul_star_coe_unitary]
  congr 1
  rw [mul_smul_comm, ← mul_assoc, mul_star_coe_unitary, one_mul, smul_mul_assoc,
    ← Quaternion.ofVec_rotateVec, neg_smul, add_comm, ← sub_eq_add_neg, ← smul_sub, ← ofVec_sub]

/-- Universal inverse formula for `udqOp`: for every motion `x : Motion`,
`(udqOp x)⁻¹ = udqOp (-x.1, -Quaternion.rotateVec (uqOp x.1 : ℍ[ℝ]) x.2)`. -/
theorem udqOp_inv_eq (x : Motion) :
    (udqOp x)⁻¹ = udqOp (-x.1, -Quaternion.rotateVec (uqOp x.1 : ℍ[ℝ]) x.2) := by
  apply Subtype.ext
  rw [coe_inv_udqOp, coe_udqOp, udqOpRaw_def, dualQuatOp_def, uqOp_neg, coe_inv_eq_inv_coe,
    inv_coe_unitary, ofVec_neg, Quaternion.ofVec_rotateVec, mul_neg, smul_neg, ← neg_smul]
  congr 2
  rw [← mul_assoc, ← mul_assoc, star_mul_coe_unitary, one_mul]

/-- Universal representation of `udqOp (-x)` as the group inverse of a twisted motion:
`udqOp (-x) = (udqOp (x.1, Quaternion.rotateVec ((uqOp x.1)⁻¹ : ℍ[ℝ]) x.2))⁻¹`. -/
theorem udqOp_neg_eq_inv_twisted (x : Motion) :
    udqOp (-x) = (udqOp (x.1, Quaternion.rotateVec ((uqOp x.1)⁻¹ : ℍ[ℝ]) x.2))⁻¹ := by
  rw [udqOp_inv_eq, ← Quaternion.rotateVec_mul, inv_coe_unitary, mul_star_coe_unitary,
    Quaternion.rotateVec_one]
  rfl

/-- Semidirect composition law for `transOp`: for all unit dual quaternions
`p, q : unitary ℍ[ℝ[ε]]`,
`transOp (p * q) = Quaternion.rotateVec ((stdUnit q)⁻¹ : ℍ[ℝ]) (transOp p) + transOp q`. -/
theorem transOp_mul (p q : unitary ℍ[ℝ[ε]]) :
    transOp (p * q) = Quaternion.rotateVec ((stdUnit q)⁻¹ : ℍ[ℝ]) (transOp p) + transOp q := by
  have hp_dual := dualPart_coe_eq_half_mul_ofVec_transOp p
  have hq_dual := dualPart_coe_eq_half_mul_ofVec_transOp q
  have hquat :
      transQuatOp (p * q) =
        Quaternion.ofVec
          (Quaternion.rotateVec ((stdUnit q)⁻¹ : ℍ[ℝ]) (transOp p) + transOp q) := by
    rw [transQuatOp_def, inv_coe_unitary (stdUnit (p * q)), stdUnit_mul, MulMemClass.coe_mul,
      star_mul, MulMemClass.coe_mul, dualPart_mul, ← coe_stdUnit p, ← coe_stdUnit q,
      hp_dual, hq_dual, mul_smul_comm, smul_mul_assoc, ← smul_add, mul_smul_comm, mul_add,
      smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
    have h1 :
        star (stdUnit q : ℍ[ℝ]) * star (stdUnit p : ℍ[ℝ]) *
            ((stdUnit p : ℍ[ℝ]) * ((stdUnit q : ℍ[ℝ]) * Quaternion.ofVec (transOp q))) =
          Quaternion.ofVec (transOp q) := by
      calc star (stdUnit q : ℍ[ℝ]) * star (stdUnit p : ℍ[ℝ]) *
              ((stdUnit p : ℍ[ℝ]) * ((stdUnit q : ℍ[ℝ]) * Quaternion.ofVec (transOp q)))
          = star (stdUnit q : ℍ[ℝ]) *
              ((star (stdUnit p : ℍ[ℝ]) * (stdUnit p : ℍ[ℝ])) *
                ((stdUnit q : ℍ[ℝ]) * Quaternion.ofVec (transOp q))) := by
            simp only [mul_assoc]
        _ = (star (stdUnit q : ℍ[ℝ]) * (stdUnit q : ℍ[ℝ])) * Quaternion.ofVec (transOp q) := by
            rw [star_mul_coe_unitary, one_mul, ← mul_assoc]
        _ = Quaternion.ofVec (transOp q) := by rw [star_mul_coe_unitary, one_mul]
    have h2 :
        star (stdUnit q : ℍ[ℝ]) * star (stdUnit p : ℍ[ℝ]) *
            ((stdUnit p : ℍ[ℝ]) * Quaternion.ofVec (transOp p) * (stdUnit q : ℍ[ℝ])) =
          Quaternion.ofVec (Quaternion.rotateVec ((stdUnit q)⁻¹ : ℍ[ℝ]) (transOp p)) := by
      rw [inv_coe_unitary, Quaternion.ofVec_rotateVec, star_star]
      calc star (stdUnit q : ℍ[ℝ]) * star (stdUnit p : ℍ[ℝ]) *
              ((stdUnit p : ℍ[ℝ]) * Quaternion.ofVec (transOp p) * (stdUnit q : ℍ[ℝ]))
          = star (stdUnit q : ℍ[ℝ]) *
              ((star (stdUnit p : ℍ[ℝ]) * (stdUnit p : ℍ[ℝ])) *
                (Quaternion.ofVec (transOp p) * (stdUnit q : ℍ[ℝ]))) := by
            simp only [mul_assoc]
        _ = star (stdUnit q : ℍ[ℝ]) * Quaternion.ofVec (transOp p) * (stdUnit q : ℍ[ℝ]) := by
            rw [star_mul_coe_unitary, one_mul, mul_assoc]
    rw [h1, h2, add_comm, Quaternion.ofVec_add]
  rw [transOp_def, hquat, Quaternion.vecPart_ofVec]

/-- Universal inverse formula for `transOp`: for every `q : unitary ℍ[ℝ[ε]]`,
`transOp q⁻¹ = -Quaternion.rotateVec (stdUnit q : ℍ[ℝ]) (transOp q)`. -/
theorem transOp_inv (q : unitary ℍ[ℝ[ε]]) :
    transOp q⁻¹ = -Quaternion.rotateVec (stdUnit q : ℍ[ℝ]) (transOp q) := by
  have hmul := transOp_mul q q⁻¹
  rw [mul_inv_cancel, transOp_one, inv_coe_unitary (stdUnit q⁻¹), stdUnit_inv,
    coe_inv_unitary, star_star] at hmul
  exact eq_neg_of_add_eq_zero_right hmul.symm

/-- Universal inverse formula for `motionOp`: for every `q : unitary ℍ[ℝ[ε]]`,
`motionOp q⁻¹ = (-rotOp (stdUnit q), -Quaternion.rotateVec (stdUnit q : ℍ[ℝ]) (transOp q))`. -/
theorem motionOp_inv_eq (q : unitary ℍ[ℝ[ε]]) :
    motionOp q⁻¹ =
      (-rotOp (stdUnit q), -Quaternion.rotateVec (stdUnit q : ℍ[ℝ]) (transOp q)) := by
  rw [motionOp_def, stdUnit_inv, rotOp_inv, transOp_inv]

/-- Necessary and sufficient fixed-vector criterion for `udqOp (-x) = (udqOp x)⁻¹`: equality holds
if and only if `uqOp x.1` fixes the translation vector `x.2` under `Quaternion.rotateVec`. -/
theorem udqOp_neg_eq_inv_iff (x : Motion) :
    udqOp (-x) = (udqOp x)⁻¹ ↔ Quaternion.rotateVec (uqOp x.1 : ℍ[ℝ]) x.2 = x.2 := by
  have hgroup : udqOp (-x) = (udqOp x)⁻¹ ↔ udqOp x * udqOp (-x) = 1 :=
    ⟨fun h ↦ by rw [h, mul_inv_cancel],
      fun h ↦ by calc udqOp (-x) = (udqOp x)⁻¹ * (udqOp x * udqOp (-x)) := by simp
        _ = (udqOp x)⁻¹ := by rw [h, mul_one]⟩
  rw [hgroup, Subtype.ext_iff, coe_udqOp_mul_udqOp_neg, OneMemClass.coe_one, ← mkDualQuat_one_zero,
    mkDualQuat_inj, and_iff_right rfl, smul_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr ?_⟩
  · rcases h with hnum | hvec
    · norm_num at hnum
    · exact sub_eq_zero.mp (Quaternion.ofVec_inj.mp (by rw [hvec, Quaternion.ofVec_zero]))
  · rw [h, sub_self, Quaternion.ofVec_zero]

/-- Commutator criterion for `udqOp (-x) = (udqOp x)⁻¹`: equality holds if and only if
`(uqOp x.1 : ℍ[ℝ])` commutes with the pure translation quaternion `Quaternion.ofVec x.2`. -/
theorem udqOp_neg_eq_inv_iff_commute (x : Motion) :
    udqOp (-x) = (udqOp x)⁻¹ ↔
      (uqOp x.1 : ℍ[ℝ]) * Quaternion.ofVec x.2 = Quaternion.ofVec x.2 * (uqOp x.1 : ℍ[ℝ]) := by
  rw [udqOp_neg_eq_inv_iff, rotateVec_coe_unitary_eq_self_iff_commute]

/-- Necessary and sufficient fixed-vector criterion for `motionOp q⁻¹ = -motionOp q`: equality
holds if and only if `stdUnit q` fixes `transOp q` under `Quaternion.rotateVec`. -/
theorem motionOp_inv_eq_neg_iff (q : unitary ℍ[ℝ[ε]]) :
    motionOp q⁻¹ = -motionOp q ↔
      Quaternion.rotateVec (stdUnit q : ℍ[ℝ]) (transOp q) = transOp q := by
  rw [motionOp_inv_eq, motionOp_def, Prod.neg_mk, Prod.mk.injEq, and_iff_right rfl, neg_inj]

/-- Commutator criterion for `motionOp q⁻¹ = -motionOp q`: equality holds if and only if the
standard and dual quaternion parts of `q` commute in `ℍ[ℝ]`. -/
theorem motionOp_inv_eq_neg_iff_commute (q : unitary ℍ[ℝ[ε]]) :
    motionOp q⁻¹ = -motionOp q ↔
      stdPart (q : ℍ[ℝ[ε]]) * dualPart (q : ℍ[ℝ[ε]]) =
        dualPart (q : ℍ[ℝ[ε]]) * stdPart (q : ℍ[ℝ[ε]]) := by
  rw [motionOp_inv_eq_neg_iff, rotateVec_coe_unitary_eq_self_iff_commute,
    dualPart_coe_eq_half_mul_ofVec_transOp, ← coe_stdUnit, mul_smul_comm, smul_mul_assoc]
  set u : ℍ[ℝ] := (stdUnit q : ℍ[ℝ])
  set t : ℍ[ℝ] := Quaternion.ofVec (transOp q)
  refine ⟨fun h ↦ by rw [mul_assoc, h], fun h ↦ ?_⟩
  have h1 : u * (u * t) = u * (t * u) := by
    have h2 := congrArg ((2 : ℝ) • ·) h
    simpa [smul_smul, mul_assoc] using h2
  calc u * t = (star u * u) * (u * t) := by rw [star_mul_coe_unitary, one_mul]
    _ = star u * (u * (u * t)) := by rw [mul_assoc]
    _ = star u * (u * (t * u)) := by rw [h1]
    _ = (star u * u) * (t * u) := by rw [← mul_assoc]
    _ = t * u := by rw [star_mul_coe_unitary, one_mul]

/-- Collinear screw-motion specialization: when the rotation vector `θ • l` and translation vector
`α • l` share a unit axis `l` (`‖l‖ = 1`), `udqOp (-(θ • l, α • l)) = (udqOp (θ • l, α • l))⁻¹`. -/
theorem udqOp_neg_eq_inv_of_collinear {l : EuclideanSpace ℝ (Fin 3)} (hl : ‖l‖ = 1) (θ α : ℝ) :
    udqOp (-(θ • l, α • l)) = (udqOp (θ • l, α • l))⁻¹ := by
  rw [udqOp_neg_eq_inv_iff, coe_uqOp_smul_of_norm_eq_one hl θ, Quaternion.rotateVec_smul,
    Quaternion.rotateVec_axisAngleQuat_self hl (θ / 2)]

/-- Non-vacuity witness for the collinear screw-motion inversion identities: there exists a
non-trivial basic screw motion `x : Motion` with `x.1 ≠ 0`, `x.2 ≠ 0`, `x.1 ∈ basicRotationSet`,
`udqOp (-x) = (udqOp x)⁻¹`, and `motionOp (udqOp x)⁻¹ = -motionOp (udqOp x)`. -/
theorem exists_nontrivial_udqOp_neg_eq_inv :
    ∃ x : Motion, x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ x.1 ∈ basicRotationSet ∧
      udqOp (-x) = (udqOp x)⁻¹ ∧ motionOp (udqOp x)⁻¹ = -motionOp (udqOp x) := by
  let l : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have hl : ‖l‖ = 1 := norm_toLp_fin3_eq_one (by norm_num)
  have hl_ne : l ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hl; norm_num at hl
  have hpi2 : (0 : ℝ) < Real.pi / 2 := by positivity
  let x : Motion := ((Real.pi / 2) • l, (1 : ℝ) • l)
  have hx1_ne : x.1 ≠ 0 := smul_ne_zero hpi2.ne' hl_ne
  have hx2_ne : x.2 ≠ 0 := smul_ne_zero one_ne_zero hl_ne
  have hx1_mem : x.1 ∈ basicRotationSet := by
    rw [mem_basicRotationSet_iff_norm_lt]
    change ‖(Real.pi / 2) • l‖ < 2 * Real.pi
    rw [norm_smul, Real.norm_of_nonneg hpi2.le, hl, mul_one]
    linarith [Real.pi_pos]
  have hudq : udqOp (-x) = (udqOp x)⁻¹ :=
    udqOp_neg_eq_inv_of_collinear hl (Real.pi / 2) 1
  have hmot : motionOp (udqOp x)⁻¹ = -motionOp (udqOp x) := by
    rw [motionOp_inv_eq_neg_iff, stdUnit_udqOp, transOp_udqOp]
    exact (udqOp_neg_eq_inv_iff x).mp hudq
  exact ⟨x, hx1_ne, hx2_ne, hx1_mem, hudq, hmot⟩

/-- Concrete rigid motion `((π, 0, 0), (0, 1, 0))` combining a half-turn about the first coordinate
axis with a unit translation along the orthogonal second coordinate axis. -/
@[nolint defsWithUnderscore]
noncomputable def inverseMotionCounterexample : Motion :=
  (WithLp.toLp 2 ![Real.pi, 0, 0], WithLp.toLp 2 ![0, 1, 0])

/-- Definitional formula for `inverseMotionCounterexample`. -/
theorem inverseMotionCounterexample_def :
    inverseMotionCounterexample =
      (WithLp.toLp 2 ![Real.pi, 0, 0], WithLp.toLp 2 ![0, 1, 0]) := by
  rfl

/-- The rotation vector of `inverseMotionCounterexample` belongs to `basicRotationSet`. -/
theorem inverseMotionCounterexample_mem_basicRotationSet :
    inverseMotionCounterexample.1 ∈ basicRotationSet := by
  rw [mem_basicRotationSet_iff, inverseMotionCounterexample_def, norm_toLp_fin3_sq]
  have hpi : 0 < Real.pi ^ 2 := by positivity
  linarith

private lemma rotateVec_inverseMotionCounterexample_ne :
    Quaternion.rotateVec (uqOp inverseMotionCounterexample.1 : ℍ[ℝ]) inverseMotionCounterexample.2 ≠
      inverseMotionCounterexample.2 := by
  let e0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have he0 : ‖e0‖ = 1 := norm_toLp_fin3_eq_one (by norm_num)
  have hr : inverseMotionCounterexample.1 = Real.pi • e0 := by
    rw [inverseMotionCounterexample_def]
    ext i
    fin_cases i <;> simp [e0]
  have huq : (uqOp inverseMotionCounterexample.1 : ℍ[ℝ]) = Quaternion.basisI ℝ := by
    rw [hr, coe_uqOp_smul_of_norm_eq_one he0 Real.pi, Quaternion.axisAngleQuat_def,
      Real.cos_pi_div_two, Real.sin_pi_div_two, one_smul]
    ext <;> simp [e0]
  rw [huq]
  have hrot :
      Quaternion.ofVec (Quaternion.rotateVec (Quaternion.basisI ℝ) inverseMotionCounterexample.2) =
        -Quaternion.basisJ ℝ := by
    rw [Quaternion.ofVec_rotateVec, inverseMotionCounterexample_def, Quaternion.ofVec_def]
    ext <;> simp
  intro h
  rw [h, inverseMotionCounterexample_def, Quaternion.ofVec_def] at hrot
  have hJ := congrArg QuaternionAlgebra.imJ hrot
  simp only [Quaternion.imJ_mkVec, Matrix.cons_val_one, QuaternionAlgebra.imJ_neg,
    Quaternion.imJ_basisJ] at hJ
  norm_num at hJ

/-- Concrete counterexample showing `udqOp (-x) ≠ (udqOp x)⁻¹` for
`x = inverseMotionCounterexample`. -/
theorem udqOp_neg_ne_inv_counterexample :
    udqOp (-inverseMotionCounterexample) ≠ (udqOp inverseMotionCounterexample)⁻¹ := by
  rw [ne_eq, udqOp_neg_eq_inv_iff]
  exact rotateVec_inverseMotionCounterexample_ne

/-- Concrete counterexample showing `udqOp x * udqOp (-x) ≠ 1` in `unitary ℍ[ℝ[ε]]` for
`x = inverseMotionCounterexample`. -/
theorem udqOp_mul_neg_ne_one_counterexample :
    udqOp inverseMotionCounterexample * udqOp (-inverseMotionCounterexample) ≠ 1 := by
  intro h
  apply udqOp_neg_ne_inv_counterexample
  calc udqOp (-inverseMotionCounterexample)
      = (udqOp inverseMotionCounterexample)⁻¹ *
          (udqOp inverseMotionCounterexample * udqOp (-inverseMotionCounterexample)) := by simp
    _ = (udqOp inverseMotionCounterexample)⁻¹ := by rw [h, mul_one]

/-- The identity `udqOp (-x) = (udqOp x)⁻¹` does not hold universally across all `x : Motion`. -/
theorem not_forall_udqOp_neg_eq_inv :
    ¬ ∀ x : Motion, udqOp (-x) = (udqOp x)⁻¹ :=
  fun h ↦ udqOp_neg_ne_inv_counterexample (h inverseMotionCounterexample)

/-- Even restricted to the basic rotation domain `x.1 ∈ basicRotationSet`, the identity
`udqOp (-x) = (udqOp x)⁻¹` does not hold universally. -/
theorem not_forall_basic_udqOp_neg_eq_inv :
    ¬ ∀ x : Motion, x.1 ∈ basicRotationSet → udqOp (-x) = (udqOp x)⁻¹ :=
  fun h ↦ udqOp_neg_ne_inv_counterexample
    (h inverseMotionCounterexample inverseMotionCounterexample_mem_basicRotationSet)

/-- Concrete non-exceptional unit dual quaternion `udqOp inverseMotionCounterexample` witnessing
`motionOp q⁻¹ ≠ -motionOp q`. -/
@[nolint defsWithUnderscore]
noncomputable def inverseUDQCounterexample : unitary ℍ[ℝ[ε]] :=
  udqOp inverseMotionCounterexample

/-- Definitional formula for `inverseUDQCounterexample`. -/
theorem inverseUDQCounterexample_def :
    inverseUDQCounterexample = udqOp inverseMotionCounterexample := by
  rfl

/-- `inverseUDQCounterexample` lies outside the exceptional locus
(`stdUnit inverseUDQCounterexample ≠ negOneUnitary`). -/
theorem stdUnit_inverseUDQCounterexample_ne_negOne :
    stdUnit inverseUDQCounterexample ≠ negOneUnitary := by
  rw [inverseUDQCounterexample_def, stdUnit_udqOp]
  exact uqOp_ne_negOneUnitary_of_mem_basicRotationSet
    inverseMotionCounterexample_mem_basicRotationSet

/-- Concrete counterexample showing `motionOp q⁻¹ ≠ -motionOp q` for
`q = inverseUDQCounterexample`. -/
theorem motionOp_inv_ne_neg_counterexample :
    motionOp inverseUDQCounterexample⁻¹ ≠ -motionOp inverseUDQCounterexample := by
  rw [ne_eq, motionOp_inv_eq_neg_iff, inverseUDQCounterexample_def, stdUnit_udqOp, transOp_udqOp]
  exact rotateVec_inverseMotionCounterexample_ne

/-- The identity `motionOp q⁻¹ = -motionOp q` does not hold universally across all
`q : unitary ℍ[ℝ[ε]]`. -/
theorem not_forall_motionOp_inv_eq_neg :
    ¬ ∀ q : unitary ℍ[ℝ[ε]], motionOp q⁻¹ = -motionOp q :=
  fun h ↦ motionOp_inv_ne_neg_counterexample (h inverseUDQCounterexample)

/-- Even restricted to non-exceptional unit dual quaternions `stdUnit q ≠ negOneUnitary`, the
identity `motionOp q⁻¹ = -motionOp q` does not hold universally. -/
theorem not_forall_nonexceptional_motionOp_inv_eq_neg :
    ¬ ∀ q : unitary ℍ[ℝ[ε]], stdUnit q ≠ negOneUnitary → motionOp q⁻¹ = -motionOp q :=
  fun h ↦ motionOp_inv_ne_neg_counterexample
    (h inverseUDQCounterexample stdUnit_inverseUDQCounterexample_ne_negOne)

end InverseMotions

end Papers.arxiv_2212_11593
