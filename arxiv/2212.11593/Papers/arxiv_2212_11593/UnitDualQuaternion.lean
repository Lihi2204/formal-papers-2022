module

/- Source paper attribution (adapted work):
   Adapted from: Liqun Qi, "Motion, Unit Dual Quaternion and Motion Optimization",
   arXiv:2212.11593 (v1), https://arxiv.org/abs/2212.11593. Copyright (c) 2022 Liqun Qi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2212_11593.UnitQuaternion

/-!
# Dual Quaternions, Unit Dual Quaternions, and the Motion Bijection

This module formalizes the dual quaternion, unit dual quaternion, and six-dimensional rigid-motion
theory from Section 2 (lines 164–253) of Liqun Qi, *Motion, Unit Dual Quaternion and Motion
Optimization* (`arXiv:2212.11593v1`), building on `Papers.arxiv_2212_11593.Defs` and
`Papers.arxiv_2212_11593.UnitQuaternion`:

1. **Dual quaternion algebra**: extensionality (`dualQuat_ext`, `dualQuat_ext_iff`) and algebraic
   laws for `stdPart`, `dualPart`, and `mkDualQuat` under zero, one, addition, negation,
   subtraction, scalar multiplication, multiplication, and conjugation.
2. **Dual-number magnitude and unit dual quaternions**: branch formulas for `dualQuatMagnitude`,
   unit-norm and orthogonality characterization of `unitary ℍ[ℝ[ε]]`, equivalence with
   `dualQuatMagnitude q = 1`, group inverse law `coe_inv_unitary_dualNumber`, distinction
   `negOneUnitaryDual ≠ 1`, and the pure-translation factorization
   `dualPart q = (1 / 2) • (stdPart q * t)`.
3. **UDQ operator, motion operator, and fundamental bijection**: properties of `dualQuatOp`,
   `udqOp`, `stdUnit`, `transQuatOp`, `transOp`, and `motionOp`, characterization of
   `motionOp q = 0`, mutual inverse bijection `motionUnitDualQuatEquiv` between basic motions
   `{x : Motion // x.1 ∈ basicRotationSet}` and non-exceptional unit dual quaternions
   `{q : unitary ℍ[ℝ[ε]] // stdUnit q ≠ negOneUnitary}`, sharpness of the exclusion
   `stdUnit q ≠ negOneUnitary` (`udqOp_motionOp_ne_of_stdUnit_eq_negOne`), and global surjectivity
   `udqOp_surjective`.
4. **Non-degenerate screw motion witness**: concrete quarter-turn screw motion `screwMotionWitness`
   verifying non-vacuity and roundtrip invertibility on the intended domain.
-/

public section

namespace Papers.arxiv_2212_11593

open DualNumber TrivSqZeroExt
open scoped Quaternion RealInnerProductSpace

/-! ### 1. Dual quaternion algebra -/

section DualQuaternionAlgebra

/-- Extensionality of dual quaternions by their standard and dual quaternion parts. -/
theorem dualQuat_ext {p q : ℍ[ℝ[ε]]} (hstd : stdPart p = stdPart q)
    (hdual : dualPart p = dualPart q) : p = q := by
  rw [← mkDualQuat_stdPart_dualPart p, ← mkDualQuat_stdPart_dualPart q, hstd, hdual]

/-- Equivalence form of dual-quaternion extensionality via `stdPart` and `dualPart`. -/
theorem dualQuat_ext_iff {p q : ℍ[ℝ[ε]]} :
    p = q ↔ stdPart p = stdPart q ∧ dualPart p = dualPart q :=
  ⟨fun h ↦ ⟨congrArg stdPart h, congrArg dualPart h⟩, fun ⟨h1, h2⟩ ↦ dualQuat_ext h1 h2⟩

@[simp, grind =] theorem mkDualQuat_inj {p₁ p₂ d₁ d₂ : ℍ[ℝ]} :
    mkDualQuat p₁ d₁ = mkDualQuat p₂ d₂ ↔ p₁ = p₂ ∧ d₁ = d₂ := by
  rw [dualQuat_ext_iff, stdPart_mkDualQuat, stdPart_mkDualQuat,
    dualPart_mkDualQuat, dualPart_mkDualQuat]

@[simp, grind =] theorem stdPart_zero : stdPart 0 = 0 := by simp [stdPart_def]
@[simp, grind =] theorem dualPart_zero : dualPart 0 = 0 := by simp [dualPart_def]
@[simp, grind =] theorem mkDualQuat_zero_zero : mkDualQuat 0 0 = 0 := by apply dualQuat_ext <;> simp
@[simp, grind =] theorem stdPart_one : stdPart 1 = 1 := by simp [stdPart_def]
@[simp, grind =] theorem dualPart_one : dualPart 1 = 0 := by simp [dualPart_def]
@[simp, grind =] theorem mkDualQuat_one_zero : mkDualQuat 1 0 = 1 := by apply dualQuat_ext <;> simp

@[simp, grind =] theorem stdPart_add (p q : ℍ[ℝ[ε]]) :
    stdPart (p + q) = stdPart p + stdPart q := by simp [stdPart_def]
@[simp, grind =] theorem dualPart_add (p q : ℍ[ℝ[ε]]) :
    dualPart (p + q) = dualPart p + dualPart q := by simp [dualPart_def]

/-- Addition law `(p + pd ε) + (q + qd ε) = (p + q) + (pd + qd) ε` on `ℍ[ℝ[ε]]`. -/
@[simp, grind =] theorem mkDualQuat_add_mkDualQuat (p pd q qd : ℍ[ℝ]) :
    mkDualQuat p pd + mkDualQuat q qd = mkDualQuat (p + q) (pd + qd) := by
  apply dualQuat_ext <;> simp

@[simp, grind =] theorem stdPart_neg (q : ℍ[ℝ[ε]]) : stdPart (-q) = -stdPart q := by
  simp [stdPart_def]
@[simp, grind =] theorem dualPart_neg (q : ℍ[ℝ[ε]]) : dualPart (-q) = -dualPart q := by
  simp [dualPart_def]
@[simp, grind =] theorem mkDualQuat_neg (p pd : ℍ[ℝ]) :
    -mkDualQuat p pd = mkDualQuat (-p) (-pd) := by apply dualQuat_ext <;> simp

@[simp, grind =] theorem stdPart_sub (p q : ℍ[ℝ[ε]]) :
    stdPart (p - q) = stdPart p - stdPart q := by simp [stdPart_def]
@[simp, grind =] theorem dualPart_sub (p q : ℍ[ℝ[ε]]) :
    dualPart (p - q) = dualPart p - dualPart q := by simp [dualPart_def]
@[simp, grind =] theorem mkDualQuat_sub_mkDualQuat (p pd q qd : ℍ[ℝ]) :
    mkDualQuat p pd - mkDualQuat q qd = mkDualQuat (p - q) (pd - qd) := by
  apply dualQuat_ext <;> simp

@[simp, grind =] theorem stdPart_smul (c : ℝ) (q : ℍ[ℝ[ε]]) :
    stdPart (c • q) = c • stdPart q := by
  rw [stdPart_def, map_smul, fst_smul, ← stdPart_def]
@[simp, grind =] theorem dualPart_smul (c : ℝ) (q : ℍ[ℝ[ε]]) :
    dualPart (c • q) = c • dualPart q := by
  rw [dualPart_def, map_smul, snd_smul, ← dualPart_def]
@[simp, grind =] theorem mkDualQuat_smul (c : ℝ) (p pd : ℍ[ℝ]) :
    c • mkDualQuat p pd = mkDualQuat (c • p) (c • pd) := by apply dualQuat_ext <;> simp

@[simp, grind =] theorem stdPart_mul (p q : ℍ[ℝ[ε]]) :
    stdPart (p * q) = stdPart p * stdPart q := by
  rw [stdPart_def, map_mul, fst_mul, ← stdPart_def, ← stdPart_def]

@[simp, grind =] theorem dualPart_mul (p q : ℍ[ℝ[ε]]) :
    dualPart (p * q) = stdPart p * dualPart q + dualPart p * stdPart q := by
  rw [dualPart_def, map_mul, DualNumber.snd_mul, ← stdPart_def, ← stdPart_def,
    ← dualPart_def, ← dualPart_def]

/-- Multiplication law `(p + pd ε) * (q + qd ε) = p * q + (p * qd + pd * q) ε` on `ℍ[ℝ[ε]]`. -/
@[simp, grind =] theorem mkDualQuat_mul_mkDualQuat (p pd q qd : ℍ[ℝ]) :
    mkDualQuat p pd * mkDualQuat q qd = mkDualQuat (p * q) (p * qd + pd * q) := by
  apply dualQuat_ext <;> simp

@[simp, grind =] theorem stdPart_star (q : ℍ[ℝ[ε]]) : stdPart (star q) = star (stdPart q) := by
  rw [stdPart_def, stdPart_def]; ext <;> simp
@[simp, grind =] theorem dualPart_star (q : ℍ[ℝ[ε]]) : dualPart (star q) = star (dualPart q) := by
  rw [dualPart_def, dualPart_def]; ext <;> simp

/-- Conjugation law `(p + pd ε)* = p* + pd* ε` on `ℍ[ℝ[ε]]`. -/
@[simp, grind =] theorem star_mkDualQuat (p pd : ℍ[ℝ]) :
    star (mkDualQuat p pd) = mkDualQuat (star p) (star pd) := by
  apply dualQuat_ext <;> simp

end DualQuaternionAlgebra

/-! ### 2. Dual-number magnitude and unit dual quaternions -/

section DualMagnitudeAndUnitary

/-- Formula for `dualQuatMagnitude` when `stdPart q ≠ 0`. -/
theorem dualQuatMagnitude_of_stdPart_ne_zero {q : ℍ[ℝ[ε]]} (hq : stdPart q ≠ 0) :
    dualQuatMagnitude q =
      inl ‖stdPart q‖ + inr (quatInner (stdPart q) (dualPart q) / (2 * ‖stdPart q‖)) := by
  simp [dualQuatMagnitude_def, hq]

/-- Formula for `dualQuatMagnitude` when `stdPart q = 0`. -/
theorem dualQuatMagnitude_of_stdPart_eq_zero {q : ℍ[ℝ[ε]]} (hq : stdPart q = 0) :
    dualQuatMagnitude q = inr ‖dualPart q‖ := by
  simp [dualQuatMagnitude_def, hq]

@[simp, grind =]
theorem dualQuatMagnitude_zero : dualQuatMagnitude 0 = 0 := by
  simp [dualQuatMagnitude_def]

@[simp, grind =]
theorem dualQuatMagnitude_one : dualQuatMagnitude 1 = 1 := by
  rw [dualQuatMagnitude_of_stdPart_ne_zero (by simp)]
  ext <;> simp

/-- Unit-norm and orthogonality characterization of unit dual quaternions: `q ∈ unitary ℍ[ℝ[ε]]`
if and only if `‖stdPart q‖ = 1` and
`stdPart q * star (dualPart q) + dualPart q * star (stdPart q) = 0`. -/
theorem mem_unitary_dualNumber_iff_norm_and_orthog (q : ℍ[ℝ[ε]]) :
    q ∈ unitary ℍ[ℝ[ε]] ↔
      ‖stdPart q‖ = 1 ∧ stdPart q * star (dualPart q) + dualPart q * star (stdPart q) = 0 := by
  rw [Quaternion.mem_unitary_dualNumber_iff, ← stdPart_def, ← dualPart_def,
    ← Quaternion.mem_unitary_iff_normSq_eq_one, mem_unitary_iff_norm_eq_one,
    ← Quaternion.inner_def, ← quatInner_eq_two_inner, quatInner_eq_zero_iff]

/-- Characterization of unit dual quaternions via `dualQuatMagnitude`:
`q ∈ unitary ℍ[ℝ[ε]]` if and only if `dualQuatMagnitude q = 1`. -/
theorem mem_unitary_dualNumber_iff_dualQuatMagnitude_eq_one (q : ℍ[ℝ[ε]]) :
    q ∈ unitary ℍ[ℝ[ε]] ↔ dualQuatMagnitude q = 1 := by
  rw [mem_unitary_dualNumber_iff_norm_and_orthog, ← quatInner_eq_zero_iff]
  refine ⟨fun ⟨hn, ho⟩ ↦ ?_, fun hm ↦ ?_⟩
  · have hne : stdPart q ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hn; norm_num at hn
    rw [dualQuatMagnitude_of_stdPart_ne_zero hne, hn, ho, zero_div, inr_zero, add_zero, inl_one]
  · by_cases hne : stdPart q = 0
    · rw [dualQuatMagnitude_of_stdPart_eq_zero hne] at hm
      have hf := congrArg TrivSqZeroExt.fst hm
      simp at hf
    · rw [dualQuatMagnitude_of_stdPart_ne_zero hne] at hm
      have hf : ‖stdPart q‖ = 1 := by simpa using congrArg TrivSqZeroExt.fst hm
      have hs : quatInner (stdPart q) (dualPart q) / (2 * ‖stdPart q‖) = 0 := by
        simpa using congrArg TrivSqZeroExt.snd hm
      rw [hf, mul_one] at hs
      exact ⟨hf, (div_eq_zero_iff.mp hs).resolve_right (by norm_num)⟩

/-- For a unit dual quaternion `q : unitary ℍ[ℝ[ε]]`, coercing the group inverse `q⁻¹` to `ℍ[ℝ[ε]]`
yields the conjugate `star (q : ℍ[ℝ[ε]])`. -/
theorem coe_inv_unitary_dualNumber (q : unitary ℍ[ℝ[ε]]) :
    ((q⁻¹ : unitary ℍ[ℝ[ε]]) : ℍ[ℝ[ε]]) = star (q : ℍ[ℝ[ε]]) := by
  rfl

/-- `negOneUnitaryDual` is distinct from `1 : unitary ℍ[ℝ[ε]]`. -/
theorem negOneUnitaryDual_ne_one : negOneUnitaryDual ≠ 1 := by
  intro h
  have hstd := congrArg (fun u : unitary ℍ[ℝ[ε]] ↦ (stdPart (u : ℍ[ℝ[ε]])).re) h
  norm_num [coe_negOneUnitaryDual] at hstd

/-- Pure-translation factorization of unit dual quaternions: `q ∈ unitary ℍ[ℝ[ε]]` if and only if
`stdPart q ∈ unitary ℍ[ℝ]` and `dualPart q = (1 / 2 : ℝ) • (stdPart q * t)` for some pure
quaternion `t : ℍ[ℝ]`. -/
theorem mem_unitary_dualNumber_iff_exists_isPure (q : ℍ[ℝ[ε]]) :
    q ∈ unitary ℍ[ℝ[ε]] ↔
      stdPart q ∈ unitary ℍ[ℝ] ∧
        ∃ t : ℍ[ℝ], t.IsPure ∧ dualPart q = (1 / 2 : ℝ) • (stdPart q * t) := by
  rw [mem_unitary_dualNumber_iff_norm_and_orthog, mem_unitary_iff_norm_eq_one]
  refine ⟨fun ⟨hn, ho⟩ ↦ ⟨hn, ?_⟩, fun ⟨hn, t, ht, hd⟩ ↦ ⟨hn, ?_⟩⟩
  · have hns : Quaternion.normSq (stdPart q) = 1 :=
      (Quaternion.mem_unitary_iff_normSq_eq_one _).mp ((mem_unitary_iff_norm_eq_one _).mpr hn)
    have hstar_mul : star (stdPart q) * stdPart q = 1 := by
      rw [Quaternion.star_mul_self, hns, Quaternion.coe_one]
    have hmul_star : stdPart q * star (stdPart q) = 1 := by
      rw [Quaternion.self_mul_star, hns, Quaternion.coe_one]
    refine ⟨(2 : ℝ) • (star (stdPart q) * dualPart q), ?_, ?_⟩
    · have hconj :
          star (stdPart q) * (stdPart q * star (dualPart q) + dualPart q * star (stdPart q)) *
            stdPart q = 0 := by
        rw [ho, mul_zero, zero_mul]
      rw [mul_add, add_mul, ← mul_assoc (star (stdPart q)) (stdPart q), hstar_mul, one_mul,
        mul_assoc (star (stdPart q)), mul_assoc (dualPart q), hstar_mul, mul_one] at hconj
      have hre : (star (stdPart q) * dualPart q).re = 0 := by
        have h1 : star (dualPart q) * stdPart q = star (star (stdPart q) * dualPart q) := by simp
        rw [h1] at hconj
        have h2 := congrArg QuaternionAlgebra.re hconj
        simp only [Quaternion.re_add, Quaternion.re_star, Quaternion.re_zero] at h2
        linarith
      rw [Quaternion.isPure_iff, Quaternion.re_smul, hre, smul_zero]
    · rw [mul_smul_comm, ← mul_assoc, hmul_star, one_mul, smul_smul]
      norm_num
  · have hns : Quaternion.normSq (stdPart q) = 1 :=
      (Quaternion.mem_unitary_iff_normSq_eq_one _).mp ((mem_unitary_iff_norm_eq_one _).mpr hn)
    have hmul_star : stdPart q * star (stdPart q) = 1 := by
      rw [Quaternion.self_mul_star, hns, Quaternion.coe_one]
    rw [hd, Quaternion.star_smul, star_mul, ht.star_eq_neg, mul_smul_comm, smul_mul_assoc,
      ← smul_add]
    have hzero : stdPart q * (-t * star (stdPart q)) + stdPart q * t * star (stdPart q) = 0 := by
      rw [neg_mul, mul_neg, ← mul_assoc, neg_add_cancel]
    rw [hzero, smul_zero]

/-- Explicit `mkDualQuat` version of `mem_unitary_dualNumber_iff_exists_isPure`. -/
theorem mkDualQuat_mem_unitary_iff_exists_isPure {q qd : ℍ[ℝ]} :
    mkDualQuat q qd ∈ unitary ℍ[ℝ[ε]] ↔
      q ∈ unitary ℍ[ℝ] ∧ ∃ t : ℍ[ℝ], t.IsPure ∧ qd = (1 / 2 : ℝ) • (q * t) := by
  rw [mem_unitary_dualNumber_iff_exists_isPure, stdPart_mkDualQuat, dualPart_mkDualQuat]

end DualMagnitudeAndUnitary

/-! ### 3. Motions, UDQ and motion operators, and the fundamental bijection -/

section MotionsAndBijection

@[simp, grind =]
theorem dualQuatOp_zero : dualQuatOp 0 = 0 := by
  simp [dualQuatOp_def]

@[simp, grind =]
theorem stdPart_udqOpRaw (x : Motion) :
    stdPart (udqOpRaw x) = (uqOp x.1 : ℍ[ℝ]) := by
  rw [udqOpRaw_def, stdPart_mkDualQuat]

@[simp, grind =]
theorem dualPart_udqOpRaw (x : Motion) :
    dualPart (udqOpRaw x) = dualQuatOp x := by
  rw [udqOpRaw_def, dualPart_mkDualQuat]

@[simp, grind =]
theorem udqOpRaw_zero : udqOpRaw 0 = 1 := by
  rw [udqOpRaw_def, Prod.fst_zero, uqOp_zero, OneMemClass.coe_one, dualQuatOp_zero,
    mkDualQuat_one_zero]

/-- Standard quaternion part of `udqOp x` coerced to `ℍ[ℝ[ε]]`. -/
@[grind =]
theorem stdPart_coe_udqOp (x : Motion) :
    stdPart ((udqOp x : unitary ℍ[ℝ[ε]]) : ℍ[ℝ[ε]]) = (uqOp x.1 : ℍ[ℝ]) := by
  rw [coe_udqOp, stdPart_udqOpRaw]

/-- Dual quaternion part of `udqOp x` coerced to `ℍ[ℝ[ε]]`. -/
@[grind =]
theorem dualPart_coe_udqOp (x : Motion) :
    dualPart ((udqOp x : unitary ℍ[ℝ[ε]]) : ℍ[ℝ[ε]]) = dualQuatOp x := by
  rw [coe_udqOp, dualPart_udqOpRaw]

@[simp, grind =]
theorem udqOp_zero : udqOp 0 = 1 := by
  apply Subtype.ext
  rw [coe_udqOp, udqOpRaw_zero, OneMemClass.coe_one]

@[simp, grind =]
theorem stdUnit_one : stdUnit 1 = 1 := by
  apply Subtype.ext
  simp

@[simp, grind =]
theorem stdUnit_mul (p q : unitary ℍ[ℝ[ε]]) :
    stdUnit (p * q) = stdUnit p * stdUnit q := by
  apply Subtype.ext
  simp

@[simp, grind =]
theorem stdUnit_inv (q : unitary ℍ[ℝ[ε]]) :
    stdUnit q⁻¹ = (stdUnit q)⁻¹ := by
  apply Subtype.ext
  rw [coe_stdUnit, coe_inv_unitary_dualNumber, stdPart_star, coe_inv_unitary, coe_stdUnit]

@[simp, grind =]
theorem stdUnit_udqOp (x : Motion) :
    stdUnit (udqOp x) = uqOp x.1 := by
  apply Subtype.ext
  simp

@[simp, grind =]
theorem stdUnit_negOneUnitaryDual :
    stdUnit negOneUnitaryDual = negOneUnitary := by
  apply Subtype.ext
  simp

/-- Reconstruction of `dualPart (q : ℍ[ℝ[ε]])` from `stdUnit q` and `transQuatOp q`. -/
theorem dualPart_coe_eq_half_mul_transQuatOp (q : unitary ℍ[ℝ[ε]]) :
    dualPart (q : ℍ[ℝ[ε]]) = (1 / 2 : ℝ) • ((stdUnit q : ℍ[ℝ]) * transQuatOp q) := by
  have hne : (stdUnit q : ℍ[ℝ]) ≠ 0 := by
    intro h0
    have hn := norm_coe_unitary (stdUnit q)
    rw [h0, norm_zero] at hn
    norm_num at hn
  rw [transQuatOp_def, mul_smul_comm, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, smul_smul]
  norm_num

/-- For every unit dual quaternion `q : unitary ℍ[ℝ[ε]]`, `transQuatOp q` is a pure quaternion. -/
theorem isPure_transQuatOp (q : unitary ℍ[ℝ[ε]]) :
    (transQuatOp q).IsPure := by
  obtain ⟨_, t, ht, hd⟩ := (mem_unitary_dualNumber_iff_exists_isPure (q : ℍ[ℝ[ε]])).mp q.2
  have hne : (stdUnit q : ℍ[ℝ]) ≠ 0 := by
    intro h0
    have hn := norm_coe_unitary (stdUnit q)
    rw [h0, norm_zero] at hn
    norm_num at hn
  have heq : transQuatOp q = t := by
    rw [transQuatOp_def, hd, ← coe_stdUnit, mul_smul_comm, ← mul_assoc,
      inv_mul_cancel₀ hne, one_mul, smul_smul]
    norm_num
  rwa [heq]

@[simp, grind =]
theorem transQuatOp_udqOp (x : Motion) :
    transQuatOp (udqOp x) = Quaternion.ofVec x.2 := by
  have hne : (uqOp x.1 : ℍ[ℝ]) ≠ 0 := by
    intro h0
    have hn := norm_coe_unitary (uqOp x.1)
    rw [h0, norm_zero] at hn
    norm_num at hn
  rw [transQuatOp_def, stdUnit_udqOp, coe_udqOp, dualPart_udqOpRaw, dualQuatOp_def,
    mul_smul_comm, ← mul_assoc, inv_mul_cancel₀ hne, one_mul, smul_smul]
  norm_num

@[simp, grind =]
theorem transQuatOp_one : transQuatOp 1 = 0 := by
  simp [transQuatOp_def]

@[simp, grind =]
theorem transQuatOp_negOneUnitaryDual : transQuatOp negOneUnitaryDual = 0 := by
  simp [transQuatOp_def]

/-- For every unit dual quaternion `q : unitary ℍ[ℝ[ε]]`,
`transQuatOp q = Quaternion.ofVec (transOp q)`. -/
theorem transQuatOp_eq_ofVec (q : unitary ℍ[ℝ[ε]]) :
    transQuatOp q = Quaternion.ofVec (transOp q) := by
  rw [Quaternion.ofVec_def, transOp_def, ← (isPure_transQuatOp q).re_eq_zero,
    Quaternion.mkVec_re_vecPart]

/-- Reconstruction formula `dualPart q = (1 / 2) • (stdUnit q * Quaternion.ofVec (transOp q))` for
any unit dual quaternion `q : unitary ℍ[ℝ[ε]]`. -/
theorem dualPart_coe_eq_half_mul_ofVec_transOp (q : unitary ℍ[ℝ[ε]]) :
    dualPart (q : ℍ[ℝ[ε]]) =
      (1 / 2 : ℝ) • ((stdUnit q : ℍ[ℝ]) * Quaternion.ofVec (transOp q)) := by
  rw [← transQuatOp_eq_ofVec, dualPart_coe_eq_half_mul_transQuatOp]

@[simp, grind =]
theorem transOp_udqOp (x : Motion) :
    transOp (udqOp x) = x.2 := by
  rw [transOp_def, transQuatOp_udqOp, Quaternion.vecPart_ofVec]

@[simp, grind =]
theorem transOp_one : transOp 1 = 0 := by
  simp [transOp_def]

@[simp, grind =]
theorem transOp_negOneUnitaryDual : transOp negOneUnitaryDual = 0 := by
  simp [transOp_def]

@[simp, grind =]
theorem motionOp_one : motionOp 1 = 0 := by
  apply Prod.ext <;> simp

@[simp, grind =]
theorem motionOp_negOneUnitaryDual : motionOp negOneUnitaryDual = 0 := by
  apply Prod.ext <;> simp

/-- `motionOp q` vanishes if and only if `q = 1` or `q = negOneUnitaryDual`. -/
theorem motionOp_eq_zero_iff (q : unitary ℍ[ℝ[ε]]) :
    motionOp q = 0 ↔ q = 1 ∨ q = negOneUnitaryDual := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hrot : rotOp (stdUnit q) = 0 := by
      simpa only [fst_motionOp, Prod.fst_zero] using congrArg Prod.fst h0
    have htr : transOp q = 0 := by
      simpa only [snd_motionOp, Prod.snd_zero] using congrArg Prod.snd h0
    have hdual : dualPart (q : ℍ[ℝ[ε]]) = 0 := by
      rw [dualPart_coe_eq_half_mul_ofVec_transOp, htr, Quaternion.ofVec_zero, mul_zero, smul_zero]
    rcases (rotOp_eq_zero_iff (stdUnit q)).mp hrot with hs1 | hsneg
    · left
      apply Subtype.ext; apply dualQuat_ext
      · rw [← coe_stdUnit, hs1, OneMemClass.coe_one, OneMemClass.coe_one, stdPart_one]
      · rw [hdual, OneMemClass.coe_one, dualPart_one]
    · right
      apply Subtype.ext; apply dualQuat_ext
      · rw [← coe_stdUnit, hsneg, coe_negOneUnitary, coe_negOneUnitaryDual,
          stdPart_neg, stdPart_one]
      · rw [hdual, coe_negOneUnitaryDual, dualPart_neg, dualPart_one, neg_zero]
  · rintro (rfl | rfl)
    · exact motionOp_one
    · exact motionOp_negOneUnitaryDual

/-- The rotation component `(motionOp q).1` of any unit dual quaternion belongs to
`basicRotationSet`. -/
theorem fst_motionOp_mem_basicRotationSet (q : unitary ℍ[ℝ[ε]]) :
    (motionOp q).1 ∈ basicRotationSet := by
  rw [fst_motionOp]
  exact rotOp_mem_basicRotationSet (stdUnit q)

/-- For every unit dual quaternion `q : unitary ℍ[ℝ[ε]]`, `motionOp q` lies in
`basicRotationSet ×ˢ Set.univ`. -/
theorem motionOp_mem_basicRotationSet_prod_univ (q : unitary ℍ[ℝ[ε]]) :
    motionOp q ∈ basicRotationSet ×ˢ Set.univ :=
  ⟨fst_motionOp_mem_basicRotationSet q, Set.mem_univ _⟩

/-- Left-inverse property on basic motions: for any `x : Motion` with `x.1 ∈ basicRotationSet`,
`motionOp (udqOp x) = x`. -/
theorem motionOp_udqOp {x : Motion} (hx : x.1 ∈ basicRotationSet) :
    motionOp (udqOp x) = x := by
  apply Prod.ext
  · rw [fst_motionOp, stdUnit_udqOp, rotOp_uqOp hx]
  · rw [snd_motionOp, transOp_udqOp]

/-- Right-inverse property on non-exceptional unit dual quaternions: for any
`q : unitary ℍ[ℝ[ε]]` with `stdUnit q ≠ negOneUnitary`, `udqOp (motionOp q) = q`. -/
theorem udqOp_motionOp {q : unitary ℍ[ℝ[ε]]} (hq : stdUnit q ≠ negOneUnitary) :
    udqOp (motionOp q) = q := by
  apply Subtype.ext
  apply dualQuat_ext
  · rw [coe_udqOp, stdPart_udqOpRaw, fst_motionOp, uqOp_rotOp hq, coe_stdUnit]
  · rw [coe_udqOp, dualPart_udqOpRaw, dualQuatOp_def, fst_motionOp, snd_motionOp,
      uqOp_rotOp hq, ← dualPart_coe_eq_half_mul_ofVec_transOp]

/-- Sharpness of `stdUnit q ≠ negOneUnitary` in `udqOp_motionOp`: whenever
`stdUnit q = negOneUnitary`, `udqOp (motionOp q)` has standard part `1` and therefore differs
from `q`. -/
theorem udqOp_motionOp_ne_of_stdUnit_eq_negOne {q : unitary ℍ[ℝ[ε]]}
    (hq : stdUnit q = negOneUnitary) :
    udqOp (motionOp q) ≠ q := by
  intro heq
  have hstd := congrArg stdUnit heq
  rw [stdUnit_udqOp, fst_motionOp, hq, rotOp_negOneUnitary, uqOp_zero] at hstd
  exact negOneUnitary_ne_one hstd.symm

/-- Exceptional behavior at `-1 : unitary ℍ[ℝ[ε]]`:
`udqOp (motionOp negOneUnitaryDual) = 1 ≠ negOneUnitaryDual`. -/
theorem udqOp_motionOp_negOneUnitaryDual :
    udqOp (motionOp negOneUnitaryDual) = 1 ∧
      udqOp (motionOp negOneUnitaryDual) ≠ negOneUnitaryDual := by
  rw [motionOp_negOneUnitaryDual, udqOp_zero]
  exact ⟨rfl, negOneUnitaryDual_ne_one.symm⟩

/-- Combined bijection theorem between motions in `basicRotationSet ×ˢ Set.univ` and unit dual
quaternions with `stdUnit q ≠ negOneUnitary`. -/
theorem udqOp_and_motionOp_bijection :
    (∀ x : Motion, udqOpRaw x ∈ unitary ℍ[ℝ[ε]]) ∧
      (∀ q : unitary ℍ[ℝ[ε]], (transQuatOp q).IsPure ∧
        transQuatOp q = Quaternion.ofVec (transOp q) ∧
        motionOp q ∈ basicRotationSet ×ˢ Set.univ) ∧
      (∀ x : Motion, x.1 ∈ basicRotationSet → motionOp (udqOp x) = x) ∧
      (∀ q : unitary ℍ[ℝ[ε]], stdUnit q ≠ negOneUnitary → udqOp (motionOp q) = q) :=
  ⟨udqOpRaw_mem_unitary,
    fun q ↦ ⟨isPure_transQuatOp q, transQuatOp_eq_ofVec q,
      motionOp_mem_basicRotationSet_prod_univ q⟩,
    fun _ hx ↦ motionOp_udqOp hx,
    fun _ hq ↦ udqOp_motionOp hq⟩

/-- Explicit equivalence between basic motions `{x : Motion // x.1 ∈ basicRotationSet}` and
non-exceptional unit dual quaternions `{q : unitary ℍ[ℝ[ε]] // stdUnit q ≠ negOneUnitary}`. -/
@[nolint defsWithUnderscore]
noncomputable def motionUnitDualQuatEquiv :
    {x : Motion // x.1 ∈ basicRotationSet} ≃
      {q : unitary ℍ[ℝ[ε]] // stdUnit q ≠ negOneUnitary} where
  toFun x :=
    ⟨udqOp x.1, by
      rw [stdUnit_udqOp]
      exact uqOp_ne_negOneUnitary_of_mem_basicRotationSet x.2⟩
  invFun q := ⟨motionOp q.1, fst_motionOp_mem_basicRotationSet q.1⟩
  left_inv x := Subtype.ext (motionOp_udqOp x.2)
  right_inv q := Subtype.ext (udqOp_motionOp q.2)

@[simp, grind =]
theorem motionUnitDualQuatEquiv_apply (x : {x : Motion // x.1 ∈ basicRotationSet}) :
    (motionUnitDualQuatEquiv x : unitary ℍ[ℝ[ε]]) = udqOp x.1 := by
  rfl

@[simp, grind =]
theorem motionUnitDualQuatEquiv_symm_apply
    (q : {q : unitary ℍ[ℝ[ε]] // stdUnit q ≠ negOneUnitary}) :
    (motionUnitDualQuatEquiv.symm q : Motion) = motionOp q.1 := by
  rfl

/-- Surjectivity of `udqOp : Motion → unitary ℍ[ℝ[ε]]`: every unit dual quaternion is hit by
`(r, transOp q)` where `uqOp r = stdUnit q`. -/
theorem udqOp_surjective : Function.Surjective udqOp := by
  intro q
  obtain ⟨r, hr⟩ := uqOp_surjective (stdUnit q)
  refine ⟨(r, transOp q), Subtype.ext (dualQuat_ext ?_ ?_)⟩
  · rw [coe_udqOp, stdPart_udqOpRaw, hr, coe_stdUnit]
  · rw [coe_udqOp, dualPart_udqOpRaw, dualQuatOp_def, hr,
      ← dualPart_coe_eq_half_mul_ofVec_transOp]

end MotionsAndBijection

/-! ### 4. Concrete non-degenerate screw motion witness -/

section ScrewMotionWitness

/-- Concrete non-degenerate screw motion combining a quarter-turn (`π / 2`) rotation about the
third coordinate axis `(0, 0, 1)` with a nonzero spatial translation `(1, 2, 3)`. -/
@[nolint defsWithUnderscore]
noncomputable def screwMotionWitness : Motion :=
  ((Real.pi / 2) • WithLp.toLp 2 ![0, 0, 1], WithLp.toLp 2 ![1, 2, 3])

theorem screwMotionWitness_def :
    screwMotionWitness =
      ((Real.pi / 2) • WithLp.toLp 2 ![0, 0, 1], WithLp.toLp 2 ![1, 2, 3]) := by
  rfl

/-- Verification that `screwMotionWitness` has nonzero rotation and translation parts,
lies in the basic rotation domain `basicRotationSet`, and satisfies both roundtrip identities for
`udqOp` and `motionOp`. -/
theorem screwMotionWitness_roundtrip :
    screwMotionWitness.1 ≠ 0 ∧
      screwMotionWitness.2 ≠ 0 ∧
      screwMotionWitness.1 ∈ basicRotationSet ∧
      motionOp (udqOp screwMotionWitness) = screwMotionWitness ∧
      udqOp (motionOp (udqOp screwMotionWitness)) = udqOp screwMotionWitness := by
  have he2_norm : ‖(WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    have hsq : ‖(WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3))]
  have hpi2 : (Real.pi / 2 : ℝ) > 0 := by positivity
  have hr_norm : ‖screwMotionWitness.1‖ = Real.pi / 2 := by
    change ‖(Real.pi / 2) • (WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3))‖ = Real.pi / 2
    rw [norm_smul, Real.norm_of_nonneg hpi2.le, he2_norm, mul_one]
  have hr_ne : screwMotionWitness.1 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hr_norm; linarith
  have ht_ne : screwMotionWitness.2 ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    norm_num [screwMotionWitness] at h1
  have hr_mem : screwMotionWitness.1 ∈ basicRotationSet := by
    rw [mem_basicRotationSet_iff_norm_lt, hr_norm]
    linarith [Real.pi_pos]
  have hround1 : motionOp (udqOp screwMotionWitness) = screwMotionWitness :=
    motionOp_udqOp hr_mem
  have hround2 : udqOp (motionOp (udqOp screwMotionWitness)) = udqOp screwMotionWitness := by
    rw [hround1]
  exact ⟨hr_ne, ht_ne, hr_mem, hround1, hround2⟩

/-- Existential non-vacuity witness for the intended basic screw-motion domain of `udqOp` and
`motionOp`. -/
theorem exists_nondegenerate_screw_motion :
    ∃ x₀ : Motion,
      x₀.1 ≠ 0 ∧ x₀.2 ≠ 0 ∧ x₀.1 ∈ basicRotationSet ∧
        motionOp (udqOp x₀) = x₀ ∧
        udqOp (motionOp (udqOp x₀)) = udqOp x₀ :=
  ⟨screwMotionWitness, screwMotionWitness_roundtrip⟩

end ScrewMotionWitness

end Papers.arxiv_2212_11593
