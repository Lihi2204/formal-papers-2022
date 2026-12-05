module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Friedberg, "Rodrigues, Olinde: "Des
   lois g\'{e}om\'{e}triques qui r\'{e}gissent les d\'{e}placements d'un syst\`{e}me solide...",
   translation and commentary", arXiv:2211.07787 (v1), https://arxiv.org/abs/2211.07787. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Dynamics.RigidBody.EulerAngles
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Papers.arxiv_2211_07787.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Counterexamples for Source Discrepancies and Intended-Domain Witnesses

This module formalizes compiling Lean counterexamples on canonical Euclidean and `SO(3)` carriers
for the discrepancies documented in `README.md#formalization-notes` for
`RF.tex` (`arXiv:2211.07787v1`), together with a non-degenerate
intended-domain screw-motion witness showing joint satisfiability of the core rigid-motion,
central-axis, trace, and Rodrigues rational-matrix hypotheses. All proofs use standard Lean axioms.

## Source correspondence (`arXiv:2211.07787v1`)

* `erratum_sec8_reverse_order_changes_amplitude`: Section 8 commentary (L787–793) on reversing
  three rotations.
* `erratum_sec12_relative_translation_depends_on_origin`: Section 12 commentary (L1130–1133) on
  origin dependence of the relative composite translation.
* `erratum_sec18_deldelq_missing_division`: Section 18.1 `\eqref{Deldelq}` (L2088) multiplication
  versus division by `1 + q² / 4`.
* `erratum_sec19_delqq_missing_half`, `erratum_sec19_ddef_missing_tan_factors`,
  `erratum_sec19_sTH_self_cross_typo`: Section 19 `\eqref{Delqq}` (L2432), `\eqref{Ddef}` (L2478),
  and `\eqref{sTH/2}` (L2511).
* `erratum_sec21_xyzGHL_half_angle_sinH`: Section 21 `\eqref{xyzGHL}` and prose (L2809, L2814) on
  the cross term in `sin² H`.
* `erratum_sec24_compinftes_cosine_indices`: Section 24 `\eqref{compinftes}` (L3021–3023) cyclic
  direction-cosine index slips in the `y` and `z` resultant screw equations.
* `erratum_sec26_TThetc0_cosine_indices`: Section 26 `\eqref{TThetc0}` (L3151–3153) repeated
  `\cos h` factor in all three parallel-rotation moment equations.
* `erratum_sec30_halfturn_coplanar_midpoints`: Section 30 (L3479–3502) midpoint-coplanarity claim
  in the proper half-turn case.
* `erratum_sec31_midpoint_diff_not_orth_to_initial_diff` and
  `erratum_sec31_midpoint_diff_not_orth_rotation_witness`: Section 31 commentary (L3620) on
  orthogonality of midpoint differences to initial side differences.
* `screw_motion_intended_domain_witness`: joint non-vacuity witness for a non-trivial screw
  motion.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2211_07787

/-! ### Helper lemmas for canonical coordinate rotations -/

private lemma rotMatrix_e2_eq_rotMatZ (θ : ℝ) :
    rotMatrix ![0, 0, 1] θ = Dynamics.rotMatZ θ := by
  rw [rotMatrix_def, Dynamics.rotMatZ_eq_exp]

private lemma rotLinear_e2_pi_div_two (v : Fin 3 → ℝ) :
    rotLinear (toE3 ![0, 0, 1]) (Real.pi / 2) (toE3 v) = toE3 ![-v 1, v 0, v 2] := by
  apply ofE3.injective
  rw [rotLinear_def, ofE3_matrixToLinear, ofE3_toE3, ofE3_toE3, rotMatrix_e2_eq_rotMatZ]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Dynamics.rotMatZ_apply,
    Real.cos_pi_div_two, Real.sin_pi_div_two]

private lemma rotLinear_e2_pi (v : Fin 3 → ℝ) :
    rotLinear (toE3 ![0, 0, 1]) Real.pi (toE3 v) = toE3 ![-v 0, -v 1, v 2] := by
  apply ofE3.injective
  rw [rotLinear_def, ofE3_matrixToLinear, ofE3_toE3, ofE3_toE3, rotMatrix_e2_eq_rotMatZ]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Dynamics.rotMatZ_apply,
    Real.cos_pi, Real.sin_pi]

/-! ### 1. Reversing the order of three rotations changes the resultant amplitude -/

/-- Counterexample showing that completely reversing the order of three quarter-turn rotations
about the coordinate axes changes both the trace (`-1` versus `1`) and the resultant rotation
amplitude (`π` versus `π / 2`). -/
theorem erratum_sec8_reverse_order_changes_amplitude :
    let R₁ := Dynamics.rotMatX (Real.pi / 2)
    let R₂ := Dynamics.rotMatY (Real.pi / 2)
    let R₃ := Dynamics.rotMatZ (Real.pi / 2)
    R₁ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      R₂ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      R₃ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      (R₁ * R₂ * R₃).trace = -1 ∧
      (R₃ * R₂ * R₁).trace = 1 ∧
      Matrix.eigenangle (R₁ * R₂ * R₃) ≠ Matrix.eigenangle (R₃ * R₂ * R₁) := by
  dsimp only
  set R₁ := Dynamics.rotMatX (Real.pi / 2) with hR₁
  set R₂ := Dynamics.rotMatY (Real.pi / 2) with hR₂
  set R₃ := Dynamics.rotMatZ (Real.pi / 2) with hR₃
  have htr123 : (R₁ * R₂ * R₃).trace = -1 := by
    simp [hR₁, hR₂, hR₃, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three,
      Dynamics.rotMatX_apply, Dynamics.rotMatY_apply, Dynamics.rotMatZ_apply,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
  have htr321 : (R₃ * R₂ * R₁).trace = 1 := by
    simp [hR₁, hR₂, hR₃, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three,
      Dynamics.rotMatX_apply, Dynamics.rotMatY_apply, Dynamics.rotMatZ_apply,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
  refine ⟨Dynamics.rotMatX_mem_specialOrthogonalGroup _,
    Dynamics.rotMatY_mem_specialOrthogonalGroup _,
    Dynamics.rotMatZ_mem_specialOrthogonalGroup _, htr123, htr321, ?_⟩
  rw [Matrix.eigenangle_def, Matrix.eigenangle_def, htr123, htr321]
  have h1 : Real.arccos ((-1 - 1) / 2) = Real.pi := by norm_num
  have h2 : Real.arccos ((1 - 1) / 2) = Real.pi / 2 := by norm_num
  rw [h1, h2]
  linarith [Real.pi_pos]

/-! ### 2. Relative composite translation depends on the chosen origin -/

/-- Counterexample showing that for a proper rotation about the `z`-axis through `0`, the
displacement of the origin `0` vanishes whereas the displacement of `(1, 0, 0)` is `(-1, 1, 0)`,
so the relative composite translation vector depends on the choice of reference origin. -/
theorem erratum_sec12_relative_translation_depends_on_origin :
    let f := axisRotation 0 (toE3 ![0, 0, 1]) (Real.pi / 2)
    IsProperRigidMotion f ∧
      displacement f 0 = 0 ∧
      displacement f (toE3 ![1, 0, 0]) = toE3 ![-1, 1, 0] ∧
      displacement f (toE3 ![1, 0, 0]) ≠ 0 := by
  dsimp only
  set f := axisRotation 0 (toE3 ![0, 0, 1]) (Real.pi / 2) with hf
  have hdisp1 : displacement f (toE3 ![1, 0, 0]) = toE3 ![-1, 1, 0] := by
    rw [hf, displacement_apply, axisRotation_apply, sub_zero, add_zero, rotLinear_e2_pi_div_two]
    apply ofE3.injective; ext i; fin_cases i <;> simp
  refine ⟨isProperRigidMotion_axisRotation _ _ _, by simp [hf], hdisp1, ?_⟩
  rw [hdisp1]
  intro h0
  have hc := congrArg (fun x : E3 ↦ x 0) h0
  simp at hc

/-! ### 3. Rational displacement formula: division versus multiplication by `1 + q² / 4` -/

/-- Counterexample showing that for `q = (0, 0, 2)` and `r = (1, 0, 0)`, the true displacement
`rodriguesRationalMatrix q *ᵥ r - r` equals `(-1, 1, 0)` and agrees with dividing by
`1 + (q ⬝ᵥ q) / 4`, whereas multiplying by `1 + (q ⬝ᵥ q) / 4` yields `(-4, 4, 0)`. -/
theorem erratum_sec18_deldelq_missing_division :
    let q : Fin 3 → ℝ := ![0, 0, 2]
    let r : Fin 3 → ℝ := ![1, 0, 0]
    rodriguesRationalMatrix q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      rodriguesRationalMatrix q *ᵥ r - r = ![-1, 1, 0] ∧
      (1 + (q ⬝ᵥ q) / 4)⁻¹ •
        (q ⨯₃ r + (1 / 2 : ℝ) • ((q ⬝ᵥ r) • q - (q ⬝ᵥ q) • r)) = ![-1, 1, 0] ∧
      (1 + (q ⬝ᵥ q) / 4) •
        (q ⨯₃ r + (1 / 2 : ℝ) • ((q ⬝ᵥ r) • q - (q ⬝ᵥ q) • r)) = ![-4, 4, 0] ∧
      (1 + (q ⬝ᵥ q) / 4) •
        (q ⨯₃ r + (1 / 2 : ℝ) • ((q ⬝ᵥ r) • q - (q ⬝ᵥ q) • r)) ≠
        rodriguesRationalMatrix q *ᵥ r - r := by
  dsimp only
  set q : Fin 3 → ℝ := ![0, 0, 2] with hq
  set r : Fin 3 → ℝ := ![1, 0, 0] with hr
  have htrue : rodriguesRationalMatrix q *ᵥ r - r = ![-1, 1, 0] := by
    rw [rodriguesRationalMatrix_mulVec, hq, hr]
    ext i; fin_cases i <;> simp [dotProduct, Fin.sum_univ_three, cross_apply] <;> norm_num
  have hdiv : (1 + (q ⬝ᵥ q) / 4)⁻¹ •
      (q ⨯₃ r + (1 / 2 : ℝ) • ((q ⬝ᵥ r) • q - (q ⬝ᵥ q) • r)) = ![-1, 1, 0] := by
    rw [hq, hr]
    ext i; fin_cases i <;> simp [dotProduct, Fin.sum_univ_three, cross_apply] <;> norm_num
  have hmul : (1 + (q ⬝ᵥ q) / 4) •
      (q ⨯₃ r + (1 / 2 : ℝ) • ((q ⬝ᵥ r) • q - (q ⬝ᵥ q) • r)) = ![-4, 4, 0] := by
    rw [hq, hr]
    ext i; fin_cases i <;> simp [dotProduct, Fin.sum_univ_three, cross_apply] <;> norm_num
  refine ⟨rodriguesRationalMatrix_mem_SO3 _, htrue, hdiv, hmul, ?_⟩
  rw [hmul, htrue]
  intro h
  have hc := congrFun h 0
  norm_num at hc

/-! ### 4. Composition-of-rotations algebraic identities -/

/-- Counterexample showing that omitting the factor `1 / 2` before `(q'' ⨯₃ q') ⨯₃ ω` in the
composite midpoint-displacement formula disagrees with the true composite rotation displacement
for `q' = (2, 0, 0)`, `q'' = (0, 2, 0)`, and midpoint `ω = (0, 1, 0)`. -/
theorem erratum_sec19_delqq_missing_half :
    let q' : Fin 3 → ℝ := ![2, 0, 0]
    let q'' : Fin 3 → ℝ := ![0, 2, 0]
    let ω : Fin 3 → ℝ := ![0, 1, 0]
    let r : Fin 3 → ℝ := ![-1, 1, -1]
    let Q : Fin 3 → ℝ :=
      (1 - (1 / 4 : ℝ) * (q' ⬝ᵥ q''))⁻¹ • (q' + q'' + (1 / 2 : ℝ) • (q'' ⨯₃ q'))
    let R := rodriguesRationalMatrix q'' * rodriguesRationalMatrix q'
    R = rodriguesRationalMatrix Q ∧
      (1 / 2 : ℝ) • (r + R *ᵥ r) = ω ∧
      R *ᵥ r - r = Q ⨯₃ ω ∧
      Q ⨯₃ ω = ![2, 0, 2] ∧
      (1 - (1 / 4 : ℝ) * (q' ⬝ᵥ q''))⁻¹ •
        ((q' + q'') ⨯₃ ω + (q'' ⨯₃ q') ⨯₃ ω) = ![4, 0, 2] ∧
      (1 - (1 / 4 : ℝ) * (q' ⬝ᵥ q''))⁻¹ •
        ((q' + q'') ⨯₃ ω + (q'' ⨯₃ q') ⨯₃ ω) ≠ Q ⨯₃ ω := by
  dsimp only
  set q' : Fin 3 → ℝ := ![2, 0, 0] with hq'
  set q'' : Fin 3 → ℝ := ![0, 2, 0] with hq''
  set ω : Fin 3 → ℝ := ![0, 1, 0] with hω
  set r : Fin 3 → ℝ := ![-1, 1, -1] with hr
  set Q : Fin 3 → ℝ :=
    (1 - (1 / 4 : ℝ) * (q' ⬝ᵥ q''))⁻¹ • (q' + q'' + (1 / 2 : ℝ) • (q'' ⨯₃ q')) with hQ_def
  have hQ : Q = ![2, 2, -2] := by
    rw [hQ_def, hq', hq'']
    ext i; fin_cases i <;> simp [dotProduct, Fin.sum_univ_three, cross_apply]
  have hR : rodriguesRationalMatrix q'' * rodriguesRationalMatrix q' =
      rodriguesRationalMatrix Q := by
    rw [hQ, hq', hq'']
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rodriguesRationalMatrix_def, Matrix.mul_apply, Fin.sum_univ_three, dotProduct,
        TauCeti.crossProductMatrix_apply] <;> norm_num
  have hRr : (rodriguesRationalMatrix q'' * rodriguesRationalMatrix q') *ᵥ r = ![1, 1, 1] := by
    rw [hR, hQ, hr, rodriguesRationalMatrix_mulVec]
    ext i; fin_cases i <;> simp [dotProduct, Fin.sum_univ_three, cross_apply] <;> norm_num
  have hmid : (1 / 2 : ℝ) • (r + (rodriguesRationalMatrix q'' * rodriguesRationalMatrix q') *ᵥ r) =
      ω := by
    rw [hRr, hr, hω]; ext i; fin_cases i <;> simp; norm_num
  have hQcross : Q ⨯₃ ω = ![2, 0, 2] := by
    rw [hQ, hω]; ext i; fin_cases i <;> simp
  have hdisp : (rodriguesRationalMatrix q'' * rodriguesRationalMatrix q') *ᵥ r - r = Q ⨯₃ ω := by
    rw [hRr, hr, hQcross]; ext i; fin_cases i <;> simp <;> norm_num
  have hprinted : (1 - (1 / 4 : ℝ) * (q' ⬝ᵥ q''))⁻¹ •
      ((q' + q'') ⨯₃ ω + (q'' ⨯₃ q') ⨯₃ ω) = ![4, 0, 2] := by
    rw [hq', hq'', hω]
    ext i; fin_cases i <;> simp [dotProduct, Fin.sum_univ_three, cross_apply]; norm_num
  refine ⟨hR, hmid, hdisp, hQcross, hprinted, ?_⟩
  rw [hprinted, hQcross]
  intro h
  have hc := congrFun h 0
  norm_num at hc

/-- Counterexample showing that the denominator `D = 1 - (1 / 4) (q' ⬝ᵥ q'')` vanishes for two
coaxial quarter-turns (`q' = q'' = (2, 0, 0)`), whereas omitting the half-angle tangent factors to
write `1 - (1 / 4) cos ν` gives `3 / 4 ≠ 0`. -/
theorem erratum_sec19_ddef_missing_tan_factors :
    let u' : Fin 3 → ℝ := ![1, 0, 0]
    let u'' : Fin 3 → ℝ := ![1, 0, 0]
    let θ' : ℝ := Real.pi / 2
    let θ'' : ℝ := Real.pi / 2
    let q' : Fin 3 → ℝ := (2 * Real.tan (θ' / 2)) • u'
    let q'' : Fin 3 → ℝ := (2 * Real.tan (θ'' / 2)) • u''
    u' ⬝ᵥ u' = 1 ∧
      u'' ⬝ᵥ u'' = 1 ∧
      q' = ![2, 0, 0] ∧
      q'' = ![2, 0, 0] ∧
      1 - (1 / 4 : ℝ) * (q' ⬝ᵥ q'') = 0 ∧
      1 - (1 / 4 : ℝ) * (u' ⬝ᵥ u'') = (3 / 4 : ℝ) ∧
      (1 - (1 / 4 : ℝ) * (u' ⬝ᵥ u'')) ≠ 1 - (1 / 4 : ℝ) * (q' ⬝ᵥ q'') := by
  dsimp only
  have hu : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 1 := by simp [dotProduct, Fin.sum_univ_three]
  have htan : Real.tan (Real.pi / 2 / 2) = 1 := by
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.tan_pi_div_four]
  have hq : (2 * Real.tan (Real.pi / 2 / 2)) • (![1, 0, 0] : Fin 3 → ℝ) = ![2, 0, 0] := by
    rw [htan]; ext i; fin_cases i <;> simp
  have hDtrue : 1 - (1 / 4 : ℝ) * ((![2, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![2, 0, 0]) = 0 := by
    simp [dotProduct, Fin.sum_univ_three]; norm_num
  have hDpr : 1 - (1 / 4 : ℝ) * ((![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0]) = 3 / 4 := by
    rw [hu]; norm_num
  refine ⟨hu, hu, hq, hq, by rw [hq, hDtrue], hDpr, ?_⟩
  rw [hq, hDtrue, hDpr]; norm_num

/-- Counterexample showing that replacing `u'' ⨯₃ u'` by the self-cross product `u'' ⨯₃ u''` in
the resultant-axis half-angle formula drops the nonzero term `(0, 0, -1 / 2)` and fails the
quaternion norm relation for orthogonal quarter-turns `u' = (1, 0, 0)`, `u'' = (0, 1, 0)`. -/
theorem erratum_sec19_sTH_self_cross_typo :
    let u' : Fin 3 → ℝ := ![1, 0, 0]
    let u'' : Fin 3 → ℝ := ![0, 1, 0]
    let θ' : ℝ := Real.pi / 2
    let θ'' : ℝ := Real.pi / 2
    let vTrue : Fin 3 → ℝ :=
      (Real.sin (θ' / 2) * Real.cos (θ'' / 2)) • u' +
        (Real.sin (θ'' / 2) * Real.cos (θ' / 2)) • u'' +
        (Real.sin (θ' / 2) * Real.sin (θ'' / 2)) • (u'' ⨯₃ u')
    let vPrinted : Fin 3 → ℝ :=
      (Real.sin (θ' / 2) * Real.cos (θ'' / 2)) • u' +
        (Real.sin (θ'' / 2) * Real.cos (θ' / 2)) • u'' +
        (Real.sin (θ' / 2) * Real.sin (θ'' / 2)) • (u'' ⨯₃ u'')
    u' ⬝ᵥ u' = 1 ∧
      u'' ⬝ᵥ u'' = 1 ∧
      (Real.sin (θ' / 2) * Real.sin (θ'' / 2)) • (u'' ⨯₃ u') = ![0, 0, -(1 / 2 : ℝ)] ∧
      vTrue = ![1 / 2, 1 / 2, -(1 / 2 : ℝ)] ∧
      vPrinted = ![1 / 2, 1 / 2, 0] ∧
      vTrue ⬝ᵥ vTrue = 3 / 4 ∧
      vPrinted ⬝ᵥ vPrinted = 1 / 2 ∧
      vPrinted ≠ vTrue := by
  dsimp only
  set u' : Fin 3 → ℝ := ![1, 0, 0] with hu'_def
  set u'' : Fin 3 → ℝ := ![0, 1, 0] with hu''_def
  have hdiv : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  have hsc : Real.sin (Real.pi / 2 / 2) * Real.cos (Real.pi / 2 / 2) = 1 / 2 := by
    rw [hdiv, Real.sin_pi_div_four, Real.cos_pi_div_four]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hss : Real.sin (Real.pi / 2 / 2) * Real.sin (Real.pi / 2 / 2) = 1 / 2 := by
    rw [hdiv, Real.sin_pi_div_four]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hterm : (Real.sin (Real.pi / 2 / 2) * Real.sin (Real.pi / 2 / 2)) • (u'' ⨯₃ u') =
      ![0, 0, -(1 / 2 : ℝ)] := by
    rw [hss, hu'_def, hu''_def]; ext i; fin_cases i <;> simp [cross_apply]
  have htrue : (Real.sin (Real.pi / 2 / 2) * Real.cos (Real.pi / 2 / 2)) • u' +
      (Real.sin (Real.pi / 2 / 2) * Real.cos (Real.pi / 2 / 2)) • u'' +
      (Real.sin (Real.pi / 2 / 2) * Real.sin (Real.pi / 2 / 2)) • (u'' ⨯₃ u') =
      ![1 / 2, 1 / 2, -(1 / 2 : ℝ)] := by
    rw [hsc, hterm, hu'_def, hu''_def]; ext i; fin_cases i <;> simp
  have hprinted : (Real.sin (Real.pi / 2 / 2) * Real.cos (Real.pi / 2 / 2)) • u' +
      (Real.sin (Real.pi / 2 / 2) * Real.cos (Real.pi / 2 / 2)) • u'' +
      (Real.sin (Real.pi / 2 / 2) * Real.sin (Real.pi / 2 / 2)) • (u'' ⨯₃ u'') =
      ![1 / 2, 1 / 2, 0] := by
    rw [hsc, cross_self, smul_zero, add_zero, hu'_def, hu''_def]; ext i; fin_cases i <;> simp
  refine ⟨by simp [hu'_def, dotProduct, Fin.sum_univ_three],
    by simp [hu''_def, dotProduct, Fin.sum_univ_three], hterm, htrue, hprinted, ?_, ?_, ?_⟩
  · rw [htrue]; simp [dotProduct, Fin.sum_univ_three]; norm_num
  · rw [hprinted]; simp [dotProduct, Fin.sum_univ_three]; norm_num
  · rw [hprinted, htrue]; intro h; have hc := congrFun h 2; norm_num at hc

/-! ### 5. Three orthogonal axes: full-angle versus half-angle sine product in `sin² H` -/

/-- Counterexample showing that for three quarter-turns `θ = θ' = θ'' = π / 2` about the
coordinate axes, the composite rotation has trace `-1` (`sin²(Θ / 2) = 1`) and `sin² H = 1`,
agreeing with the full-angle numerator `1 - cos θ cos θ'' + sin θ sin θ' sin θ''`, whereas the
half-angle sine product `sin(θ / 2) sin(θ' / 2) sin(θ'' / 2)` yields a value strictly less than
`1`. -/
theorem erratum_sec21_xyzGHL_half_angle_sinH :
    let θ : ℝ := Real.pi / 2
    let θ' : ℝ := Real.pi / 2
    let θ'' : ℝ := Real.pi / 2
    let R := Dynamics.rotMatZ (-θ'') * Dynamics.rotMatY (-θ') * Dynamics.rotMatX (-θ)
    R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      R.trace = -1 ∧
      (1 - R 1 1) / (2 * 1) = 1 ∧
      (1 - Real.cos θ * Real.cos θ'' + Real.sin θ * Real.sin θ' * Real.sin θ'') /
        (2 * 1) = 1 ∧
      (1 - Real.cos θ * Real.cos θ'' +
        Real.sin (θ / 2) * Real.sin (θ' / 2) * Real.sin (θ'' / 2)) / (2 * 1) ≠ 1 := by
  dsimp only
  set R := Dynamics.rotMatZ (-(Real.pi / 2)) * Dynamics.rotMatY (-(Real.pi / 2)) *
    Dynamics.rotMatX (-(Real.pi / 2)) with hR
  have hSO : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Submonoid.mul_mem _
      (Submonoid.mul_mem _ (Dynamics.rotMatZ_mem_specialOrthogonalGroup _)
        (Dynamics.rotMatY_mem_specialOrthogonalGroup _))
      (Dynamics.rotMatX_mem_specialOrthogonalGroup _)
  have htr : R.trace = -1 := by
    simp [hR, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three,
      Dynamics.rotMatX_apply, Dynamics.rotMatY_apply, Dynamics.rotMatZ_apply,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hR11 : R 1 1 = -1 := by
    simp [hR, Matrix.mul_apply, Fin.sum_univ_three, Dynamics.rotMatX_apply, Dynamics.rotMatY_apply,
      Dynamics.rotMatZ_apply, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  refine ⟨hSO, htr, by rw [hR11]; norm_num,
    by rw [Real.cos_pi_div_two, Real.sin_pi_div_two]; norm_num, ?_⟩
  rw [Real.cos_pi_div_two, show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hlt : Real.sqrt 2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
  intro heq
  have hcube : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 := by linarith
  have hprod : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by nlinarith
  rw [hprod] at hcube
  linarith

/-! ### 5b. Cyclic direction-cosine slips in Sections 24 and 26 -/

/-- Counterexample showing that for a pure infinitesimal rotation of unit magnitude about the
`x`-axis shifted through `(0, 0, 1)` (direction cosines `(1, 0, 0)` and origin displacement
`(0, -1, 0)` in Rodrigues's convention `\delta r = \delta + r \times \theta`), the exact `y`-axis
resultant equation `\beta - T \cos H + \Theta (Z \cos G - X \cos L) = 0` holds, whereas replacing
`\cos G` by `\cos L` in the second line of `\eqref{compinftes}` yields `-1 ≠ 0`. -/
theorem erratum_sec24_compinftes_cosine_indices :
    let u : Fin 3 → ℝ := ![1, 0, 0]
    let W : Fin 3 → ℝ := ![0, 0, 1]
    let Θ : ℝ := 1
    let T : ℝ := 0
    let δ : Fin 3 → ℝ := T • u - W ⨯₃ (Θ • u)
    u ⬝ᵥ u = 1 ∧
      δ = ![0, -1, 0] ∧
      δ 1 - T * u 1 + Θ * (W 2 * u 0 - W 0 * u 2) = 0 ∧
      δ 1 - T * u 1 + Θ * (W 2 * u 2 - W 0 * u 2) = -1 ∧
      δ 1 - T * u 1 + Θ * (W 2 * u 2 - W 0 * u 2) ≠ 0 := by
  dsimp only
  have hu : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 1 := by simp [dotProduct, Fin.sum_univ_three]
  have hδ : (0 : ℝ) • (![1, 0, 0] : Fin 3 → ℝ) -
      (![0, 0, 1] : Fin 3 → ℝ) ⨯₃ ((1 : ℝ) • ![1, 0, 0]) = ![0, -1, 0] := by
    ext i; fin_cases i <;> simp [cross_apply]
  refine ⟨hu, hδ, ?_, ?_, ?_⟩
  · rw [hδ]; simp
  · rw [hδ]; simp
  · rw [hδ]; simp

/-- Counterexample showing that for a single unit infinitesimal rotation about the `x`-axis shifted
through `(0, 1, 0)` (direction cosines `(1, 0, 0)` and origin displacement `\theta (u \times W) =
(0, 0, 1)`), the exact `z`-component equation `\gamma = \theta (Y \cos g - X \cos h)` gives `1`,
whereas replacing `\cos g` by `\cos h` as printed in `\eqref{TThetc0}` yields `0 ≠ 1`. -/
theorem erratum_sec26_TThetc0_cosine_indices :
    let u : Fin 3 → ℝ := ![1, 0, 0]
    let W : Fin 3 → ℝ := ![0, 1, 0]
    let θ : ℝ := 1
    let δ : Fin 3 → ℝ := θ • (u ⨯₃ W)
    u ⬝ᵥ u = 1 ∧
      δ = ![0, 0, 1] ∧
      δ 2 = θ * (W 1 * u 0 - W 0 * u 1) ∧
      θ * (W 1 * u 1 - W 0 * u 1) = 0 ∧
      δ 2 ≠ θ * (W 1 * u 1 - W 0 * u 1) := by
  dsimp only
  have hu : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 1 := by simp [dotProduct, Fin.sum_univ_three]
  have hδ : (1 : ℝ) • ((![1, 0, 0] : Fin 3 → ℝ) ⨯₃ ![0, 1, 0]) = ![0, 0, 1] := by
    ext i; fin_cases i <;> simp [cross_apply]
  refine ⟨hu, hδ, ?_, ?_, ?_⟩
  · rw [hδ]; simp
  · simp
  · rw [hδ]; simp

/-! ### 6. Proper half-turn counterexample to midpoint-coplanarity claim -/

/-- Counterexample showing that a proper half-turn about the `z`-axis maps the four non-coplanar
vertices of the standard unit tetrahedron to points whose four displacement midpoints all lie on
the `z`-axis (hence are coplanar), so the midpoint linear combination vanishes for `(μ, ν, π) =
(0, 1, 0)` while the corresponding displacement combination equals `-2 ≠ 0`. -/
theorem erratum_sec30_halfturn_coplanar_midpoints :
    let f := axisRotation 0 (toE3 ![0, 0, 1]) Real.pi
    let r₀ : E3 := 0
    let r₁ : E3 := toE3 ![1, 0, 0]
    let r₂ : E3 := toE3 ![0, 1, 0]
    let r : E3 := toE3 ![0, 0, 1]
    let μ : ℝ := 0
    let ν : ℝ := 1
    let π : ℝ := 0
    AffineIndependent ℝ ![r₀, r₁, r₂, r] ∧
      IsProperRigidMotion f ∧
      1 + (linearToMatrix f.linearIsometryEquiv).trace = 0 ∧
      ((dispMidpoint f r₀) 0 = 0 ∧ (dispMidpoint f r₀) 1 = 0) ∧
      ((dispMidpoint f r₁) 0 = 0 ∧ (dispMidpoint f r₁) 1 = 0) ∧
      ((dispMidpoint f r₂) 0 = 0 ∧ (dispMidpoint f r₂) 1 = 0) ∧
      ((dispMidpoint f r) 0 = 0 ∧ (dispMidpoint f r) 1 = 0) ∧
      μ • (dispMidpoint f r - dispMidpoint f r₀) +
        ν • (dispMidpoint f r₁ - dispMidpoint f r₀) +
        π • (dispMidpoint f r₂ - dispMidpoint f r₀) = 0 ∧
      μ * (dispMidpoint f r 0 - dispMidpoint f r₀ 0) +
        ν * (dispMidpoint f r₁ 0 - dispMidpoint f r₀ 0) +
        π * (dispMidpoint f r₂ 0 - dispMidpoint f r₀ 0) = 0 ∧
      μ * (displacement f r 0 - displacement f r₀ 0) +
        ν * (displacement f r₁ 0 - displacement f r₀ 0) +
        π * (displacement f r₂ 0 - displacement f r₀ 0) = -2 ∧
      μ * (displacement f r 0 - displacement f r₀ 0) +
        ν * (displacement f r₁ 0 - displacement f r₀ 0) +
        π * (displacement f r₂ 0 - displacement f r₀ 0) ≠ 0 := by
  dsimp only
  set f : E3 ≃ᵃⁱ[ℝ] E3 := axisRotation 0 (toE3 ![0, 0, 1]) Real.pi with hf
  set r₀ : E3 := 0 with hr₀
  set r₁ : E3 := toE3 ![1, 0, 0] with hr₁
  set r₂ : E3 := toE3 ![0, 1, 0] with hr₂
  set r : E3 := toE3 ![0, 0, 1] with hr
  have hind : AffineIndependent ℝ ![r₀, r₁, r₂, r] := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ ![r₀, r₁, r₂, r] (0 : Fin 4),
      Fintype.linearIndependent_iff]
    intro c hc ⟨x, hx⟩
    have huniv : (Finset.univ : Finset {x : Fin 4 // x ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by
      ext ⟨y, hy⟩; fin_cases y <;> simp at hy ⊢
    rw [huniv] at hc
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, vsub_eq_sub, hr₀, sub_zero] at hc
    fin_cases x
    · exact absurd rfl hx
    · simpa [hr₁, hr₂, hr] using congrArg (fun v : E3 ↦ v 0) hc
    · simpa [hr₁, hr₂, hr] using congrArg (fun v : E3 ↦ v 1) hc
    · simpa [hr₁, hr₂, hr] using congrArg (fun v : E3 ↦ v 2) hc
  have htr : 1 + (linearToMatrix f.linearIsometryEquiv).trace = 0 := by
    rw [hf, axisRotation_linear, linearToMatrix_rotLinear, ofE3_toE3, rotMatrix_e2_eq_rotMatZ]
    simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Dynamics.rotMatZ_apply, Real.cos_pi]
  have hdisp0 : displacement f r₀ = 0 := by simp [hf, hr₀]
  have hdisp1 : displacement f r₁ = toE3 ![-2, 0, 0] := by
    rw [hf, hr₁, displacement_apply, axisRotation_apply, sub_zero, add_zero, rotLinear_e2_pi]
    apply ofE3.injective; ext i; fin_cases i <;> simp; norm_num
  have hdisp2 : displacement f r₂ = toE3 ![0, -2, 0] := by
    rw [hf, hr₂, displacement_apply, axisRotation_apply, sub_zero, add_zero, rotLinear_e2_pi]
    apply ofE3.injective; ext i; fin_cases i <;> simp; norm_num
  have hdispr : displacement f r = 0 := by
    rw [hf, hr, displacement_apply, axisRotation_apply, sub_zero, add_zero, rotLinear_e2_pi]
    apply ofE3.injective; ext i; fin_cases i <;> simp
  have hmid0 : dispMidpoint f r₀ = 0 := by rw [dispMidpoint_eq_add_half, hdisp0, hr₀]; simp
  have hmid1 : dispMidpoint f r₁ = 0 := by
    rw [dispMidpoint_eq_add_half, hdisp1, hr₁]
    apply ofE3.injective; ext i; fin_cases i <;> simp
  have hmid2 : dispMidpoint f r₂ = 0 := by
    rw [dispMidpoint_eq_add_half, hdisp2, hr₂]
    apply ofE3.injective; ext i; fin_cases i <;> simp
  have hmidr : dispMidpoint f r = r := by rw [dispMidpoint_eq_add_half, hdispr]; simp
  refine ⟨hind, isProperRigidMotion_axisRotation _ _ _, htr, by simp [hmid0], by simp [hmid1],
    by simp [hmid2], by rw [hmidr, hr]; simp, by rw [hmid0, hmid1]; simp; rfl,
    by simp [hmid0, hmid1], ?_, ?_⟩
  · rw [hdisp0, hdisp1]; simp
  · rw [hdisp0, hdisp1]; simp

/-! ### 7. Midpoint differences need not be orthogonal to initial side differences -/

/-- Counterexample showing that for the identity rigid motion and `r₁ = (1, 0, 0)`, `r₂ = 0`, the
midpoint difference is orthogonal to the displacement difference (`0`) while its inner product with
the initial side difference `r₁ - r₂` equals `1 ≠ 0`. -/
theorem erratum_sec31_midpoint_diff_not_orth_to_initial_diff :
    let f : E3 ≃ᵃⁱ[ℝ] E3 := 1
    let r₁ : E3 := toE3 ![1, 0, 0]
    let r₂ : E3 := 0
    IsProperRigidMotion f ∧
      ‖f r₁ - f r₂‖ = ‖r₁ - r₂‖ ∧
      ⟪dispMidpoint f r₁ - dispMidpoint f r₂,
        displacement f r₁ - displacement f r₂⟫_ℝ = 0 ∧
      ⟪dispMidpoint f r₁ - dispMidpoint f r₂, r₁ - r₂⟫_ℝ = 1 ∧
      ⟪dispMidpoint f r₁ - dispMidpoint f r₂, r₁ - r₂⟫_ℝ ≠ 0 := by
  dsimp only
  have hdisp1 : displacement (1 : E3 ≃ᵃⁱ[ℝ] E3) (toE3 ![1, 0, 0]) = 0 := by simp
  have hdisp2 : displacement (1 : E3 ≃ᵃⁱ[ℝ] E3) 0 = 0 := by simp
  have hmid1 : dispMidpoint (1 : E3 ≃ᵃⁱ[ℝ] E3) (toE3 ![1, 0, 0]) = toE3 ![1, 0, 0] := by
    rw [dispMidpoint_eq_add_half, hdisp1]; simp
  have hmid2 : dispMidpoint (1 : E3 ≃ᵃⁱ[ℝ] E3) 0 = 0 := by
    rw [dispMidpoint_eq_add_half, hdisp2]; simp
  have hinner : ⟪toE3 ![1, 0, 0] - (0 : E3), toE3 ![1, 0, 0] - (0 : E3)⟫_ℝ = 1 := by
    rw [sub_zero, inner_toE3]; simp [dotProduct, Fin.sum_univ_three]
  refine ⟨isProperRigidMotion_one, rfl, by rw [hdisp1, hdisp2, sub_self, inner_zero_right],
    by rw [hmid1, hmid2, hinner], by rw [hmid1, hmid2, hinner]; norm_num⟩

/-- Non-identity rotation witness showing that even for a quarter-turn about the `z`-axis, the
midpoint difference is orthogonal to the displacement difference (`0`) while its inner product with
the initial side difference `r₁ - r₂` equals `1 / 2 ≠ 0`. -/
theorem erratum_sec31_midpoint_diff_not_orth_rotation_witness :
    let f : E3 ≃ᵃⁱ[ℝ] E3 := axisRotation 0 (toE3 ![0, 0, 1]) (Real.pi / 2)
    let r₁ : E3 := toE3 ![1, 0, 0]
    let r₂ : E3 := 0
    IsProperRigidMotion f ∧
      f ≠ 1 ∧
      ‖f r₁ - f r₂‖ = ‖r₁ - r₂‖ ∧
      ⟪dispMidpoint f r₁ - dispMidpoint f r₂,
        displacement f r₁ - displacement f r₂⟫_ℝ = 0 ∧
      ⟪dispMidpoint f r₁ - dispMidpoint f r₂, r₁ - r₂⟫_ℝ = 1 / 2 ∧
      ⟪dispMidpoint f r₁ - dispMidpoint f r₂, r₁ - r₂⟫_ℝ ≠ 0 := by
  dsimp only
  set f : E3 ≃ᵃⁱ[ℝ] E3 := axisRotation 0 (toE3 ![0, 0, 1]) (Real.pi / 2) with hf
  set r₁ : E3 := toE3 ![1, 0, 0] with hr₁
  have hf1 : f r₁ = toE3 ![0, 1, 0] := by
    rw [hf, hr₁, axisRotation_apply, sub_zero, add_zero, rotLinear_e2_pi_div_two]
    apply ofE3.injective; ext i; fin_cases i <;> simp
  have hfne : f ≠ 1 := by
    intro h1
    have hc := congrArg (fun g : E3 ≃ᵃⁱ[ℝ] E3 ↦ g r₁ 0) h1
    rw [hf1] at hc; simp [hr₁] at hc
  have hdisp1 : displacement f r₁ = toE3 ![-1, 1, 0] := by
    rw [displacement_apply, hf1, hr₁]
    apply ofE3.injective; ext i; fin_cases i <;> simp
  have hdisp0 : displacement f 0 = 0 := by simp [hf]
  have hmid1 : dispMidpoint f r₁ = toE3 ![1 / 2, 1 / 2, 0] := by
    rw [dispMidpoint_eq_add_half, hdisp1, hr₁]
    apply ofE3.injective; ext i; fin_cases i <;> simp; norm_num
  have hmid0 : dispMidpoint f 0 = 0 := by rw [dispMidpoint_eq_add_half, hdisp0]; simp
  have horth :
      ⟪dispMidpoint f r₁ - dispMidpoint f 0, displacement f r₁ - displacement f 0⟫_ℝ = 0 := by
    rw [hmid1, hmid0, hdisp1, hdisp0, sub_zero, sub_zero, inner_toE3]
    simp [dotProduct, Fin.sum_univ_three]
  have hnonorth : ⟪dispMidpoint f r₁ - dispMidpoint f 0, r₁ - 0⟫_ℝ = 1 / 2 := by
    rw [hmid1, hmid0, sub_zero, sub_zero, hr₁, inner_toE3]
    simp [dotProduct, Fin.sum_univ_three]
  refine ⟨isProperRigidMotion_axisRotation _ _ _, hfne,
    by simpa [dist_eq_norm] using f.dist_map r₁ 0, horth, hnonorth, by rw [hnonorth]; norm_num⟩

/-! ### 8. Joint intended-domain screw-motion witness -/

/-- Joint intended-domain witness exhibiting a non-trivial proper screw motion about the line
through `(1, 0, 0)` in direction `(0, 0, 1)` with quarter-turn rotation and translation `3`,
simultaneously verifying properness, non-identity linear part, non-half-turn trace `1 + tr R = 2`,
central-axis membership, origin displacement `(1, -1, 3)`, and agreement with Rodrigues's rational
rotation matrix at `q = (0, 0, 2)`. -/
theorem screw_motion_intended_domain_witness :
    let u : E3 := toE3 ![0, 0, 1]
    let p₀ : E3 := toE3 ![1, 0, 0]
    let f : E3 ≃ᵃⁱ[ℝ] E3 := translation ((3 : ℝ) • u) * axisRotation p₀ u (Real.pi / 2)
    IsProperRigidMotion f ∧
      f.linearIsometryEquiv ≠ LinearIsometryEquiv.refl ℝ E3 ∧
      1 + (linearToMatrix f.linearIsometryEquiv).trace = 2 ∧
      1 + (linearToMatrix f.linearIsometryEquiv).trace ≠ 0 ∧
      IsCentralAxisPoint f u 3 p₀ ∧
      displacement f 0 = toE3 ![1, -1, 3] ∧
      rodriguesRationalMatrix ![0, 0, 2] = linearToMatrix f.linearIsometryEquiv := by
  dsimp only
  set u : E3 := toE3 ![0, 0, 1] with hu
  set p₀ : E3 := toE3 ![1, 0, 0] with hp₀
  set f : E3 ≃ᵃⁱ[ℝ] E3 := translation ((3 : ℝ) • u) * axisRotation p₀ u (Real.pi / 2) with hf
  have hlin : f.linearIsometryEquiv = rotLinear u (Real.pi / 2) := by
    apply LinearIsometryEquiv.ext
    intro x
    have h0 := f.map_vsub x 0
    simp only [vsub_eq_sub, sub_zero] at h0
    rw [h0, hf, AffineIsometryEquiv.coe_mul, Function.comp_apply, Function.comp_apply,
      translation_apply, translation_apply, axisRotation_apply, axisRotation_apply,
      zero_sub, map_sub, map_neg]
    abel
  have hmat : linearToMatrix f.linearIsometryEquiv = Dynamics.rotMatZ (Real.pi / 2) := by
    rw [hlin, linearToMatrix_rotLinear, hu, ofE3_toE3, rotMatrix_e2_eq_rotMatZ]
  have hne : f.linearIsometryEquiv ≠ LinearIsometryEquiv.refl ℝ E3 := by
    intro h1
    have hm := congrArg (fun L : E3 ≃ₗᵢ[ℝ] E3 ↦ linearToMatrix L 0 0) h1
    rw [hmat, linearToMatrix_one] at hm
    simp [Dynamics.rotMatZ_apply, Real.cos_pi_div_two] at hm
  have htr : 1 + (linearToMatrix f.linearIsometryEquiv).trace = 2 := by
    rw [hmat]
    simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Dynamics.rotMatZ_apply,
      Real.cos_pi_div_two]
    norm_num
  have haxis : IsCentralAxisPoint f u 3 p₀ := by
    rw [isCentralAxisPoint_iff, displacement_apply, hf, AffineIsometryEquiv.coe_mul,
      Function.comp_apply, translation_apply, axisRotation_apply, sub_self, map_zero, zero_add,
      add_sub_cancel_left]
  have hdisp0 : displacement f 0 = toE3 ![1, -1, 3] := by
    rw [displacement_apply, sub_zero, hf, AffineIsometryEquiv.coe_mul, Function.comp_apply,
      translation_apply, axisRotation_apply, zero_sub]
    have hneg : -p₀ = toE3 ![-1, 0, 0] := by
      apply ofE3.injective; ext i; fin_cases i <;> simp [hp₀]
    rw [hneg, hu, rotLinear_e2_pi_div_two]
    apply ofE3.injective; ext i; fin_cases i <;> simp [hp₀]
  have hrod : rodriguesRationalMatrix ![0, 0, 2] = linearToMatrix f.linearIsometryEquiv := by
    rw [hmat, ← rotMatrix_e2_eq_rotMatZ]
    have hdiv : Real.pi / 2 / 2 = Real.pi / 4 := by ring
    have hq : (![0, 0, 2] : Fin 3 → ℝ) = (2 * Real.tan (Real.pi / 2 / 2)) • ![0, 0, 1] := by
      rw [hdiv, Real.tan_pi_div_four]; ext i; fin_cases i <;> simp
    have hu_unit : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1] = 1 := by
      simp [dotProduct, Fin.sum_univ_three]
    have hcos : Real.cos (Real.pi / 2 / 2) ≠ 0 := by rw [hdiv, Real.cos_pi_div_four]; positivity
    rw [hq, rodriguesRationalMatrix_two_tan_half hu_unit hcos]
  exact ⟨(isProperRigidMotion_translation _).mul (isProperRigidMotion_axisRotation _ _ _),
    hne, htr, by rw [htr]; norm_num, haxis, hdisp0, hrod⟩

end Papers.arxiv_2211_07787
