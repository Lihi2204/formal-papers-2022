module

/- Source paper attribution (adapted work):
   Adapted from: Liqun Qi, "Motion, Unit Dual Quaternion and Motion Optimization",
   arXiv:2212.11593 (v1), https://arxiv.org/abs/2212.11593. Copyright (c) 2022 Liqun Qi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2212_11593.OperatorProperties

/-!
# Double Rotations and Double Motions (Theorem 4.1(d))

This module formalizes Section 4 (lines 384–390, 408, and 411) of Liqun Qi, *Motion, Unit Dual
Quaternion and Motion Optimization* (`arXiv:2212.11593v1`), inside
`namespace Papers.arxiv_2212_11593`:

1. **Repaired three-branch double-rotation law (`rotOp_sq_eq`)**: for every unit quaternion
   `q : unitary ℍ[ℝ]`, unit axis `‖l‖ = 1`, and angle `0 ≤ θ < 2π` with `rotOp q = θ • l`,
   `rotOp (q ^ 2)` equals `2 • rotOp q` for `0 ≤ θ < π`, `0` for `θ = π`, and
   `(2 * (θ - 2 * π)) • l` for `π < θ < 2π`.
2. **Exact validity range and counterexample for Eq. (30)**: `rotOp_sq_eq_printed_iff`
   characterizes the printed two-branch formula (`2 * (θ - π) • l` for `θ ≥ π`) as holding if and
   only if `θ ≤ π`; `doubleRotCounterexample` (`θ = 3π / 2`, `l = (1, 0, 0)`, with
   `doubleRotCounterexample_ne_negOneUnitary`) refutes both the unrestricted and non-exceptional
   universal two-branch formulas (`not_forall_rotOp_sq_printed` and
   `not_forall_nonexceptional_rotOp_sq_printed`), and `rotOp_sq_pi_div_three` and `rotOp_sq_pi`
   witness the acute and critical branches.
3. **Arbitrary integer and natural powers (`rotOp_zpow_eq`, `rotOp_pow_eq`, `rotOp_cube_witness`)**:
   extends Theorem 4.1(d) (`main.tex:411`) to arbitrary `q ^ k` (`k : ℤ` and `k : ℕ`) via `4π`
   periodicity, with `rotOp_cube_witness` witnessing both the `(2π, 4π)` and `m = 1` wrap-around
   branches at `k = 3`.
4. **Failure of double-motion linearity (line 411)**: `transOp_sq` computes the translation part of
   `q ^ 2`, and `exists_motionOp_sq_ne_two_smul` shows `motionOp (q ^ 2) ≠ 2 • motionOp q` even
   when `‖(motionOp q).1‖ < π`.
-/

public section

namespace Papers.arxiv_2212_11593

open DualNumber
open scoped Quaternion RealInnerProductSpace

/-! ### Private helpers -/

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

private lemma mul_star_coe_unitary (u : unitary ℍ[ℝ]) :
    (u : ℍ[ℝ]) * star (u : ℍ[ℝ]) = 1 := by
  rw [Quaternion.self_mul_star, normSq_coe_unitary, Quaternion.coe_one]

end Helpers

/-! ### Double rotations and double motions: repaired three-branch law and counterexamples -/

section DoubleRotationsAndMotions

/-- Universal three-branch formula for the rotation vector of a squared unit quaternion `q ^ 2`:
for any `q : unitary ℍ[ℝ]`, unit axis `‖l‖ = 1`, and angle `θ ∈ [0, 2π)` with `rotOp q = θ • l`
(including both `q = 1` and `q = negOneUnitary` at `θ = 0`), `rotOp (q ^ 2)` equals
`(2 : ℝ) • rotOp q` for `0 ≤ θ < π`, `0` for `θ = π`, and `(2 * (θ - 2 * π)) • l` for
`π < θ < 2π`. -/
theorem rotOp_sq_eq {q : unitary ℍ[ℝ]} {l : EuclideanSpace ℝ (Fin 3)} {θ : ℝ}
    (hl : ‖l‖ = 1) (hθ₀ : 0 ≤ θ) (hθ₂ : θ < 2 * Real.pi) (hR : rotOp q = θ • l) :
    rotOp (q ^ 2) =
      if θ < Real.pi then
        (2 : ℝ) • rotOp q
      else if θ = Real.pi then
        0
      else
        (2 * (θ - 2 * Real.pi)) • l := by
  rcases eq_or_lt_of_le hθ₀ with rfl | hθ_pos
  · rw [zero_smul] at hR
    rw [ite_eq_left Real.pi_pos, hR, smul_zero]
    rcases (rotOp_eq_zero_iff q).mp hR with rfl | rfl
    · rw [one_pow, rotOp_one]
    · have hsq : negOneUnitary ^ 2 = 1 := by
        apply Subtype.ext
        rw [SubmonoidClass.coe_pow, coe_negOneUnitary, neg_one_sq, OneMemClass.coe_one]
      rw [hsq, rotOp_one]
  · have hl_ne : l ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hl
      norm_num at hl
    have hq_ne_negOne : q ≠ negOneUnitary := by
      intro hneg
      rw [hneg, rotOp_negOneUnitary] at hR
      exact smul_ne_zero hθ_pos.ne' hl_ne hR.symm
    have hq_coe : (q : ℍ[ℝ]) = Quaternion.axisAngleQuat l (θ / 2) := by
      calc (q : ℍ[ℝ]) = (uqOp (rotOp q) : ℍ[ℝ]) := by rw [uqOp_rotOp hq_ne_negOne]
        _ = (uqOp (θ • l) : ℍ[ℝ]) := by rw [hR]
        _ = Quaternion.axisAngleQuat l (θ / 2) := coe_uqOp_smul_of_norm_eq_one hl θ
    have hq_sq_coe : ((q ^ 2 : unitary ℍ[ℝ]) : ℍ[ℝ]) = Quaternion.axisAngleQuat l θ := by
      rw [SubmonoidClass.coe_pow, sq, hq_coe, Quaternion.axisAngleQuat_add hl, add_halves]
    by_cases hlt : θ < Real.pi
    · rw [ite_eq_left hlt]
      have hq2_eq : q ^ 2 = uqOp ((2 * θ) • l) := by
        apply Subtype.ext
        rw [hq_sq_coe, coe_uqOp_smul_of_norm_eq_one hl (2 * θ)]
        congr 1
        ring
      have hmem : (2 * θ) • l ∈ basicRotationSet := by
        rw [mem_basicRotationSet_iff_norm_lt, norm_smul,
          Real.norm_of_nonneg (by positivity), hl, mul_one]
        linarith
      rw [hq2_eq, rotOp_uqOp hmem, hR, smul_smul]
    · rw [ite_eq_right hlt]
      by_cases heq : θ = Real.pi
      · rw [ite_eq_left heq]
        have hq2_negOne : q ^ 2 = negOneUnitary := by
          apply Subtype.ext
          rw [hq_sq_coe, heq, Quaternion.axisAngleQuat_def, Real.cos_pi, Real.sin_pi, zero_smul,
            coe_negOneUnitary]
          ext <;> simp
        rw [hq2_negOne, rotOp_negOneUnitary]
      · rw [ite_eq_right heq]
        have hgt : Real.pi < θ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        have hq2_eq : q ^ 2 = uqOp ((2 * (θ - 2 * Real.pi)) • l) := by
          apply Subtype.ext
          rw [hq_sq_coe, coe_uqOp_smul_of_norm_eq_one hl (2 * (θ - 2 * Real.pi)),
            show 2 * (θ - 2 * Real.pi) / 2 = θ - 2 * Real.pi by ring,
            Quaternion.axisAngleQuat_def, Quaternion.axisAngleQuat_def,
            Real.cos_sub_two_pi, Real.sin_sub_two_pi]
        have hmem : (2 * (θ - 2 * Real.pi)) • l ∈ basicRotationSet := by
          have hneg : 2 * (θ - 2 * Real.pi) < 0 := by linarith
          rw [mem_basicRotationSet_iff_norm_lt, norm_smul, Real.norm_eq_abs,
            abs_of_neg hneg, hl, mul_one]
          linarith
        rw [hq2_eq, rotOp_uqOp hmem]

/-- On the closed half-range `0 ≤ θ ≤ π`, `rotOp (q ^ 2)` agrees with the two-branch expression
`if θ < π then 2 • rotOp q else 2 * (θ - π) • l`. -/
theorem rotOp_sq_eq_printed_of_le_pi {q : unitary ℍ[ℝ]} {l : EuclideanSpace ℝ (Fin 3)} {θ : ℝ}
    (hl : ‖l‖ = 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ Real.pi) (hR : rotOp q = θ • l) :
    rotOp (q ^ 2) =
      if θ < Real.pi then (2 : ℝ) • rotOp q else (2 * (θ - Real.pi)) • l := by
  have hθ₂ : θ < 2 * Real.pi := by linarith [Real.pi_pos]
  rw [rotOp_sq_eq hl hθ₀ hθ₂ hR]
  by_cases hlt : θ < Real.pi
  · simp [hlt]
  · have heq : θ = Real.pi := le_antisymm hθ₁ (not_lt.mp hlt)
    simp [heq]

/-- For `q : unitary ℍ[ℝ]`, unit axis `‖l‖ = 1`, and `0 ≤ θ < 2π` with `rotOp q = θ • l`, the
two-branch expression `if θ < π then 2 • rotOp q else 2 * (θ - π) • l` equals `rotOp (q ^ 2)`
if and only if `θ ≤ π`. -/
theorem rotOp_sq_eq_printed_iff {q : unitary ℍ[ℝ]} {l : EuclideanSpace ℝ (Fin 3)} {θ : ℝ}
    (hl : ‖l‖ = 1) (hθ₀ : 0 ≤ θ) (hθ₂ : θ < 2 * Real.pi) (hR : rotOp q = θ • l) :
    (rotOp (q ^ 2) =
        if θ < Real.pi then (2 : ℝ) • rotOp q else (2 * (θ - Real.pi)) • l) ↔
      θ ≤ Real.pi := by
  refine ⟨fun h ↦ ?_, fun hle ↦ rotOp_sq_eq_printed_of_le_pi hl hθ₀ hle hR⟩
  by_contra hnotle
  have hgt : Real.pi < θ := not_le.mp hnotle
  have hlt : ¬ θ < Real.pi := not_lt.mpr hgt.le
  have heq : θ ≠ Real.pi := hgt.ne'
  rw [rotOp_sq_eq hl hθ₀ hθ₂ hR, ite_eq_right hlt, ite_eq_right heq, ite_eq_right hlt] at h
  have hsub : ((2 * (θ - 2 * Real.pi)) - (2 * (θ - Real.pi))) • l = 0 := by
    rw [sub_smul, h, sub_self]
  have hpi_smul : (-2 * Real.pi) • l = 0 := by
    convert hsub using 2
    ring
  have hnorm := congrArg norm hpi_smul
  rw [norm_smul, hl, mul_one, norm_zero, Real.norm_eq_abs,
    abs_of_neg (by linarith [Real.pi_pos])] at hnorm
  linarith [Real.pi_pos]

/-- Unit coordinate axis `(1, 0, 0)` used for concrete double-rotation evaluations and the
`θ = 3π / 2` counterexample. -/
@[nolint defsWithUnderscore]
noncomputable def doubleRotAxis : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, 0, 0]

/-- Definitional formula for `doubleRotAxis`. -/
theorem doubleRotAxis_def :
    doubleRotAxis = WithLp.toLp 2 ![1, 0, 0] := by
  rfl

/-- Rotation angle `3π / 2 ∈ (π, 2π)` witnessing the discrepancy in the reflex-angle regime. -/
@[nolint defsWithUnderscore]
noncomputable def doubleRotAngle : ℝ :=
  3 * Real.pi / 2

/-- Definitional formula for `doubleRotAngle`. -/
theorem doubleRotAngle_def :
    doubleRotAngle = 3 * Real.pi / 2 := by
  rfl

/-- Unit quaternion `uqOp ((3π / 2) • doubleRotAxis)` with rotation angle `3π / 2`. -/
@[nolint defsWithUnderscore]
noncomputable def doubleRotCounterexample : unitary ℍ[ℝ] :=
  uqOp (doubleRotAngle • doubleRotAxis)

/-- Definitional formula for `doubleRotCounterexample`. -/
theorem doubleRotCounterexample_def :
    doubleRotCounterexample = uqOp (doubleRotAngle • doubleRotAxis) := by
  rfl

/-- `doubleRotAxis` is a unit vector (`‖doubleRotAxis‖ = 1`). -/
theorem norm_doubleRotAxis : ‖doubleRotAxis‖ = 1 := by
  rw [doubleRotAxis_def]
  exact norm_toLp_fin3_eq_one (by norm_num)

/-- Bounds confirming `0 ≤ doubleRotAngle`, `doubleRotAngle < 2π`, and `¬ doubleRotAngle < π`. -/
theorem doubleRotAngle_bounds :
    0 ≤ doubleRotAngle ∧ doubleRotAngle < 2 * Real.pi ∧ ¬ doubleRotAngle < Real.pi := by
  rw [doubleRotAngle_def]
  refine ⟨by positivity, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- The rotation vector of `doubleRotCounterexample` is `doubleRotAngle • doubleRotAxis`. -/
theorem rotOp_doubleRotCounterexample :
    rotOp doubleRotCounterexample = doubleRotAngle • doubleRotAxis := by
  rw [doubleRotCounterexample_def]
  apply rotOp_uqOp
  rw [mem_basicRotationSet_iff_norm_lt, norm_smul,
    Real.norm_of_nonneg doubleRotAngle_bounds.1, norm_doubleRotAxis, mul_one]
  exact doubleRotAngle_bounds.2.1

/-- Exact evaluation `rotOp (doubleRotCounterexample ^ 2) = (-π) • doubleRotAxis`. -/
theorem rotOp_sq_doubleRotCounterexample :
    rotOp (doubleRotCounterexample ^ 2) = (-Real.pi) • doubleRotAxis := by
  have hb := doubleRotAngle_bounds
  have hne : doubleRotAngle ≠ Real.pi := by
    rw [doubleRotAngle_def]
    linarith [Real.pi_pos]
  rw [rotOp_sq_eq norm_doubleRotAxis hb.1 hb.2.1 rotOp_doubleRotCounterexample,
    ite_eq_right hb.2.2, ite_eq_right hne, doubleRotAngle_def]
  congr 1
  ring

/-- At `doubleRotCounterexample`, `rotOp (q ^ 2)` differs from the printed reflex-branch vector
`(2 * (doubleRotAngle - π)) • doubleRotAxis = π • doubleRotAxis`. -/
theorem rotOp_sq_doubleRotCounterexample_ne_printed :
    rotOp (doubleRotCounterexample ^ 2) ≠ (2 * (doubleRotAngle - Real.pi)) • doubleRotAxis := by
  rw [rotOp_sq_doubleRotCounterexample, doubleRotAngle_def, doubleRotAxis_def]
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  simp only [PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one] at h0
  linarith [Real.pi_pos]

/-- Refutation of the universal two-branch double-rotation formula across `0 ≤ θ < 2π`. -/
theorem not_forall_rotOp_sq_printed :
    ¬ ∀ (q : unitary ℍ[ℝ]) (l : EuclideanSpace ℝ (Fin 3)) (θ : ℝ),
      ‖l‖ = 1 → 0 ≤ θ → θ < 2 * Real.pi → rotOp q = θ • l →
        rotOp (q ^ 2) =
          if θ < Real.pi then (2 : ℝ) • rotOp q else (2 * (θ - Real.pi)) • l := by
  intro h
  have hb := doubleRotAngle_bounds
  have hinst := h doubleRotCounterexample doubleRotAxis doubleRotAngle
    norm_doubleRotAxis hb.1 hb.2.1 rotOp_doubleRotCounterexample
  rw [ite_eq_right hb.2.2] at hinst
  exact rotOp_sq_doubleRotCounterexample_ne_printed hinst

/-- `doubleRotCounterexample` lies outside the exceptional locus
(`doubleRotCounterexample ≠ negOneUnitary`). -/
theorem doubleRotCounterexample_ne_negOneUnitary :
    doubleRotCounterexample ≠ negOneUnitary := by
  rw [doubleRotCounterexample_def]
  apply uqOp_ne_negOneUnitary_of_mem_basicRotationSet
  rw [mem_basicRotationSet_iff_norm_lt, norm_smul,
    Real.norm_of_nonneg doubleRotAngle_bounds.1, norm_doubleRotAxis, mul_one]
  exact doubleRotAngle_bounds.2.1

/-- Even restricted to non-exceptional unit quaternions `q ≠ negOneUnitary`, the two-branch
double-rotation formula does not hold universally across `0 ≤ θ < 2π`. -/
theorem not_forall_nonexceptional_rotOp_sq_printed :
    ¬ ∀ (q : unitary ℍ[ℝ]) (l : EuclideanSpace ℝ (Fin 3)) (θ : ℝ),
      q ≠ negOneUnitary → ‖l‖ = 1 → 0 ≤ θ → θ < 2 * Real.pi → rotOp q = θ • l →
        rotOp (q ^ 2) =
          if θ < Real.pi then (2 : ℝ) • rotOp q else (2 * (θ - Real.pi)) • l := by
  intro h
  have hb := doubleRotAngle_bounds
  have hinst := h doubleRotCounterexample doubleRotAxis doubleRotAngle
    doubleRotCounterexample_ne_negOneUnitary norm_doubleRotAxis hb.1 hb.2.1
    rotOp_doubleRotCounterexample
  rw [ite_eq_right hb.2.2] at hinst
  exact rotOp_sq_doubleRotCounterexample_ne_printed hinst

/-- Concrete evaluation witness for the acute/obtuse branch `0 < θ < π` (`θ = π / 3`):
`rotOp (q ^ 2) = (2π / 3) • doubleRotAxis`. -/
theorem rotOp_sq_pi_div_three :
    let q := uqOp ((Real.pi / 3) • doubleRotAxis)
    rotOp q = (Real.pi / 3) • doubleRotAxis ∧
      rotOp (q ^ 2) = (2 * Real.pi / 3) • doubleRotAxis := by
  dsimp only
  have h0 : (0 : ℝ) ≤ Real.pi / 3 := by positivity
  have hlt : Real.pi / 3 < Real.pi := by linarith [Real.pi_pos]
  have h2 : Real.pi / 3 < 2 * Real.pi := by linarith [Real.pi_pos]
  have hmem : (Real.pi / 3) • doubleRotAxis ∈ basicRotationSet := by
    rw [mem_basicRotationSet_iff_norm_lt, norm_smul, Real.norm_of_nonneg h0,
      norm_doubleRotAxis, mul_one]
    exact h2
  have hR : rotOp (uqOp ((Real.pi / 3) • doubleRotAxis)) = (Real.pi / 3) • doubleRotAxis :=
    rotOp_uqOp hmem
  refine ⟨hR, ?_⟩
  rw [rotOp_sq_eq norm_doubleRotAxis h0 h2 hR, ite_eq_left hlt, hR, smul_smul]
  congr 1
  ring

/-- Concrete evaluation witness for the critical half-turn boundary `θ = π`:
`rotOp q = π • doubleRotAxis` while `rotOp (q ^ 2) = 0`. -/
theorem rotOp_sq_pi :
    let q := uqOp (Real.pi • doubleRotAxis)
    rotOp q = Real.pi • doubleRotAxis ∧ rotOp (q ^ 2) = 0 := by
  dsimp only
  have h0 : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have h2 : Real.pi < 2 * Real.pi := by linarith [Real.pi_pos]
  have hmem : Real.pi • doubleRotAxis ∈ basicRotationSet := by
    rw [mem_basicRotationSet_iff_norm_lt, norm_smul, Real.norm_of_nonneg h0,
      norm_doubleRotAxis, mul_one]
    exact h2
  have hR : rotOp (uqOp (Real.pi • doubleRotAxis)) = Real.pi • doubleRotAxis :=
    rotOp_uqOp hmem
  refine ⟨hR, ?_⟩
  rw [rotOp_sq_eq norm_doubleRotAxis h0 h2 hR, ite_eq_right (lt_irrefl Real.pi), ite_eq_left rfl]

/-- Extension of Theorem 4.1(d) (`main.tex:411`) to arbitrary integer powers `q ^ k` (`k : ℤ`):
reducing `(k : ℝ) * θ` modulo `4π` to `ψ = (k : ℝ) * θ - 4π * ⌊(k : ℝ) * θ / (4π)⌋ ∈ [0, 4π)`,
`rotOp (q ^ k)` equals `ψ • l` for `ψ < 2π`, `0` for `ψ = 2π`, and `(ψ - 4π) • l` for
`2π < ψ < 4π`. -/
theorem rotOp_zpow_eq {q : unitary ℍ[ℝ]} {l : EuclideanSpace ℝ (Fin 3)} {θ : ℝ}
    (hl : ‖l‖ = 1) (hθ₀ : 0 ≤ θ) (hθ₂ : θ < 2 * Real.pi) (hR : rotOp q = θ • l) (k : ℤ) :
    let ψ : ℝ := (k : ℝ) * θ - 4 * Real.pi * ⌊(k : ℝ) * θ / (4 * Real.pi)⌋
    rotOp (q ^ k) =
      if ψ < 2 * Real.pi then ψ • l
      else if ψ = 2 * Real.pi then 0
      else (ψ - 4 * Real.pi) • l := by
  intro ψ
  have h4pi : (0 : ℝ) < 4 * Real.pi := by positivity
  have hψ₀ : 0 ≤ ψ := by
    dsimp only [ψ]
    have hsub := Int.sub_floor_div_mul_nonneg ((k : ℝ) * θ) h4pi
    linarith
  have hψ₄ : ψ < 4 * Real.pi := by
    dsimp only [ψ]
    have hsub := Int.sub_floor_div_mul_lt ((k : ℝ) * θ) h4pi
    linarith
  rcases eq_or_lt_of_le hθ₀ with rfl | hθ_pos
  · have hψ_zero : ψ = 0 := by
      dsimp only [ψ]
      simp
    rw [hψ_zero, ite_eq_left (by positivity), zero_smul]
    rw [zero_smul] at hR
    rcases (rotOp_eq_zero_iff q).mp hR with rfl | rfl
    · rw [one_zpow, rotOp_one]
    · have hzpow : negOneUnitary ^ k = if Even k then 1 else negOneUnitary := by
        apply Subtype.ext
        rw [Unitary.coe_zpow, coe_negOneUnitary, neg_one_zpow_eq_ite]
        split_ifs <;> simp
      rw [hzpow]
      split_ifs <;> simp
  · have hl_ne : l ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hl; norm_num at hl
    have hq_ne_negOne : q ≠ negOneUnitary := fun hneg ↦ by
      rw [hneg, rotOp_negOneUnitary] at hR
      exact smul_ne_zero hθ_pos.ne' hl_ne hR.symm
    have hq_coe : (q : ℍ[ℝ]) = Quaternion.axisAngleQuat l (θ / 2) := by
      calc (q : ℍ[ℝ]) = (uqOp (rotOp q) : ℍ[ℝ]) := by rw [uqOp_rotOp hq_ne_negOne]
        _ = (uqOp (θ • l) : ℍ[ℝ]) := by rw [hR]
        _ = Quaternion.axisAngleQuat l (θ / 2) := coe_uqOp_smul_of_norm_eq_one hl θ
    have hax_zpow : ∀ (n : ℤ) (α : ℝ),
        Quaternion.axisAngleQuat l α ^ n = Quaternion.axisAngleQuat l ((n : ℝ) * α) := by
      intro n α
      have hne : Quaternion.axisAngleQuat l α ≠ 0 := fun h0 ↦ by
        have := Quaternion.normSq_axisAngleQuat hl α
        rw [h0, map_zero] at this
        norm_num at this
      induction n using Int.induction_on with
      | zero => simp
      | succ m ih =>
        rw [zpow_add₀ hne, zpow_one, ih, Quaternion.axisAngleQuat_add hl]
        congr 1; push_cast; ring
      | pred m ih =>
        rw [sub_eq_add_neg, zpow_add₀ hne, zpow_neg_one, ih, Quaternion.inv_def,
          Quaternion.normSq_axisAngleQuat hl, inv_one, one_smul,
          Quaternion.star_axisAngleQuat, Quaternion.axisAngleQuat_add hl]
        congr 1; push_cast; ring
    set m : ℤ := ⌊(k : ℝ) * θ / (4 * Real.pi)⌋
    have hqk_coe : ((q ^ k : unitary ℍ[ℝ]) : ℍ[ℝ]) = Quaternion.axisAngleQuat l (ψ / 2) := by
      rw [Unitary.coe_zpow, hq_coe, hax_zpow]
      have hhalf : (k : ℝ) * (θ / 2) = ψ / 2 + (m : ℝ) * (2 * Real.pi) := by
        dsimp only [ψ, m]
        ring
      rw [hhalf, Quaternion.axisAngleQuat_def, Quaternion.axisAngleQuat_def,
        Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    by_cases hlt : ψ < 2 * Real.pi
    · rw [ite_eq_left hlt]
      have hqk_eq : q ^ k = uqOp (ψ • l) := by
        apply Subtype.ext
        rw [hqk_coe, coe_uqOp_smul_of_norm_eq_one hl ψ]
      have hmem : ψ • l ∈ basicRotationSet := by
        rw [mem_basicRotationSet_iff_norm_lt, norm_smul, Real.norm_of_nonneg hψ₀, hl, mul_one]
        exact hlt
      rw [hqk_eq, rotOp_uqOp hmem]
    · rw [ite_eq_right hlt]
      by_cases heq : ψ = 2 * Real.pi
      · rw [ite_eq_left heq]
        have hqk_negOne : q ^ k = negOneUnitary := by
          apply Subtype.ext
          rw [hqk_coe, heq, show (2 * Real.pi) / 2 = Real.pi by ring,
            Quaternion.axisAngleQuat_def, Real.cos_pi, Real.sin_pi, zero_smul,
            coe_negOneUnitary]
          ext <;> simp
        rw [hqk_negOne, rotOp_negOneUnitary]
      · rw [ite_eq_right heq]
        have hgt : 2 * Real.pi < ψ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        have hqk_eq : q ^ k = uqOp ((ψ - 4 * Real.pi) • l) := by
          apply Subtype.ext
          rw [hqk_coe, coe_uqOp_smul_of_norm_eq_one hl (ψ - 4 * Real.pi),
            show (ψ - 4 * Real.pi) / 2 = ψ / 2 - 2 * Real.pi by ring,
            Quaternion.axisAngleQuat_def, Quaternion.axisAngleQuat_def,
            Real.cos_sub_two_pi, Real.sin_sub_two_pi]
        have hmem : (ψ - 4 * Real.pi) • l ∈ basicRotationSet := by
          have hneg : ψ - 4 * Real.pi < 0 := by linarith
          rw [mem_basicRotationSet_iff_norm_lt, norm_smul, Real.norm_eq_abs,
            abs_of_neg hneg, hl, mul_one]
          linarith
        rw [hqk_eq, rotOp_uqOp hmem]

/-- Extension of Theorem 4.1(d) (`main.tex:411`) to arbitrary natural powers `q ^ k` (`k : ℕ`):
reducing `(k : ℝ) * θ` modulo `4π` to `ψ = (k : ℝ) * θ - 4π * ⌊(k : ℝ) * θ / (4π)⌋ ∈ [0, 4π)`,
`rotOp (q ^ k)` equals `ψ • l` for `ψ < 2π`, `0` for `ψ = 2π`, and `(ψ - 4π) • l` for
`2π < ψ < 4π`. -/
theorem rotOp_pow_eq {q : unitary ℍ[ℝ]} {l : EuclideanSpace ℝ (Fin 3)} {θ : ℝ}
    (hl : ‖l‖ = 1) (hθ₀ : 0 ≤ θ) (hθ₂ : θ < 2 * Real.pi) (hR : rotOp q = θ • l) (k : ℕ) :
    let ψ : ℝ := (k : ℝ) * θ - 4 * Real.pi * ⌊(k : ℝ) * θ / (4 * Real.pi)⌋
    rotOp (q ^ k) =
      if ψ < 2 * Real.pi then ψ • l
      else if ψ = 2 * Real.pi then 0
      else (ψ - 4 * Real.pi) • l := by
  simpa only [zpow_natCast, Int.cast_natCast] using rotOp_zpow_eq hl hθ₀ hθ₂ hR (k : ℤ)

/-- Concrete `k = 3` witnesses confirming both the `(2π, 4π)` reflex branch (`θ = π`,
`rotOp (q ^ 3) = (-π) • doubleRotAxis`) and the `m = 1` wrap-around branch (`θ = 5π / 3`,
`rotOp (q ^ 3) = π • doubleRotAxis`) of `rotOp_pow_eq`. -/
theorem rotOp_cube_witness :
    let q₁ := uqOp (Real.pi • doubleRotAxis)
    let q₂ := uqOp ((5 * Real.pi / 3) • doubleRotAxis)
    rotOp (q₁ ^ 3) = (-Real.pi) • doubleRotAxis ∧
      rotOp (q₂ ^ 3) = Real.pi • doubleRotAxis := by
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  have hR₁ : rotOp (uqOp (Real.pi • doubleRotAxis)) = Real.pi • doubleRotAxis :=
    rotOp_sq_pi.1
  have h5_0 : (0 : ℝ) ≤ 5 * Real.pi / 3 := by positivity
  have h5_2 : 5 * Real.pi / 3 < 2 * Real.pi := by linarith
  have hmem₂ : (5 * Real.pi / 3) • doubleRotAxis ∈ basicRotationSet := by
    rw [mem_basicRotationSet_iff_norm_lt, norm_smul, Real.norm_of_nonneg h5_0,
      norm_doubleRotAxis, mul_one]
    exact h5_2
  have hR₂ : rotOp (uqOp ((5 * Real.pi / 3) • doubleRotAxis)) =
      (5 * Real.pi / 3) • doubleRotAxis :=
    rotOp_uqOp hmem₂
  refine ⟨?_, ?_⟩
  · have hpow := rotOp_pow_eq norm_doubleRotAxis hpi.le (by linarith) hR₁ 3
    dsimp only at hpow
    have hfl : ⌊((3 : ℕ) : ℝ) * Real.pi / (4 * Real.pi)⌋ = 0 := by
      rw [Int.floor_eq_iff, Int.cast_zero, zero_add]
      refine ⟨by positivity, ?_⟩
      rw [div_lt_one (by positivity)]
      norm_num
      linarith
    rw [hfl, Int.cast_zero, mul_zero, sub_zero] at hpow
    have hlt : ¬ ((3 : ℕ) : ℝ) * Real.pi < 2 * Real.pi := by norm_num; linarith
    have hne : ((3 : ℕ) : ℝ) * Real.pi ≠ 2 * Real.pi := by
      rw [Nat.cast_ofNat]
      linarith
    rw [hpow, ite_eq_right hlt, ite_eq_right hne]
    congr 1
    norm_num
    ring
  · have hpow := rotOp_pow_eq norm_doubleRotAxis h5_0 h5_2 hR₂ 3
    dsimp only at hpow
    have hfl : ⌊((3 : ℕ) : ℝ) * (5 * Real.pi / 3) / (4 * Real.pi)⌋ = 1 := by
      rw [Int.floor_eq_iff, Int.cast_one, one_add_one_eq_two]
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ (by positivity)]
        norm_num
        linarith
      · rw [div_lt_iff₀ (by positivity)]
        norm_num
        linarith
    rw [hfl, Int.cast_one, mul_one] at hpow
    have hlt : ((3 : ℕ) : ℝ) * (5 * Real.pi / 3) - 4 * Real.pi < 2 * Real.pi := by
      norm_num
      linarith
    rw [hpow, ite_eq_left hlt]
    congr 1
    ring

/-- Translation component of a squared unit dual quaternion `q ^ 2`:
`transOp (q ^ 2) = Quaternion.rotateVec ((stdUnit q)⁻¹ : ℍ[ℝ]) (transOp q) + transOp q`. -/
theorem transOp_sq (q : unitary ℍ[ℝ[ε]]) :
    transOp (q ^ 2) = Quaternion.rotateVec ((stdUnit q)⁻¹ : ℍ[ℝ]) (transOp q) + transOp q := by
  rw [sq, transOp_mul]

/-- Even in the small-angle regime `‖(motionOp q).1‖ < π`, the double-motion identity
`motionOp (q ^ 2) = (2 : ℝ) • motionOp q` fails in general: there exists `q : unitary ℍ[ℝ[ε]]`
with `‖(motionOp q).1‖ < π` and `motionOp (q ^ 2) ≠ (2 : ℝ) • motionOp q`. -/
theorem exists_motionOp_sq_ne_two_smul :
    ∃ q : unitary ℍ[ℝ[ε]],
      ‖(motionOp q).1‖ < Real.pi ∧ motionOp (q ^ 2) ≠ (2 : ℝ) • motionOp q := by
  let e2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  let e0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have he2 : ‖e2‖ = 1 := norm_toLp_fin3_eq_one (by norm_num)
  have hpi2_pos : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  let x : Motion := ((Real.pi / 2) • e2, e0)
  have hx_norm : ‖x.1‖ = Real.pi / 2 := by
    change ‖(Real.pi / 2) • e2‖ = Real.pi / 2
    rw [norm_smul, Real.norm_of_nonneg hpi2_pos, he2, mul_one]
  have hx_mem : x.1 ∈ basicRotationSet := by
    rw [mem_basicRotationSet_iff_norm_lt, hx_norm]
    linarith [Real.pi_pos]
  let q : unitary ℍ[ℝ[ε]] := udqOp x
  have hmq : motionOp q = x := motionOp_udqOp hx_mem
  refine ⟨q, ?_, ?_⟩
  · rw [hmq, hx_norm]
    linarith [Real.pi_pos]
  · intro hsq
    have h2 := congrArg Prod.snd hsq
    rw [snd_motionOp, transOp_sq, transOp_udqOp, hmq, Prod.smul_snd,
      show x.2 = e0 from rfl, two_smul] at h2
    have hrot_inv : Quaternion.rotateVec ((stdUnit q)⁻¹ : ℍ[ℝ]) e0 = e0 := add_right_cancel h2
    have hrot : Quaternion.rotateVec (stdUnit q : ℍ[ℝ]) e0 = e0 := by
      calc Quaternion.rotateVec (stdUnit q : ℍ[ℝ]) e0
          = Quaternion.rotateVec (stdUnit q : ℍ[ℝ])
              (Quaternion.rotateVec ((stdUnit q)⁻¹ : ℍ[ℝ]) e0) := by
            rw [hrot_inv]
        _ = Quaternion.rotateVec ((stdUnit q : ℍ[ℝ]) * ((stdUnit q)⁻¹ : ℍ[ℝ])) e0 := by
            rw [Quaternion.rotateVec_mul]
        _ = e0 := by rw [inv_coe_unitary, mul_star_coe_unitary, Quaternion.rotateVec_one]
    have hstd : (stdUnit q : ℍ[ℝ]) = Quaternion.axisAngleQuat e2 (Real.pi / 4) := by
      rw [stdUnit_udqOp, show x.1 = (Real.pi / 2) • e2 from rfl,
        coe_uqOp_smul_of_norm_eq_one he2 (Real.pi / 2)]
      congr 1
      ring
    rw [hstd, Quaternion.rotateVec_axisAngleQuat_e2_quarter_pi] at hrot
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hrot
    simp [e0] at hc

end DoubleRotationsAndMotions

end Papers.arxiv_2212_11593
