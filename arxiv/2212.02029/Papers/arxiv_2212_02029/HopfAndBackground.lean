module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Livschitz, Weiqing Gu, "The LG
   Fibration", arXiv:2212.02029, https://arxiv.org/abs/2212.02029. Original paper copyright (c)
   2022 Daniel Livschitz, Weiqing Gu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Multicomplex.Rotation
public import PaperLib.Geometry.Euclidean.Rodrigues
public import PaperLib.Geometry.Sphere.Polyspherical

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Section 2: Hopf Fibration, Quaternion Rotations, Polyspherical Coordinates, and Bicomplex Space

Formalization of Section 2 (Background, lines 56–207) of Livschitz and Gu, *The LG Fibration*
(`arXiv:2212.02029`):

1. **Section 2.1 — The Hopf Fibration and Erratum 1**: literal paper formula `hopfFibrationPaper`
   and polyspherical RHS `hopfPaperPolysphericalRHS`, exact norm-defect identity
   `‖hopfFibrationPaper x‖ ^ 2 = ‖x‖ ^ 4 - 16 * x 0 * x 1 * x 2 * x 3`, sphere-membership and
   polyspherical counterexamples (`hopfFibrationPaper_not_mem_sphere_witness`,
   `hopfFibrationPaper_polyspherical_ne_witness`), and the repaired Hopf fibration
   `hopfFibrationVec` / `hopfFibration : S³ → S²` with surjectivity, polyspherical identity, and
   exact `S¹` fiber characterization (`hopfFibration_circle_fiber`).
2. **Section 2.1 — Quaternion 3D Rotation**: axis-angle unit quaternion `quatRotAxis`, unit
   norm-square, inverse-equals-conjugate (`star`), real invariance under conjugation, and
   conjugation of pure imaginary vectors matching `NormedSpace.exp (θ • n̂) *ᵥ p`.
3. **Section 2.2 — Polyspherical Coordinates**: inductive sphere splitting
   (`polyspherical_split_surjective`) and Vilenkin–Klimyk basis-sum bridges
   (`polysphericalCoord_eq_basis_sum`, `polysphericalCoord_succ_basis_step`,
   `polysphericalSphere_succ_bridge`, `polysphericalSphere_image_fullAngleBox`) via
   `Geometry.Sphere.polysphericalJoin`, `polysphericalCoord`, `polysphericalSphere_succ`, and
   `surjective_polysphericalSphere_fullAngleBox`.
4. **Section 2.3 — Rotations in Bicomplex Space**: units `bicomplexI`, `bicomplexJ`, algebraic
   laws and standard basis `{1, i, j, ij}`, bicomplex rotation product `bicomplexRot θ ψ`,
   coordinate expansion, unit-sphere membership, and partial factorization.
-/

public section

namespace Papers.arxiv_2212_02029

open scoped Matrix

/-! ### Section 2.1: The Hopf Fibration (Paper Formula, Counterexamples, and Repair) -/

section HopfFibration

/-- Literal paper formula for the Hopf fibration (`main.tex`, line 67):
`(a^2 + b^2 - c^2 - d^2, 2(ad - bc), 2(ac - bd))`. -/
noncomputable def hopfFibrationPaper (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2,
    2 * (x 0 * x 3 - x 1 * x 2),
    2 * (x 0 * x 2 - x 1 * x 3)]

/-- Definitional unfolding of `hopfFibrationPaper`. -/
theorem hopfFibrationPaper_def (x : EuclideanSpace ℝ (Fin 4)) :
    hopfFibrationPaper x =
      !₂[x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2,
        2 * (x 0 * x 3 - x 1 * x 2),
        2 * (x 0 * x 2 - x 1 * x 3)] := by
  rw [hopfFibrationPaper]

/-- Coordinate evaluation of `hopfFibrationPaper`. -/
@[simp]
theorem hopfFibrationPaper_apply (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 3) :
    hopfFibrationPaper x i =
      ![x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2,
        2 * (x 0 * x 3 - x 1 * x 2),
        2 * (x 0 * x 2 - x 1 * x 3)] i := by
  rw [hopfFibrationPaper_def]

/-- Literal paper right-hand side in polyspherical coordinates (`main.tex`, line 74):
`(cos(2θ₃), -sin(2θ₃)sin(θ₁ - θ₂), -sin(2θ₃)cos(θ₁ + θ₂))`. -/
noncomputable def hopfPaperPolysphericalRHS (θ₁ θ₂ θ₃ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos (2 * θ₃),
    -Real.sin (2 * θ₃) * Real.sin (θ₁ - θ₂),
    -Real.sin (2 * θ₃) * Real.cos (θ₁ + θ₂)]

/-- Definitional unfolding of `hopfPaperPolysphericalRHS`. -/
theorem hopfPaperPolysphericalRHS_def (θ₁ θ₂ θ₃ : ℝ) :
    hopfPaperPolysphericalRHS θ₁ θ₂ θ₃ =
      !₂[Real.cos (2 * θ₃),
        -Real.sin (2 * θ₃) * Real.sin (θ₁ - θ₂),
        -Real.sin (2 * θ₃) * Real.cos (θ₁ + θ₂)] := by
  rw [hopfPaperPolysphericalRHS]

/-- Coordinate evaluation of `hopfPaperPolysphericalRHS`. -/
@[simp]
theorem hopfPaperPolysphericalRHS_apply (θ₁ θ₂ θ₃ : ℝ) (i : Fin 3) :
    hopfPaperPolysphericalRHS θ₁ θ₂ θ₃ i =
      ![Real.cos (2 * θ₃),
        -Real.sin (2 * θ₃) * Real.sin (θ₁ - θ₂),
        -Real.sin (2 * θ₃) * Real.cos (θ₁ + θ₂)] i := by
  rw [hopfPaperPolysphericalRHS_def]

/-- Exact squared-norm defect of the literal paper formula `hopfFibrationPaper`:
`‖hopfFibrationPaper x‖ ^ 2 = ‖x‖ ^ 4 - 16 * x 0 * x 1 * x 2 * x 3`. -/
theorem hopfFibrationPaper_norm_sq (x : EuclideanSpace ℝ (Fin 4)) :
    ‖hopfFibrationPaper x‖ ^ 2 = ‖x‖ ^ 4 - 16 * x 0 * x 1 * x 2 * x 3 := by
  have h1 : ‖hopfFibrationPaper x‖ ^ 2 =
      (x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2) ^ 2 +
        (2 * (x 0 * x 3 - x 1 * x 2)) ^ 2 +
        (2 * (x 0 * x 2 - x 1 * x 3)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [hopfFibrationPaper_apply]
  have h2 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  rw [h1, show ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 by ring, h2]
  ring

/-- Counterexample witnessing that the literal paper formula fails to map `S³` into `S²`:
`x = (1 / 2) • !₂[1, 1, 1, 1]` lies on `S³`, whereas `hopfFibrationPaper x = 0 ∉ S²`. -/
theorem hopfFibrationPaper_not_mem_sphere_witness :
    let x : EuclideanSpace ℝ (Fin 4) := (1 / 2 : ℝ) • !₂[1, 1, 1, 1]
    x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ∧
      hopfFibrationPaper x = 0 ∧
      hopfFibrationPaper x ∉ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  intro x
  have hx_norm : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
      simp [x]
      norm_num
    nlinarith [norm_nonneg x]
  have hx_mem : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact hx_norm
  have hzero : hopfFibrationPaper x = 0 := by
    ext i
    fin_cases i <;> simp [hopfFibrationPaper_apply, x]
  refine ⟨hx_mem, hzero, ?_⟩
  rw [hzero, Metric.mem_sphere, dist_zero_right, norm_zero]
  norm_num

/-- Counterexample witnessing that the literal paper formula disagrees with the stated
polyspherical right-hand side at `(0, 0, π / 4)`: the input lies on `S³` and
`hopfFibrationPaper` evaluates to `!₂[0, 0, 1]` while `hopfPaperPolysphericalRHS` evaluates to
`!₂[0, 0, -1]`. -/
theorem hopfFibrationPaper_polyspherical_ne_witness :
    let x : EuclideanSpace ℝ (Fin 4) :=
      !₂[Real.cos 0 * Real.cos (Real.pi / 4), Real.sin 0 * Real.cos (Real.pi / 4),
        Real.cos 0 * Real.sin (Real.pi / 4), Real.sin 0 * Real.sin (Real.pi / 4)]
    x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ∧
      hopfFibrationPaper x = !₂[0, 0, 1] ∧
      hopfPaperPolysphericalRHS 0 0 (Real.pi / 4) = !₂[0, 0, -1] ∧
      hopfFibrationPaper x ≠ hopfPaperPolysphericalRHS 0 0 (Real.pi / 4) := by
  intro x
  have hx_norm : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
      simp only [x, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_four, Real.sin_pi_div_four,
        one_mul, zero_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero]
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [norm_nonneg x]
  have hx_mem : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact hx_norm
  have hlhs : hopfFibrationPaper x = !₂[0, 0, 1] := by
    ext i
    fin_cases i
    · simp [hopfFibrationPaper_apply, x]
    · simp [hopfFibrationPaper_apply, x]
    · suffices 2 * (Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4)) = 1 by
        simpa [hopfFibrationPaper_apply, x] using this
      rw [Real.cos_pi_div_four, Real.sin_pi_div_four, ← sq, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
  have hrhs : hopfPaperPolysphericalRHS 0 0 (Real.pi / 4) = !₂[0, 0, -1] := by
    ext i
    fin_cases i <;> simp [hopfPaperPolysphericalRHS_apply, show 2 * (Real.pi / 4) = Real.pi / 2
      by ring, Real.cos_pi_div_two, Real.sin_pi_div_two]
  refine ⟨hx_mem, hlhs, hrhs, ?_⟩
  intro heq
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) heq
  rw [hlhs, hrhs] at h2
  simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h2
  norm_num at h2

/-- Repaired Hopf map on `ℝ⁴` (`+bd` in the third coordinate):
`(a^2 + b^2 - c^2 - d^2, 2(ad - bc), 2(ac + bd))`. -/
noncomputable def hopfFibrationVec (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2,
    2 * (x 0 * x 3 - x 1 * x 2),
    2 * (x 0 * x 2 + x 1 * x 3)]

/-- Definitional unfolding of `hopfFibrationVec`. -/
theorem hopfFibrationVec_def (x : EuclideanSpace ℝ (Fin 4)) :
    hopfFibrationVec x =
      !₂[x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2,
        2 * (x 0 * x 3 - x 1 * x 2),
        2 * (x 0 * x 2 + x 1 * x 3)] := by
  rw [hopfFibrationVec]

/-- Coordinate evaluation of `hopfFibrationVec`. -/
@[simp]
theorem hopfFibrationVec_apply (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 3) :
    hopfFibrationVec x i =
      ![x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2,
        2 * (x 0 * x 3 - x 1 * x 2),
        2 * (x 0 * x 2 + x 1 * x 3)] i := by
  rw [hopfFibrationVec_def]

/-- Exact norm-squared identity `‖hopfFibrationVec x‖ ^ 2 = ‖x‖ ^ 4`. -/
theorem norm_sq_hopfFibrationVec (x : EuclideanSpace ℝ (Fin 4)) :
    ‖hopfFibrationVec x‖ ^ 2 = ‖x‖ ^ 4 := by
  have h1 : ‖hopfFibrationVec x‖ ^ 2 =
      (x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2) ^ 2 +
        (2 * (x 0 * x 3 - x 1 * x 2)) ^ 2 +
        (2 * (x 0 * x 2 + x 1 * x 3)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [hopfFibrationVec_apply]
  have h2 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  rw [h1, show ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 by ring, h2]
  ring

/-- `hopfFibrationVec` maps `S³` into `S²`. -/
theorem hopfFibrationVec_mem_sphere {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    hopfFibrationVec x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right] at hx ⊢
  have hsq : ‖hopfFibrationVec x‖ ^ 2 = 1 ^ 2 := by
    rw [norm_sq_hopfFibrationVec, hx]
    norm_num
  nlinarith [norm_nonneg (hopfFibrationVec x)]

/-- Repaired Hopf fibration `S³ → S²`. -/
noncomputable def hopfFibration
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨hopfFibrationVec x, hopfFibrationVec_mem_sphere x.2⟩

/-- Definitional unfolding of `hopfFibration`. -/
theorem hopfFibration_def (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    hopfFibration x = ⟨hopfFibrationVec x, hopfFibrationVec_mem_sphere x.2⟩ := by
  rw [hopfFibration]

/-- Ambient Euclidean coercion of `hopfFibration`. -/
@[simp]
theorem coe_hopfFibration (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (hopfFibration x : EuclideanSpace ℝ (Fin 3)) = hopfFibrationVec x := by
  rw [hopfFibration_def]

/-- Explicit section of `hopfFibration` proving surjectivity from `S³` onto `S²`. -/
theorem surjective_hopfFibration : Function.Surjective hopfFibration := by
  intro y
  let u : ℝ := (y : EuclideanSpace ℝ (Fin 3)) 0
  let v : ℝ := (y : EuclideanSpace ℝ (Fin 3)) 1
  let w : ℝ := (y : EuclideanSpace ℝ (Fin 3)) 2
  have hy_sq : u ^ 2 + v ^ 2 + w ^ 2 = 1 := by
    have hy := mem_sphere_zero_iff_norm.mp y.2
    have h := EuclideanSpace.real_norm_sq_eq (y : EuclideanSpace ℝ (Fin 3))
    rw [hy, one_pow, Fin.sum_univ_three] at h
    simpa [u, v, w, add_assoc] using h.symm
  by_cases hu : u = -1
  · have hvw : v ^ 2 + w ^ 2 = 0 := by rw [hu] at hy_sq; linarith
    have hv : v = 0 := by nlinarith [sq_nonneg v, sq_nonneg w]
    have hw : w = 0 := by nlinarith [sq_nonneg v, sq_nonneg w]
    let x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      ⟨!₂[0, 0, 1, 0], by
        rw [Metric.mem_sphere, dist_zero_right]
        have hsq : ‖(!₂[0, 0, 1, 0] : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
          simp
        nlinarith [norm_nonneg (!₂[0, 0, 1, 0] : EuclideanSpace ℝ (Fin 4))]⟩
    refine ⟨x, ?_⟩
    ext1; ext i; fin_cases i
    · simp [x, u, hu]
    · simp [x, v, hv]
    · simp [x, w, hw]
  · have hu_ge : -1 ≤ u := by nlinarith [sq_nonneg v, sq_nonneg w]
    have hpos : 0 < (1 + u) / 2 := by
      have hne : 1 + u ≠ 0 := fun h ↦ hu (by linarith)
      have hge : 0 ≤ 1 + u := by linarith
      linarith [lt_of_le_of_ne hge hne.symm]
    let a : ℝ := Real.sqrt ((1 + u) / 2)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr hpos
    have ha_sq : a ^ 2 = (1 + u) / 2 := Real.sq_sqrt hpos.le
    let c : ℝ := w / (2 * a)
    let d : ℝ := v / (2 * a)
    have hcd : c ^ 2 + d ^ 2 = (1 - u) / 2 := by
      dsimp [c, d]
      field_simp [ha_pos.ne']
      rw [ha_sq]
      nlinarith [hy_sq]
    have hx_mem : !₂[a, 0, c, d] ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖(!₂[a, 0, c, d] : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
        simp
        linarith
      nlinarith [norm_nonneg (!₂[a, 0, c, d] : EuclideanSpace ℝ (Fin 4))]
    refine ⟨⟨!₂[a, 0, c, d], hx_mem⟩, ?_⟩
    ext1; ext i; fin_cases i
    · suffices a ^ 2 - c ^ 2 - d ^ 2 = u by
        simpa [hopfFibrationVec_apply] using this
      linarith
    · simp [hopfFibrationVec_apply, d]
      field_simp [ha_pos.ne']; rfl
    · simp [hopfFibrationVec_apply, c]
      field_simp [ha_pos.ne']; rfl

/-- Polyspherical evaluation of `hopfFibrationVec` matching the repaired formula:
`(cos(2θ₃), -sin(2θ₃)sin(θ₁ - θ₂), sin(2θ₃)cos(θ₁ - θ₂))`. -/
theorem hopfFibrationVec_polyspherical (θ₁ θ₂ θ₃ : ℝ) :
    hopfFibrationVec
        !₂[Real.cos θ₁ * Real.cos θ₃, Real.sin θ₁ * Real.cos θ₃,
          Real.cos θ₂ * Real.sin θ₃, Real.sin θ₂ * Real.sin θ₃] =
      !₂[Real.cos (2 * θ₃),
        -Real.sin (2 * θ₃) * Real.sin (θ₁ - θ₂),
        Real.sin (2 * θ₃) * Real.cos (θ₁ - θ₂)] := by
  ext i
  fin_cases i
  · have h1 := Real.cos_sq_add_sin_sq θ₁
    have h2 := Real.cos_sq_add_sin_sq θ₂
    suffices
        (Real.cos θ₁ * Real.cos θ₃) ^ 2 + (Real.sin θ₁ * Real.cos θ₃) ^ 2 -
          (Real.cos θ₂ * Real.sin θ₃) ^ 2 - (Real.sin θ₂ * Real.sin θ₃) ^ 2 =
          Real.cos (2 * θ₃) by
      simpa [hopfFibrationVec_apply] using this
    calc (Real.cos θ₁ * Real.cos θ₃) ^ 2 + (Real.sin θ₁ * Real.cos θ₃) ^ 2 -
          (Real.cos θ₂ * Real.sin θ₃) ^ 2 - (Real.sin θ₂ * Real.sin θ₃) ^ 2
        = (Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2) * Real.cos θ₃ ^ 2 -
            (Real.cos θ₂ ^ 2 + Real.sin θ₂ ^ 2) * Real.sin θ₃ ^ 2 := by ring
      _ = Real.cos θ₃ ^ 2 - Real.sin θ₃ ^ 2 := by rw [h1, h2]; ring
      _ = Real.cos (2 * θ₃) := by rw [Real.cos_two_mul']
  · suffices
        2 * (Real.cos θ₁ * Real.cos θ₃ * (Real.sin θ₂ * Real.sin θ₃) -
          Real.sin θ₁ * Real.cos θ₃ * (Real.cos θ₂ * Real.sin θ₃)) =
          -Real.sin (2 * θ₃) * Real.sin (θ₁ - θ₂) by
      simpa [hopfFibrationVec_apply] using this
    rw [Real.sin_two_mul, Real.sin_sub]
    ring
  · suffices
        2 * (Real.cos θ₁ * Real.cos θ₃ * (Real.cos θ₂ * Real.sin θ₃) +
          Real.sin θ₁ * Real.cos θ₃ * (Real.sin θ₂ * Real.sin θ₃)) =
          Real.sin (2 * θ₃) * Real.cos (θ₁ - θ₂) by
      simpa [hopfFibrationVec_apply] using this
    rw [Real.sin_two_mul, Real.cos_sub]
    ring

/-- Repaired Hopf fibration evaluated on the polyspherical join of two `S¹` points. -/
theorem hopfFibration_polyspherical (θ₁ θ₂ θ₃ : ℝ) :
    (hopfFibration
        (Geometry.Sphere.polysphericalJoin
          (Geometry.Sphere.polysphericalSphere 1 ![θ₁])
          (Geometry.Sphere.polysphericalSphere 1 ![θ₂]) θ₃) :
        EuclideanSpace ℝ (Fin 3)) =
      !₂[Real.cos (2 * θ₃),
        -Real.sin (2 * θ₃) * Real.sin (θ₁ - θ₂),
        Real.sin (2 * θ₃) * Real.cos (θ₁ - θ₂)] := by
  have hjoin :
      (Geometry.Sphere.polysphericalJoin
        (Geometry.Sphere.polysphericalSphere 1 ![θ₁])
        (Geometry.Sphere.polysphericalSphere 1 ![θ₂]) θ₃ : EuclideanSpace ℝ (Fin 4)) =
      !₂[Real.cos θ₁ * Real.cos θ₃, Real.sin θ₁ * Real.cos θ₃,
        Real.cos θ₂ * Real.sin θ₃, Real.sin θ₂ * Real.sin θ₃] := by
    rw [Geometry.Sphere.coe_polysphericalJoin]
    ext i
    fin_cases i
    · change Geometry.Sphere.polysphericalJoinVec
          (Geometry.Sphere.polysphericalSphere 1 ![θ₁] : EuclideanSpace ℝ (Fin 2))
          (Geometry.Sphere.polysphericalSphere 1 ![θ₂] : EuclideanSpace ℝ (Fin 2))
          θ₃ (Fin.castAdd 2 0) = _
      rw [Geometry.Sphere.polysphericalJoinVec_castAdd, Geometry.Sphere.coe_polysphericalSphere,
        Geometry.Sphere.polysphericalCoord_zero, Fin.prod_univ_one]
      simp [mul_comm]
    · change Geometry.Sphere.polysphericalJoinVec
          (Geometry.Sphere.polysphericalSphere 1 ![θ₁] : EuclideanSpace ℝ (Fin 2))
          (Geometry.Sphere.polysphericalSphere 1 ![θ₂] : EuclideanSpace ℝ (Fin 2))
          θ₃ (Fin.castAdd 2 1) = _
      rw [Geometry.Sphere.polysphericalJoinVec_castAdd, Geometry.Sphere.coe_polysphericalSphere,
        show (1 : Fin 2) = Fin.succ 0 from rfl, Geometry.Sphere.polysphericalCoord_succ_index]
      simp [mul_comm]
    · change Geometry.Sphere.polysphericalJoinVec
          (Geometry.Sphere.polysphericalSphere 1 ![θ₁] : EuclideanSpace ℝ (Fin 2))
          (Geometry.Sphere.polysphericalSphere 1 ![θ₂] : EuclideanSpace ℝ (Fin 2))
          θ₃ (Fin.natAdd 2 0) = _
      rw [Geometry.Sphere.polysphericalJoinVec_natAdd, Geometry.Sphere.coe_polysphericalSphere,
        Geometry.Sphere.polysphericalCoord_zero, Fin.prod_univ_one]
      simp [mul_comm]
    · change Geometry.Sphere.polysphericalJoinVec
          (Geometry.Sphere.polysphericalSphere 1 ![θ₁] : EuclideanSpace ℝ (Fin 2))
          (Geometry.Sphere.polysphericalSphere 1 ![θ₂] : EuclideanSpace ℝ (Fin 2))
          θ₃ (Fin.natAdd 2 1) = _
      rw [Geometry.Sphere.polysphericalJoinVec_natAdd, Geometry.Sphere.coe_polysphericalSphere,
        show (1 : Fin 2) = Fin.succ 0 from rfl, Geometry.Sphere.polysphericalCoord_succ_index]
      simp [mul_comm]
  rw [coe_hopfFibration, hjoin, hopfFibrationVec_polyspherical]

/-- The `S¹` phase action `(a + bi, c + di) ↦ e^{it} (a + bi, c + di)` on `ℝ⁴`. -/
noncomputable def hopfCircleActVec (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  !₂[Real.cos t * x 0 - Real.sin t * x 1,
    Real.sin t * x 0 + Real.cos t * x 1,
    Real.cos t * x 2 - Real.sin t * x 3,
    Real.sin t * x 2 + Real.cos t * x 3]

/-- Definitional unfolding of `hopfCircleActVec`. -/
theorem hopfCircleActVec_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    hopfCircleActVec t x =
      !₂[Real.cos t * x 0 - Real.sin t * x 1,
        Real.sin t * x 0 + Real.cos t * x 1,
        Real.cos t * x 2 - Real.sin t * x 3,
        Real.sin t * x 2 + Real.cos t * x 3] := by
  rw [hopfCircleActVec]

/-- Coordinate evaluation of `hopfCircleActVec`. -/
@[simp]
theorem hopfCircleActVec_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    hopfCircleActVec t x i =
      ![Real.cos t * x 0 - Real.sin t * x 1,
        Real.sin t * x 0 + Real.cos t * x 1,
        Real.cos t * x 2 - Real.sin t * x 3,
        Real.sin t * x 2 + Real.cos t * x 3] i := by
  rw [hopfCircleActVec_def]

/-- The `S¹` phase action preserves Euclidean norm squared. -/
theorem norm_sq_hopfCircleActVec (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    ‖hopfCircleActVec t x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_four, Fin.sum_univ_four]
  simp [hopfCircleActVec_apply]
  have hsc := Real.sin_sq_add_cos_sq t
  linear_combination (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * hsc

/-- The `S¹` phase action maps `S³` into `S³`. -/
theorem hopfCircleActVec_mem_sphere (t : ℝ) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    hopfCircleActVec t x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right] at hx ⊢
  have hsq : ‖hopfCircleActVec t x‖ ^ 2 = 1 ^ 2 := by
    rw [norm_sq_hopfCircleActVec, hx]
  nlinarith [norm_nonneg (hopfCircleActVec t x)]

/-- The `S¹` phase action `e^{it}` on `S³`. -/
noncomputable def hopfCircleAct (t : ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨hopfCircleActVec t x, hopfCircleActVec_mem_sphere t x.2⟩

/-- Definitional unfolding of `hopfCircleAct`. -/
theorem hopfCircleAct_def (t : ℝ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    hopfCircleAct t x = ⟨hopfCircleActVec t x, hopfCircleActVec_mem_sphere t x.2⟩ := by
  rw [hopfCircleAct]

/-- Ambient Euclidean coercion of `hopfCircleAct`. -/
@[simp]
theorem coe_hopfCircleAct (t : ℝ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (hopfCircleAct t x : EuclideanSpace ℝ (Fin 4)) = hopfCircleActVec t x := by
  rw [hopfCircleAct_def]

/-- Invariance of `hopfFibration` under the `S¹` phase action `hopfCircleAct`. -/
theorem hopfFibration_hopfCircleAct (t : ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    hopfFibration (hopfCircleAct t x) = hopfFibration x := by
  let a := (x : EuclideanSpace ℝ (Fin 4)) 0
  let b := (x : EuclideanSpace ℝ (Fin 4)) 1
  let c := (x : EuclideanSpace ℝ (Fin 4)) 2
  let d := (x : EuclideanSpace ℝ (Fin 4)) 3
  ext1; ext i
  have hsc := Real.sin_sq_add_cos_sq t
  fin_cases i
  · suffices
        (Real.cos t * a - Real.sin t * b) ^ 2 + (Real.sin t * a + Real.cos t * b) ^ 2 -
            (Real.cos t * c - Real.sin t * d) ^ 2 -
          (Real.sin t * c + Real.cos t * d) ^ 2 =
          a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2 by
      simpa [hopfFibrationVec_apply, hopfCircleActVec_apply, a, b, c, d] using this
    linear_combination (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) * hsc
  · suffices
        2 * ((Real.cos t * a - Real.sin t * b) * (Real.sin t * c + Real.cos t * d) -
            (Real.sin t * a + Real.cos t * b) * (Real.cos t * c - Real.sin t * d)) =
          2 * (a * d - b * c) by
      simpa [hopfFibrationVec_apply, hopfCircleActVec_apply, a, b, c, d] using this
    linear_combination (2 * (a * d - b * c)) * hsc
  · suffices
        2 * ((Real.cos t * a - Real.sin t * b) * (Real.cos t * c - Real.sin t * d) +
            (Real.sin t * a + Real.cos t * b) * (Real.sin t * c + Real.cos t * d)) =
          2 * (a * c + b * d) by
      simpa [hopfFibrationVec_apply, hopfCircleActVec_apply, a, b, c, d] using this
    linear_combination (2 * (a * c + b * d)) * hsc

/-- Exact `S¹` fiber characterization of `hopfFibration`: two points on `S³` have the same
Hopf image if and only if they differ by the `S¹` phase action `e^{it}`. -/
theorem hopfFibration_circle_fiber
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    hopfFibration x = hopfFibration y ↔ ∃ t : ℝ, hopfCircleAct t x = y := by
  constructor
  · intro hxy
    let z₁ : ℂ := ⟨(x : EuclideanSpace ℝ (Fin 4)) 0, (x : EuclideanSpace ℝ (Fin 4)) 1⟩
    let z₂ : ℂ := ⟨(x : EuclideanSpace ℝ (Fin 4)) 2, (x : EuclideanSpace ℝ (Fin 4)) 3⟩
    let w₁ : ℂ := ⟨(y : EuclideanSpace ℝ (Fin 4)) 0, (y : EuclideanSpace ℝ (Fin 4)) 1⟩
    let w₂ : ℂ := ⟨(y : EuclideanSpace ℝ (Fin 4)) 2, (y : EuclideanSpace ℝ (Fin 4)) 3⟩
    have hx_sq : Complex.normSq z₁ + Complex.normSq z₂ = 1 := by
      have hx := mem_sphere_zero_iff_norm.mp x.2
      have h := EuclideanSpace.real_norm_sq_eq (x : EuclideanSpace ℝ (Fin 4))
      rw [hx, one_pow, Fin.sum_univ_four] at h
      simp only [z₁, z₂, Complex.normSq_mk]
      linarith
    have hy_sq : Complex.normSq w₁ + Complex.normSq w₂ = 1 := by
      have hy := mem_sphere_zero_iff_norm.mp y.2
      have h := EuclideanSpace.real_norm_sq_eq (y : EuclideanSpace ℝ (Fin 4))
      rw [hy, one_pow, Fin.sum_univ_four] at h
      simp only [w₁, w₂, Complex.normSq_mk]
      linarith
    have h0 :
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 -
            (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 - (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 =
          (y : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (y : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 -
            (y : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 - (y : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 := by
      simpa [hopfFibrationVec_apply] using congrArg
        (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          (p : EuclideanSpace ℝ (Fin 3)) 0) hxy
    have h1 :
        (x : EuclideanSpace ℝ (Fin 4)) 0 * (x : EuclideanSpace ℝ (Fin 4)) 3 -
            (x : EuclideanSpace ℝ (Fin 4)) 1 * (x : EuclideanSpace ℝ (Fin 4)) 2 =
          (y : EuclideanSpace ℝ (Fin 4)) 0 * (y : EuclideanSpace ℝ (Fin 4)) 3 -
            (y : EuclideanSpace ℝ (Fin 4)) 1 * (y : EuclideanSpace ℝ (Fin 4)) 2 := by
      simpa [hopfFibrationVec_apply] using congrArg
        (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          (p : EuclideanSpace ℝ (Fin 3)) 1) hxy
    have h2 :
        (x : EuclideanSpace ℝ (Fin 4)) 0 * (x : EuclideanSpace ℝ (Fin 4)) 2 +
            (x : EuclideanSpace ℝ (Fin 4)) 1 * (x : EuclideanSpace ℝ (Fin 4)) 3 =
          (y : EuclideanSpace ℝ (Fin 4)) 0 * (y : EuclideanSpace ℝ (Fin 4)) 2 +
            (y : EuclideanSpace ℝ (Fin 4)) 1 * (y : EuclideanSpace ℝ (Fin 4)) 3 := by
      simpa [hopfFibrationVec_apply] using congrArg
        (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          (p : EuclideanSpace ℝ (Fin 3)) 2) hxy
    have hdiff : Complex.normSq z₁ - Complex.normSq z₂ =
        Complex.normSq w₁ - Complex.normSq w₂ := by
      simp only [z₁, z₂, w₁, w₂, Complex.normSq_mk]
      linarith
    have hn1 : Complex.normSq w₁ = Complex.normSq z₁ := by linarith
    have hn2 : Complex.normSq w₂ = Complex.normSq z₂ := by linarith
    have hcross : z₁ * star z₂ = w₁ * star w₂ := by
      apply Complex.ext
      · simp [z₁, z₂, w₁, w₂]
        linarith
      · simp [z₁, z₂, w₁, w₂]
        linarith
    have hexists_u : ∃ u : ℂ, ‖u‖ = 1 ∧ u * z₁ = w₁ ∧ u * z₂ = w₂ := by
      by_cases hz1 : z₁ = 0
      · have hw1 : w₁ = 0 := by
          rw [hz1, Complex.normSq_zero, Complex.normSq_eq_zero] at hn1
          exact hn1
        have hz2_ne : z₂ ≠ 0 := by
          intro hz2
          rw [hz1, hz2, Complex.normSq_zero, add_zero] at hx_sq
          norm_num at hx_sq
        refine ⟨w₂ / z₂, ?_, by simp [hz1, hw1], div_mul_cancel₀ w₂ hz2_ne⟩
        rw [norm_div]
        have hnw : ‖w₂‖ ^ 2 = ‖z₂‖ ^ 2 := by
          simpa [Complex.normSq_eq_norm_sq] using hn2
        have hnz : ‖w₂‖ = ‖z₂‖ := by nlinarith [norm_nonneg w₂, norm_nonneg z₂]
        rw [hnz, div_self (norm_ne_zero_iff.mpr hz2_ne)]
      · let u : ℂ := w₁ / z₁
        have hu_norm : ‖u‖ = 1 := by
          dsimp [u]
          rw [norm_div]
          have hnw : ‖w₁‖ ^ 2 = ‖z₁‖ ^ 2 := by
            simpa [Complex.normSq_eq_norm_sq] using hn1
          have hnz : ‖w₁‖ = ‖z₁‖ := by nlinarith [norm_nonneg w₁, norm_nonneg z₁]
          rw [hnz, div_self (norm_ne_zero_iff.mpr hz1)]
        have huz1 : u * z₁ = w₁ := div_mul_cancel₀ w₁ hz1
        have hu_star : u * star u = 1 := by
          rw [Complex.star_def, Complex.mul_conj', hu_norm]
          norm_num
        have hconj_eq : star z₂ = u * star w₂ := by
          apply mul_left_cancel₀ hz1
          rw [hcross, ← huz1]
          ring
        have huz2 : u * z₂ = w₂ := by
          have hs := congrArg star hconj_eq
          rw [star_star, star_mul, star_star] at hs
          calc u * z₂ = u * (w₂ * star u) := by rw [hs]
            _ = (u * star u) * w₂ := by ring
            _ = w₂ := by rw [hu_star, one_mul]
        exact ⟨u, hu_norm, huz1, huz2⟩
    obtain ⟨u, hu_norm, huz1, huz2⟩ := hexists_u
    let t : ℝ := Complex.arg u
    have hexp_u : Complex.exp ((t : ℂ) * Complex.I) = u := by
      have h := Complex.norm_mul_exp_arg_mul_I u
      rw [hu_norm, Complex.ofReal_one, one_mul] at h
      exact h
    have hcos : Real.cos t = u.re := by
      rw [← Complex.exp_ofReal_mul_I_re, hexp_u]
    have hsin : Real.sin t = u.im := by
      rw [← Complex.exp_ofReal_mul_I_im, hexp_u]
    refine ⟨t, ?_⟩
    ext1; ext i
    fin_cases i
    · have h := congrArg Complex.re huz1
      simpa [hopfCircleActVec_apply, z₁, w₁, hcos, hsin] using h
    · have h := congrArg Complex.im huz1
      simpa [hopfCircleActVec_apply, z₁, w₁, hcos, hsin, mul_comm, add_comm] using h
    · have h := congrArg Complex.re huz2
      simpa [hopfCircleActVec_apply, z₂, w₂, hcos, hsin] using h
    · have h := congrArg Complex.im huz2
      simpa [hopfCircleActVec_apply, z₂, w₂, hcos, hsin, mul_comm, add_comm] using h
  · rintro ⟨t, rfl⟩
    exact (hopfFibration_hopfCircleAct t x).symm

end HopfFibration

/-! ### Section 2.1 (continued): Quaternion 3D Rotation -/

section QuaternionRotation

/-- Axis-angle unit quaternion `q = cos(θ / 2) + sin(θ / 2) (u_x i + u_y j + u_z k)`
(`main.tex`, line 85). -/
noncomputable def quatRotAxis (u : Fin 3 → ℝ) (θ : ℝ) : Quaternion ℝ :=
  ⟨Real.cos (θ / 2), Real.sin (θ / 2) * u 0, Real.sin (θ / 2) * u 1, Real.sin (θ / 2) * u 2⟩

/-- Definitional unfolding of `quatRotAxis`. -/
theorem quatRotAxis_def (u : Fin 3 → ℝ) (θ : ℝ) :
    quatRotAxis u θ =
      ⟨Real.cos (θ / 2), Real.sin (θ / 2) * u 0, Real.sin (θ / 2) * u 1,
        Real.sin (θ / 2) * u 2⟩ := by
  rw [quatRotAxis]

/-- Component evaluation of `quatRotAxis`. -/
@[simp]
theorem quatRotAxis_re (u : Fin 3 → ℝ) (θ : ℝ) :
    (quatRotAxis u θ).re = Real.cos (θ / 2) := by
  rw [quatRotAxis_def]

/-- First imaginary component of `quatRotAxis`. -/
@[simp]
theorem quatRotAxis_imI (u : Fin 3 → ℝ) (θ : ℝ) :
    (quatRotAxis u θ).imI = Real.sin (θ / 2) * u 0 := by
  rw [quatRotAxis_def]

/-- Second imaginary component of `quatRotAxis`. -/
@[simp]
theorem quatRotAxis_imJ (u : Fin 3 → ℝ) (θ : ℝ) :
    (quatRotAxis u θ).imJ = Real.sin (θ / 2) * u 1 := by
  rw [quatRotAxis_def]

/-- Third imaginary component of `quatRotAxis`. -/
@[simp]
theorem quatRotAxis_imK (u : Fin 3 → ℝ) (θ : ℝ) :
    (quatRotAxis u θ).imK = Real.sin (θ / 2) * u 2 := by
  rw [quatRotAxis_def]

/-- For a unit axis `u` (`u ⬝ᵥ u = 1`), `quatRotAxis u θ` is a unit quaternion. -/
theorem normSq_quatRotAxis {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (θ : ℝ) :
    (quatRotAxis u θ).normSq = 1 := by
  rw [Quaternion.normSq_eq_re_sq_add_dotProduct_imVec]
  have him : Quaternion.imVec (quatRotAxis u θ) = Real.sin (θ / 2) • u := by
    ext i; fin_cases i <;> simp
  rw [him, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hu, mul_one, ← sq,
    quatRotAxis_re]
  exact Real.cos_sq_add_sin_sq (θ / 2)

/-- For a unit axis `u`, `(quatRotAxis u θ)⁻¹ = star (quatRotAxis u θ)`. -/
theorem quatRotAxis_inv_eq_star {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (θ : ℝ) :
    (quatRotAxis u θ)⁻¹ = star (quatRotAxis u θ) := by
  have hns : (quatRotAxis u θ).normSq = 1 := normSq_quatRotAxis hu θ
  have hmul : quatRotAxis u θ * star (quatRotAxis u θ) = 1 := by
    rw [Quaternion.self_mul_star, hns, Quaternion.coe_one]
  exact inv_eq_of_mul_eq_one_right hmul

/-- Real scalars are invariant under conjugation by `quatRotAxis u θ` (`main.tex`, line 91). -/
theorem quatRotAxis_conj_real {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (θ r : ℝ) :
    quatRotAxis u θ * (r : Quaternion ℝ) * (quatRotAxis u θ)⁻¹ = (r : Quaternion ℝ) := by
  have hns : (quatRotAxis u θ).normSq = 1 := normSq_quatRotAxis hu θ
  have hne : quatRotAxis u θ ≠ 0 := fun h ↦ by simp [h] at hns
  rw [(Quaternion.coe_commutes r (quatRotAxis u θ)).symm, mul_assoc, mul_inv_cancel₀ hne, mul_one]

/-- Conjugation of a pure imaginary quaternion `⟨0, p 0, p 1, p 2⟩` by `quatRotAxis u θ`
equals the spatial rotation `NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ u) *ᵥ p`. -/
theorem quatRotAxis_conj_pure_eq_exp {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (θ : ℝ)
    (p : Fin 3 → ℝ) :
    Quaternion.imVec
        (quatRotAxis u θ * (⟨0, p 0, p 1, p 2⟩ : Quaternion ℝ) * (quatRotAxis u θ)⁻¹) =
      NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ u) *ᵥ p := by
  let q : Quaternion ℝ := quatRotAxis u θ
  have hstar_eq : star q = quatRotAxis u (-θ) := by
    ext <;> simp [q, neg_div]
  have hstar_ns : (star q).normSq = 1 := by
    rw [Quaternion.normSq_star, normSq_quatRotAxis hu θ]
  have htoSO3 : Quaternion.toSO3 (star q) =
      NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ u) := by
    rw [hstar_eq, quatRotAxis_def, Quaternion.toSO3_cos_sin_half hu (-θ), neg_smul, neg_neg]
  rw [← htoSO3, Quaternion.toSO3_mulVec_eq_imVec_conj hstar_ns p, star_star,
    quatRotAxis_inv_eq_star hu θ]

end QuaternionRotation

/-! ### Section 2.2: Polyspherical Coordinates -/

section PolysphericalBridge

/-- Inductive sphere-splitting surjectivity (`main.tex`, lines 108–114): for `1 ≤ k < n`, every
point on `S^{n - 1}` arises as `(w cos θ, z sin θ)` with `w ∈ S^{n - k - 1}`, `z ∈ S^{k - 1}`,
and `θ ∈ [0, 2π)`. -/
theorem polyspherical_split_surjective {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin ((n - k) + k))) 1) :
    ∃ (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - k))) 1)
      (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
      (θ : ℝ), θ ∈ Set.Ico 0 (2 * Real.pi) ∧
      Geometry.Sphere.polysphericalJoin w z θ = x :=
  Geometry.Sphere.surjective_polysphericalJoin_Ico (Nat.sub_pos_of_lt hkn) hk x

/-- Basis-sum expansion of `Geometry.Sphere.polysphericalCoord` (`main.tex`, lines 119, 129). -/
theorem polysphericalCoord_eq_basis_sum (m : ℕ) (θ : Fin m → ℝ) :
    Geometry.Sphere.polysphericalCoord m θ =
      (∏ k : Fin m, Real.cos (θ k)) • EuclideanSpace.single (0 : Fin (m + 1)) 1 +
        ∑ k : Fin m,
          (Real.sin (θ k) * ∏ ℓ ∈ Finset.Ioi k, Real.cos (θ ℓ)) •
            EuclideanSpace.single k.succ (1 : ℝ) := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [Geometry.Sphere.polysphericalCoord_zero]
    simp [Fin.succ_ne_zero]
  · rw [Geometry.Sphere.polysphericalCoord_succ_index]
    suffices ∑ k : Fin m,
        (Real.sin (θ k) * ∏ ℓ ∈ Finset.Ioi k, Real.cos (θ ℓ)) *
          Pi.single (M := fun _ ↦ ℝ) k.succ (1 : ℝ) j.succ =
        Real.sin (θ j) * ∏ ℓ ∈ Finset.Ioi j, Real.cos (θ ℓ) by
      simpa [Fin.succ_ne_zero] using this.symm
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [Pi.single_eq_of_ne (Fin.succ_inj.ne.mpr hkj.symm)]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))

/-- Inductive polyspherical basis step from `ℝ^{m + 1}` to `ℝ^{m + 2}` (`main.tex`, lines
123–129). -/
theorem polysphericalCoord_succ_basis_step (m : ℕ) (θ : Fin (m + 1) → ℝ) :
    Real.cos (θ (Fin.last m)) •
        ((∏ k : Fin m, Real.cos (θ k.castSucc)) •
            EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℝ) +
          ∑ k : Fin m,
            (Real.sin (θ k.castSucc) *
                ∏ ℓ ∈ Finset.Ioi k, Real.cos (θ ℓ.castSucc)) •
              EuclideanSpace.single k.succ.castSucc (1 : ℝ)) +
        Real.sin (θ (Fin.last m)) • EuclideanSpace.single (Fin.last (m + 1)) (1 : ℝ) =
      Geometry.Sphere.polysphericalCoord (m + 1) θ := by
  ext i
  rw [Geometry.Sphere.polysphericalCoord_succ]
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · change _ = Geometry.Sphere.polysphericalJoinVec
        (Geometry.Sphere.polysphericalCoord m (Fin.init θ))
        (EuclideanSpace.single (0 : Fin 1) 1) (θ (Fin.last m)) (Fin.castAdd 1 0)
    rw [Geometry.Sphere.polysphericalJoinVec_castAdd, Geometry.Sphere.polysphericalCoord_zero]
    simp [Fin.init, Fin.succ_ne_zero, Fin.last]
  · refine Fin.lastCases ?_ (fun r ↦ ?_) j
    · change _ = Geometry.Sphere.polysphericalJoinVec
          (Geometry.Sphere.polysphericalCoord m (Fin.init θ))
          (EuclideanSpace.single (0 : Fin 1) 1) (θ (Fin.last m)) (Fin.natAdd (m + 1) 0)
      rw [Geometry.Sphere.polysphericalJoinVec_natAdd]
      have h0 : Fin.last (m + 1) ≠ 0 := by simp [Fin.ext_iff]
      simp [h0]
    · change _ = Geometry.Sphere.polysphericalJoinVec
          (Geometry.Sphere.polysphericalCoord m (Fin.init θ))
          (EuclideanSpace.single (0 : Fin 1) 1) (θ (Fin.last m)) (Fin.castAdd 1 r.succ)
      rw [Geometry.Sphere.polysphericalJoinVec_castAdd,
        Geometry.Sphere.polysphericalCoord_succ_index]
      have h0 : r.castSucc.succ ≠ 0 := Fin.succ_ne_zero r.castSucc
      have hlast : r.castSucc.succ ≠ Fin.last (m + 1) := by
        intro h
        have := congrArg Fin.val h
        simp [Fin.val_last] at this
        omega
      suffices hsum :
          ∑ k : Fin m,
              (Real.sin (θ k.castSucc) * ∏ ℓ ∈ Finset.Ioi k, Real.cos (θ ℓ.castSucc)) *
                Pi.single (M := fun _ ↦ ℝ) k.castSucc.succ (1 : ℝ) r.castSucc.succ =
            Real.sin (θ r.castSucc) * ∏ ℓ ∈ Finset.Ioi r, Real.cos (θ ℓ.castSucc) by
        simpa [h0, hlast, Fin.init] using Or.inl hsum
      rw [Finset.sum_eq_single r]
      · simp
      · intro k _ hkr
        have hne : r.castSucc.succ ≠ k.castSucc.succ := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
          exact hkr (Fin.ext hv.symm)
        simp [Pi.single_eq_of_ne hne]
      · intro hr
        exact False.elim (hr (Finset.mem_univ r))

/-- Sphere-valued inductive step bridging `Geometry.Sphere.polysphericalSphere_succ` and
`Geometry.Sphere.polysphericalJoin`. -/
theorem polysphericalSphere_succ_bridge (m : ℕ) (θ : Fin (m + 1) → ℝ) :
    Geometry.Sphere.polysphericalSphere (m + 1) θ =
      Geometry.Sphere.polysphericalJoin
        (Geometry.Sphere.polysphericalSphere m (Fin.init θ))
        ⟨EuclideanSpace.single (0 : Fin 1) 1, by simp⟩ (θ (Fin.last m)) :=
  Geometry.Sphere.polysphericalSphere_succ m θ

/-- Full-sphere polyspherical surjectivity (`main.tex`, lines 119–135): for `m ≥ 1`, every point
on `S^m` is in the image of `fullAngleBox m = [0, π)^{m - 1} × [0, 2π)` under
`Geometry.Sphere.polysphericalSphere m`. -/
theorem polysphericalSphere_image_fullAngleBox {m : ℕ} (hm : 1 ≤ m) :
    Geometry.Sphere.polysphericalSphere m '' Geometry.Sphere.fullAngleBox m = Set.univ := by
  ext x
  simp only [Set.mem_image, Set.mem_univ, iff_true]
  exact Geometry.Sphere.surjective_polysphericalSphere_fullAngleBox hm x

end PolysphericalBridge

/-! ### Section 2.3: Rotations in Bicomplex Space -/

section BicomplexRotations

/-- First principal bicomplex imaginary unit `i = unit ℝ 2 0` in `Multicomplex ℝ 2`. -/
def bicomplexI : Multicomplex ℝ 2 := Multicomplex.unit ℝ 2 0

/-- Second principal bicomplex imaginary unit `j = unit ℝ 2 1` in `Multicomplex ℝ 2`. -/
def bicomplexJ : Multicomplex ℝ 2 := Multicomplex.unit ℝ 2 1

/-- Definitional unfolding of `bicomplexI`. -/
theorem bicomplexI_def : bicomplexI = Multicomplex.unit ℝ 2 0 := by rw [bicomplexI]

/-- Definitional unfolding of `bicomplexJ`. -/
theorem bicomplexJ_def : bicomplexJ = Multicomplex.unit ℝ 2 1 := by rw [bicomplexJ]

/-- Fundamental algebraic laws of the bicomplex imaginary units (`main.tex`, line 146):
`i^2 = j^2 = -1`, `ij = ji`, `(ij)^2 = 1`, and `i ≠ j`. -/
theorem bicomplex_units_laws :
    bicomplexI ^ 2 = -1 ∧ bicomplexJ ^ 2 = -1 ∧
      bicomplexI * bicomplexJ = bicomplexJ * bicomplexI ∧
      (bicomplexI * bicomplexJ) ^ 2 = 1 ∧
      bicomplexI ≠ bicomplexJ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [bicomplexI_def, Multicomplex.unit_sq]
  · rw [bicomplexJ_def, Multicomplex.unit_sq]
  · rw [bicomplexI_def, bicomplexJ_def, Multicomplex.unit_comm]
  · rw [mul_pow, bicomplexI_def, bicomplexJ_def, Multicomplex.unit_sq, Multicomplex.unit_sq]
    norm_num
  · rw [bicomplexI_def, bicomplexJ_def]
    exact (Multicomplex.unit_injective (R := ℝ) 2).ne (by decide)

/-- The four elements of `Multicomplex.standardBasis ℝ 2` correspond to `{1, i, j, ij}`
(`main.tex`, line 149). -/
theorem bicomplex_standardBasis_eq :
    Multicomplex.standardBasis ℝ 2 ∅ = 1 ∧
      Multicomplex.standardBasis ℝ 2 {0} = bicomplexI ∧
      Multicomplex.standardBasis ℝ 2 {1} = bicomplexJ ∧
      Multicomplex.standardBasis ℝ 2 {0, 1} = bicomplexI * bicomplexJ := by
  simp only [Multicomplex.standardBasis_apply, Multicomplex.prodUnit_empty,
    Multicomplex.prodUnit_singleton, bicomplexI_def, bicomplexJ_def]
  refine ⟨trivial, trivial, trivial, ?_⟩
  rw [Multicomplex.prodUnit_def, Finset.prod_pair (by decide)]

/-- Closed-form real linear combination in `{1, i, j, ij}` for every `x : Multicomplex ℝ 2`
(`main.tex`, line 155). -/
theorem bicomplex_repr_eq (x : Multicomplex ℝ 2) :
    x = algebraMap ℝ (Multicomplex ℝ 2) (Multicomplex.coord x ∅) +
        Multicomplex.coord x {0} • bicomplexI +
        Multicomplex.coord x {1} • bicomplexJ +
        Multicomplex.coord x {0, 1} • (bicomplexI * bicomplexJ) := by
  conv_lhs => rw [Multicomplex.repr_eq_sum x]
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have hp : Multicomplex.prodUnit ℝ 2 {0, 1} = bicomplexI * bicomplexJ := by
    rw [Multicomplex.prodUnit_def, Finset.prod_pair (by decide), bicomplexI_def, bicomplexJ_def]
  rw [Multicomplex.prodUnit_empty, Multicomplex.prodUnit_singleton,
    Multicomplex.prodUnit_singleton, hp, ← Algebra.algebraMap_eq_smul_one,
    ← bicomplexI_def, ← bicomplexJ_def]
  abel

/-- Product of two simple bicomplex rotations `e^{iθ} · e^{jψ}` (`main.tex`, line 169). -/
noncomputable def bicomplexRot (θ ψ : ℝ) : Multicomplex ℝ 2 :=
  Multicomplex.rotProd 2 ![θ, ψ]

/-- Definitional unfolding of `bicomplexRot`. -/
theorem bicomplexRot_def (θ ψ : ℝ) :
    bicomplexRot θ ψ = Multicomplex.rotProd 2 ![θ, ψ] := by
  rw [bicomplexRot]

/-- Exponential product factorization in the `L¹` Banach algebra `WithL1Norm 2` (`main.tex`,
lines 158, 169): `e^{iθ} · e^{jψ} = rotProd 2 ![θ, ψ]`. -/
theorem bicomplexRot_eq_exp_mul_exp (θ ψ : ℝ) :
    Multicomplex.WithL1Norm.ofMulticomplex (bicomplexRot θ ψ) =
      NormedSpace.exp (Multicomplex.WithL1Norm.ofMulticomplex (θ • bicomplexI)) *
        NormedSpace.exp (Multicomplex.WithL1Norm.ofMulticomplex (ψ • bicomplexJ)) := by
  rw [bicomplexRot_def, Multicomplex.rotProd_exp_sum, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, bicomplexI_def, bicomplexJ_def]
  have hsum : Multicomplex.WithL1Norm.ofMulticomplex
      (θ • Multicomplex.unit ℝ 2 0 + ψ • Multicomplex.unit ℝ 2 1) =
      Multicomplex.WithL1Norm.ofMulticomplex (θ • Multicomplex.unit ℝ 2 0) +
      Multicomplex.WithL1Norm.ofMulticomplex (ψ • Multicomplex.unit ℝ 2 1) := rfl
  rw [hsum]
  exact NormedSpace.exp_add_of_commute (Commute.all _ _)

/-- Explicit coordinate expansion of `bicomplexRot θ ψ` (`main.tex`, line 170):
`cos θ cos ψ + i sin θ cos ψ + j cos θ sin ψ + ij sin θ sin ψ`. -/
theorem bicomplexRot_expand (θ ψ : ℝ) :
    bicomplexRot θ ψ =
      algebraMap ℝ (Multicomplex ℝ 2) (Real.cos θ * Real.cos ψ) +
        (Real.sin θ * Real.cos ψ) • bicomplexI +
        (Real.cos θ * Real.sin ψ) • bicomplexJ +
        (Real.sin θ * Real.sin ψ) • (bicomplexI * bicomplexJ) := by
  rw [bicomplex_repr_eq (bicomplexRot θ ψ), bicomplexRot_def]
  simp only [Multicomplex.coord_rotProd]
  have hc0 : (∅ : Finset (Fin 2))ᶜ = {0, 1} := by decide
  have hc1 : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  have hc2 : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
  have hc3 : ({0, 1} : Finset (Fin 2))ᶜ = ∅ := by decide
  rw [hc0, hc1, hc2, hc3]
  simp [Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1), mul_comm (Real.sin ψ) (Real.cos θ)]

/-- Self inner product of `bicomplexRot θ ψ` equals `1` (`main.tex`, lines 183–188). -/
theorem bicomplexRot_inner_self_eq_one (θ ψ : ℝ) :
    Multicomplex.inner (bicomplexRot θ ψ) (bicomplexRot θ ψ) = 1 := by
  rw [bicomplexRot_def, ← Multicomplex.euclidNormSq_eq_inner, Multicomplex.euclidNormSq_rotProd]

/-- Every element `bicomplexRot θ ψ` lies on the unit sphere `S³` (`main.tex`, line 194). -/
theorem bicomplexRot_norm_eq_one (θ ψ : ℝ) :
    ‖Multicomplex.toEuclidean 2 (bicomplexRot θ ψ)‖ = 1 := by
  rw [bicomplexRot_def, Multicomplex.norm_toEuclidean_rotProd]

/-- Partial factorization identity (`main.tex`, line 206):
`bicomplexRot θ ψ = cos θ cos ψ + i sin θ cos ψ + j * e^{iθ} * sin ψ`. -/
theorem bicomplexRot_partial_factor (θ ψ : ℝ) :
    bicomplexRot θ ψ =
      algebraMap ℝ (Multicomplex ℝ 2) (Real.cos θ * Real.cos ψ) +
        (Real.sin θ * Real.cos ψ) • bicomplexI +
        Real.sin ψ • (bicomplexJ * Multicomplex.expUnit 2 0 θ) := by
  rw [bicomplexRot_def, Multicomplex.rotProd_eq_cos_add_sum, Fin.prod_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hIoi0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have hIio0 : Finset.Iio (0 : Fin 2) = ∅ := by decide
  have hIoi1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  have hIio1 : Finset.Iio (1 : Fin 2) = {0} := by decide
  rw [hIoi0, hIio0, hIoi1, hIio1]
  simp only [Finset.prod_singleton, Finset.prod_empty, mul_one,
    Algebra.mul_smul_comm, bicomplexI_def, bicomplexJ_def]
  abel

end BicomplexRotations

end Papers.arxiv_2212_02029
