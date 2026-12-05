module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Ponomarev, "A short note on the
   appearance of the simplest antilinear ODE in several physical contexts", arXiv:2203.07277
   (v1), https://arxiv.org/abs/2203.07277. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07277.GeneralSystems
public import Papers.arxiv_2203_07277.HomogeneousTransform
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear 1D Schrödinger Equation Reduction to the Antilinear ODE

Formalizes Section 3.1 (`subsec:cont_Schr`, `eq:Schr_eq`--`eq:W_eq`) of Dmitry Ponomarev,
"A short note on the appearance of the simplest antilinear ODE in several physical contexts"
(`arXiv:2203.07277v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_07277.schrVecU`, `schrMatrixA`, `schrVecV`, `schrMatrixB`, `schrVecW`,
  `schrCoeffC0`: Schrödinger state vectors, matrices, and antidiagonal coefficient (`eq:U_eq`--
  `eq:W_eq`).
* `Papers.arxiv_2203_07277.hasDerivAt_schrVecW`, `schr_reduces_to_antilinear`,
  `schr_reduces_to_antilinear_of_contDiffOn`: reduction to `HomogeneousTransform` (`eq:W_eq`).
* `Papers.arxiv_2203_07277.schr_recover_u_u'`, `schr_solution_unique`,
  `schr_real_reduces_to_antilinear`, `schr_sanity_nonzero`: recovery, uniqueness, and checks.

## Source correspondence

* Section 3.1 (`subsec:cont_Schr`, equations `eq:Schr_eq`--`eq:W_eq`) in
  `main.tex` (`arXiv:2203.07277v1`).

## Formalization Notes

None in Section 3.1.
-/

public section

namespace Papers.arxiv_2203_07277

open Complex Matrix MeasureTheory Set intervalIntegral
open scoped Topology

/-! ### Matrix and vector objects (`eq:Schr_U_vec_def`--`eq:W_eq`) -/

/-- Coefficient matrix `A(x)` for `U' = A U` (`eq:U_eq`). -/
noncomputable def schrMatrixA (a a' : ℝ → ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => (Real.sqrt (a x) : ℂ) | 1, 0 => -(Real.sqrt (a x) : ℂ)
    | 1, 1 => -((a' x / (2 * a x) : ℝ) : ℂ) | _, _ => 0
/-- Definitional equation for `schrMatrixA`. -/
theorem schrMatrixA_def (a a' : ℝ → ℝ) (x : ℝ) : schrMatrixA a a' x = Matrix.of fun i j ↦
    match i, j with | 0, 1 => (Real.sqrt (a x) : ℂ) | 1, 0 => -(Real.sqrt (a x) : ℂ)
                    | 1, 1 => -((a' x / (2 * a x) : ℝ) : ℂ) | _, _ => 0 := by rfl
@[simp] theorem schrMatrixA_mulVec_0 (a a' : ℝ → ℝ) (x : ℝ) (v : Fin 2 → ℂ) :
    (schrMatrixA a a' x *ᵥ v) 0 = (Real.sqrt (a x) : ℂ) * v 1 := by
  simp [schrMatrixA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
@[simp] theorem schrMatrixA_mulVec_1 (a a' : ℝ → ℝ) (x : ℝ) (v : Fin 2 → ℂ) :
    (schrMatrixA a a' x *ᵥ v) 1 =
      -(Real.sqrt (a x) : ℂ) * v 0 - ((a' x / (2 * a x) : ℝ) : ℂ) * v 1 := by
  simp [schrMatrixA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- Diagonal coefficient `b₀(x) = i a^{1/2}(x) - a'(x) / (4 a(x))` (`eq:b0_def`). -/
noncomputable def schrB0 (a a' : ℝ → ℝ) (x : ℝ) : ℂ :=
  Complex.I * (Real.sqrt (a x) : ℂ) - ((a' x / (4 * a x) : ℝ) : ℂ)
/-- Definitional equation for `schrB0`. -/
theorem schrB0_def (a a' : ℝ → ℝ) (x : ℝ) : schrB0 a a' x =
    Complex.I * (Real.sqrt (a x) : ℂ) - ((a' x / (4 * a x) : ℝ) : ℂ) := by rfl
/-- Complex conjugate of `schrB0`. -/
theorem conj_schrB0 (a a' : ℝ → ℝ) (x : ℝ) : starRingEnd ℂ (schrB0 a a' x) =
    -Complex.I * (Real.sqrt (a x) : ℂ) - ((a' x / (4 * a x) : ℝ) : ℂ) := by
  rw [schrB0_def, map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
/-- Difference `b₀(x) - conj (b₀(x)) = 2 i a^{1/2}(x)`. -/
theorem schrB0_sub_conj (a a' : ℝ → ℝ) (x : ℝ) :
    schrB0 a a' x - starRingEnd ℂ (schrB0 a a' x) = 2 * Complex.I * (Real.sqrt (a x) : ℂ) := by
  rw [conj_schrB0, schrB0_def]; ring

/-- Transformed matrix `B(x) = P A(x) P⁻¹` (`eq:V_eq`). -/
noncomputable def schrMatrixB (a a' : ℝ → ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => schrB0 a a' x | 0, 1 => Complex.I * ((a' x / (4 * a x) : ℝ) : ℂ)
    | 1, 0 => -Complex.I * ((a' x / (4 * a x) : ℝ) : ℂ) | 1, 1 => starRingEnd ℂ (schrB0 a a' x)
/-- Definitional equation for `schrMatrixB`. -/
theorem schrMatrixB_def (a a' : ℝ → ℝ) (x : ℝ) : schrMatrixB a a' x = Matrix.of fun i j ↦
    match i, j with | 0, 0 => schrB0 a a' x | 0, 1 => Complex.I * ((a' x / (4 * a x) : ℝ) : ℂ)
                    | 1, 0 => -Complex.I * ((a' x / (4 * a x) : ℝ) : ℂ)
                    | 1, 1 => starRingEnd ℂ (schrB0 a a' x) := by rfl
@[simp] theorem schrMatrixB_mulVec_0 (a a' : ℝ → ℝ) (x : ℝ) (v : Fin 2 → ℂ) :
    (schrMatrixB a a' x *ᵥ v) 0 =
      schrB0 a a' x * v 0 + Complex.I * ((a' x / (4 * a x) : ℝ) : ℂ) * v 1 := by
  simp [schrMatrixB_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
@[simp] theorem schrMatrixB_mulVec_1 (a a' : ℝ → ℝ) (x : ℝ) (v : Fin 2 → ℂ) :
    (schrMatrixB a a' x *ᵥ v) 1 = -Complex.I * ((a' x / (4 * a x) : ℝ) : ℂ) * v 0 +
      starRingEnd ℂ (schrB0 a a' x) * v 1 := by
  simp [schrMatrixB_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Diagonal-plus-antidiagonal splitting of `B(x)` (`eq:V_eq`). -/
theorem schrMatrixB_eq_diag_sub (a a' : ℝ → ℝ) (x : ℝ) :
    schrMatrixB a a' x = Matrix.diagonal ![schrB0 a a' x, starRingEnd ℂ (schrB0 a a' x)] -
      ((a' x / (4 * a x) : ℝ) : ℂ) • Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 1 => -Complex.I | 1, 0 => Complex.I | _, _ => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [schrMatrixB_def] <;> ring

/-- Skew-plus-rank-one decomposition of `A(x)` (`eq:U_eq`). -/
theorem schrMatrixA_decomp (a a' : ℝ → ℝ) (x : ℝ) : schrMatrixA a a' x =
    (Real.sqrt (a x) : ℂ) • (Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 1 => (1 : ℂ) | 1, 0 => (-1 : ℂ) | _, _ => 0) +
    ((a' x / (2 * a x) : ℝ) : ℂ) • (Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 1, 1 => (-1 : ℂ) | _, _ => 0) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [schrMatrixA_def]
/-- Conjugation identity `P A(x) P⁻¹ = B(x)` (`eq:V_eq`). -/
theorem diagTransformP_conj_schrMatrixA (a a' : ℝ → ℝ) (x : ℝ) :
    diagTransformP * schrMatrixA a a' x * diagTransformPInv = schrMatrixB a a' x := by
  rw [schrMatrixA_decomp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul]; erw [diagTransformP_conj_skew, diagTransformP_conj_e22_neg]
  ext i j; fin_cases i <;> fin_cases j <;> simp [schrMatrixB_def, schrB0_def, map_ofNat] <;> ring

/-- State vector `U(x) = (u(x), u'(x) / a^{1/2}(x))` (`eq:Schr_U_vec_def`). -/
noncomputable def schrVecU (a : ℝ → ℝ) (u u' : ℝ → ℂ) (x : ℝ) : Fin 2 → ℂ :=
  ![u x, (1 / (Real.sqrt (a x) : ℂ)) * u' x]
/-- Definitional equation for `schrVecU`. -/
theorem schrVecU_def (a : ℝ → ℝ) (u u' : ℝ → ℂ) (x : ℝ) :
    schrVecU a u u' x = ![u x, (1 / (Real.sqrt (a x) : ℂ)) * u' x] := by rfl
@[simp] theorem schrVecU_apply_0 (a : ℝ → ℝ) (u u' : ℝ → ℂ) (x : ℝ) :
    schrVecU a u u' x 0 = u x := by rfl
@[simp] theorem schrVecU_apply_1 (a : ℝ → ℝ) (u u' : ℝ → ℂ) (x : ℝ) :
    schrVecU a u u' x 1 = (1 / (Real.sqrt (a x) : ℂ)) * u' x := by rfl

/-- Transformed vector `V(x) = P U(x)` (`eq:V_eq`). -/
noncomputable def schrVecV (a : ℝ → ℝ) (u u' : ℝ → ℂ) (x : ℝ) : Fin 2 → ℂ :=
  diagTransformP *ᵥ schrVecU a u u' x
/-- Definitional equation for `schrVecV`. -/
theorem schrVecV_def (a : ℝ → ℝ) (u u' : ℝ → ℂ) (x : ℝ) :
    schrVecV a u u' x = diagTransformP *ᵥ schrVecU a u u' x := by rfl
@[simp] theorem schrVecV_apply_0 (a : ℝ → ℝ) (u u' : ℝ → ℂ) (x : ℝ) : schrVecV a u u' x 0 =
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * (Complex.I * u x + (1 / (Real.sqrt (a x) : ℂ)) * u' x) := by
  simp [schrVecV_def]
@[simp] theorem schrVecV_apply_1 (a : ℝ → ℝ) (u u' : ℝ → ℂ) (x : ℝ) : schrVecV a u u' x 1 =
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * (u x + Complex.I * ((1 / (Real.sqrt (a x) : ℂ)) * u' x)) := by
  simp [schrVecV_def]
/-- Initial value `V(0) = P U(0)` (`main.tex:470-474`). -/
theorem schrVecV_zero (a : ℝ → ℝ) (u u' : ℝ → ℂ) : schrVecV a u u' 0 =
    ((1 / Real.sqrt 2 : ℝ) : ℂ) • ![Complex.I * u 0 + u' 0 / (Real.sqrt (a 0) : ℂ),
      u 0 + Complex.I * (u' 0 / (Real.sqrt (a 0) : ℂ))] := by
  ext i; fin_cases i <;> simp [div_eq_inv_mul]

/-- Off-diagonal coupling coefficient `c₀(x)` in `W'(x) = C(x) W(x)` (`eq:W_eq`). -/
noncomputable def schrCoeffC0 (a a' : ℝ → ℝ) (x : ℝ) : ℂ :=
  Complex.I * ((a' x / (4 * a x) : ℝ) : ℂ) *
    Complex.exp (-2 * Complex.I * ∫ τ in (0 : ℝ)..x, (Real.sqrt (a τ) : ℂ))
/-- Definitional equation for `schrCoeffC0`. -/
theorem schrCoeffC0_def (a a' : ℝ → ℝ) (x : ℝ) : schrCoeffC0 a a' x =
    Complex.I * ((a' x / (4 * a x) : ℝ) : ℂ) *
      Complex.exp (-2 * Complex.I * ∫ τ in (0 : ℝ)..x, (Real.sqrt (a τ) : ℂ)) := by rfl

/-- Reduced state vector `W(x)` obtained via exponential diagonal transform (`eq:W_eq`). -/
noncomputable def schrVecW (a a' : ℝ → ℝ) (u u' : ℝ → ℂ) (x : ℝ) : Fin 2 → ℂ :=
  expDiagTransform (schrB0 a a') (starRingEnd ℂ ∘ schrB0 a a') (schrVecV a u u') x
/-- Definitional equation for `schrVecW`. -/
theorem schrVecW_def (a a' : ℝ → ℝ) (u u' : ℝ → ℂ) (x : ℝ) : schrVecW a a' u u' x =
    expDiagTransform (schrB0 a a') (starRingEnd ℂ ∘ schrB0 a a') (schrVecV a u u') x := by rfl
@[simp] theorem schrVecW_apply_0 (a a' : ℝ → ℝ) (u u' : ℝ → ℂ) (x : ℝ) : schrVecW a a' u u' x 0 =
    Complex.exp (-∫ τ in (0 : ℝ)..x, schrB0 a a' τ) * schrVecV a u u' x 0 :=
  expDiagTransform_apply_0 _ _ _ _
@[simp] theorem schrVecW_apply_1 (a a' : ℝ → ℝ) (u u' : ℝ → ℂ) (x : ℝ) : schrVecW a a' u u' x 1 =
    Complex.exp (-∫ τ in (0 : ℝ)..x, starRingEnd ℂ (schrB0 a a' τ)) * schrVecV a u u' x 1 :=
  expDiagTransform_apply_1 _ _ _ _
@[simp] theorem schrVecW_zero (a a' : ℝ → ℝ) (u u' : ℝ → ℂ) :
    schrVecW a a' u u' 0 = schrVecV a u u' 0 := by simp [schrVecW_def]

/-! ### `C¹([0, x₀])` regularity helpers and continuity -/

private theorem hasDerivWithinAt_of_contDiffOn_one {x₀ : ℝ} {a : ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 a (Icc 0 x₀)) {x : ℝ} (hx : x ∈ Icc 0 x₀) :
    HasDerivWithinAt a (derivWithin a (Icc 0 x₀) x) (Icc 0 x₀) x :=
  (ha.differentiableOn (by simp) x hx).hasDerivWithinAt
private theorem continuousOn_derivWithin_of_contDiffOn_one {x₀ : ℝ} (hx₀ : 0 < x₀) {a : ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 a (Icc 0 x₀)) : ContinuousOn (derivWithin a (Icc 0 x₀)) (Icc 0 x₀) :=
  ha.continuousOn_derivWithin (uniqueDiffOn_Icc hx₀) le_rfl

private theorem continuousOn_primitive_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 x₀)) :
    ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, g τ) (Icc 0 x₀) := by
  simpa [uIcc_of_le hx₀] using intervalIntegral.continuousOn_primitive_interval'
    ((by rwa [uIcc_of_le hx₀] : ContinuousOn g (uIcc 0 x₀)).intervalIntegrable (μ := volume))
    left_mem_uIcc

private theorem continuousOn_ofReal_div_4a {x₀ : ℝ} {a a' : ℝ → ℝ}
    (ha_pos : ∀ x ∈ Icc 0 x₀, 0 < a x)
    (ha : ContinuousOn a (Icc 0 x₀)) (ha' : ContinuousOn a' (Icc 0 x₀)) :
    ContinuousOn (fun t ↦ ((a' t / (4 * a t) : ℝ) : ℂ)) (Icc 0 x₀) :=
  Complex.continuous_ofReal.comp_continuousOn
    (ha'.div (continuousOn_const.mul ha) fun t ht ↦ mul_ne_zero (by norm_num) (ha_pos t ht).ne')

private theorem continuousOn_schrB0 {x₀ : ℝ} {a a' : ℝ → ℝ} (ha_pos : ∀ x ∈ Icc 0 x₀, 0 < a x)
    (ha : ContinuousOn a (Icc 0 x₀)) (ha' : ContinuousOn a' (Icc 0 x₀)) :
    ContinuousOn (schrB0 a a') (Icc 0 x₀) :=
  (continuousOn_const.fun_mul (Complex.continuous_ofReal.comp_continuousOn ha.sqrt)).fun_sub
    (continuousOn_ofReal_div_4a ha_pos ha ha')

/-- Continuity of `schrCoeffC0 a a'` on `[0, x₀]`. -/
theorem continuousOn_schrCoeffC0 {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {a a' : ℝ → ℝ}
    (ha_pos : ∀ x ∈ Icc 0 x₀, 0 < a x)
    (ha : ContinuousOn a (Icc 0 x₀)) (ha' : ContinuousOn a' (Icc 0 x₀)) :
    ContinuousOn (schrCoeffC0 a a') (Icc 0 x₀) :=
  (continuousOn_const.fun_mul (continuousOn_ofReal_div_4a ha_pos ha ha')).fun_mul
    (Complex.continuous_exp.comp_continuousOn (continuousOn_const.fun_mul
      (continuousOn_primitive_Icc hx₀ (Complex.continuous_ofReal.comp_continuousOn ha.sqrt))))

private theorem continuousOn_schrVecV {x₀ : ℝ} {a : ℝ → ℝ} {u u' : ℝ → ℂ}
    (ha_pos : ∀ x ∈ Icc 0 x₀, 0 < a x) (ha : ContinuousOn a (Icc 0 x₀))
    (hu : ContinuousOn u (Icc 0 x₀)) (hu' : ContinuousOn u' (Icc 0 x₀)) :
    ContinuousOn (schrVecV a u u') (Icc 0 x₀) := by
  have hu1 : ContinuousOn (fun t ↦ (1 / (Real.sqrt (a t) : ℂ)) * u' t) (Icc 0 x₀) :=
    (continuousOn_const.div (Complex.continuous_ofReal.comp_continuousOn ha.sqrt)
      fun t ht ↦ Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ha_pos t ht)).ne').mul hu'
  rw [continuousOn_pi, Fin.forall_fin_two]; refine ⟨?_, ?_⟩
  · simp only [schrVecV_apply_0]
    exact continuousOn_const.fun_mul ((continuousOn_const.fun_mul hu).fun_add hu1)
  · simp only [schrVecV_apply_1]
    exact continuousOn_const.fun_mul (hu.fun_add (continuousOn_const.fun_mul hu1))

/-- Continuity of `schrVecW a a' u u'` on `[0, x₀]`. -/
theorem continuousOn_schrVecW {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {a a' : ℝ → ℝ} {u u' : ℝ → ℂ}
    (ha_pos : ∀ x ∈ Icc 0 x₀, 0 < a x)
    (ha : ContinuousOn a (Icc 0 x₀)) (ha' : ContinuousOn a' (Icc 0 x₀))
    (hu : ContinuousOn u (Icc 0 x₀)) (hu' : ContinuousOn u' (Icc 0 x₀)) :
    ContinuousOn (schrVecW a a' u u') (Icc 0 x₀) := by
  have hB0 := continuousOn_schrB0 ha_pos ha ha'
  have hV := continuousOn_pi.mp (continuousOn_schrVecV ha_pos ha hu hu')
  rw [continuousOn_pi, Fin.forall_fin_two]; refine ⟨?_, ?_⟩
  · simp only [schrVecW_apply_0]
    exact (continuousOn_primitive_Icc hx₀ hB0).fun_neg.cexp.fun_mul (hV 0)
  · simp only [schrVecW_apply_1]
    exact (continuousOn_primitive_Icc hx₀
      (continuous_conj.comp_continuousOn hB0)).fun_neg.cexp.fun_mul (hV 1)

/-! ### ODE reduction theorems (`eq:Schr_eq` → `eq:U_eq` → `eq:V_eq` → `eq:W_eq`) -/

private theorem hasDerivAt_mulVec_const (M : Matrix (Fin 2) (Fin 2) ℂ) {F : ℝ → Fin 2 → ℂ}
    {d : Fin 2 → ℂ} {x : ℝ} (hF : HasDerivAt F d x) : HasDerivAt (fun t ↦ M *ᵥ F t) (M *ᵥ d) x := by
  rw [hasDerivAt_pi, Fin.forall_fin_two] at hF ⊢; refine ⟨?_, ?_⟩ <;>
    · simp_rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact (hF.1.const_mul (M _ 0)).add (hF.2.const_mul (M _ 1))

/-- Reduction from `u'' + a u = 0` (`eq:Schr_eq`) to `U' = A U` (`eq:U_eq`) on `(0, x₀)`. -/
theorem hasDerivAt_schrVecU {x₀ : ℝ} {a a' : ℝ → ℝ} {u u' : ℝ → ℂ}
    (ha_pos : ∀ x ∈ Icc 0 x₀, 0 < a x)
    (ha_deriv : ∀ x ∈ Icc 0 x₀, HasDerivWithinAt a (a' x) (Icc 0 x₀) x)
    (hu_deriv : ∀ x ∈ Ioo 0 x₀, HasDerivAt u (u' x) x)
    (hu'_deriv : ∀ x ∈ Ioo 0 x₀, HasDerivAt u' (-((a x : ℝ) : ℂ) * u x) x)
    {x : ℝ} (hx : x ∈ Ioo 0 x₀) :
    HasDerivAt (schrVecU a u u') (schrMatrixA a a' x *ᵥ schrVecU a u u' x) x := by
  have ha_x := ha_pos x (Ioo_subset_Icc_self hx)
  have hs : (Real.sqrt (a x) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ha_x).ne'
  have hsq : (Real.sqrt (a x) : ℂ) ^ 2 = (a x : ℂ) := by norm_cast; exact Real.sq_sqrt ha_x.le
  rw [hasDerivAt_pi, Fin.forall_fin_two]
  refine ⟨(hu_deriv x hx).congr_deriv (by simp; field_simp [hs]),
    (((hasDerivAt_const x (1 : ℂ)).fun_div (((Real.hasDerivAt_sqrt ha_x.ne').comp x
      ((ha_deriv x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))).ofReal_comp)
      hs).mul (hu'_deriv x hx)).congr_deriv ?_⟩
  dsimp; simp only [schrMatrixA_mulVec_1, schrVecU_apply_0, schrVecU_apply_1]
  push_cast; field_simp [hs, ha_x.ne']; rw [← hsq]; ring

/-- Reduction from `eq:Schr_eq` to `V' = B V` (`eq:V_eq`) on `(0, x₀)`. -/
theorem hasDerivAt_schrVecV {x₀ : ℝ} {a a' : ℝ → ℝ} {u u' : ℝ → ℂ}
    (ha_pos : ∀ x ∈ Icc 0 x₀, 0 < a x)
    (ha_deriv : ∀ x ∈ Icc 0 x₀, HasDerivWithinAt a (a' x) (Icc 0 x₀) x)
    (hu_deriv : ∀ x ∈ Ioo 0 x₀, HasDerivAt u (u' x) x)
    (hu'_deriv : ∀ x ∈ Ioo 0 x₀, HasDerivAt u' (-((a x : ℝ) : ℂ) * u x) x)
    {x : ℝ} (hx : x ∈ Ioo 0 x₀) :
    HasDerivAt (schrVecV a u u') (schrMatrixB a a' x *ᵥ schrVecV a u u' x) x := by
  refine (hasDerivAt_mulVec_const diagTransformP
    (hasDerivAt_schrVecU ha_pos ha_deriv hu_deriv hu'_deriv hx)).congr_deriv ?_
  rw [Matrix.mulVec_mulVec, show diagTransformP * schrMatrixA a a' x =
      schrMatrixB a a' x * diagTransformP by rw [← Matrix.mul_one (diagTransformP * _),
      ← diagTransformPInv_mul, ← Matrix.mul_assoc, diagTransformP_conj_schrMatrixA],
    ← Matrix.mulVec_mulVec, schrVecV_def]

/-- Reduction of `eq:Schr_eq` to `W' = antidiagMatrix c₀ W` within `[0, x₀]` (`eq:W_eq`). -/
theorem hasDerivWithinAt_schrVecW {x₀ : ℝ} (hx₀ : 0 < x₀) {a a' : ℝ → ℝ} {u u' : ℝ → ℂ}
    (ha_pos : ∀ x ∈ Icc 0 x₀, 0 < a x) (ha' : ContinuousOn a' (Icc 0 x₀))
    (ha_deriv : ∀ x ∈ Icc 0 x₀, HasDerivWithinAt a (a' x) (Icc 0 x₀) x)
    (hu_cont : ContinuousOn u (Icc 0 x₀)) (hu'_cont : ContinuousOn u' (Icc 0 x₀))
    (hu_deriv : ∀ x ∈ Ioo 0 x₀, HasDerivAt u (u' x) x)
    (hu'_deriv : ∀ x ∈ Ioo 0 x₀, HasDerivAt u' (-((a x : ℝ) : ℂ) * u x) x) {x : ℝ}
    (hx : x ∈ Icc 0 x₀) : HasDerivWithinAt (schrVecW a a' u u')
      (antidiagMatrix (schrCoeffC0 a a') x *ᵥ schrVecW a a' u u' x) (Icc 0 x₀) x := by
  have ha : ContinuousOn a (Icc 0 x₀) := fun t ht ↦ (ha_deriv t ht).continuousWithinAt
  have hB0 := continuousOn_schrB0 ha_pos ha ha'; have hcB0 := continuous_conj.comp_continuousOn hB0
  have hVc := continuousOn_schrVecV ha_pos ha hu_cont hu'_cont
  let r : ℝ → ℂ := fun t ↦ Complex.I * ((a' t / (4 * a t) : ℝ) : ℂ); let s : ℝ → ℂ := fun t ↦ -r t
  have hBVc : ContinuousOn (fun t ↦ schrMatrixB a a' t *ᵥ schrVecV a u u' t) (Icc 0 x₀) := by
    have hd := continuousOn_ofReal_div_4a ha_pos ha ha'
    have hVc' := continuousOn_pi.mp hVc; rw [continuousOn_pi, Fin.forall_fin_two]; refine ⟨?_, ?_⟩
    · simp only [schrMatrixB_mulVec_0]
      exact (hB0.fun_mul (hVc' 0)).fun_add ((continuousOn_const.fun_mul hd).fun_mul (hVc' 1))
    · simp only [schrMatrixB_mulVec_1]
      exact ((continuousOn_const.fun_mul hd).fun_mul (hVc' 0)).fun_add (hcB0.fun_mul (hVc' 1))
  have hV_deriv : ∀ t ∈ Icc 0 x₀, HasDerivWithinAt (schrVecV a u u')
      (pqrsMatrix (schrB0 a a') (starRingEnd ℂ ∘ schrB0 a a') r s t *ᵥ schrVecV a u u' t)
      (Icc 0 x₀) t := fun t ht ↦ by
    rw [show pqrsMatrix (schrB0 a a') (starRingEnd ℂ ∘ schrB0 a a') r s t = schrMatrixB a a' t by
      ext i j; fin_cases i <;> fin_cases j <;> simp [schrMatrixB_def, r, s]]
    exact hasDerivWithinAt_Icc_of_continuousOn_hasDerivAt_Ioo hx₀ hVc hBVc
      (fun t ht ↦ hasDerivAt_schrVecV ha_pos ha_deriv hu_deriv hu'_deriv ht) ht
  have hs_cond : ∀ t ∈ Icc 0 x₀, s t = starRingEnd ℂ (r t) * Complex.exp (-2 * ((∫ τ in (0 : ℝ)..t,
      (schrB0 a a' τ - (starRingEnd ℂ ∘ schrB0 a a') τ)).re : ℂ)) := fun t ht ↦
    (weak_antidiag_cond_of_eq_conj
      ((hB0.fun_sub hcB0).mono (uIcc_subset_Icc ⟨le_rfl, hx₀.le⟩ ht)).intervalIntegrable
      fun _ _ ↦ (Complex.conj_conj _).symm).mpr
      (by dsimp [r, s]; rw [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul])
  have hc0 : r x * Complex.exp (-∫ τ in (0 : ℝ)..x,
      (schrB0 a a' τ - starRingEnd ℂ (schrB0 a a' τ))) = schrCoeffC0 a a' x := by
    dsimp [r]; rw [schrCoeffC0_def]; simp_rw [schrB0_sub_conj, intervalIntegral.integral_const_mul]
    congr 2; ring
  refine (hasDerivWithinAt_expDiagTransform_of_weak_cond hx₀ hB0 hcB0 hs_cond
    hV_deriv hx).congr_deriv ?_
  ext i; fin_cases i <;> simp [schrVecW_def, hc0]

/-- Reduction of `eq:Schr_eq` to `W' = antidiagMatrix c₀ W` on `(0, x₀)` (`eq:W_eq`). -/
theorem hasDerivAt_schrVecW {x₀ : ℝ} {a a' : ℝ → ℝ} {u u' : ℝ → ℂ}
    (ha_pos : ∀ x ∈ Icc 0 x₀, 0 < a x) (ha' : ContinuousOn a' (Icc 0 x₀))
    (ha_deriv : ∀ x ∈ Icc 0 x₀, HasDerivWithinAt a (a' x) (Icc 0 x₀) x)
    (hu_cont : ContinuousOn u (Icc 0 x₀)) (hu'_cont : ContinuousOn u' (Icc 0 x₀))
    (hu_deriv : ∀ x ∈ Ioo 0 x₀, HasDerivAt u (u' x) x)
    (hu'_deriv : ∀ x ∈ Ioo 0 x₀, HasDerivAt u' (-((a x : ℝ) : ℂ) * u x) x) {x : ℝ}
    (hx : x ∈ Ioo 0 x₀) : HasDerivAt (schrVecW a a' u u')
      (antidiagMatrix (schrCoeffC0 a a') x *ᵥ schrVecW a a' u u' x) x :=
  (hasDerivWithinAt_schrVecW (hx.1.trans hx.2) ha_pos ha' ha_deriv hu_cont hu'_cont
    hu_deriv hu'_deriv (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

/-- Full reduction of `eq:Schr_eq` to `HomogeneousTransform`: fundamental matrix and decoupled
scalar antilinear ODEs for `ZPlusHom` and `ZMinusHom`. -/
theorem schr_reduces_to_antilinear {x₀ : ℝ} (hx₀ : 0 < x₀) {a a' : ℝ → ℝ} {u u' : ℝ → ℂ}
    (ha_pos : ∀ x ∈ Icc 0 x₀, 0 < a x) (ha' : ContinuousOn a' (Icc 0 x₀))
    (ha_deriv : ∀ x ∈ Icc 0 x₀, HasDerivWithinAt a (a' x) (Icc 0 x₀) x)
    (hu_cont : ContinuousOn u (Icc 0 x₀)) (hu'_cont : ContinuousOn u' (Icc 0 x₀))
    (hu_deriv : ∀ x ∈ Ioo 0 x₀, HasDerivAt u (u' x) x)
    (hu'_deriv : ∀ x ∈ Ioo 0 x₀, HasDerivAt u' (-((a x : ℝ) : ℂ) * u x) x) :
    let c₀ := schrCoeffC0 a a'; let V₀ := schrVecV a u u' 0
    (∀ x ∈ Icc 0 x₀, schrVecW a a' u u' x = homFundamentalMatrix c₀ x *ᵥ V₀) ∧
    schrVecW a a' u u' 0 = V₀ ∧
    (∀ x ∈ Icc 0 x₀, schrVecW a a' u u' x 0 = ((ZPlusHom c₀ x + ZMinusHom c₀ x) / 2) * V₀ 0 +
      ((ZPlusHom c₀ x - ZMinusHom c₀ x) / 2) * V₀ 1) ∧
    (∀ x ∈ Icc 0 x₀, schrVecW a a' u u' x 1 =
      starRingEnd ℂ ((ZPlusHom c₀ x - ZMinusHom c₀ x) / 2) * V₀ 0 +
        starRingEnd ℂ ((ZPlusHom c₀ x + ZMinusHom c₀ x) / 2) * V₀ 1) ∧
    ZPlusHom c₀ 0 = 1 ∧ ZMinusHom c₀ 0 = 1 ∧
    (∀ x ∈ Ioo 0 x₀, HasDerivAt (ZPlusHom c₀) (c₀ x * starRingEnd ℂ (ZPlusHom c₀ x)) x) ∧
    (∀ x ∈ Ioo 0 x₀, HasDerivAt (ZMinusHom c₀) (-c₀ x * starRingEnd ℂ (ZMinusHom c₀ x)) x) := by
  intro c₀ V₀
  have ha : ContinuousOn a (Icc 0 x₀) := fun t ht ↦ (ha_deriv t ht).continuousWithinAt
  have hc₀ := continuousOn_schrCoeffC0 hx₀.le ha_pos ha ha'
  have hW : ∀ x ∈ Icc 0 x₀, schrVecW a a' u u' x = homFundamentalMatrix c₀ x *ᵥ V₀ := fun x hx ↦ by
    simpa [schrVecW_zero] using eqOn_homFundamentalMatrix_of_antidiag_hom hx₀ hc₀
      (continuousOn_schrVecW hx₀.le ha_pos ha ha' hu_cont hu'_cont)
      (fun _ hx ↦ hasDerivAt_schrVecW ha_pos ha' ha_deriv hu_cont hu'_cont hu_deriv hu'_deriv hx) hx
  refine ⟨hW, schrVecW_zero _ _ _ _, fun x hx ↦ ?_, fun x hx ↦ ?_, ZPlusHom_at_zero _,
    ZMinusHom_at_zero _, fun _ hx ↦ hasDerivAt_ZPlusHom hc₀ hx,
    fun _ hx ↦ hasDerivAt_ZMinusHom hc₀ hx⟩
  · rw [hW x hx, homFundamentalMatrix_mulVec_0, ZPlusHom_def, ZMinusHom_def]; ring
  · rw [hW x hx, homFundamentalMatrix_eq_conj]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ZPlusHom_def, ZMinusHom_def]

/-- Literal `a ∈ C¹([0, x₀])` specialization of `schr_reduces_to_antilinear`. -/
theorem schr_reduces_to_antilinear_of_contDiffOn {x₀ : ℝ} (hx₀ : 0 < x₀) {a : ℝ → ℝ}
    {u u' : ℝ → ℂ} (ha_pos : ∀ x ∈ Icc 0 x₀, 0 < a x) (ha : ContDiffOn ℝ 1 a (Icc 0 x₀))
    (hu_cont : ContinuousOn u (Icc 0 x₀)) (hu'_cont : ContinuousOn u' (Icc 0 x₀))
    (hu_deriv : ∀ x ∈ Ioo 0 x₀, HasDerivAt u (u' x) x)
    (hu'_deriv : ∀ x ∈ Ioo 0 x₀, HasDerivAt u' (-((a x : ℝ) : ℂ) * u x) x) :
    EqOn (schrVecW a (derivWithin a (Icc 0 x₀)) u u')
      (fun x ↦ homFundamentalMatrix (schrCoeffC0 a (derivWithin a (Icc 0 x₀))) x *ᵥ
        schrVecV a u u' 0) (Icc 0 x₀) :=
  (schr_reduces_to_antilinear hx₀ ha_pos (continuousOn_derivWithin_of_contDiffOn_one hx₀ ha)
    (fun _ hx ↦ hasDerivWithinAt_of_contDiffOn_one ha hx) hu_cont hu'_cont hu_deriv hu'_deriv).1

/-! ### Inverse recovery, uniqueness, and real-valued specialization -/

/-- Exact recovery of `U(x)` from `W(x)` via inverse exponential factor and `P⁻¹`. -/
theorem schrVecU_recover (a a' : ℝ → ℝ) (u u' : ℝ → ℂ) (x : ℝ) : schrVecU a u u' x =
    diagTransformPInv *ᵥ ![Complex.exp (∫ τ in (0 : ℝ)..x, schrB0 a a' τ) * schrVecW a a' u u' x 0,
      Complex.exp (∫ τ in (0 : ℝ)..x, starRingEnd ℂ (schrB0 a a' τ)) *
        schrVecW a a' u u' x 1] := by
  rw [show (![_, _] : Fin 2 → ℂ) = schrVecV a u u' x from by
    ext i; fin_cases i <;> simp [← mul_assoc, ← Complex.exp_add],
    schrVecV_def, Matrix.mulVec_mulVec, diagTransformPInv_mul, one_mulVec]

/-- Recovery of `u(x)` and `u'(x)` from `schrVecW a a' u u' x`. -/
theorem schr_recover_u_u' (a a' : ℝ → ℝ) (u u' : ℝ → ℂ) {x : ℝ} (hax : 0 < a x) :
    let Vrec : Fin 2 → ℂ :=
      ![Complex.exp (∫ τ in (0 : ℝ)..x, schrB0 a a' τ) * schrVecW a a' u u' x 0,
        Complex.exp (∫ τ in (0 : ℝ)..x, starRingEnd ℂ (schrB0 a a' τ)) * schrVecW a a' u u' x 1]
    u x = (diagTransformPInv *ᵥ Vrec) 0 ∧
      u' x = (Real.sqrt (a x) : ℂ) * (diagTransformPInv *ᵥ Vrec) 1 := by
  have hU := schrVecU_recover a a' u u' x
  have hs : (Real.sqrt (a x) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hax).ne'
  refine ⟨by simpa [schrVecU_apply_0] using congrFun hU 0, ?_⟩
  have h1 := congrFun hU 1; simp only [schrVecU_apply_1] at h1; rw [← h1]; field_simp [hs]

/-- Uniqueness of solutions `(u, u')` to the linear Schrödinger IVP on `[0, x₀]`. -/
theorem schr_solution_unique {x₀ : ℝ} (hx₀ : 0 < x₀) {a a' : ℝ → ℝ}
    (ha_pos : ∀ x ∈ Icc 0 x₀, 0 < a x) (ha' : ContinuousOn a' (Icc 0 x₀))
    (ha_deriv : ∀ x ∈ Icc 0 x₀, HasDerivWithinAt a (a' x) (Icc 0 x₀) x) {u₁ u₁' u₂ u₂' : ℝ → ℂ}
    (hu₁c : ContinuousOn u₁ (Icc 0 x₀)) (hu₁'c : ContinuousOn u₁' (Icc 0 x₀))
    (hu₂c : ContinuousOn u₂ (Icc 0 x₀)) (hu₂'c : ContinuousOn u₂' (Icc 0 x₀))
    (hu₁d : ∀ x ∈ Ioo 0 x₀, HasDerivAt u₁ (u₁' x) x)
    (hu₁'d : ∀ x ∈ Ioo 0 x₀, HasDerivAt u₁' (-((a x : ℝ) : ℂ) * u₁ x) x)
    (hu₂d : ∀ x ∈ Ioo 0 x₀, HasDerivAt u₂ (u₂' x) x)
    (hu₂'d : ∀ x ∈ Ioo 0 x₀, HasDerivAt u₂' (-((a x : ℝ) : ℂ) * u₂ x) x)
    (h0 : u₁ 0 = u₂ 0) (h0' : u₁' 0 = u₂' 0) : EqOn u₁ u₂ (Icc 0 x₀) ∧ EqOn u₁' u₂' (Icc 0 x₀) := by
  have hW₁ := (schr_reduces_to_antilinear hx₀ ha_pos ha' ha_deriv hu₁c hu₁'c hu₁d hu₁'d).1
  have hW₂ := (schr_reduces_to_antilinear hx₀ ha_pos ha' ha_deriv hu₂c hu₂'c hu₂d hu₂'d).1
  have hV0 : schrVecV a u₁ u₁' 0 = schrVecV a u₂ u₂' 0 := by ext i; fin_cases i <;> simp [h0, h0']
  have hU (x) (hx : x ∈ Icc 0 x₀) : schrVecU a u₁ u₁' x = schrVecU a u₂ u₂' x := by
    rw [schrVecU_recover a a' u₁ u₁' x, schrVecU_recover a a' u₂ u₂' x, hW₁ x hx, hW₂ x hx, hV0]
  refine ⟨fun x hx ↦ congrFun (hU x hx) 0, fun x hx ↦ ?_⟩
  have hs : (Real.sqrt (a x) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (ha_pos x hx)).ne'
  exact mul_left_cancel₀ (one_div_ne_zero hs)
    (by simpa [schrVecU_apply_1] using congrFun (hU x hx) 1)

/-- Conjugate symmetry `W₁(x) = i conj (W₀(x))` for real-valued `u, u'`. -/
theorem schrVecW_real_symm (a a' : ℝ → ℝ) (u u' : ℝ → ℝ) (x : ℝ) :
    schrVecW a a' (fun t ↦ (u t : ℂ)) (fun t ↦ (u' t : ℂ)) x 1 =
      Complex.I * starRingEnd ℂ (schrVecW a a' (fun t ↦ (u t : ℂ)) (fun t ↦ (u' t : ℂ)) x 0) := by
  simp only [schrVecW_apply_0, schrVecW_apply_1, schrVecV_apply_0, schrVecV_apply_1, map_mul,
    ← Complex.exp_conj, map_neg, intervalIntegral.intervalIntegral_conj, map_add, Complex.conj_I,
    Complex.conj_ofReal, map_div₀, map_one]; ring_nf; simp [Complex.I_sq]

/-- Real-valued Schrödinger reduction and recovery of `u(x)` and `u'(x)` from `W₀(x)`. -/
theorem schr_real_reduces_to_antilinear {x₀ : ℝ} (hx₀ : 0 < x₀) {a a' u u' : ℝ → ℝ}
    (ha_pos : ∀ x ∈ Icc 0 x₀, 0 < a x) (ha' : ContinuousOn a' (Icc 0 x₀))
    (ha_deriv : ∀ x ∈ Icc 0 x₀, HasDerivWithinAt a (a' x) (Icc 0 x₀) x)
    (hu_cont : ContinuousOn u (Icc 0 x₀)) (hu'_cont : ContinuousOn u' (Icc 0 x₀))
    (hu_deriv : ∀ x ∈ Ioo 0 x₀, HasDerivAt u (u' x) x)
    (hu'_deriv : ∀ x ∈ Ioo 0 x₀, HasDerivAt u' (-a x * u x) x) :
    let uC : ℝ → ℂ := fun t ↦ (u t : ℂ); let u'C : ℝ → ℂ := fun t ↦ (u' t : ℂ)
    (∀ x ∈ Icc 0 x₀,
      schrVecW a a' uC u'C x = homFundamentalMatrix (schrCoeffC0 a a') x *ᵥ schrVecV a uC u'C 0) ∧
    (∀ x ∈ Icc 0 x₀, u x = Real.sqrt 2 *
      (Complex.exp (∫ τ in (0 : ℝ)..x, schrB0 a a' τ) * schrVecW a a' uC u'C x 0).im) ∧
    (∀ x ∈ Icc 0 x₀, u' x = Real.sqrt 2 * Real.sqrt (a x) *
      (Complex.exp (∫ τ in (0 : ℝ)..x, schrB0 a a' τ) * schrVecW a a' uC u'C x 0).re) := by
  intro uC u'C
  have hW := (schr_reduces_to_antilinear hx₀ ha_pos ha' ha_deriv
    (Complex.continuous_ofReal.comp_continuousOn hu_cont)
    (Complex.continuous_ofReal.comp_continuousOn hu'_cont)
    (fun x hx ↦ (hu_deriv x hx).ofReal_comp)
    (fun x hx ↦ ((hu'_deriv x hx).ofReal_comp).congr_deriv (by dsimp [uC]; push_cast; ring))).1
  have hsqrt2 : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨hW, fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;>
    · simp only [schrVecW_apply_0, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
        one_mul, schrVecV_apply_0, uC, u'C]
      norm_cast; simp [Complex.mul_im, Complex.add_im, Complex.mul_re, Complex.add_re]
      field_simp [hsqrt2, (Real.sqrt_pos.mpr (ha_pos x hx)).ne']; rw [Real.sq_sqrt (by norm_num)]

/-! ### Nonconstant explicit sanity check on `[0, 1]` -/

/-- Explicit nonconstant solution `u(x) = 2 - x²` with `a(x) = 2 / (2 - x²)` on `[0, 1]`. -/
theorem schr_sanity_nonzero :
    let x₀ : ℝ := 1; let a : ℝ → ℝ := fun x ↦ 2 / (2 - x ^ 2)
    let a' : ℝ → ℝ := fun x ↦ 4 * x / (2 - x ^ 2) ^ 2
    let u : ℝ → ℂ := fun x ↦ ((2 - x ^ 2 : ℝ) : ℂ); let u' : ℝ → ℂ := fun x ↦ ((-2 * x : ℝ) : ℂ)
    (∀ x ∈ Icc 0 x₀, 0 < a x) ∧ (∀ x ∈ Icc 0 x₀, schrVecW a a' u u' x =
      homFundamentalMatrix (schrCoeffC0 a a') x *ᵥ schrVecV a u u' 0) ∧
    schrVecW a a' u u' 0 ≠ 0 ∧ schrCoeffC0 a a' (1 / 2) ≠ 0 ∧
    ¬ (∀ x ∈ Icc 0 x₀, schrVecW a a' u u' x = schrVecW a a' u u' 0) := by
  intro x₀ a a' u u'
  have hden : ∀ x ∈ Icc 0 x₀, 0 < 2 - x ^ 2 := fun x hx ↦ by nlinarith [hx.1, hx.2]
  have ha_pos : ∀ x ∈ Icc 0 x₀, 0 < a x := fun x hx ↦ div_pos (by norm_num) (hden x hx)
  have ha_deriv : ∀ x ∈ Icc 0 x₀, HasDerivWithinAt a (a' x) (Icc 0 x₀) x := fun x hx ↦
    (((hasDerivAt_const x (2 : ℝ)).fun_div ((hasDerivAt_const x 2).fun_sub (hasDerivAt_pow 2 x))
      (hden x hx).ne').congr_deriv (by simp [a']; ring)).hasDerivWithinAt
  have ha' : ContinuousOn a' (Icc 0 x₀) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ pow_ne_zero 2 (hden x hx).ne'
  have hu_d : ∀ x ∈ Ioo 0 x₀, HasDerivAt u (u' x) x := fun x _ ↦
    ((hasDerivAt_const x 2).fun_sub (hasDerivAt_pow 2 x)).congr_deriv (by ring) |>.ofReal_comp
  have hu'_d : ∀ x ∈ Ioo 0 x₀, HasDerivAt u' (-((a x : ℝ) : ℂ) * u x) x := fun x hx ↦
    (((hasDerivAt_id x).const_mul (-2 : ℝ)).ofReal_comp).congr_deriv (by
      have : (2 - (x : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (hden x (Ioo_subset_Icc_self hx)).ne'
      simp only [a, u]; push_cast; field_simp [this])
  have hW := (schr_reduces_to_antilinear (by norm_num : 0 < x₀)
    ha_pos ha' ha_deriv (by fun_prop) (by fun_prop) hu_d hu'_d).1
  have hW0_1 : schrVecW a a' u u' 0 1 ≠ 0 := by rw [schrVecW_zero, schrVecV_apply_1]; simp [u, u']
  have hc0_half : schrCoeffC0 a a' (1 / 2) ≠ 0 := by
    rw [schrCoeffC0_def]
    exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (by norm_num [a, a'])) (Complex.exp_ne_zero _)
  refine ⟨ha_pos, hW, fun h0 ↦ hW0_1 (congrFun h0 1), hc0_half, fun hconst ↦ ?_⟩
  have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 x₀ := by norm_num [x₀]
  have h0_coord := congrFun ((hasDerivAt_schrVecW ha_pos ha' ha_deriv (by fun_prop) (by fun_prop)
    hu_d hu'_d hhalf).unique ((hasDerivAt_const (1 / 2 : ℝ)
      (schrVecW a a' u u' 0)).congr_of_eventuallyEq (Filter.Eventually.mono
        (Ioo_mem_nhds hhalf.1 hhalf.2) fun t ht ↦ hconst t (Ioo_subset_Icc_self ht)))) 0
  rw [antidiagMatrix_mulVec_0, hconst _ (Ioo_subset_Icc_self hhalf), Pi.zero_apply] at h0_coord
  exact (mul_ne_zero hc0_half hW0_1) h0_coord

end Papers.arxiv_2203_07277
