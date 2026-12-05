module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tere M-Seara, Mercè Ollé, Óscar Rodríguez,
   Jaume Soler, "Generalised analytical results on $n$-ejection-collision orbits in the RTBP.
   Analysis of bifurcations", arXiv:2203.02950, https://arxiv.org/abs/2203.02950, DOI:
   https://doi.org/10.1007/s00332-022-09873-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02950.ScaledPerturbation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Unperturbed Synodic Two-Body System and Closed-Form Ejection Orbits

Formalizes phase-space planar rotations, the unperturbed synodic Levi-Civita two-body vector field
$\bm{\mathcal{F}}_0$, the closed-form sidereal-to-synodic general flow, and the unperturbed
ejection family $\bm{\mathcal{U}}_0^e(\theta_0, \hat{\mathcal{T}})$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2203_02950.phaseRot`, `Papers.arxiv_2203_02950.phaseRotMat`.
- `Papers.arxiv_2203_02950.unpertF0`, `Papers.arxiv_2203_02950.unpertF0_phaseRot`.
- `Papers.arxiv_2203_02950.siderealInit`, `Papers.arxiv_2203_02950.siderealFreq`,
  `Papers.arxiv_2203_02950.siderealFlow`, `Papers.arxiv_2203_02950.siderealRotTime`,
  `Papers.arxiv_2203_02950.synodicGeneralFlow`,
  `Papers.arxiv_2203_02950.hasDerivAt_synodicGeneralFlow`.
- `Papers.arxiv_2203_02950.ejectionRotHalf`, `Papers.arxiv_2203_02950.unpertEjection`,
  `Papers.arxiv_2203_02950.hasDerivAt_unpertEjection`,
  `Papers.arxiv_2203_02950.unpertEjection_eq_phaseRot`,
  `Papers.arxiv_2203_02950.unpertEjection_norm_sq`,
  `Papers.arxiv_2203_02950.unpertEjection_modifiedAngularMomentum_zero`.

## Source correspondence

From `main.tex` (`arXiv:2203.02950v1`):
- Section 7 (`main.tex:1132–1363`): equations `\eqref{eq:F01}`, `\eqref{eq:u0sys}`, `\eqref{ic}`,
  `\eqref{eq:KeplerNou}`–`\eqref{eq:tempsRotacio}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_02950

open scoped Matrix

noncomputable section

/-! ### 1. Phase-space rotations and symmetries -/

/-- Simultaneous planar rotation by `θ` on position `(z 0, z 1)` and velocity `(z 2, z 3)`. -/
@[expose] def phaseRot (θ : ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![z 0 * Real.cos θ - z 1 * Real.sin θ, z 0 * Real.sin θ + z 1 * Real.cos θ,
    z 2 * Real.cos θ - z 3 * Real.sin θ, z 2 * Real.sin θ + z 3 * Real.cos θ]

theorem phaseRot_def (θ : ℝ) (z : Fin 4 → ℝ) : phaseRot θ z =
    ![z 0 * Real.cos θ - z 1 * Real.sin θ, z 0 * Real.sin θ + z 1 * Real.cos θ,
      z 2 * Real.cos θ - z 3 * Real.sin θ, z 2 * Real.sin θ + z 3 * Real.cos θ] := rfl
@[simp, grind =] theorem phaseRot_apply_zero (θ : ℝ) (z : Fin 4 → ℝ) :
    phaseRot θ z 0 = z 0 * Real.cos θ - z 1 * Real.sin θ := rfl
@[simp, grind =] theorem phaseRot_apply_one (θ : ℝ) (z : Fin 4 → ℝ) :
    phaseRot θ z 1 = z 0 * Real.sin θ + z 1 * Real.cos θ := rfl
@[simp, grind =] theorem phaseRot_apply_two (θ : ℝ) (z : Fin 4 → ℝ) :
    phaseRot θ z 2 = z 2 * Real.cos θ - z 3 * Real.sin θ := rfl
@[simp, grind =] theorem phaseRot_apply_three (θ : ℝ) (z : Fin 4 → ℝ) :
    phaseRot θ z 3 = z 2 * Real.sin θ + z 3 * Real.cos θ := rfl

@[simp] theorem phaseRot_zero (z : Fin 4 → ℝ) : phaseRot 0 z = z := by
  ext i; fin_cases i <;> simp [phaseRot]

theorem phaseRot_add (θ₁ θ₂ : ℝ) (z : Fin 4 → ℝ) :
    phaseRot (θ₁ + θ₂) z = phaseRot θ₁ (phaseRot θ₂ z) := by
  ext i; fin_cases i <;> simp [phaseRot, Real.cos_add, Real.sin_add] <;> ring

@[simp] theorem phaseRot_neg_cancel (θ : ℝ) (z : Fin 4 → ℝ) :
    phaseRot (-θ) (phaseRot θ z) = z := by
  rw [← phaseRot_add, neg_add_cancel, phaseRot_zero]

@[simp] theorem phaseRot_cancel_neg (θ : ℝ) (z : Fin 4 → ℝ) :
    phaseRot θ (phaseRot (-θ) z) = z := by
  rw [← phaseRot_add, add_neg_cancel, phaseRot_zero]

theorem phaseRot_add_vec (θ : ℝ) (z₁ z₂ : Fin 4 → ℝ) :
    phaseRot θ (z₁ + z₂) = phaseRot θ z₁ + phaseRot θ z₂ := by
  ext i; fin_cases i <;> simp [phaseRot] <;> ring

theorem phaseRot_sub_vec (θ : ℝ) (z₁ z₂ : Fin 4 → ℝ) :
    phaseRot θ (z₁ - z₂) = phaseRot θ z₁ - phaseRot θ z₂ := by
  ext i; fin_cases i <;> simp [phaseRot] <;> ring

@[simp] theorem phaseRot_zero_vec (θ : ℝ) : phaseRot θ 0 = 0 := by
  ext i; fin_cases i <;> simp [phaseRot]

theorem phaseRot_smul (θ c : ℝ) (z : Fin 4 → ℝ) :
    phaseRot θ (c • z) = c • phaseRot θ z := by
  ext i; fin_cases i <;> simp [phaseRot] <;> ring

theorem phaseRot_sq_zero_add_one (θ : ℝ) (z : Fin 4 → ℝ) :
    (phaseRot θ z 0) ^ 2 + (phaseRot θ z 1) ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
  calc (z 0 * Real.cos θ - z 1 * Real.sin θ) ^ 2 + (z 0 * Real.sin θ + z 1 * Real.cos θ) ^ 2
      = ((z 0) ^ 2 + (z 1) ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = (z 0) ^ 2 + (z 1) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

theorem phaseRot_sq_two_add_three (θ : ℝ) (z : Fin 4 → ℝ) :
    (phaseRot θ z 2) ^ 2 + (phaseRot θ z 3) ^ 2 = (z 2) ^ 2 + (z 3) ^ 2 := by
  calc (z 2 * Real.cos θ - z 3 * Real.sin θ) ^ 2 + (z 2 * Real.sin θ + z 3 * Real.cos θ) ^ 2
      = ((z 2) ^ 2 + (z 3) ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = (z 2) ^ 2 + (z 3) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

private lemma rot2_angle_lip (a b θ₁ θ₂ : ℝ) :
    |(a * Real.cos θ₁ - b * Real.sin θ₁) - (a * Real.cos θ₂ - b * Real.sin θ₂)| +
      |(a * Real.sin θ₁ + b * Real.cos θ₁) - (a * Real.sin θ₂ + b * Real.cos θ₂)| ≤
      2 * (|a| + |b|) * |θ₁ - θ₂| := by
  have hc := Real.abs_cos_sub_cos_le θ₁ θ₂
  have hs := Real.abs_sin_sub_sin_le θ₁ θ₂
  have h1 : |(a * Real.cos θ₁ - b * Real.sin θ₁) - (a * Real.cos θ₂ - b * Real.sin θ₂)| ≤
      (|a| + |b|) * |θ₁ - θ₂| := by
    rw [show (a * Real.cos θ₁ - b * Real.sin θ₁) - (a * Real.cos θ₂ - b * Real.sin θ₂) =
      a * (Real.cos θ₁ - Real.cos θ₂) - b * (Real.sin θ₁ - Real.sin θ₂) by ring]
    exact (abs_sub _ _).trans <| by
      rw [abs_mul, abs_mul]
      nlinarith [mul_le_mul_of_nonneg_left hc (abs_nonneg a),
        mul_le_mul_of_nonneg_left hs (abs_nonneg b)]
  have h2 : |(a * Real.sin θ₁ + b * Real.cos θ₁) - (a * Real.sin θ₂ + b * Real.cos θ₂)| ≤
      (|a| + |b|) * |θ₁ - θ₂| := by
    rw [show (a * Real.sin θ₁ + b * Real.cos θ₁) - (a * Real.sin θ₂ + b * Real.cos θ₂) =
      a * (Real.sin θ₁ - Real.sin θ₂) + b * (Real.cos θ₁ - Real.cos θ₂) by ring]
    exact (abs_add_le _ _).trans <| by
      rw [abs_mul, abs_mul]
      nlinarith [mul_le_mul_of_nonneg_left hs (abs_nonneg a),
        mul_le_mul_of_nonneg_left hc (abs_nonneg b)]
  linarith

/-- Angle-difference Lipschitz estimate on the position components of `phaseRot`. -/
theorem phaseRot_sub_angle_pos_le (θ₁ θ₂ : ℝ) (z : Fin 4 → ℝ) :
    |phaseRot θ₁ z 0 - phaseRot θ₂ z 0| + |phaseRot θ₁ z 1 - phaseRot θ₂ z 1| ≤
      2 * (|z 0| + |z 1|) * |θ₁ - θ₂| :=
  rot2_angle_lip (z 0) (z 1) θ₁ θ₂

/-- Angle-difference Lipschitz estimate on the velocity components of `phaseRot`. -/
theorem phaseRot_sub_angle_vel_le (θ₁ θ₂ : ℝ) (z : Fin 4 → ℝ) :
    |phaseRot θ₁ z 2 - phaseRot θ₂ z 2| + |phaseRot θ₁ z 3 - phaseRot θ₂ z 3| ≤
      2 * (|z 2| + |z 3|) * |θ₁ - θ₂| :=
  rot2_angle_lip (z 2) (z 3) θ₁ θ₂

/-- Block-diagonal `4 × 4` matrix representing `phaseRot θ`. -/
@[expose] def phaseRotMat (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![Real.cos θ, -Real.sin θ, 0, 0],
              ![Real.sin θ, Real.cos θ, 0, 0],
              ![0, 0, Real.cos θ, -Real.sin θ],
              ![0, 0, Real.sin θ, Real.cos θ]]

theorem phaseRotMat_def (θ : ℝ) : phaseRotMat θ =
    Matrix.of ![![Real.cos θ, -Real.sin θ, 0, 0],
                ![Real.sin θ, Real.cos θ, 0, 0],
                ![0, 0, Real.cos θ, -Real.sin θ],
                ![0, 0, Real.sin θ, Real.cos θ]] := rfl

@[simp, grind =] theorem phaseRotMat_apply_zero_zero (θ : ℝ) :
    phaseRotMat θ 0 0 = Real.cos θ := rfl
@[simp, grind =] theorem phaseRotMat_apply_zero_one (θ : ℝ) :
    phaseRotMat θ 0 1 = -Real.sin θ := rfl
@[simp, grind =] theorem phaseRotMat_apply_zero_two (θ : ℝ) :
    phaseRotMat θ 0 2 = 0 := rfl
@[simp, grind =] theorem phaseRotMat_apply_zero_three (θ : ℝ) :
    phaseRotMat θ 0 3 = 0 := rfl
@[simp, grind =] theorem phaseRotMat_apply_one_zero (θ : ℝ) :
    phaseRotMat θ 1 0 = Real.sin θ := rfl
@[simp, grind =] theorem phaseRotMat_apply_one_one (θ : ℝ) :
    phaseRotMat θ 1 1 = Real.cos θ := rfl
@[simp, grind =] theorem phaseRotMat_apply_one_two (θ : ℝ) :
    phaseRotMat θ 1 2 = 0 := rfl
@[simp, grind =] theorem phaseRotMat_apply_one_three (θ : ℝ) :
    phaseRotMat θ 1 3 = 0 := rfl
@[simp, grind =] theorem phaseRotMat_apply_two_zero (θ : ℝ) :
    phaseRotMat θ 2 0 = 0 := rfl
@[simp, grind =] theorem phaseRotMat_apply_two_one (θ : ℝ) :
    phaseRotMat θ 2 1 = 0 := rfl
@[simp, grind =] theorem phaseRotMat_apply_two_two (θ : ℝ) :
    phaseRotMat θ 2 2 = Real.cos θ := rfl
@[simp, grind =] theorem phaseRotMat_apply_two_three (θ : ℝ) :
    phaseRotMat θ 2 3 = -Real.sin θ := rfl
@[simp, grind =] theorem phaseRotMat_apply_three_zero (θ : ℝ) :
    phaseRotMat θ 3 0 = 0 := rfl
@[simp, grind =] theorem phaseRotMat_apply_three_one (θ : ℝ) :
    phaseRotMat θ 3 1 = 0 := rfl
@[simp, grind =] theorem phaseRotMat_apply_three_two (θ : ℝ) :
    phaseRotMat θ 3 2 = Real.sin θ := rfl
@[simp, grind =] theorem phaseRotMat_apply_three_three (θ : ℝ) :
    phaseRotMat θ 3 3 = Real.cos θ := rfl

@[simp] theorem phaseRotMat_mulVec (θ : ℝ) (z : Fin 4 → ℝ) :
    phaseRotMat θ *ᵥ z = phaseRot θ z := by
  ext i; fin_cases i <;> simp [phaseRotMat, phaseRot, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    <;> ring

@[simp] theorem phaseRotMat_zero : phaseRotMat 0 = 1 :=
  Matrix.mulVec_injective <| funext fun z ↦ by simp

theorem phaseRotMat_add (θ₁ θ₂ : ℝ) :
    phaseRotMat (θ₁ + θ₂) = phaseRotMat θ₁ * phaseRotMat θ₂ :=
  Matrix.mulVec_injective <| funext fun z ↦ by
    rw [← Matrix.mulVec_mulVec, phaseRotMat_mulVec, phaseRotMat_mulVec, phaseRotMat_mulVec,
      phaseRot_add]

@[simp] theorem phaseRotMat_mul_neg (θ : ℝ) : phaseRotMat θ * phaseRotMat (-θ) = 1 := by
  rw [← phaseRotMat_add, add_neg_cancel, phaseRotMat_zero]

@[simp] theorem phaseRotMat_neg_mul (θ : ℝ) : phaseRotMat (-θ) * phaseRotMat θ = 1 := by
  rw [← phaseRotMat_add, neg_add_cancel, phaseRotMat_zero]

/-! ### 2. Unperturbed synodic two-body vector field -/

/-- Unperturbed synodic two-body vector field in scaled Levi-Civita coordinates. -/
@[expose] def unpertF0 (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![z 2, z 3,
    -(n : ℝ) ^ 2 * z 0 + 8 * (z 0 ^ 2 + z 1 ^ 2) * z 3 * ξ ^ 3 +
      12 * (z 0 ^ 2 + z 1 ^ 2) ^ 2 * z 0 * ξ ^ 6,
    -(n : ℝ) ^ 2 * z 1 - 8 * (z 0 ^ 2 + z 1 ^ 2) * z 2 * ξ ^ 3 +
      12 * (z 0 ^ 2 + z 1 ^ 2) ^ 2 * z 1 * ξ ^ 6]

theorem unpertF0_def (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) : unpertF0 n ξ z =
    ![z 2, z 3,
      -(n : ℝ) ^ 2 * z 0 + 8 * (z 0 ^ 2 + z 1 ^ 2) * z 3 * ξ ^ 3 +
        12 * (z 0 ^ 2 + z 1 ^ 2) ^ 2 * z 0 * ξ ^ 6,
      -(n : ℝ) ^ 2 * z 1 - 8 * (z 0 ^ 2 + z 1 ^ 2) * z 2 * ξ ^ 3 +
        12 * (z 0 ^ 2 + z 1 ^ 2) ^ 2 * z 1 * ξ ^ 6] := rfl
@[simp, grind =] theorem unpertF0_apply_zero (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) :
    unpertF0 n ξ z 0 = z 2 := rfl
@[simp, grind =] theorem unpertF0_apply_one (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) :
    unpertF0 n ξ z 1 = z 3 := rfl
@[simp, grind =] theorem unpertF0_apply_two (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) :
    unpertF0 n ξ z 2 = -(n : ℝ) ^ 2 * z 0 + 8 * (z 0 ^ 2 + z 1 ^ 2) * z 3 * ξ ^ 3 +
      12 * (z 0 ^ 2 + z 1 ^ 2) ^ 2 * z 0 * ξ ^ 6 := rfl
@[simp, grind =] theorem unpertF0_apply_three (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) :
    unpertF0 n ξ z 3 = -(n : ℝ) ^ 2 * z 1 - 8 * (z 0 ^ 2 + z 1 ^ 2) * z 2 * ξ ^ 3 +
      12 * (z 0 ^ 2 + z 1 ^ 2) ^ 2 * z 1 * ξ ^ 6 := rfl

/-- Exact equivariance of `unpertF0` under `phaseRot`. -/
theorem unpertF0_phaseRot (n : ℕ) (ξ θ : ℝ) (z : Fin 4 → ℝ) :
    unpertF0 n ξ (phaseRot θ z) = phaseRot θ (unpertF0 n ξ z) := by
  have hr := phaseRot_sq_zero_add_one θ z
  ext i; fin_cases i
  · rfl
  · rfl
  · change unpertF0 n ξ (phaseRot θ z) 2 = phaseRot θ (unpertF0 n ξ z) 2
    rw [unpertF0_apply_two, hr]; simp only [phaseRot_apply_zero, phaseRot_apply_two,
      phaseRot_apply_three, unpertF0_apply_two, unpertF0_apply_three]; ring
  · change unpertF0 n ξ (phaseRot θ z) 3 = phaseRot θ (unpertF0 n ξ z) 3
    rw [unpertF0_apply_three, hr]; simp only [phaseRot_apply_one, phaseRot_apply_two,
      phaseRot_apply_three, unpertF0_apply_two, unpertF0_apply_three]; ring

/-! ### 3. Sidereal-to-synodic closed-form general flow and ejection family -/

/-- Sidereal initial-state transformation from synodic Levi-Civita initial conditions. -/
@[expose] def siderealInit (ξ : ℝ) (z₀ : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![z₀ 0, z₀ 1, z₀ 2 - 2 * (z₀ 0 ^ 2 + z₀ 1 ^ 2) * z₀ 1 * ξ ^ 3,
    z₀ 3 + 2 * (z₀ 0 ^ 2 + z₀ 1 ^ 2) * z₀ 0 * ξ ^ 3]

theorem siderealInit_def (ξ : ℝ) (z₀ : Fin 4 → ℝ) : siderealInit ξ z₀ =
    ![z₀ 0, z₀ 1, z₀ 2 - 2 * (z₀ 0 ^ 2 + z₀ 1 ^ 2) * z₀ 1 * ξ ^ 3,
      z₀ 3 + 2 * (z₀ 0 ^ 2 + z₀ 1 ^ 2) * z₀ 0 * ξ ^ 3] := rfl

/-- Sidereal harmonic frequency `ω` determined by sidereal initial state `zBar₀`. -/
@[expose] def siderealFreq (n : ℕ) (ξ : ℝ) (zBar₀ : Fin 4 → ℝ) : ℝ :=
  √((n : ℝ) ^ 2 - 4 * (zBar₀ 0 * zBar₀ 3 - zBar₀ 1 * zBar₀ 2) * ξ ^ 3)

theorem siderealFreq_def (n : ℕ) (ξ : ℝ) (zBar₀ : Fin 4 → ℝ) : siderealFreq n ξ zBar₀ =
    √((n : ℝ) ^ 2 - 4 * (zBar₀ 0 * zBar₀ 3 - zBar₀ 1 * zBar₀ 2) * ξ ^ 3) := rfl

/-- Closed-form sidereal Levi-Civita two-body trajectory. -/
@[expose] def siderealFlow (n : ℕ) (ξ : ℝ) (zBar₀ : Fin 4 → ℝ) (T : ℝ) : Fin 4 → ℝ :=
  let ω := siderealFreq n ξ zBar₀
  ![zBar₀ 0 * Real.cos (ω * T) + zBar₀ 2 / ω * Real.sin (ω * T),
    zBar₀ 1 * Real.cos (ω * T) + zBar₀ 3 / ω * Real.sin (ω * T),
    -zBar₀ 0 * ω * Real.sin (ω * T) + zBar₀ 2 * Real.cos (ω * T),
    -zBar₀ 1 * ω * Real.sin (ω * T) + zBar₀ 3 * Real.cos (ω * T)]

theorem siderealFlow_def (n : ℕ) (ξ : ℝ) (zBar₀ : Fin 4 → ℝ) (T : ℝ) :
    siderealFlow n ξ zBar₀ T =
      let ω := siderealFreq n ξ zBar₀
      ![zBar₀ 0 * Real.cos (ω * T) + zBar₀ 2 / ω * Real.sin (ω * T),
        zBar₀ 1 * Real.cos (ω * T) + zBar₀ 3 / ω * Real.sin (ω * T),
        -zBar₀ 0 * ω * Real.sin (ω * T) + zBar₀ 2 * Real.cos (ω * T),
        -zBar₀ 1 * ω * Real.sin (ω * T) + zBar₀ 3 * Real.cos (ω * T)] := rfl

/-- Physical time `t(T)` along the sidereal Levi-Civita two-body trajectory. -/
@[expose] def siderealRotTime (n : ℕ) (ξ : ℝ) (zBar₀ : Fin 4 → ℝ) (T : ℝ) : ℝ :=
  let ω := siderealFreq n ξ zBar₀
  2 * ((zBar₀ 0 ^ 2 + zBar₀ 1 ^ 2) * (T + Real.cos (ω * T) * Real.sin (ω * T) / ω) +
    2 * (zBar₀ 0 * zBar₀ 2 + zBar₀ 1 * zBar₀ 3) / ω ^ 2 * Real.sin (ω * T) ^ 2 +
    (zBar₀ 2 ^ 2 + zBar₀ 3 ^ 2) / ω ^ 2 * (T - Real.cos (ω * T) * Real.sin (ω * T) / ω)) * ξ ^ 3

theorem siderealRotTime_def (n : ℕ) (ξ : ℝ) (zBar₀ : Fin 4 → ℝ) (T : ℝ) :
    siderealRotTime n ξ zBar₀ T =
      let ω := siderealFreq n ξ zBar₀
      2 * ((zBar₀ 0 ^ 2 + zBar₀ 1 ^ 2) * (T + Real.cos (ω * T) * Real.sin (ω * T) / ω) +
        2 * (zBar₀ 0 * zBar₀ 2 + zBar₀ 1 * zBar₀ 3) / ω ^ 2 * Real.sin (ω * T) ^ 2 +
        (zBar₀ 2 ^ 2 + zBar₀ 3 ^ 2) / ω ^ 2 *
          (T - Real.cos (ω * T) * Real.sin (ω * T) / ω)) * ξ ^ 3 := rfl

/-- Closed-form synodic Levi-Civita two-body trajectory parameterized by sidereal initial state. -/
@[expose] def synodicGeneralFlow (n : ℕ) (ξ : ℝ) (zBar₀ : Fin 4 → ℝ) (T : ℝ) : Fin 4 → ℝ :=
  let b := siderealFlow n ξ zBar₀ T
  let r2 := b 0 ^ 2 + b 1 ^ 2
  phaseRot (-siderealRotTime n ξ zBar₀ T / 2)
    ![b 0, b 1, b 2 + 2 * r2 * b 1 * ξ ^ 3, b 3 - 2 * r2 * b 0 * ξ ^ 3]

theorem synodicGeneralFlow_def (n : ℕ) (ξ : ℝ) (zBar₀ : Fin 4 → ℝ) (T : ℝ) :
    synodicGeneralFlow n ξ zBar₀ T =
      let b := siderealFlow n ξ zBar₀ T
      let r2 := b 0 ^ 2 + b 1 ^ 2
      phaseRot (-siderealRotTime n ξ zBar₀ T / 2)
        ![b 0, b 1, b 2 + 2 * r2 * b 1 * ξ ^ 3, b 3 - 2 * r2 * b 0 * ξ ^ 3] := rfl

/-- Initial value of `synodicGeneralFlow` at `T = 0`. -/
theorem synodicGeneralFlow_zero_time (n : ℕ) (ξ : ℝ) (zBar₀ : Fin 4 → ℝ) :
    synodicGeneralFlow n ξ zBar₀ 0 =
      ![zBar₀ 0, zBar₀ 1, zBar₀ 2 + 2 * (zBar₀ 0 ^ 2 + zBar₀ 1 ^ 2) * zBar₀ 1 * ξ ^ 3,
        zBar₀ 3 - 2 * (zBar₀ 0 ^ 2 + zBar₀ 1 ^ 2) * zBar₀ 0 * ξ ^ 3] := by
  simp [synodicGeneralFlow, siderealRotTime, siderealFlow]

/-- Initial value identity for `synodicGeneralFlow` initialized at `siderealInit ξ z₀`. -/
theorem synodicGeneralFlow_siderealInit_zero (n : ℕ) (ξ : ℝ) (z₀ : Fin 4 → ℝ) :
    synodicGeneralFlow n ξ (siderealInit ξ z₀) 0 = z₀ := by
  rw [synodicGeneralFlow_zero_time]
  ext i; fin_cases i <;> simp [siderealInit]

private lemma siderealFlow_angMom (n : ℕ) (ξ : ℝ) {zBar₀ : Fin 4 → ℝ}
    (hω : 0 < siderealFreq n ξ zBar₀) (T : ℝ) :
    siderealFlow n ξ zBar₀ T 0 * siderealFlow n ξ zBar₀ T 3 -
      siderealFlow n ξ zBar₀ T 1 * siderealFlow n ξ zBar₀ T 2 =
      zBar₀ 0 * zBar₀ 3 - zBar₀ 1 * zBar₀ 2 := by
  have hne := hω.ne'
  have hsc := Real.cos_sq_add_sin_sq (siderealFreq n ξ zBar₀ * T)
  simp only [siderealFlow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hne]; linear_combination (zBar₀ 0 * zBar₀ 3 - zBar₀ 1 * zBar₀ 2) *
    siderealFreq n ξ zBar₀ * hsc

private lemma hasDerivAt_of_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {f' g' : E} {t : ℝ} (hg : HasDerivAt g g' t)
    (hfn : ∀ s, f s = g s) (hd : f' = g') : HasDerivAt f f' t := by
  rw [show f = g from funext hfn, hd]; exact hg

private lemma hasDerivAt_phaseRot_comp {φ : ℝ → ℝ} {W : ℝ → (Fin 4 → ℝ)} {φ' : ℝ}
    {W' : Fin 4 → ℝ} {T : ℝ} (hφ : HasDerivAt φ φ' T) (hW : HasDerivAt W W' T) :
    HasDerivAt (fun s ↦ phaseRot (φ s) (W s))
      (phaseRot (φ T) ![W' 0 - φ' * W T 1, W' 1 + φ' * W T 0,
        W' 2 - φ' * W T 3, W' 3 + φ' * W T 2]) T := by
  rw [hasDerivAt_pi] at hW ⊢
  have hc : HasDerivAt (fun s ↦ Real.cos (φ s)) (-Real.sin (φ T) * φ') T := hφ.cos
  have hs : HasDerivAt (fun s ↦ Real.sin (φ s)) (Real.cos (φ T) * φ') T := hφ.sin
  intro i; fin_cases i
  · exact hasDerivAt_of_eq (((hW 0).mul hc).sub ((hW 1).mul hs))
      (fun s ↦ rfl) (by dsimp [phaseRot]; ring)
  · exact hasDerivAt_of_eq (((hW 0).mul hs).add ((hW 1).mul hc))
      (fun s ↦ rfl) (by dsimp [phaseRot]; ring)
  · exact hasDerivAt_of_eq (((hW 2).mul hc).sub ((hW 3).mul hs))
      (fun s ↦ rfl) (by dsimp [phaseRot]; ring)
  · exact hasDerivAt_of_eq (((hW 2).mul hs).add ((hW 3).mul hc))
      (fun s ↦ rfl) (by dsimp [phaseRot]; ring)

/-- Closed-form synodic general flow solves `dU / dT = unpertF0 n ξ U` whenever the sidereal
frequency radicand is strictly positive. -/
theorem hasDerivAt_synodicGeneralFlow (n : ℕ) (ξ : ℝ) {zBar₀ : Fin 4 → ℝ}
    (hpos : 0 < (n : ℝ) ^ 2 - 4 * (zBar₀ 0 * zBar₀ 3 - zBar₀ 1 * zBar₀ 2) * ξ ^ 3) (T : ℝ) :
    HasDerivAt (synodicGeneralFlow n ξ zBar₀)
      (unpertF0 n ξ (synodicGeneralFlow n ξ zBar₀ T)) T := by
  set ω := siderealFreq n ξ zBar₀
  have hω : 0 < ω := Real.sqrt_pos.mpr hpos
  have hω_ne : ω ≠ 0 := hω.ne'
  have hω_sq : ω ^ 2 = (n : ℝ) ^ 2 - 4 * (zBar₀ 0 * zBar₀ 3 - zBar₀ 1 * zBar₀ 2) * ξ ^ 3 :=
    Real.sq_sqrt hpos.le
  have hid : HasDerivAt (fun s : ℝ ↦ s) 1 T := hasDerivAt_id' T
  have hlin : HasDerivAt (fun s ↦ ω * s) ω T := by simpa using hid.const_mul ω
  have hc : HasDerivAt (fun s ↦ Real.cos (ω * s)) (-Real.sin (ω * T) * ω) T := hlin.cos
  have hs : HasDerivAt (fun s ↦ Real.sin (ω * s)) (Real.cos (ω * T) * ω) T := hlin.sin
  have hfreq_ne : siderealFreq n ξ zBar₀ ≠ 0 := hω.ne'
  set b := siderealFlow n ξ zBar₀
  have hb0 : HasDerivAt (fun s ↦ b s 0) (b T 2) T :=
    hasDerivAt_of_eq ((hc.const_mul (zBar₀ 0)).add (hs.const_mul (zBar₀ 2 / ω)))
      (fun _ ↦ rfl) (by dsimp [b, siderealFlow, ω]; field_simp [hfreq_ne])
  have hb1 : HasDerivAt (fun s ↦ b s 1) (b T 3) T :=
    hasDerivAt_of_eq ((hc.const_mul (zBar₀ 1)).add (hs.const_mul (zBar₀ 3 / ω)))
      (fun _ ↦ rfl) (by dsimp [b, siderealFlow, ω]; field_simp [hfreq_ne])
  have hb2 : HasDerivAt (fun s ↦ b s 2) (-ω ^ 2 * b T 0) T :=
    hasDerivAt_of_eq ((hs.const_mul (-zBar₀ 0 * ω)).add (hc.const_mul (zBar₀ 2)))
      (fun _ ↦ by dsimp [b, siderealFlow, ω])
      (by dsimp [b, siderealFlow, ω]; field_simp [hfreq_ne]; ring)
  have hb3 : HasDerivAt (fun s ↦ b s 3) (-ω ^ 2 * b T 1) T :=
    hasDerivAt_of_eq ((hs.const_mul (-zBar₀ 1 * ω)).add (hc.const_mul (zBar₀ 3)))
      (fun _ ↦ by dsimp [b, siderealFlow, ω])
      (by dsimp [b, siderealFlow, ω]; field_simp [hfreq_ne]; ring)
  have hcs : HasDerivAt (fun s ↦ Real.cos (ω * s) * Real.sin (ω * s) / ω)
      (Real.cos (ω * T) ^ 2 - Real.sin (ω * T) ^ 2) T :=
    hasDerivAt_of_eq ((hc.mul hs).div_const ω) (fun _ ↦ rfl) (by field_simp [hω_ne]; ring)
  have ht : HasDerivAt (siderealRotTime n ξ zBar₀) (4 * (b T 0 ^ 2 + b T 1 ^ 2) * ξ ^ 3) T := by
    have h1 := (hid.add hcs).const_mul (zBar₀ 0 ^ 2 + zBar₀ 1 ^ 2)
    have h2 := (hs.mul hs).const_mul (2 * (zBar₀ 0 * zBar₀ 2 + zBar₀ 1 * zBar₀ 3) / ω ^ 2)
    have h3 := (hid.sub hcs).const_mul ((zBar₀ 2 ^ 2 + zBar₀ 3 ^ 2) / ω ^ 2)
    refine hasDerivAt_of_eq ((((h1.add h2).add h3).const_mul 2).mul_const (ξ ^ 3))
      (fun s ↦ by dsimp [siderealRotTime, ω]; ring) ?_
    dsimp [b, siderealFlow, ω]; field_simp [hfreq_ne]
    linear_combination 2 * ξ ^ 3 *
      ((zBar₀ 0 ^ 2 + zBar₀ 1 ^ 2) * siderealFreq n ξ zBar₀ ^ 2 + zBar₀ 2 ^ 2 + zBar₀ 3 ^ 2) *
      Real.cos_sq_add_sin_sq (siderealFreq n ξ zBar₀ * T)
  have hr2 : HasDerivAt (fun s ↦ b s 0 ^ 2 + b s 1 ^ 2)
      (2 * b T 0 * b T 2 + 2 * b T 1 * b T 3) T :=
    hasDerivAt_of_eq ((hb0.mul hb0).add (hb1.mul hb1)) (fun _ ↦ by dsimp; ring) (by ring)
  set W : ℝ → (Fin 4 → ℝ) := fun s ↦ ![b s 0, b s 1,
    b s 2 + 2 * (b s 0 ^ 2 + b s 1 ^ 2) * b s 1 * ξ ^ 3,
    b s 3 - 2 * (b s 0 ^ 2 + b s 1 ^ 2) * b s 0 * ξ ^ 3]
  have hW : HasDerivAt W ![b T 2, b T 3,
      -ω ^ 2 * b T 0 + 2 * ((2 * b T 0 * b T 2 + 2 * b T 1 * b T 3) * b T 1 +
        (b T 0 ^ 2 + b T 1 ^ 2) * b T 3) * ξ ^ 3,
      -ω ^ 2 * b T 1 - 2 * ((2 * b T 0 * b T 2 + 2 * b T 1 * b T 3) * b T 0 +
        (b T 0 ^ 2 + b T 1 ^ 2) * b T 2) * ξ ^ 3] T := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact hb0
    · exact hb1
    · exact hasDerivAt_of_eq (hb2.add (((hr2.mul hb1).const_mul 2).mul_const (ξ ^ 3)))
        (fun s ↦ by dsimp [W]; ring) (by dsimp)
    · exact hasDerivAt_of_eq (hb3.sub (((hr2.mul hb0).const_mul 2).mul_const (ξ ^ 3)))
        (fun s ↦ by dsimp [W]; ring) (by dsimp)
  have hφ : HasDerivAt (fun s ↦ -siderealRotTime n ξ zBar₀ s / 2)
      (-2 * (b T 0 ^ 2 + b T 1 ^ 2) * ξ ^ 3) T :=
    hasDerivAt_of_eq (ht.neg.div_const 2) (fun _ ↦ rfl) (by ring)
  have hmain := hasDerivAt_phaseRot_comp hφ hW
  have hang := siderealFlow_angMom n ξ hω T
  refine hasDerivAt_of_eq hmain (fun _ ↦ rfl) ?_
  change unpertF0 n ξ (phaseRot (-siderealRotTime n ξ zBar₀ T / 2) (W T)) = _
  rw [unpertF0_phaseRot]; congr 1
  have hω_sub : ω ^ 2 = (n : ℝ) ^ 2 - 4 * (b T 0 * b T 3 - b T 1 * b T 2) * ξ ^ 3 := by
    rw [hω_sq, ← hang]
  ext i; fin_cases i
  · dsimp [W, unpertF0]; ring
  · dsimp [W, unpertF0]; ring
  · dsimp [W, unpertF0]; rw [hω_sub]; ring
  · dsimp [W, unpertF0]; rw [hω_sub]; ring

/-- Half rotation angle `t / 2` along an unperturbed ejection trajectory. -/
@[expose] def ejectionRotHalf (n : ℕ) (ξ T : ℝ) : ℝ :=
  (T - Real.cos ((n : ℝ) * T) * Real.sin ((n : ℝ) * T) / (n : ℝ)) * ξ ^ 3

theorem ejectionRotHalf_def (n : ℕ) (ξ T : ℝ) : ejectionRotHalf n ξ T =
    (T - Real.cos ((n : ℝ) * T) * Real.sin ((n : ℝ) * T) / (n : ℝ)) * ξ ^ 3 := rfl

@[simp, grind =] theorem ejectionRotHalf_zero (n : ℕ) (ξ : ℝ) : ejectionRotHalf n ξ 0 = 0 := by
  simp [ejectionRotHalf]

theorem ejectionRotHalf_pi (n : ℕ) (ξ : ℝ) :
    ejectionRotHalf n ξ Real.pi = Real.pi * ξ ^ 3 := by
  simp [ejectionRotHalf, Real.sin_nat_mul_pi]

theorem hasDerivAt_ejectionRotHalf {n : ℕ} (hn : 1 ≤ n) (ξ T : ℝ) :
    HasDerivAt (ejectionRotHalf n ξ) (2 * Real.sin ((n : ℝ) * T) ^ 2 * ξ ^ 3) T := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_of_ne_zero (by omega) |>.ne'
  have hid : HasDerivAt (fun s : ℝ ↦ s) 1 T := hasDerivAt_id' T
  have hlin : HasDerivAt (fun s ↦ (n : ℝ) * s) (n : ℝ) T := by simpa using hid.const_mul (n : ℝ)
  have hcs := (hlin.cos.mul hlin.sin).div_const (n : ℝ)
  refine hasDerivAt_of_eq ((hid.sub hcs).mul_const (ξ ^ 3)) (fun _ ↦ rfl) ?_
  field_simp [hn0]
  rw [show Real.cos ((n : ℝ) * T) ^ 2 = 1 - Real.sin ((n : ℝ) * T) ^ 2 by
    linarith [Real.cos_sq_add_sin_sq ((n : ℝ) * T)]]
  ring

/-- Unperturbed synodic two-body ejection trajectory with initial angle `θ₀`. -/
@[expose] def unpertEjection (n : ℕ) (ξ θ₀ T : ℝ) : Fin 4 → ℝ :=
  let φ := θ₀ - ejectionRotHalf n ξ T
  let s := Real.sin ((n : ℝ) * T)
  let c := Real.cos ((n : ℝ) * T)
  ![Real.cos φ * s, Real.sin φ * s,
    (n : ℝ) * Real.cos φ * c + 2 * s ^ 3 * Real.sin φ * ξ ^ 3,
    (n : ℝ) * Real.sin φ * c - 2 * s ^ 3 * Real.cos φ * ξ ^ 3]

theorem unpertEjection_def (n : ℕ) (ξ θ₀ T : ℝ) : unpertEjection n ξ θ₀ T =
    let φ := θ₀ - ejectionRotHalf n ξ T
    let s := Real.sin ((n : ℝ) * T)
    let c := Real.cos ((n : ℝ) * T)
    ![Real.cos φ * s, Real.sin φ * s,
      (n : ℝ) * Real.cos φ * c + 2 * s ^ 3 * Real.sin φ * ξ ^ 3,
      (n : ℝ) * Real.sin φ * c - 2 * s ^ 3 * Real.cos φ * ξ ^ 3] := rfl
@[simp, grind =] theorem unpertEjection_apply_zero (n : ℕ) (ξ θ₀ T : ℝ) :
    unpertEjection n ξ θ₀ T 0 =
      Real.cos (θ₀ - ejectionRotHalf n ξ T) * Real.sin ((n : ℝ) * T) := rfl
@[simp, grind =] theorem unpertEjection_apply_one (n : ℕ) (ξ θ₀ T : ℝ) :
    unpertEjection n ξ θ₀ T 1 =
      Real.sin (θ₀ - ejectionRotHalf n ξ T) * Real.sin ((n : ℝ) * T) := rfl
@[simp, grind =] theorem unpertEjection_apply_two (n : ℕ) (ξ θ₀ T : ℝ) :
    unpertEjection n ξ θ₀ T 2 =
      (n : ℝ) * Real.cos (θ₀ - ejectionRotHalf n ξ T) * Real.cos ((n : ℝ) * T) +
        2 * Real.sin ((n : ℝ) * T) ^ 3 * Real.sin (θ₀ - ejectionRotHalf n ξ T) * ξ ^ 3 := rfl
@[simp, grind =] theorem unpertEjection_apply_three (n : ℕ) (ξ θ₀ T : ℝ) :
    unpertEjection n ξ θ₀ T 3 =
      (n : ℝ) * Real.sin (θ₀ - ejectionRotHalf n ξ T) * Real.cos ((n : ℝ) * T) -
        2 * Real.sin ((n : ℝ) * T) ^ 3 * Real.cos (θ₀ - ejectionRotHalf n ξ T) * ξ ^ 3 := rfl

/-- Specialization of `synodicGeneralFlow` at `(0, 0, n cos θ₀, n sin θ₀)` recovers
`unpertEjection`. -/
theorem unpertEjection_eq_synodicGeneralFlow {n : ℕ} (hn : 1 ≤ n) (ξ θ₀ T : ℝ) :
    unpertEjection n ξ θ₀ T =
      synodicGeneralFlow n ξ ![0, 0, (n : ℝ) * Real.cos θ₀, (n : ℝ) * Real.sin θ₀] T := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  set zBar₀ : Fin 4 → ℝ := ![0, 0, (n : ℝ) * Real.cos θ₀, (n : ℝ) * Real.sin θ₀]
  have hω : siderealFreq n ξ zBar₀ = (n : ℝ) := by
    simp [siderealFreq, zBar₀, Real.sqrt_sq hn_pos.le]
  have ht : -siderealRotTime n ξ zBar₀ T / 2 = -ejectionRotHalf n ξ T := by
    simp only [siderealRotTime, hω, zBar₀, ejectionRotHalf, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have h23 : ((n : ℝ) * Real.cos θ₀) ^ 2 + ((n : ℝ) * Real.sin θ₀) ^ 2 = (n : ℝ) ^ 2 := by
      linear_combination (n : ℝ) ^ 2 * Real.cos_sq_add_sin_sq θ₀
    rw [h23]; field_simp [hn_ne]; ring
  simp only [synodicGeneralFlow, ht, siderealFlow, hω, zBar₀, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, unpertEjection]
  have hr2 : (Real.cos θ₀ * Real.sin ((n : ℝ) * T)) ^ 2 +
      (Real.sin θ₀ * Real.sin ((n : ℝ) * T)) ^ 2 = Real.sin ((n : ℝ) * T) ^ 2 := by
    linear_combination Real.sin ((n : ℝ) * T) ^ 2 * Real.cos_sq_add_sin_sq θ₀
  ext i; fin_cases i <;>
    simp [phaseRot, sub_eq_add_neg, Real.cos_add, Real.sin_add, hn_ne, hr2] <;> ring

/-- Initial condition of `unpertEjection` at `T = 0`. -/
@[simp] theorem unpertEjection_zero_time (n : ℕ) (ξ θ₀ : ℝ) :
    unpertEjection n ξ θ₀ 0 = ![0, 0, (n : ℝ) * Real.cos θ₀, (n : ℝ) * Real.sin θ₀] := by
  ext i; fin_cases i <;> simp [unpertEjection]

/-- `unpertEjection` solves the unperturbed synodic system `dU / dT = unpertF0 n ξ U`. -/
theorem hasDerivAt_unpertEjection {n : ℕ} (hn : 1 ≤ n) (ξ θ₀ T : ℝ) :
    HasDerivAt (unpertEjection n ξ θ₀) (unpertF0 n ξ (unpertEjection n ξ θ₀ T)) T := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have heq : unpertEjection n ξ θ₀ =
      synodicGeneralFlow n ξ ![0, 0, (n : ℝ) * Real.cos θ₀, (n : ℝ) * Real.sin θ₀] :=
    funext (unpertEjection_eq_synodicGeneralFlow hn ξ θ₀)
  rw [heq]
  exact hasDerivAt_synodicGeneralFlow n ξ (by simp [sq_pos_of_pos hn_pos]) T

/-- Exact co-rotating symmetry of `unpertEjection` with respect to `θ₀`. -/
theorem unpertEjection_eq_phaseRot (n : ℕ) (ξ θ₀ T : ℝ) :
    unpertEjection n ξ θ₀ T = phaseRot θ₀ (unpertEjection n ξ 0 T) := by
  ext i; fin_cases i <;>
    simp [unpertEjection, phaseRot, sub_eq_add_neg, Real.cos_add, Real.sin_add] <;> ring

/-- Squared Euclidean distance of `unpertEjection` in Levi-Civita position space. -/
theorem unpertEjection_norm_sq (n : ℕ) (ξ θ₀ T : ℝ) :
    (unpertEjection n ξ θ₀ T 0) ^ 2 + (unpertEjection n ξ θ₀ T 1) ^ 2 =
      Real.sin ((n : ℝ) * T) ^ 2 := by
  simp only [unpertEjection_apply_zero, unpertEjection_apply_one]
  linear_combination Real.sin ((n : ℝ) * T) ^ 2 *
    Real.cos_sq_add_sin_sq (θ₀ - ejectionRotHalf n ξ T)

theorem unpertEjection_norm_sq_le_one (n : ℕ) (ξ θ₀ T : ℝ) :
    (unpertEjection n ξ θ₀ T 0) ^ 2 + (unpertEjection n ξ θ₀ T 1) ^ 2 ≤ 1 := by
  rw [unpertEjection_norm_sq]; exact Real.sin_sq_le_one _

theorem unpertEjection_pi_zero (n : ℕ) (ξ θ₀ : ℝ) :
    unpertEjection n ξ θ₀ Real.pi 0 = 0 := by
  simp [Real.sin_nat_mul_pi]

theorem unpertEjection_pi_one (n : ℕ) (ξ θ₀ : ℝ) :
    unpertEjection n ξ θ₀ Real.pi 1 = 0 := by
  simp [Real.sin_nat_mul_pi]

theorem unpertEjection_pi_two (n : ℕ) (ξ θ₀ : ℝ) :
    unpertEjection n ξ θ₀ Real.pi 2 =
      (-1 : ℝ) ^ n * (n : ℝ) * Real.cos (θ₀ - Real.pi * ξ ^ 3) := by
  rw [unpertEjection_apply_two, ejectionRotHalf_pi, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
  ring

theorem unpertEjection_pi_three (n : ℕ) (ξ θ₀ : ℝ) :
    unpertEjection n ξ θ₀ Real.pi 3 =
      (-1 : ℝ) ^ n * (n : ℝ) * Real.sin (θ₀ - Real.pi * ξ ^ 3) := by
  rw [unpertEjection_apply_three, ejectionRotHalf_pi, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
  ring

/-- Modified synodic angular momentum vanishes identically along `unpertEjection`. -/
theorem unpertEjection_modifiedAngularMomentum_zero (n : ℕ) (ξ θ₀ T : ℝ) :
    unpertEjection n ξ θ₀ T 0 * unpertEjection n ξ θ₀ T 3 -
      unpertEjection n ξ θ₀ T 1 * unpertEjection n ξ θ₀ T 2 +
      2 * ξ ^ 3 * ((unpertEjection n ξ θ₀ T 0) ^ 2 + (unpertEjection n ξ θ₀ T 1) ^ 2) ^ 2 = 0 := by
  rw [unpertEjection_norm_sq]
  simp only [unpertEjection_apply_zero, unpertEjection_apply_one, unpertEjection_apply_two,
    unpertEjection_apply_three]
  linear_combination -2 * ξ ^ 3 * Real.sin ((n : ℝ) * T) ^ 4 *
    Real.cos_sq_add_sin_sq (θ₀ - ejectionRotHalf n ξ T)

theorem abs_unpertEjection_zero_le_one (n : ℕ) (ξ θ₀ T : ℝ) :
    |unpertEjection n ξ θ₀ T 0| ≤ 1 := by
  rw [unpertEjection_apply_zero, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
    (Real.abs_cos_le_one _)

theorem abs_unpertEjection_one_le_one (n : ℕ) (ξ θ₀ T : ℝ) :
    |unpertEjection n ξ θ₀ T 1| ≤ 1 := by
  rw [unpertEjection_apply_one, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
    (Real.abs_sin_le_one _)

theorem abs_unpertEjection_two_le (n : ℕ) (ξ θ₀ T : ℝ) :
    |unpertEjection n ξ θ₀ T 2| ≤ (n : ℝ) + 2 * |ξ| ^ 3 := by
  rw [unpertEjection_apply_two]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    calc (n : ℝ) * |Real.cos _| * |Real.cos _| ≤ (n : ℝ) * 1 * 1 := by
          gcongr <;> exact Real.abs_cos_le_one _
      _ = (n : ℝ) := by ring
  · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, abs_pow]
    have hs3 : |Real.sin ((n : ℝ) * T)| ^ 3 ≤ 1 :=
      pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
    calc 2 * |Real.sin _| ^ 3 * |Real.sin _| * |ξ| ^ 3 ≤ 2 * 1 * 1 * |ξ| ^ 3 := by
          gcongr; exact Real.abs_sin_le_one _
      _ = 2 * |ξ| ^ 3 := by ring

theorem abs_unpertEjection_three_le (n : ℕ) (ξ θ₀ T : ℝ) :
    |unpertEjection n ξ θ₀ T 3| ≤ (n : ℝ) + 2 * |ξ| ^ 3 := by
  rw [unpertEjection_apply_three]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    calc (n : ℝ) * |Real.sin _| * |Real.cos _| ≤ (n : ℝ) * 1 * 1 := by
          gcongr; exacts [Real.abs_sin_le_one _, Real.abs_cos_le_one _]
      _ = (n : ℝ) := by ring
  · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, abs_pow]
    have hs3 : |Real.sin ((n : ℝ) * T)| ^ 3 ≤ 1 :=
      pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
    calc 2 * |Real.sin _| ^ 3 * |Real.cos _| * |ξ| ^ 3 ≤ 2 * 1 * 1 * |ξ| ^ 3 := by
          gcongr; exact Real.abs_cos_le_one _
      _ = 2 * |ξ| ^ 3 := by ring

theorem continuous_ejectionRotHalf (n : ℕ) (ξ : ℝ) : Continuous (ejectionRotHalf n ξ) := by
  unfold ejectionRotHalf; fun_prop

theorem continuous_phaseRotMat_entry {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) (i j : Fin 4) : Continuous (fun x ↦ phaseRotMat (f x) i j) := by
  fin_cases i <;> fin_cases j <;> dsimp [phaseRotMat] <;> fun_prop

theorem continuous_unpertEjection (n : ℕ) (ξ θ₀ : ℝ) : Continuous (unpertEjection n ξ θ₀) := by
  unfold unpertEjection ejectionRotHalf
  rw [continuous_pi_iff]; intro i; fin_cases i <;> dsimp <;> fun_prop

end

end Papers.arxiv_2203_02950
