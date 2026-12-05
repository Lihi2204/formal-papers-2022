module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. R. Rajagopal, Casey Rodriguez, "On an
   elastic strain-limiting special Cosserat rod model", arXiv:2205.10875 (v1),
   https://arxiv.org/abs/2205.10875. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2205_10875.Kinematics

/-!
# Constitutive Relations for an Elastic Strain-Limiting Special Cosserat Rod

This module formalizes the algebraic constitutive framework of Section 3.1 ("Constitutive
relations") of K. R. Rajagopal and Casey Rodriguez, *"On an elastic strain-limiting special
Cosserat rod model"* (`arXiv:2205.10875v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_10875.RodMaterialConstants`: positive material parameters
  `(p, α, β, γ, ζ, η, ι)` with positive twist-extension determinant `β ^ 2 * η ^ 2 - ι ^ 2 > 0`.
- `Papers.arxiv_2205_10875.strainQuadForm` and `Papers.arxiv_2205_10875.stressQuadForm`:
  the strain and stress quadratic forms `Q(u, v)` and `Q*(m, n)`, proved positive-definite via
  sum-of-squares decompositions.
- `Papers.arxiv_2205_10875.strainFromStressU` and
  `Papers.arxiv_2205_10875.strainFromStressV`: the forward constitutive relations expressing
  `(u, v)` in terms of `(m, n)`, together with `Q(u, v) < 1` and all four componentwise bounds.
- `Papers.arxiv_2205_10875.stressFromStrainM` and
  `Papers.arxiv_2205_10875.stressFromStrainN`: the inverse constitutive relations on
  `{ (u, v) | Q(u, v) < 1 }`, proved mutually inverse to the forward relations.
- `Papers.arxiv_2205_10875.IsStrainLimitedEquilibrium`: coupling of a Cosserat
  `RodConfiguration` and `RodEquilibrium` via the strain-limiting constitutive law.

## Source correspondence

- Section 3.1 (`Strain_Limited_SCRod.tex`, lines 538–611, 631–648): quadratic forms
   (`Q` and `Q*`), forward constitutive equations ,
  , , , global bound
   and component bounds –, and
  inverse constitutive equations –.

## Formalization Notes

Two typographical slips in Section 3.1 of `arXiv:2205.10875v1` are repaired here (with
counterexamples in `exists_alpha_beta_pos_det_not_posDef` and in `EnergyAndSymmetry.lean`):
1. Line 575 prints `α ^ 2 * β ^ 2 - ι ^ 2 > 0` instead of `β ^ 2 * η ^ 2 - ι ^ 2 > 0` (the
   determinant of the `(u₃, v₃ - 1)` block of `Q`, used in `Q*`, ,
   , , , and Section 3.2).
2. Line 580 prints `(1 / ζ ^ 2) * (v₁ ^ 2 + v₂ ^ 2)` inside `Q*(m, n)` instead of
   `(1 / ζ ^ 2) * (n₁ ^ 2 + n₂ ^ 2)`.
-/

public section

namespace Papers.arxiv_2205_10875

open Real
open scoped RealInnerProductSpace

/-! ## Material parameters -/

/-- Positive material parameters `(p, α, β, γ, ζ, η, ι)` characterizing the strain-limiting
special Cosserat rod model, with positive-definiteness condition `β ^ 2 * η ^ 2 - ι ^ 2 > 0`. -/
structure RodMaterialConstants where
  /-- Strain-limiting exponent `p > 0`. -/
  p : ℝ
  /-- Bending material parameter `α > 0`. -/
  α : ℝ
  /-- Twisting material parameter `β > 0`. -/
  β : ℝ
  /-- Force scale parameter `γ > 0`. -/
  γ : ℝ
  /-- Shearing material parameter `ζ > 0`. -/
  ζ : ℝ
  /-- Dilatational (extensional) material parameter `η > 0`. -/
  η : ℝ
  /-- Twist-extension chirality coupling parameter `ι ∈ ℝ`. -/
  ι : ℝ
  /-- Positivity of the exponent `p`. -/
  hp : 0 < p
  /-- Positivity of the bending parameter `α`. -/
  hα : 0 < α
  /-- Positivity of the twisting parameter `β`. -/
  hβ : 0 < β
  /-- Positivity of the force scale `γ`. -/
  hγ : 0 < γ
  /-- Positivity of the shearing parameter `ζ`. -/
  hζ : 0 < ζ
  /-- Positivity of the dilatational parameter `η`. -/
  hη : 0 < η
  /-- Positivity of the twist-extension determinant `β ^ 2 * η ^ 2 - ι ^ 2`. -/
  hΔ : 0 < β ^ 2 * η ^ 2 - ι ^ 2

/-- Determinant `β ^ 2 * η ^ 2 - ι ^ 2` of the `(u₃, v₃ - 1)` block of `Q`. -/
abbrev RodMaterialConstants.det23 (P : RodMaterialConstants) : ℝ :=
  P.β ^ 2 * P.η ^ 2 - P.ι ^ 2

/-- Positivity of `P.det23`. -/
theorem RodMaterialConstants.det23_pos (P : RodMaterialConstants) : 0 < P.det23 :=
  P.hΔ

/-! ## Strain and stress quadratic forms -/

/-- Strain quadratic form `Q(u, v)` measuring deviation of `(u, v)` from `(0, (0, 0, 1))`. -/
def strainQuadForm (P : RodMaterialConstants) (u v : Fin 3 → ℝ) : ℝ :=
  P.α ^ 2 * (u 0 ^ 2 + u 1 ^ 2) + P.β ^ 2 * u 2 ^ 2 + P.ζ ^ 2 * (v 0 ^ 2 + v 1 ^ 2) +
    P.η ^ 2 * (v 2 - 1) ^ 2 + 2 * P.ι * u 2 * (v 2 - 1)

/-- Definitional formula for `strainQuadForm`. -/
theorem strainQuadForm_def (P : RodMaterialConstants) (u v : Fin 3 → ℝ) :
    strainQuadForm P u v =
      P.α ^ 2 * (u 0 ^ 2 + u 1 ^ 2) + P.β ^ 2 * u 2 ^ 2 + P.ζ ^ 2 * (v 0 ^ 2 + v 1 ^ 2) +
        P.η ^ 2 * (v 2 - 1) ^ 2 + 2 * P.ι * u 2 * (v 2 - 1) := by rfl

/-- Complementary stress quadratic form `Q*(m, n)` dual to `Q(u, v)`. -/
noncomputable def stressQuadForm (P : RodMaterialConstants) (m n : Fin 3 → ℝ) : ℝ :=
  (1 / P.α ^ 2) * (m 0 ^ 2 + m 1 ^ 2) + (1 / P.ζ ^ 2) * (n 0 ^ 2 + n 1 ^ 2) +
    (P.η ^ 2 / P.det23) * m 2 ^ 2 + (P.β ^ 2 / P.det23) * n 2 ^ 2 -
    (2 * P.ι / P.det23) * m 2 * n 2

/-- Definitional formula for `stressQuadForm`. -/
theorem stressQuadForm_def (P : RodMaterialConstants) (m n : Fin 3 → ℝ) :
    stressQuadForm P m n =
      (1 / P.α ^ 2) * (m 0 ^ 2 + m 1 ^ 2) + (1 / P.ζ ^ 2) * (n 0 ^ 2 + n 1 ^ 2) +
        (P.η ^ 2 / P.det23) * m 2 ^ 2 + (P.β ^ 2 / P.det23) * n 2 ^ 2 -
        (2 * P.ι / P.det23) * m 2 * n 2 := by rfl

@[simp]
theorem strainQuadForm_zero_unit (P : RodMaterialConstants) :
    strainQuadForm P 0 ![0, 0, 1] = 0 := by
  simp [strainQuadForm]

@[simp]
theorem stressQuadForm_zero (P : RodMaterialConstants) :
    stressQuadForm P 0 0 = 0 := by
  simp [stressQuadForm]

/-- Sum-of-squares identity for `β ^ 2 * Q(u, v)`. -/
theorem mul_strainQuadForm_eq_sos (P : RodMaterialConstants) (u v : Fin 3 → ℝ) :
    P.β ^ 2 * strainQuadForm P u v =
      (P.β * P.α * u 0) ^ 2 + (P.β * P.α * u 1) ^ 2 +
        (P.β * P.ζ * v 0) ^ 2 + (P.β * P.ζ * v 1) ^ 2 +
        (P.β ^ 2 * u 2 + P.ι * (v 2 - 1)) ^ 2 + P.det23 * (v 2 - 1) ^ 2 := by
  unfold strainQuadForm RodMaterialConstants.det23
  ring

/-- Sum-of-squares identity for `η ^ 2 * Q(u, v)` isolating `u 2 ^ 2`. -/
theorem mul_strainQuadForm_eq_sos_u2 (P : RodMaterialConstants) (u v : Fin 3 → ℝ) :
    P.η ^ 2 * strainQuadForm P u v =
      (P.η * P.α * u 0) ^ 2 + (P.η * P.α * u 1) ^ 2 +
        (P.η * P.ζ * v 0) ^ 2 + (P.η * P.ζ * v 1) ^ 2 +
        (P.η ^ 2 * (v 2 - 1) + P.ι * u 2) ^ 2 + P.det23 * u 2 ^ 2 := by
  unfold strainQuadForm RodMaterialConstants.det23
  ring

/-- Nonnegativity of `Q(u, v)`. -/
theorem strainQuadForm_nonneg (P : RodMaterialConstants) (u v : Fin 3 → ℝ) :
    0 ≤ strainQuadForm P u v := by
  have hβ2 : 0 < P.β ^ 2 := sq_pos_of_pos P.hβ
  have hΔ : 0 ≤ P.det23 := le_of_lt P.det23_pos
  have hsos : 0 ≤ P.β ^ 2 * strainQuadForm P u v := by
    rw [mul_strainQuadForm_eq_sos]
    positivity
  exact nonneg_of_mul_nonneg_right hsos hβ2

/-- Positive definiteness of `Q(u, v)`: `Q(u, v) = 0 ↔ u = 0 ∧ v = ![0, 0, 1]`. -/
theorem strainQuadForm_eq_zero_iff (P : RodMaterialConstants) (u v : Fin 3 → ℝ) :
    strainQuadForm P u v = 0 ↔ u = 0 ∧ v = ![0, 0, 1] := by
  constructor
  · intro hQ
    have hΔ : 0 < P.det23 := P.det23_pos
    have hsos :
        (P.β * P.α * u 0) ^ 2 + (P.β * P.α * u 1) ^ 2 +
          (P.β * P.ζ * v 0) ^ 2 + (P.β * P.ζ * v 1) ^ 2 +
          (P.β ^ 2 * u 2 + P.ι * (v 2 - 1)) ^ 2 + P.det23 * (v 2 - 1) ^ 2 = 0 := by
      rw [← mul_strainQuadForm_eq_sos, hQ, mul_zero]
    have hba : P.β * P.α ≠ 0 := mul_ne_zero (ne_of_gt P.hβ) (ne_of_gt P.hα)
    have hbz : P.β * P.ζ ≠ 0 := mul_ne_zero (ne_of_gt P.hβ) (ne_of_gt P.hζ)
    have hu0 : u 0 = 0 := (mul_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))).resolve_left hba
    have hu1 : u 1 = 0 := (mul_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))).resolve_left hba
    have hv0 : v 0 = 0 := (mul_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))).resolve_left hbz
    have hv1 : v 1 = 0 := (mul_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))).resolve_left hbz
    have hv2 : v 2 = 1 := by
      have h6 : P.det23 * (v 2 - 1) ^ 2 = 0 := by nlinarith
      linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp h6).resolve_left (ne_of_gt hΔ))]
    have hu2 : u 2 = 0 := by
      have h5 : P.β ^ 2 * u 2 + P.ι * (v 2 - 1) = 0 := sq_eq_zero_iff.mp (by nlinarith)
      rw [hv2, sub_self, mul_zero, add_zero] at h5
      exact (mul_eq_zero.mp h5).resolve_left (pow_ne_zero 2 (ne_of_gt P.hβ))
    exact ⟨by funext i; fin_cases i <;> simp [hu0, hu1, hu2],
      by funext i; fin_cases i <;> simp [hv0, hv1, hv2]⟩
  · rintro ⟨rfl, rfl⟩
    exact strainQuadForm_zero_unit P

/-- Sum-of-squares identity for `det23 * η ^ 2 * Q*(m, n)`. -/
theorem mul_stressQuadForm_eq_sos (P : RodMaterialConstants) (m n : Fin 3 → ℝ) :
    P.det23 * P.η ^ 2 * stressQuadForm P m n =
      P.det23 * (P.η / P.α * m 0) ^ 2 + P.det23 * (P.η / P.α * m 1) ^ 2 +
        P.det23 * (P.η / P.ζ * n 0) ^ 2 + P.det23 * (P.η / P.ζ * n 1) ^ 2 +
        (P.η ^ 2 * m 2 - P.ι * n 2) ^ 2 + P.det23 * n 2 ^ 2 := by
  have hα : P.α ≠ 0 := ne_of_gt P.hα
  have hζ : P.ζ ≠ 0 := ne_of_gt P.hζ
  have hΔ : P.det23 ≠ 0 := ne_of_gt P.det23_pos
  unfold stressQuadForm RodMaterialConstants.det23 at *
  field_simp
  ring

/-- Nonnegativity of `Q*(m, n)`. -/
theorem stressQuadForm_nonneg (P : RodMaterialConstants) (m n : Fin 3 → ℝ) :
    0 ≤ stressQuadForm P m n := by
  have hpos : 0 < P.det23 * P.η ^ 2 := mul_pos P.det23_pos (sq_pos_of_pos P.hη)
  have hΔ : 0 ≤ P.det23 := le_of_lt P.det23_pos
  have hsos : 0 ≤ P.det23 * P.η ^ 2 * stressQuadForm P m n := by
    rw [mul_stressQuadForm_eq_sos]
    positivity
  exact nonneg_of_mul_nonneg_right hsos hpos

/-- Positive definiteness of `Q*(m, n)`: `Q*(m, n) = 0 ↔ m = 0 ∧ n = 0`. -/
theorem stressQuadForm_eq_zero_iff (P : RodMaterialConstants) (m n : Fin 3 → ℝ) :
    stressQuadForm P m n = 0 ↔ m = 0 ∧ n = 0 := by
  constructor
  · intro hQ
    have hΔ : 0 < P.det23 := P.det23_pos
    have hsos :
        P.det23 * (P.η / P.α * m 0) ^ 2 + P.det23 * (P.η / P.α * m 1) ^ 2 +
          P.det23 * (P.η / P.ζ * n 0) ^ 2 + P.det23 * (P.η / P.ζ * n 1) ^ 2 +
          (P.η ^ 2 * m 2 - P.ι * n 2) ^ 2 + P.det23 * n 2 ^ 2 = 0 := by
      rw [← mul_stressQuadForm_eq_sos, hQ, mul_zero]
    have hηα : P.η / P.α ≠ 0 := div_ne_zero (ne_of_gt P.hη) (ne_of_gt P.hα)
    have hηζ : P.η / P.ζ ≠ 0 := div_ne_zero (ne_of_gt P.hη) (ne_of_gt P.hζ)
    have hm0 : m 0 = 0 := (mul_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (by nlinarith : P.det23 * (P.η / P.α * m 0) ^ 2 = 0)).resolve_left
        (ne_of_gt hΔ)))).resolve_left hηα
    have hm1 : m 1 = 0 := (mul_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (by nlinarith : P.det23 * (P.η / P.α * m 1) ^ 2 = 0)).resolve_left
        (ne_of_gt hΔ)))).resolve_left hηα
    have hn0 : n 0 = 0 := (mul_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (by nlinarith : P.det23 * (P.η / P.ζ * n 0) ^ 2 = 0)).resolve_left
        (ne_of_gt hΔ)))).resolve_left hηζ
    have hn1 : n 1 = 0 := (mul_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (by nlinarith : P.det23 * (P.η / P.ζ * n 1) ^ 2 = 0)).resolve_left
        (ne_of_gt hΔ)))).resolve_left hηζ
    have hn2 : n 2 = 0 := sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (by nlinarith : P.det23 * n 2 ^ 2 = 0)).resolve_left (ne_of_gt hΔ))
    have hm2 : m 2 = 0 := by
      have h5 : P.η ^ 2 * m 2 - P.ι * n 2 = 0 := sq_eq_zero_iff.mp (by nlinarith)
      rw [hn2, mul_zero, sub_zero] at h5
      exact (mul_eq_zero.mp h5).resolve_left (pow_ne_zero 2 (ne_of_gt P.hη))
    exact ⟨by funext i; fin_cases i <;> simp [hm0, hm1, hm2],
      by funext i; fin_cases i <;> simp [hn0, hn1, hn2]⟩
  · rintro ⟨rfl, rfl⟩
    exact stressQuadForm_zero P

/-! ## Forward constitutive relations and strain-limiting bounds -/

/-- Compliance prefactor `(γ ^ p + Q*(m, n) ^ (p / 2)) ^ (-1 / p)`. -/
noncomputable def complianceFactor (P : RodMaterialConstants) (m n : Fin 3 → ℝ) : ℝ :=
  (P.γ ^ P.p + (stressQuadForm P m n) ^ (P.p / 2)) ^ (-(1 / P.p))

/-- Definitional formula for `complianceFactor`. -/
theorem complianceFactor_def (P : RodMaterialConstants) (m n : Fin 3 → ℝ) :
    complianceFactor P m n =
      (P.γ ^ P.p + (stressQuadForm P m n) ^ (P.p / 2)) ^ (-(1 / P.p)) := by rfl

/-- Forward constitutive relation for flexural-torsional strain `u(m, n)`. -/
noncomputable def strainFromStressU (P : RodMaterialConstants) (m n : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![complianceFactor P m n * (1 / P.α ^ 2) * m 0,
    complianceFactor P m n * (1 / P.α ^ 2) * m 1,
    complianceFactor P m n * (1 / P.det23) * (P.η ^ 2 * m 2 - P.ι * n 2)]

@[simp]
theorem strainFromStressU_zero (P : RodMaterialConstants) (m n : Fin 3 → ℝ) :
    strainFromStressU P m n 0 = complianceFactor P m n * (1 / P.α ^ 2) * m 0 := by rfl

@[simp]
theorem strainFromStressU_one (P : RodMaterialConstants) (m n : Fin 3 → ℝ) :
    strainFromStressU P m n 1 = complianceFactor P m n * (1 / P.α ^ 2) * m 1 := by rfl

@[simp]
theorem strainFromStressU_two (P : RodMaterialConstants) (m n : Fin 3 → ℝ) :
    strainFromStressU P m n 2 =
      complianceFactor P m n * (1 / P.det23) * (P.η ^ 2 * m 2 - P.ι * n 2) := by rfl

/-- Forward constitutive relation for shear-extensional strain `v(m, n)`. -/
noncomputable def strainFromStressV (P : RodMaterialConstants) (m n : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![complianceFactor P m n * (1 / P.ζ ^ 2) * n 0,
    complianceFactor P m n * (1 / P.ζ ^ 2) * n 1,
    1 + complianceFactor P m n * (1 / P.det23) * (-P.ι * m 2 + P.β ^ 2 * n 2)]

@[simp]
theorem strainFromStressV_zero (P : RodMaterialConstants) (m n : Fin 3 → ℝ) :
    strainFromStressV P m n 0 = complianceFactor P m n * (1 / P.ζ ^ 2) * n 0 := by rfl

@[simp]
theorem strainFromStressV_one (P : RodMaterialConstants) (m n : Fin 3 → ℝ) :
    strainFromStressV P m n 1 = complianceFactor P m n * (1 / P.ζ ^ 2) * n 1 := by rfl

@[simp]
theorem strainFromStressV_two (P : RodMaterialConstants) (m n : Fin 3 → ℝ) :
    strainFromStressV P m n 2 =
      1 + complianceFactor P m n * (1 / P.det23) * (-P.ι * m 2 + P.β ^ 2 * n 2) := by rfl

/-- Positivity of the compliance prefactor `complianceFactor P m n`. -/
theorem complianceFactor_pos (P : RodMaterialConstants) (m n : Fin 3 → ℝ) :
    0 < complianceFactor P m n := by
  apply rpow_pos_of_pos
  have h1 : 0 < P.γ ^ P.p := rpow_pos_of_pos P.hγ P.p
  have h2 : 0 ≤ (stressQuadForm P m n) ^ (P.p / 2) :=
    rpow_nonneg (stressQuadForm_nonneg P m n) _
  linarith

/-- Evaluation of `Q` on `(u(m, n), v(m, n))`. -/
theorem strainQuadForm_strainFromStress_eq (P : RodMaterialConstants) (m n : Fin 3 → ℝ) :
    strainQuadForm P (strainFromStressU P m n) (strainFromStressV P m n) =
      (P.γ ^ P.p + (stressQuadForm P m n) ^ (P.p / 2)) ^ (-(2 / P.p)) * stressQuadForm P m n := by
  have hα : P.α ≠ 0 := ne_of_gt P.hα
  have hζ : P.ζ ≠ 0 := ne_of_gt P.hζ
  have hΔ : P.det23 ≠ 0 := ne_of_gt P.det23_pos
  have hB : 0 < P.γ ^ P.p + (stressQuadForm P m n) ^ (P.p / 2) := by
    have h1 : 0 < P.γ ^ P.p := rpow_pos_of_pos P.hγ P.p
    have h2 : 0 ≤ (stressQuadForm P m n) ^ (P.p / 2) :=
      rpow_nonneg (stressQuadForm_nonneg P m n) _
    linarith
  have hc2 :
      (complianceFactor P m n) ^ 2 =
        (P.γ ^ P.p + (stressQuadForm P m n) ^ (P.p / 2)) ^ (-(2 / P.p)) := by
    unfold complianceFactor
    rw [← rpow_natCast, ← rpow_mul (le_of_lt hB)]
    congr 1
    push_cast
    ring
  have halg :
      strainQuadForm P (strainFromStressU P m n) (strainFromStressV P m n) =
        (complianceFactor P m n) ^ 2 * stressQuadForm P m n := by
    dsimp [strainQuadForm, stressQuadForm, strainFromStressU, strainFromStressV]
    unfold RodMaterialConstants.det23 at *
    field_simp
    ring
  rw [halg, hc2]

/-- Global strain-limiting inequality: `Q(u(m, n), v(m, n)) < 1` for all `(m, n)`. -/
theorem strainQuadForm_strainFromStress_lt_one (P : RodMaterialConstants) (m n : Fin 3 → ℝ) :
    strainQuadForm P (strainFromStressU P m n) (strainFromStressV P m n) < 1 := by
  rw [strainQuadForm_strainFromStress_eq]
  set q := stressQuadForm P m n
  have hq_nonneg : 0 ≤ q := stressQuadForm_nonneg P m n
  rcases eq_or_lt_of_le hq_nonneg with hq0 | hq_pos
  · simp [← hq0]
  · have hp : 0 < P.p := P.hp
    have hqp : 0 < q ^ (P.p / 2) := rpow_pos_of_pos hq_pos (P.p / 2)
    have hγp : 0 < P.γ ^ P.p := rpow_pos_of_pos P.hγ P.p
    have hlt : q ^ (P.p / 2) < P.γ ^ P.p + q ^ (P.p / 2) := lt_add_of_pos_left _ hγp
    have hneg : -(2 / P.p) < 0 := neg_lt_zero.mpr (div_pos two_pos hp)
    have hrpow :
        (P.γ ^ P.p + q ^ (P.p / 2)) ^ (-(2 / P.p)) < (q ^ (P.p / 2)) ^ (-(2 / P.p)) :=
      rpow_lt_rpow_of_neg hqp hlt hneg
    have hinv : (q ^ (P.p / 2)) ^ (-(2 / P.p)) = q⁻¹ := by
      rw [← rpow_mul hq_nonneg]
      have hexp : (P.p / 2) * (-(2 / P.p)) = -1 := by field_simp
      rw [hexp, rpow_neg_one]
    calc
      (P.γ ^ P.p + q ^ (P.p / 2)) ^ (-(2 / P.p)) * q < q⁻¹ * q := by
        rw [← hinv]
        exact mul_lt_mul_of_pos_right hrpow hq_pos
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hq_pos)

private theorem sqrt_lt_one_div_of_mul_lt_one {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s)
    (hlt : a ^ 2 * s < 1) : Real.sqrt s < 1 / a := by
  have hsq : s < (1 / a) ^ 2 := by
    rw [div_pow, one_pow]
    exact (lt_div_iff₀' (sq_pos_of_pos ha)).mpr hlt
  calc
    Real.sqrt s < Real.sqrt ((1 / a) ^ 2) := Real.sqrt_lt_sqrt hs hsq
    _ = 1 / a := Real.sqrt_sq (div_nonneg zero_le_one (le_of_lt ha))

private theorem abs_lt_mul_rpow_neg_half {c d x : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hlt : d * x ^ 2 < c ^ 2) : |x| < c * d ^ (-(1 / 2 : ℝ)) := by
  have hb_pos : 0 < c * d ^ (-(1 / 2 : ℝ)) := mul_pos hc (rpow_pos_of_pos hd _)
  have hb_sq : (c * d ^ (-(1 / 2 : ℝ))) ^ 2 = c ^ 2 / d := by
    rw [mul_pow, ← rpow_natCast (d ^ _), ← rpow_mul (le_of_lt hd)]
    have hexp : (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 := by norm_num
    rw [hexp, rpow_neg_one, div_eq_mul_inv]
  have hsq : x ^ 2 < (c * d ^ (-(1 / 2 : ℝ))) ^ 2 := hb_sq ▸ (lt_div_iff₀' hd).mpr hlt
  exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq (le_of_lt hb_pos))

/-- Any strain state with `Q(u, v) < 1` satisfies `√(u₁² + u₂²) < 1 / α`. -/
theorem strainQuadForm_lt_one_u01_lt (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq : strainQuadForm P u v < 1) :
    Real.sqrt (u 0 ^ 2 + u 1 ^ 2) < 1 / P.α := by
  have hΔ : 0 ≤ P.det23 := le_of_lt P.det23_pos
  have hdiff : P.β ^ 2 * (strainQuadForm P u v - P.α ^ 2 * (u 0 ^ 2 + u 1 ^ 2)) =
      (P.β * P.ζ * v 0) ^ 2 + (P.β * P.ζ * v 1) ^ 2 +
        (P.β ^ 2 * u 2 + P.ι * (v 2 - 1)) ^ 2 + P.det23 * (v 2 - 1) ^ 2 := by
    unfold strainQuadForm RodMaterialConstants.det23; ring
  have hnonneg : 0 ≤ P.β ^ 2 * (strainQuadForm P u v - P.α ^ 2 * (u 0 ^ 2 + u 1 ^ 2)) := by
    rw [hdiff]; positivity
  have hle : P.α ^ 2 * (u 0 ^ 2 + u 1 ^ 2) ≤ strainQuadForm P u v := by
    linarith [nonneg_of_mul_nonneg_right hnonneg (sq_pos_of_pos P.hβ)]
  exact sqrt_lt_one_div_of_mul_lt_one P.hα (by positivity) (lt_of_le_of_lt hle hq)

/-- Any strain state with `Q(u, v) < 1` satisfies `|u₃| < η (β² η² - ι²)⁻¹/²`. -/
theorem strainQuadForm_lt_one_u2_abs_lt (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq : strainQuadForm P u v < 1) :
    |u 2| < P.η * P.det23 ^ (-(1 / 2 : ℝ)) := by
  have hle : P.det23 * u 2 ^ 2 ≤ P.η ^ 2 * strainQuadForm P u v := by
    rw [mul_strainQuadForm_eq_sos_u2]
    linarith [show 0 ≤ (P.η * P.α * u 0) ^ 2 + (P.η * P.α * u 1) ^ 2 +
      (P.η * P.ζ * v 0) ^ 2 + (P.η * P.ζ * v 1) ^ 2 +
      (P.η ^ 2 * (v 2 - 1) + P.ι * u 2) ^ 2 by positivity]
  exact abs_lt_mul_rpow_neg_half P.hη P.det23_pos
    (lt_of_le_of_lt hle (by simpa using mul_lt_mul_of_pos_left hq (sq_pos_of_pos P.hη)))

/-- Any strain state with `Q(u, v) < 1` satisfies `√(v₁² + v₂²) < 1 / ζ`. -/
theorem strainQuadForm_lt_one_v01_lt (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq : strainQuadForm P u v < 1) :
    Real.sqrt (v 0 ^ 2 + v 1 ^ 2) < 1 / P.ζ := by
  have hΔ : 0 ≤ P.det23 := le_of_lt P.det23_pos
  have hdiff : P.β ^ 2 * (strainQuadForm P u v - P.ζ ^ 2 * (v 0 ^ 2 + v 1 ^ 2)) =
      (P.β * P.α * u 0) ^ 2 + (P.β * P.α * u 1) ^ 2 +
        (P.β ^ 2 * u 2 + P.ι * (v 2 - 1)) ^ 2 + P.det23 * (v 2 - 1) ^ 2 := by
    unfold strainQuadForm RodMaterialConstants.det23; ring
  have hnonneg : 0 ≤ P.β ^ 2 * (strainQuadForm P u v - P.ζ ^ 2 * (v 0 ^ 2 + v 1 ^ 2)) := by
    rw [hdiff]; positivity
  have hle : P.ζ ^ 2 * (v 0 ^ 2 + v 1 ^ 2) ≤ strainQuadForm P u v := by
    linarith [nonneg_of_mul_nonneg_right hnonneg (sq_pos_of_pos P.hβ)]
  exact sqrt_lt_one_div_of_mul_lt_one P.hζ (by positivity) (lt_of_le_of_lt hle hq)

/-- Any strain state with `Q(u, v) < 1` satisfies `|v₃ - 1| < β (β² η² - ι²)⁻¹/²`. -/
theorem strainQuadForm_lt_one_v2_sub_one_abs_lt (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq : strainQuadForm P u v < 1) :
    |v 2 - 1| < P.β * P.det23 ^ (-(1 / 2 : ℝ)) := by
  have hle : P.det23 * (v 2 - 1) ^ 2 ≤ P.β ^ 2 * strainQuadForm P u v := by
    rw [mul_strainQuadForm_eq_sos]
    linarith [show 0 ≤ (P.β * P.α * u 0) ^ 2 + (P.β * P.α * u 1) ^ 2 +
      (P.β * P.ζ * v 0) ^ 2 + (P.β * P.ζ * v 1) ^ 2 +
      (P.β ^ 2 * u 2 + P.ι * (v 2 - 1)) ^ 2 by positivity]
  exact abs_lt_mul_rpow_neg_half P.hβ P.det23_pos
    (lt_of_le_of_lt hle (by simpa using mul_lt_mul_of_pos_left hq (sq_pos_of_pos P.hβ)))

/-- Flexural strain bound `√(u₁² + u₂²) < 1 / α` for `(u(m, n), v(m, n))`. -/
theorem strainFromStress_u01_lt (P : RodMaterialConstants) (m n : Fin 3 → ℝ) :
    Real.sqrt ((strainFromStressU P m n 0) ^ 2 + (strainFromStressU P m n 1) ^ 2) < 1 / P.α :=
  strainQuadForm_lt_one_u01_lt P (strainQuadForm_strainFromStress_lt_one P m n)

/-- Torsional strain bound `|u₃| < η (β² η² - ι²)⁻¹/²` for `(u(m, n), v(m, n))`. -/
theorem strainFromStress_u2_abs_lt (P : RodMaterialConstants) (m n : Fin 3 → ℝ) :
    |strainFromStressU P m n 2| < P.η * P.det23 ^ (-(1 / 2 : ℝ)) :=
  strainQuadForm_lt_one_u2_abs_lt P (strainQuadForm_strainFromStress_lt_one P m n)

/-- Shear strain bound `√(v₁² + v₂²) < 1 / ζ` for `(u(m, n), v(m, n))`. -/
theorem strainFromStress_v01_lt (P : RodMaterialConstants) (m n : Fin 3 → ℝ) :
    Real.sqrt ((strainFromStressV P m n 0) ^ 2 + (strainFromStressV P m n 1) ^ 2) < 1 / P.ζ :=
  strainQuadForm_lt_one_v01_lt P (strainQuadForm_strainFromStress_lt_one P m n)

/-- Extensional strain bound `|v₃ - 1| < β (β² η² - ι²)⁻¹/²` for `(u(m, n), v(m, n))`. -/
theorem strainFromStress_v2_sub_one_abs_lt (P : RodMaterialConstants) (m n : Fin 3 → ℝ) :
    |strainFromStressV P m n 2 - 1| < P.β * P.det23 ^ (-(1 / 2 : ℝ)) :=
  strainQuadForm_lt_one_v2_sub_one_abs_lt P (strainQuadForm_strainFromStress_lt_one P m n)

/-! ## Inverse constitutive relations and mutual inversion -/

/-- Stiffness prefactor `γ * (1 - Q(u, v) ^ (p / 2)) ^ (-1 / p)`. -/
noncomputable def stiffnessFactor (P : RodMaterialConstants) (u v : Fin 3 → ℝ) : ℝ :=
  P.γ * (1 - (strainQuadForm P u v) ^ (P.p / 2)) ^ (-(1 / P.p))

/-- Definitional formula for `stiffnessFactor`. -/
theorem stiffnessFactor_def (P : RodMaterialConstants) (u v : Fin 3 → ℝ) :
    stiffnessFactor P u v =
      P.γ * (1 - (strainQuadForm P u v) ^ (P.p / 2)) ^ (-(1 / P.p)) := by rfl

/-- Inverse constitutive relation for contact couple `m(u, v)` on `{Q(u, v) < 1}`. -/
noncomputable def stressFromStrainM (P : RodMaterialConstants) (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![stiffnessFactor P u v * P.α ^ 2 * u 0,
    stiffnessFactor P u v * P.α ^ 2 * u 1,
    stiffnessFactor P u v * (P.β ^ 2 * u 2 + P.ι * (v 2 - 1))]

@[simp]
theorem stressFromStrainM_zero (P : RodMaterialConstants) (u v : Fin 3 → ℝ) :
    stressFromStrainM P u v 0 = stiffnessFactor P u v * P.α ^ 2 * u 0 := by rfl

@[simp]
theorem stressFromStrainM_one (P : RodMaterialConstants) (u v : Fin 3 → ℝ) :
    stressFromStrainM P u v 1 = stiffnessFactor P u v * P.α ^ 2 * u 1 := by rfl

@[simp]
theorem stressFromStrainM_two (P : RodMaterialConstants) (u v : Fin 3 → ℝ) :
    stressFromStrainM P u v 2 = stiffnessFactor P u v * (P.β ^ 2 * u 2 + P.ι * (v 2 - 1)) := by
  rfl

/-- Inverse constitutive relation for contact force `n(u, v)` on `{Q(u, v) < 1}`. -/
noncomputable def stressFromStrainN (P : RodMaterialConstants) (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![stiffnessFactor P u v * P.ζ ^ 2 * v 0,
    stiffnessFactor P u v * P.ζ ^ 2 * v 1,
    stiffnessFactor P u v * (P.ι * u 2 + P.η ^ 2 * (v 2 - 1))]

@[simp]
theorem stressFromStrainN_zero (P : RodMaterialConstants) (u v : Fin 3 → ℝ) :
    stressFromStrainN P u v 0 = stiffnessFactor P u v * P.ζ ^ 2 * v 0 := by rfl

@[simp]
theorem stressFromStrainN_one (P : RodMaterialConstants) (u v : Fin 3 → ℝ) :
    stressFromStrainN P u v 1 = stiffnessFactor P u v * P.ζ ^ 2 * v 1 := by rfl

@[simp]
theorem stressFromStrainN_two (P : RodMaterialConstants) (u v : Fin 3 → ℝ) :
    stressFromStrainN P u v 2 = stiffnessFactor P u v * (P.ι * u 2 + P.η ^ 2 * (v 2 - 1)) := by
  rfl

/-- Positivity of `1 - Q(u, v) ^ (p / 2)` on the admissible domain `Q(u, v) < 1`. -/
theorem one_sub_strainQuadForm_rpow_pos (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq : strainQuadForm P u v < 1) :
    0 < 1 - (strainQuadForm P u v) ^ (P.p / 2) := by
  have hp2 : 0 < P.p / 2 := half_pos P.hp
  have hlt : (strainQuadForm P u v) ^ (P.p / 2) < (1 : ℝ) ^ (P.p / 2) :=
    rpow_lt_rpow (strainQuadForm_nonneg P u v) hq hp2
  rw [one_rpow] at hlt
  linarith

/-- Positivity of `stiffnessFactor P u v` on the admissible domain `Q(u, v) < 1`. -/
theorem stiffnessFactor_pos (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq : strainQuadForm P u v < 1) :
    0 < stiffnessFactor P u v :=
  mul_pos P.hγ (rpow_pos_of_pos (one_sub_strainQuadForm_rpow_pos P hq) _)

/-- Evaluation of `Q*` on `(m(u, v), n(u, v))` for `Q(u, v) < 1`. -/
theorem stressQuadForm_stressFromStrain_eq (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq : strainQuadForm P u v < 1) :
    stressQuadForm P (stressFromStrainM P u v) (stressFromStrainN P u v) =
      P.γ ^ 2 * (1 - (strainQuadForm P u v) ^ (P.p / 2)) ^ (-(2 / P.p)) *
        strainQuadForm P u v := by
  have hα : P.α ≠ 0 := ne_of_gt P.hα
  have hζ : P.ζ ≠ 0 := ne_of_gt P.hζ
  have hΔ : P.det23 ≠ 0 := ne_of_gt P.det23_pos
  have hA : 0 ≤ 1 - (strainQuadForm P u v) ^ (P.p / 2) :=
    le_of_lt (one_sub_strainQuadForm_rpow_pos P hq)
  have hs2 :
      (stiffnessFactor P u v) ^ 2 =
        P.γ ^ 2 * (1 - (strainQuadForm P u v) ^ (P.p / 2)) ^ (-(2 / P.p)) := by
    unfold stiffnessFactor
    rw [mul_pow, ← rpow_natCast ((1 - _) ^ _), ← rpow_mul hA]
    congr 2
    push_cast
    ring
  have halg :
      stressQuadForm P (stressFromStrainM P u v) (stressFromStrainN P u v) =
        (stiffnessFactor P u v) ^ 2 * strainQuadForm P u v := by
    dsimp [stressQuadForm, strainQuadForm, stressFromStrainM, stressFromStrainN]
    unfold RodMaterialConstants.det23 at *
    have hΔ' : P.η ^ 2 * P.β ^ 2 - P.ι ^ 2 ≠ 0 := fun h => hΔ (by linear_combination h)
    field_simp
    ring
  rw [halg, hs2]

private theorem stiffness_mul_compliance (P : RodMaterialConstants) (m n : Fin 3 → ℝ) :
    stiffnessFactor P (strainFromStressU P m n) (strainFromStressV P m n) *
      complianceFactor P m n = 1 := by
  set q := stressQuadForm P m n
  set B := P.γ ^ P.p + q ^ (P.p / 2)
  have hp : P.p ≠ 0 := ne_of_gt P.hp
  have hγ : 0 < P.γ := P.hγ
  have hγp : 0 < P.γ ^ P.p := rpow_pos_of_pos hγ P.p
  have hqp_nonneg : 0 ≤ q ^ (P.p / 2) := rpow_nonneg (stressQuadForm_nonneg P m n) _
  have hB : 0 < B := by linarith
  have hQ_eq :
      strainQuadForm P (strainFromStressU P m n) (strainFromStressV P m n) =
        B ^ (-(2 / P.p)) * q :=
    strainQuadForm_strainFromStress_eq P m n
  have hQ_rpow :
      (strainQuadForm P (strainFromStressU P m n) (strainFromStressV P m n)) ^ (P.p / 2) =
        B⁻¹ * q ^ (P.p / 2) := by
    rw [hQ_eq, mul_rpow (rpow_nonneg (le_of_lt hB) _) (stressQuadForm_nonneg P m n),
      ← rpow_mul (le_of_lt hB)]
    have hexp : (-(2 / P.p)) * (P.p / 2) = -1 := by field_simp
    rw [hexp, rpow_neg_one]
  have h1sub :
      1 - (strainQuadForm P (strainFromStressU P m n) (strainFromStressV P m n)) ^ (P.p / 2) =
        P.γ ^ P.p * B⁻¹ := by
    rw [hQ_rpow]
    have hB_ne : B ≠ 0 := ne_of_gt hB
    calc
      1 - B⁻¹ * q ^ (P.p / 2) = (B - q ^ (P.p / 2)) * B⁻¹ := by field_simp
      _ = P.γ ^ P.p * B⁻¹ := by simp [B]
  have hs :
      stiffnessFactor P (strainFromStressU P m n) (strainFromStressV P m n) =
        B ^ (1 / P.p) := by
    unfold stiffnessFactor
    rw [h1sub, mul_rpow (le_of_lt hγp) (inv_nonneg.mpr (le_of_lt hB)),
      ← rpow_mul (le_of_lt hγ), inv_rpow (le_of_lt hB), ← rpow_neg (le_of_lt hB)]
    have h1 : P.p * (-(1 / P.p)) = -1 := by field_simp
    have h2 : -(-(1 / P.p)) = 1 / P.p := neg_neg _
    rw [h1, h2, rpow_neg_one, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hγ), one_mul]
  rw [hs]
  change B ^ (1 / P.p) * B ^ (-(1 / P.p)) = 1
  rw [← rpow_add hB, add_neg_cancel, rpow_zero]

private theorem compliance_mul_stiffness (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq : strainQuadForm P u v < 1) :
    complianceFactor P (stressFromStrainM P u v) (stressFromStrainN P u v) *
      stiffnessFactor P u v = 1 := by
  set q := strainQuadForm P u v
  set A := 1 - q ^ (P.p / 2)
  have hp : P.p ≠ 0 := ne_of_gt P.hp
  have hγ : 0 < P.γ := P.hγ
  have hγp : 0 < P.γ ^ P.p := rpow_pos_of_pos hγ P.p
  have hA : 0 < A := one_sub_strainQuadForm_rpow_pos P hq
  have hQ_eq :
      stressQuadForm P (stressFromStrainM P u v) (stressFromStrainN P u v) =
        P.γ ^ 2 * A ^ (-(2 / P.p)) * q :=
    stressQuadForm_stressFromStrain_eq P hq
  have hQ_rpow :
      (stressQuadForm P (stressFromStrainM P u v) (stressFromStrainN P u v)) ^ (P.p / 2) =
        P.γ ^ P.p * A⁻¹ * q ^ (P.p / 2) := by
    rw [hQ_eq, mul_rpow (mul_nonneg (sq_nonneg _) (rpow_nonneg (le_of_lt hA) _))
        (strainQuadForm_nonneg P u v),
      mul_rpow (sq_nonneg _) (rpow_nonneg (le_of_lt hA) _),
      ← rpow_natCast P.γ, ← rpow_mul (le_of_lt hγ), ← rpow_mul (le_of_lt hA)]
    have hexp1 : (2 : ℕ) * (P.p / 2) = P.p := by push_cast; ring
    have hexp2 : (-(2 / P.p)) * (P.p / 2) = -1 := by field_simp
    rw [hexp1, hexp2, rpow_neg_one]
  have hadd :
      P.γ ^ P.p +
        (stressQuadForm P (stressFromStrainM P u v) (stressFromStrainN P u v)) ^ (P.p / 2) =
        P.γ ^ P.p * A⁻¹ := by
    rw [hQ_rpow]
    have hA_ne : A ≠ 0 := ne_of_gt hA
    calc
      P.γ ^ P.p + P.γ ^ P.p * A⁻¹ * q ^ (P.p / 2) =
          P.γ ^ P.p * (A + q ^ (P.p / 2)) * A⁻¹ := by field_simp
      _ = P.γ ^ P.p * A⁻¹ := by simp [A]
  have hc :
      complianceFactor P (stressFromStrainM P u v) (stressFromStrainN P u v) =
        P.γ⁻¹ * A ^ (1 / P.p) := by
    unfold complianceFactor
    rw [hadd, mul_rpow (le_of_lt hγp) (inv_nonneg.mpr (le_of_lt hA)),
      ← rpow_mul (le_of_lt hγ), inv_rpow (le_of_lt hA), ← rpow_neg (le_of_lt hA)]
    have h1 : P.p * (-(1 / P.p)) = -1 := by field_simp
    have h2 : -(-(1 / P.p)) = 1 / P.p := neg_neg _
    rw [h1, h2, rpow_neg_one]
  rw [hc]
  change P.γ⁻¹ * A ^ (1 / P.p) * (P.γ * A ^ (-(1 / P.p))) = 1
  calc
    P.γ⁻¹ * A ^ (1 / P.p) * (P.γ * A ^ (-(1 / P.p))) =
        (P.γ⁻¹ * P.γ) * (A ^ (1 / P.p) * A ^ (-(1 / P.p))) := by ring
    _ = 1 * 1 := by
        rw [inv_mul_cancel₀ (ne_of_gt hγ), ← rpow_add hA, add_neg_cancel, rpow_zero]
    _ = 1 := mul_one 1

/-- Left-inverse property for contact couple `m`. -/
theorem stressFromStrainM_strainFromStress (P : RodMaterialConstants) (m n : Fin 3 → ℝ) :
    stressFromStrainM P (strainFromStressU P m n) (strainFromStressV P m n) = m := by
  have hα : P.α ≠ 0 := ne_of_gt P.hα
  have hΔ : P.det23 ≠ 0 := ne_of_gt P.det23_pos
  have hsc := stiffness_mul_compliance P m n
  set s := stiffnessFactor P (strainFromStressU P m n) (strainFromStressV P m n)
  set c := complianceFactor P m n
  funext i; fin_cases i
  · change s * P.α ^ 2 * (c * (1 / P.α ^ 2) * m 0) = m 0
    linear_combination (P.α ^ 2 * (1 / P.α ^ 2) * m 0) * hsc +
      m 0 * div_self (pow_ne_zero 2 hα)
  · change s * P.α ^ 2 * (c * (1 / P.α ^ 2) * m 1) = m 1
    linear_combination (P.α ^ 2 * (1 / P.α ^ 2) * m 1) * hsc +
      m 1 * div_self (pow_ne_zero 2 hα)
  · change s * (P.β ^ 2 * (c * (1 / P.det23) * (P.η ^ 2 * m 2 - P.ι * n 2)) +
      P.ι * ((1 + c * (1 / P.det23) * (-P.ι * m 2 + P.β ^ 2 * n 2)) - 1)) = m 2
    have halg : s * (P.β ^ 2 * (c * (1 / P.det23) * (P.η ^ 2 * m 2 - P.ι * n 2)) +
        P.ι * ((1 + c * (1 / P.det23) * (-P.ι * m 2 + P.β ^ 2 * n 2)) - 1)) = (s * c) * m 2 := by
      unfold RodMaterialConstants.det23 at *; field_simp; ring
    rw [halg, hsc, one_mul]

/-- Left-inverse property for contact force `n`. -/
theorem stressFromStrainN_strainFromStress (P : RodMaterialConstants) (m n : Fin 3 → ℝ) :
    stressFromStrainN P (strainFromStressU P m n) (strainFromStressV P m n) = n := by
  have hζ : P.ζ ≠ 0 := ne_of_gt P.hζ
  have hΔ : P.det23 ≠ 0 := ne_of_gt P.det23_pos
  have hsc := stiffness_mul_compliance P m n
  set s := stiffnessFactor P (strainFromStressU P m n) (strainFromStressV P m n)
  set c := complianceFactor P m n
  funext i; fin_cases i
  · change s * P.ζ ^ 2 * (c * (1 / P.ζ ^ 2) * n 0) = n 0
    linear_combination (P.ζ ^ 2 * (1 / P.ζ ^ 2) * n 0) * hsc +
      n 0 * div_self (pow_ne_zero 2 hζ)
  · change s * P.ζ ^ 2 * (c * (1 / P.ζ ^ 2) * n 1) = n 1
    linear_combination (P.ζ ^ 2 * (1 / P.ζ ^ 2) * n 1) * hsc +
      n 1 * div_self (pow_ne_zero 2 hζ)
  · change s * (P.ι * (c * (1 / P.det23) * (P.η ^ 2 * m 2 - P.ι * n 2)) +
      P.η ^ 2 * ((1 + c * (1 / P.det23) * (-P.ι * m 2 + P.β ^ 2 * n 2)) - 1)) = n 2
    have halg :
        s * (P.ι * (c * (1 / P.det23) * (P.η ^ 2 * m 2 - P.ι * n 2)) +
          P.η ^ 2 * ((1 + c * (1 / P.det23) * (-P.ι * m 2 + P.β ^ 2 * n 2)) - 1)) =
          (s * c) * n 2 := by
      unfold RodMaterialConstants.det23 at *; field_simp; ring
    rw [halg, hsc, one_mul]

/-- Right-inverse property for flexural-torsional strain `u` when `Q(u, v) < 1`. -/
theorem strainFromStressU_stressFromStrain (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq : strainQuadForm P u v < 1) :
    strainFromStressU P (stressFromStrainM P u v) (stressFromStrainN P u v) = u := by
  have hα : P.α ≠ 0 := ne_of_gt P.hα
  have hΔ : P.det23 ≠ 0 := ne_of_gt P.det23_pos
  have hcs := compliance_mul_stiffness P hq
  set c := complianceFactor P (stressFromStrainM P u v) (stressFromStrainN P u v)
  set s := stiffnessFactor P u v
  funext i; fin_cases i
  · change c * (1 / P.α ^ 2) * (s * P.α ^ 2 * u 0) = u 0
    linear_combination ((1 / P.α ^ 2) * P.α ^ 2 * u 0) * hcs +
      u 0 * div_self (pow_ne_zero 2 hα)
  · change c * (1 / P.α ^ 2) * (s * P.α ^ 2 * u 1) = u 1
    linear_combination ((1 / P.α ^ 2) * P.α ^ 2 * u 1) * hcs +
      u 1 * div_self (pow_ne_zero 2 hα)
  · change c * (1 / P.det23) *
      (P.η ^ 2 * (s * (P.β ^ 2 * u 2 + P.ι * (v 2 - 1))) -
        P.ι * (s * (P.ι * u 2 + P.η ^ 2 * (v 2 - 1)))) = u 2
    have halg : c * (1 / P.det23) * (P.η ^ 2 * (s * (P.β ^ 2 * u 2 + P.ι * (v 2 - 1))) -
        P.ι * (s * (P.ι * u 2 + P.η ^ 2 * (v 2 - 1)))) = (c * s) * u 2 := by
      unfold RodMaterialConstants.det23 at *; field_simp; ring
    rw [halg, hcs, one_mul]

/-- Right-inverse property for shear-extensional strain `v` when `Q(u, v) < 1`. -/
theorem strainFromStressV_stressFromStrain (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq : strainQuadForm P u v < 1) :
    strainFromStressV P (stressFromStrainM P u v) (stressFromStrainN P u v) = v := by
  have hζ : P.ζ ≠ 0 := ne_of_gt P.hζ
  have hΔ : P.det23 ≠ 0 := ne_of_gt P.det23_pos
  have hcs := compliance_mul_stiffness P hq
  set c := complianceFactor P (stressFromStrainM P u v) (stressFromStrainN P u v)
  set s := stiffnessFactor P u v
  funext i; fin_cases i
  · change c * (1 / P.ζ ^ 2) * (s * P.ζ ^ 2 * v 0) = v 0
    linear_combination ((1 / P.ζ ^ 2) * P.ζ ^ 2 * v 0) * hcs +
      v 0 * div_self (pow_ne_zero 2 hζ)
  · change c * (1 / P.ζ ^ 2) * (s * P.ζ ^ 2 * v 1) = v 1
    linear_combination ((1 / P.ζ ^ 2) * P.ζ ^ 2 * v 1) * hcs +
      v 1 * div_self (pow_ne_zero 2 hζ)
  · change 1 + c * (1 / P.det23) *
      (-P.ι * (s * (P.β ^ 2 * u 2 + P.ι * (v 2 - 1))) +
        P.β ^ 2 * (s * (P.ι * u 2 + P.η ^ 2 * (v 2 - 1)))) = v 2
    have halg : 1 + c * (1 / P.det23) * (-P.ι * (s * (P.β ^ 2 * u 2 + P.ι * (v 2 - 1))) +
        P.β ^ 2 * (s * (P.ι * u 2 + P.η ^ 2 * (v 2 - 1)))) = 1 + (c * s) * (v 2 - 1) := by
      unfold RodMaterialConstants.det23 at *; field_simp; ring
    rw [halg, hcs]; ring

/-! ## Constitutive Equilibrium Coupling and Determinant Sharpness -/

/-- A Cosserat rod configuration `cfg` and equilibrium state `eq` satisfy the strain-limiting
constitutive law with parameters `P` if `(u(s), v(s))` equals `(u(m(s), n(s)), v(m(s), n(s)))`
at every `s ∈ [0, cfg.L]`. -/
def IsStrainLimitedEquilibrium (P : RodMaterialConstants) (cfg : RodConfiguration)
    (eq : RodEquilibrium cfg) : Prop :=
  ∀ s ∈ Set.Icc 0 cfg.L,
    cfg.strainU s = strainFromStressU P (eq.coupleComp s) (eq.forceComp s) ∧
      cfg.strainV s = strainFromStressV P (eq.coupleComp s) (eq.forceComp s)

@[simp]
theorem isStrainLimitedEquilibrium_iff (P : RodMaterialConstants) (cfg : RodConfiguration)
    (eq : RodEquilibrium cfg) :
    IsStrainLimitedEquilibrium P cfg eq ↔
      ∀ s ∈ Set.Icc 0 cfg.L,
        cfg.strainU s = strainFromStressU P (eq.coupleComp s) (eq.forceComp s) ∧
          cfg.strainV s = strainFromStressV P (eq.coupleComp s) (eq.forceComp s) := by
  rfl

/-- Every strain-limited equilibrium state satisfies `Q(u(s), v(s)) < 1` on `[0, cfg.L]`. -/
theorem IsStrainLimitedEquilibrium.strainQuadForm_lt_one {P : RodMaterialConstants}
    {cfg : RodConfiguration} {eq : RodEquilibrium cfg}
    (hconst : IsStrainLimitedEquilibrium P cfg eq) {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) :
    strainQuadForm P (cfg.strainU s) (cfg.strainV s) < 1 := by
  rcases hconst s hs with ⟨hu, hv⟩
  rw [hu, hv]
  exact strainQuadForm_strainFromStress_lt_one P _ _

/-- Equivalence between the forward and inverse constitutive formulations on `[0, cfg.L]`. -/
theorem isStrainLimitedEquilibrium_iff_stressFromStrain (P : RodMaterialConstants)
    (cfg : RodConfiguration) (eq : RodEquilibrium cfg) :
    IsStrainLimitedEquilibrium P cfg eq ↔
      ∀ s ∈ Set.Icc 0 cfg.L,
        strainQuadForm P (cfg.strainU s) (cfg.strainV s) < 1 ∧
          eq.coupleComp s = stressFromStrainM P (cfg.strainU s) (cfg.strainV s) ∧
          eq.forceComp s = stressFromStrainN P (cfg.strainU s) (cfg.strainV s) := by
  constructor
  · intro h s hs
    rcases h s hs with ⟨hu, hv⟩
    exact ⟨by rw [hu, hv]; exact strainQuadForm_strainFromStress_lt_one P _ _,
      by rw [hu, hv, stressFromStrainM_strainFromStress],
      by rw [hu, hv, stressFromStrainN_strainFromStress]⟩
  · intro h s hs
    rcases h s hs with ⟨hq, hm, hn⟩
    exact ⟨by rw [hm, hn, strainFromStressU_stressFromStrain P hq],
      by rw [hm, hn, strainFromStressV_stressFromStrain P hq]⟩

/-- The stress-free straight reference rod satisfies the strain-limiting constitutive law for all
material parameters `P` and reference lengths `L > 0`. -/
theorem unstressedStraightRod_isStrainLimitedEquilibrium (P : RodMaterialConstants)
    (L : ℝ) (hL : 0 < L) :
    IsStrainLimitedEquilibrium P (straightRod L hL) (unstressedStraightRod L hL) := by
  intro s _
  have hc0 : (unstressedStraightRod L hL).coupleComp s = 0 := by ext k; simp
  have hf0 : (unstressedStraightRod L hL).forceComp s = 0 := by ext k; simp
  rw [straightRod_strainU, straightRod_strainV, hc0, hf0]
  exact ⟨by funext k; fin_cases k <;> simp, by funext k; fin_cases k <;> simp⟩

/-- Witness showing that positive parameters `(α, β, γ, ζ, η)` satisfying the printed inequality
`α ^ 2 * β ^ 2 - ι ^ 2 > 0` need not make `Q(u, v)` positive-definite when `β ^ 2 * η ^ 2 - ι ^ 2`
is negative. -/
theorem exists_alpha_beta_pos_det_not_posDef :
    ∃ (α β γ ζ η ι : ℝ) (u v : Fin 3 → ℝ),
      0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < ζ ∧ 0 < η ∧ 0 < α ^ 2 * β ^ 2 - ι ^ 2 ∧
        α ^ 2 * (u 0 ^ 2 + u 1 ^ 2) + β ^ 2 * u 2 ^ 2 + ζ ^ 2 * (v 0 ^ 2 + v 1 ^ 2) +
          η ^ 2 * (v 2 - 1) ^ 2 + 2 * ι * u 2 * (v 2 - 1) < 0 :=
  ⟨2, 1, 1, 1, 1 / 2, 1, ![0, 0, 1], ![0, 0, 0], by norm_num⟩

end Papers.arxiv_2205_10875
