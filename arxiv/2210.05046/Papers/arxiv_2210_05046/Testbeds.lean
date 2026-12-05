module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darshan Gadginmath, Vishaal Krishnan,
   Fabio Pasqualetti, "Data-Driven Feedback Linearization using the Koopman Generator",
   arXiv:2210.05046 (v1), https://arxiv.org/abs/2210.05046. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Papers.arxiv_2210_05046.Defs

import Mathlib.RingTheory.Polynomial.Hermite.Gaussian

/-!
# Analytical Testbeds and Probabilist's Hermite Dictionary

This module formalizes the probabilist's Hermite polynomial dictionary basis identities and the two
nonlinear control-affine analytical testbeds (the modified Van der Pol oscillator and the
six-dimensional nonlinear system) for `arXiv:2210.05046v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2210.05046».hermite_eval_eq_rodrigues`,
  `Papers.«arxiv-2210.05046».hermite_zero_to_four`,
  `Papers.«arxiv-2210.05046».hermite_eval_zero_to_four`: Rodrigues differential representation and
  explicit polynomial and evaluation formulas for the probabilist's Hermite polynomials `H_0`
  through `H_4` over `ℝ`.
* `Papers.«arxiv-2210.05046».vanderPolF`, `Papers.«arxiv-2210.05046».vanderPolG`,
  `Papers.«arxiv-2210.05046».vanderPolDomain`,
  `Papers.«arxiv-2210.05046».vanderPol_hasRelativeDegreeOn_fst`,
  `Papers.«arxiv-2210.05046».vanderPol_linearizingAlpha_fst`,
  `Papers.«arxiv-2210.05046».vanderPol_linearizingBeta_fst`,
  `Papers.«arxiv-2210.05046».vanderPol_normalForm_fst`,
  `Papers.«arxiv-2210.05046».vanderPolUnscaledAlpha`,
  `Papers.«arxiv-2210.05046».vanderPol_unscaled_alpha_not_normalForm`,
  `Papers.«arxiv-2210.05046».vanderPol_hasRelativeDegreeOn_half_sq`: full-state and output
  feedback linearization of the modified Van der Pol oscillator.
* `Papers.«arxiv-2210.05046».sixDimTestbedF`, `Papers.«arxiv-2210.05046».sixDimTestbedG`,
  `Papers.«arxiv-2210.05046».sixDimTestbed_stateTransform`,
  `Papers.«arxiv-2210.05046».sixDimTestbed_hasRelativeDegreeOn`: drift and input vector fields,
  iterated Lie-derivative state coordinates, and full-state relative degree `6` of the
  six-dimensional nonlinear testbed system.

## Source correspondence

* `main_2.tex` (`arXiv:2210.05046v1`):
  - Section IV dictionary setup (lines 1088–1095): `hermite_eval_eq_rodrigues`,
    `hermite_zero_to_four`, `hermite_eval_zero_to_four`.
  - Subsection IV-A (`\label{sec:vanderpol}`, `\label{eqn:vanderpol}`, lines 1096–1108,
    1119–1160): `vanderPolF`, `vanderPolG`, `vanderPolDomain`, `vanderPol_hasRelativeDegreeOn_fst`,
    `vanderPol_linearizingAlpha_fst`, `vanderPol_linearizingBeta_fst`, `vanderPol_normalForm_fst`,
    `vanderPolUnscaledAlpha`, `vanderPol_unscaled_alpha_not_normalForm`,
    `vanderPol_hasRelativeDegreeOn_half_sq`.
  - Subsection IV-A (`\label{eqn:complex-sys}`, lines 1109–1118): `sixDimTestbedF`,
    `sixDimTestbedG`, `sixDimTestbed_stateTransform`, `sixDimTestbed_hasRelativeDegreeOn`.

## Formalization notes

* Subsection IV-A.1 prose (line 1122): the drift-cancelling feedback term for the modified
  Van der Pol oscillator requires the input-gain factor `(1 - x_2^2)⁻¹`; see
  `vanderPol_linearizingAlpha_fst`, `vanderPol_unscaled_alpha_not_normalForm`, and
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2210_05046

open Polynomial

/-! ### 1. Probabilist's Hermite polynomial dictionary basis -/

section HermiteDictionary

/-- Real evaluation of `Polynomial.hermite n` agrees with Rodrigues' differential formula
`(-1)^n exp(x² / 2) (d^n / dx^n) exp(-x² / 2)`. -/
theorem hermite_eval_eq_rodrigues (n : ℕ) (x : ℝ) :
    ((Polynomial.hermite n).map (Int.castRingHom ℝ)).eval x =
      (-1 : ℝ) ^ n * Real.exp (x ^ 2 / 2) * deriv^[n] (fun y ↦ Real.exp (-(y ^ 2 / 2))) x := by
  have haeval : ((Polynomial.hermite n).map (Int.castRingHom ℝ)).eval x =
      Polynomial.aeval x (Polynomial.hermite n) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    rfl
  rw [haeval, Polynomial.hermite_eq_deriv_gaussian']
  ring

/-- Explicit polynomial forms over `ℝ` of the probabilist's Hermite polynomials `H_0` through
`H_4`: `1`, `X`, `X² - 1`, `X³ - 3 X`, and `X⁴ - 6 X² + 3`. -/
theorem hermite_zero_to_four :
    (Polynomial.hermite 0).map (Int.castRingHom ℝ) = 1 ∧
      (Polynomial.hermite 1).map (Int.castRingHom ℝ) = X ∧
      (Polynomial.hermite 2).map (Int.castRingHom ℝ) = X ^ 2 - 1 ∧
      (Polynomial.hermite 3).map (Int.castRingHom ℝ) = X ^ 3 - 3 * X ∧
      (Polynomial.hermite 4).map (Int.castRingHom ℝ) = X ^ 4 - 6 * X ^ 2 + 3 :=
  ⟨by simp, by simp, by simp; ring, by simp; ring, by simp; ring⟩

/-- Pointwise evaluation formulas on `x : ℝ` for the probabilist's Hermite polynomials `H_0`
through `H_4`: `1`, `x`, `x² - 1`, `x³ - 3 x`, and `x⁴ - 6 x² + 3`. -/
theorem hermite_eval_zero_to_four (x : ℝ) :
    ((Polynomial.hermite 0).map (Int.castRingHom ℝ)).eval x = 1 ∧
      ((Polynomial.hermite 1).map (Int.castRingHom ℝ)).eval x = x ∧
      ((Polynomial.hermite 2).map (Int.castRingHom ℝ)).eval x = x ^ 2 - 1 ∧
      ((Polynomial.hermite 3).map (Int.castRingHom ℝ)).eval x = x ^ 3 - 3 * x ∧
      ((Polynomial.hermite 4).map (Int.castRingHom ℝ)).eval x = x ^ 4 - 6 * x ^ 2 + 3 := by
  rcases hermite_zero_to_four with ⟨h0, h1, h2, h3, h4⟩
  rw [h0, h1, h2, h3, h4]
  simp

end HermiteDictionary

/-! ### 2. Coordinate Lie-derivative helpers on `EuclideanSpace ℝ (Fin n)` -/

section CoordHelpers

private lemma hasFDerivAt_sq_of_hasFDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q : F → ℝ} {dq : F →L[ℝ] ℝ} {x : F} (hq : HasFDerivAt q dq x) :
    HasFDerivAt (fun y ↦ (q y) ^ 2) ((2 * q x) • dq) x := by
  convert hq.mul hq using 1
  · ext y; simp [sq]
  · ext δ; simp only [add_apply, smul_apply, smul_eq_mul]; ring

private lemma hasFDerivAt_euclid_coord {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt

private lemma lieDeriv_coord_apply {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    lieDeriv v (fun y ↦ y i) x = (v x) i := by
  rw [lieDeriv_apply, (hasFDerivAt_euclid_coord i x).fderiv]
  rfl

private lemma lieDeriv_const_mul_coord_apply {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : ℝ) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    lieDeriv v (fun y ↦ c * y i) x = c * (v x) i := by
  rw [lieDeriv_apply, ((hasFDerivAt_euclid_coord i x).const_mul c).fderiv]
  simp only [smul_apply, smul_eq_mul]
  rfl

end CoordHelpers

/-! ### 3. Modified Van der Pol oscillator analytical testbed -/

section VanDerPol

/-- Drift vector field `f(x) = (x₂, -x₁ + (1/2)(1 - x₁²) x₂)` of the modified Van der Pol
oscillator on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def vanderPolF (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 1, -x 0 + (1 / 2 : ℝ) * (1 - (x 0) ^ 2) * x 1]

theorem vanderPolF_def :
    vanderPolF =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 ![x 1, -x 0 + (1 / 2 : ℝ) * (1 - (x 0) ^ 2) * x 1] := by rfl

@[simp, grind =]
theorem vanderPolF_apply (x : EuclideanSpace ℝ (Fin 2)) :
    vanderPolF x = WithLp.toLp 2 ![x 1, -x 0 + (1 / 2 : ℝ) * (1 - (x 0) ^ 2) * x 1] := by rfl

/-- Control input vector field `g(x) = (0, 1 - x₂²)` of the modified Van der Pol oscillator on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def vanderPolG (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, 1 - (x 1) ^ 2]

theorem vanderPolG_def :
    vanderPolG = fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![0, 1 - (x 1) ^ 2] := by rfl

@[simp, grind =]
theorem vanderPolG_apply (x : EuclideanSpace ℝ (Fin 2)) :
    vanderPolG x = WithLp.toLp 2 ![0, 1 - (x 1) ^ 2] := by rfl

/-- Nonsingular control-gain domain `{x ∈ ℝ² | x₂² ≠ 1}` for full-state feedback linearization
of the modified Van der Pol oscillator. -/
def vanderPolDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (x 1) ^ 2 ≠ 1}

theorem vanderPolDomain_def :
    vanderPolDomain = {x : EuclideanSpace ℝ (Fin 2) | (x 1) ^ 2 ≠ 1} := by rfl

@[simp, grind =]
theorem mem_vanderPolDomain {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ vanderPolDomain ↔ (x 1) ^ 2 ≠ 1 := by rfl

private lemma vanderPol_lieDeriv_fst :
    lieDeriv vanderPolF (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) = fun x ↦ x 1 := by
  ext x; rw [lieDeriv_coord_apply, vanderPolF_apply]; rfl

/-- Full-state output `h(x) = x₁` has relative degree `2` for `(vanderPolF, vanderPolG)` on
`vanderPolDomain = {x | x₂² ≠ 1}`. -/
theorem vanderPol_hasRelativeDegreeOn_fst :
    HasRelativeDegreeOn vanderPolF vanderPolG vanderPolDomain 2 (fun x ↦ x 0) := by
  rw [hasRelativeDegreeOn_iff]
  refine ⟨by omega, ?_, ?_⟩
  · intro k hk x _
    have hk0 : k = 0 := by omega
    subst hk0
    rw [lieDeriv_iterate_zero, lieDeriv_coord_apply, vanderPolG_apply]; rfl
  · intro x hx
    change lieDeriv vanderPolG (lieDeriv vanderPolF (fun y ↦ y 0)) x ≠ 0
    rw [vanderPol_lieDeriv_fst, lieDeriv_coord_apply, vanderPolG_apply]
    change (1 : ℝ) - (x 1) ^ 2 ≠ 0
    exact sub_ne_zero.mpr (Ne.symm hx)

/-- Exact model-based drift-cancellation feedback law for `h(x) = x₁` on the modified
Van der Pol oscillator:
`α(x) = (1 - x₂²)⁻¹ * (x₁ - (1/2)(1 - x₁²) x₂)`. -/
theorem vanderPol_linearizingAlpha_fst (x : EuclideanSpace ℝ (Fin 2)) :
    linearizingAlpha vanderPolF vanderPolG 2 (fun y ↦ y 0) x =
      (1 - (x 1) ^ 2)⁻¹ * (x 0 - (1 / 2 : ℝ) * (1 - (x 0) ^ 2) * x 1) := by
  rw [linearizingAlpha_apply]
  have h1 : (lieDeriv vanderPolF)^[2 - 1] (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) =
      fun y ↦ y 1 := vanderPol_lieDeriv_fst
  have h2 : (lieDeriv vanderPolF)^[2] (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x =
      -x 0 + (1 / 2 : ℝ) * (1 - (x 0) ^ 2) * x 1 := by
    rw [lieDeriv_iterate_succ_apply, Function.iterate_one, vanderPol_lieDeriv_fst,
      lieDeriv_coord_apply, vanderPolF_apply]
    rfl
  rw [h1, h2, lieDeriv_coord_apply, vanderPolG_apply]
  change -((1 : ℝ) - (x 1) ^ 2)⁻¹ * (-x 0 + (1 / 2 : ℝ) * (1 - (x 0) ^ 2) * x 1) = _
  ring

/-- Exact model-based input-scaling feedback law `β(x) = (1 - x₂²)⁻¹` for `h(x) = x₁` on the
modified Van der Pol oscillator. -/
theorem vanderPol_linearizingBeta_fst (x : EuclideanSpace ℝ (Fin 2)) :
    linearizingBeta vanderPolF vanderPolG 2 (fun y ↦ y 0) x = (1 - (x 1) ^ 2)⁻¹ := by
  rw [linearizingBeta_apply]
  have h1 : (lieDeriv vanderPolF)^[2 - 1] (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) =
      fun y ↦ y 1 := vanderPol_lieDeriv_fst
  rw [h1, lieDeriv_coord_apply, vanderPolG_apply]; rfl

/-- For every `x ∈ vanderPolDomain` and external input `v : ℝ`, applying the model-based
feedback law `u = α(x) + β(x) v` transforms `(vanderPolF, vanderPolG)` into the Brunovsky
double-integrator normal form `(x₂, v)`. -/
theorem vanderPol_normalForm_fst {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ vanderPolDomain)
    (v : ℝ) :
    controlAffineSys vanderPolF vanderPolG x
        (linearizingAlpha vanderPolF vanderPolG 2 (fun y ↦ y 0) x +
          linearizingBeta vanderPolF vanderPolG 2 (fun y ↦ y 0) x * v) =
      WithLp.toLp 2 ![x 1, v] := by
  have hne : (1 : ℝ) - (x 1) ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  rw [controlAffineSys_apply, vanderPol_linearizingAlpha_fst, vanderPol_linearizingBeta_fst,
    vanderPolF_apply, vanderPolG_apply]
  ext i; fin_cases i
  · simp
  · change (-x 0 + (1 / 2 : ℝ) * (1 - (x 0) ^ 2) * x 1) +
        (((1 - (x 1) ^ 2)⁻¹ * (x 0 - (1 / 2 : ℝ) * (1 - (x 0) ^ 2) * x 1) +
          (1 - (x 1) ^ 2)⁻¹ * v) * (1 - (x 1) ^ 2)) = v
    field_simp [hne]; ring

/-- Unscaled drift expression `x₁ - (1/2)(1 - x₁²) x₂` omitting the factor `(1 - x₂²)⁻¹`. -/
noncomputable def vanderPolUnscaledAlpha (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 - (1 / 2 : ℝ) * (1 - (x 0) ^ 2) * x 1

theorem vanderPolUnscaledAlpha_def :
    vanderPolUnscaledAlpha =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 - (1 / 2 : ℝ) * (1 - (x 0) ^ 2) * x 1 := by rfl

@[simp, grind =]
theorem vanderPolUnscaledAlpha_apply (x : EuclideanSpace ℝ (Fin 2)) :
    vanderPolUnscaledAlpha x = x 0 - (1 / 2 : ℝ) * (1 - (x 0) ^ 2) * x 1 := by rfl

/-- Concrete counterexample at `x = (1, 2) ∈ vanderPolDomain` showing that omitting `(1 - x₂²)⁻¹`
in `vanderPolUnscaledAlpha` fails to cancel the nonlinear drift at `v = 0`, yielding second
coordinate `-4 ≠ 0`. -/
theorem vanderPol_unscaled_alpha_not_normalForm :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    x ∈ vanderPolDomain ∧
      (controlAffineSys vanderPolF vanderPolG x
        (vanderPolUnscaledAlpha x +
          linearizingBeta vanderPolF vanderPolG 2 (fun y ↦ y 0) x * 0)) 1 = -4 := by
  intro x
  have hx0 : x 0 = 1 := rfl
  have hx1 : x 1 = 2 := rfl
  refine ⟨?_, ?_⟩
  · rw [mem_vanderPolDomain, hx1]; norm_num
  · rw [controlAffineSys_apply, vanderPolUnscaledAlpha_apply, vanderPol_linearizingBeta_fst,
      vanderPolF_apply, vanderPolG_apply]
    change (-x 0 + (1 / 2 : ℝ) * (1 - (x 0) ^ 2) * x 1) +
        (x 0 - (1 / 2 : ℝ) * (1 - (x 0) ^ 2) * x 1 + (1 - (x 1) ^ 2)⁻¹ * 0) *
          (1 - (x 1) ^ 2) = -4
    rw [hx0, hx1]; norm_num

/-- Output `h(x) = (1/2) x₁²` has relative degree `2` for `(vanderPolF, vanderPolG)` on the
nonsingular domain `{x ∈ ℝ² | x₁ ≠ 0 ∧ x₂² ≠ 1}`. -/
theorem vanderPol_hasRelativeDegreeOn_half_sq :
    HasRelativeDegreeOn vanderPolF vanderPolG
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ≠ 0 ∧ (x 1) ^ 2 ≠ 1} 2
      (fun x ↦ (1 / 2 : ℝ) * (x 0) ^ 2) := by
  have hep : ∀ (i : Fin 2) (w : EuclideanSpace ℝ (Fin 2)),
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) w = w i := fun _ _ ↦ rfl
  have hh0 : ∀ (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x : EuclideanSpace ℝ (Fin 2)),
      lieDeriv v (fun y ↦ (1 / 2 : ℝ) * (y 0) ^ 2) x = x 0 * (v x) 0 := by
    intro v x
    have hfd := (hasFDerivAt_sq_of_hasFDerivAt
      (hasFDerivAt_euclid_coord 0 x)).const_mul (1 / 2 : ℝ)
    rw [lieDeriv_apply, hfd.fderiv]
    simp only [smul_apply, hep, smul_eq_mul]; ring
  have hLf : lieDeriv vanderPolF (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (y 0) ^ 2) =
      fun x ↦ x 0 * x 1 := by
    ext x; rw [hh0, vanderPolF_apply]; rfl
  rw [hasRelativeDegreeOn_iff]
  refine ⟨by omega, ?_, ?_⟩
  · intro k hk x _
    have hk0 : k = 0 := by omega
    subst hk0
    rw [lieDeriv_iterate_zero, hh0, vanderPolG_apply]
    change x 0 * (0 : ℝ) = 0; ring
  · intro x hx
    change lieDeriv vanderPolG
      (lieDeriv vanderPolF (fun y ↦ (1 / 2 : ℝ) * (y 0) ^ 2)) x ≠ 0
    rw [hLf]
    have hprod : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 * y 1)
        (x 0 • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
          x 1 • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x :=
      (hasFDerivAt_euclid_coord 0 x).mul (hasFDerivAt_euclid_coord 1 x)
    have hval : lieDeriv vanderPolG (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 * y 1) x =
        x 0 * (1 - (x 1) ^ 2) := by
      rw [lieDeriv_apply, hprod.fderiv]
      simp only [add_apply, smul_apply, hep, smul_eq_mul, vanderPolG_apply]
      change x 0 * ((1 : ℝ) - (x 1) ^ 2) + x 1 * 0 = x 0 * (1 - (x 1) ^ 2); ring
    rw [hval]
    exact mul_ne_zero hx.1 (sub_ne_zero.mpr (Ne.symm hx.2))

end VanDerPol

/-! ### 4. Six-dimensional nonlinear analytical testbed -/

section SixDimTestbed

/-- Drift vector field of the six-dimensional nonlinear testbed system with parameter vector
`a : Fin 10 → ℝ` (indexing `a₁, …, a₁₀` as `a 0, …, a 9`) on `EuclideanSpace ℝ (Fin 6)`:
`(a₀ x₂, a₁ x₃, a₂ x₄, a₃ x₅, a₄ x₆, a₅ x₁² - a₆ sin(x₂) + a₇ x₃² + a₈ x₄²)`. -/
noncomputable def sixDimTestbedF (a : Fin 10 → ℝ)
    (x : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2
    ![a 0 * x 1, a 1 * x 2, a 2 * x 3, a 3 * x 4, a 4 * x 5,
      a 5 * (x 0) ^ 2 - a 6 * Real.sin (x 1) + a 7 * (x 2) ^ 2 + a 8 * (x 3) ^ 2]

theorem sixDimTestbedF_def (a : Fin 10 → ℝ) :
    sixDimTestbedF a =
      fun x : EuclideanSpace ℝ (Fin 6) ↦
        WithLp.toLp 2
          ![a 0 * x 1, a 1 * x 2, a 2 * x 3, a 3 * x 4, a 4 * x 5,
            a 5 * (x 0) ^ 2 - a 6 * Real.sin (x 1) + a 7 * (x 2) ^ 2 + a 8 * (x 3) ^ 2] := by
  rfl

@[simp, grind =]
theorem sixDimTestbedF_apply (a : Fin 10 → ℝ) (x : EuclideanSpace ℝ (Fin 6)) :
    sixDimTestbedF a x =
      WithLp.toLp 2
        ![a 0 * x 1, a 1 * x 2, a 2 * x 3, a 3 * x 4, a 4 * x 5,
          a 5 * (x 0) ^ 2 - a 6 * Real.sin (x 1) + a 7 * (x 2) ^ 2 + a 8 * (x 3) ^ 2] := by
  rfl

/-- Control input vector field `(0, 0, 0, 0, 0, a₉ (1 - x₁²))` of the six-dimensional nonlinear
testbed system on `EuclideanSpace ℝ (Fin 6)`. -/
noncomputable def sixDimTestbedG (a : Fin 10 → ℝ)
    (x : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![0, 0, 0, 0, 0, a 9 * (1 - (x 0) ^ 2)]

theorem sixDimTestbedG_def (a : Fin 10 → ℝ) :
    sixDimTestbedG a =
      fun x : EuclideanSpace ℝ (Fin 6) ↦
        WithLp.toLp 2 ![0, 0, 0, 0, 0, a 9 * (1 - (x 0) ^ 2)] := by
  rfl

@[simp, grind =]
theorem sixDimTestbedG_apply (a : Fin 10 → ℝ) (x : EuclideanSpace ℝ (Fin 6)) :
    sixDimTestbedG a x =
      WithLp.toLp 2 ![0, 0, 0, 0, 0, a 9 * (1 - (x 0) ^ 2)] := by
  rfl

private lemma sixDimTestbed_lieDeriv_iter (a : Fin 10 → ℝ) :
    (lieDeriv (sixDimTestbedF a))^[0] (fun y : EuclideanSpace ℝ (Fin 6) ↦ y 0) =
        (fun x ↦ x 0) ∧
      (lieDeriv (sixDimTestbedF a))^[1] (fun y : EuclideanSpace ℝ (Fin 6) ↦ y 0) =
        (fun x ↦ a 0 * x 1) ∧
      (lieDeriv (sixDimTestbedF a))^[2] (fun y : EuclideanSpace ℝ (Fin 6) ↦ y 0) =
        (fun x ↦ (a 0 * a 1) * x 2) ∧
      (lieDeriv (sixDimTestbedF a))^[3] (fun y : EuclideanSpace ℝ (Fin 6) ↦ y 0) =
        (fun x ↦ (a 0 * a 1 * a 2) * x 3) ∧
      (lieDeriv (sixDimTestbedF a))^[4] (fun y : EuclideanSpace ℝ (Fin 6) ↦ y 0) =
        (fun x ↦ (a 0 * a 1 * a 2 * a 3) * x 4) ∧
      (lieDeriv (sixDimTestbedF a))^[5] (fun y : EuclideanSpace ℝ (Fin 6) ↦ y 0) =
        (fun x ↦ (a 0 * a 1 * a 2 * a 3 * a 4) * x 5) := by
  have h0 : (lieDeriv (sixDimTestbedF a))^[0] (fun y : EuclideanSpace ℝ (Fin 6) ↦ y 0) =
      fun x ↦ x 0 := rfl
  have h1 : (lieDeriv (sixDimTestbedF a))^[1] (fun y : EuclideanSpace ℝ (Fin 6) ↦ y 0) =
      fun x ↦ a 0 * x 1 := by
    ext x
    rw [Function.iterate_one, lieDeriv_coord_apply, sixDimTestbedF_apply]
    rfl
  have h2 : (lieDeriv (sixDimTestbedF a))^[2] (fun y : EuclideanSpace ℝ (Fin 6) ↦ y 0) =
      fun x ↦ (a 0 * a 1) * x 2 := by
    ext x
    rw [lieDeriv_iterate_succ_apply, h1, lieDeriv_const_mul_coord_apply, sixDimTestbedF_apply]
    change a 0 * (a 1 * x 2) = (a 0 * a 1) * x 2
    ring
  have h3 : (lieDeriv (sixDimTestbedF a))^[3] (fun y : EuclideanSpace ℝ (Fin 6) ↦ y 0) =
      fun x ↦ (a 0 * a 1 * a 2) * x 3 := by
    ext x
    rw [lieDeriv_iterate_succ_apply, h2, lieDeriv_const_mul_coord_apply, sixDimTestbedF_apply]
    change (a 0 * a 1) * (a 2 * x 3) = (a 0 * a 1 * a 2) * x 3
    ring
  have h4 : (lieDeriv (sixDimTestbedF a))^[4] (fun y : EuclideanSpace ℝ (Fin 6) ↦ y 0) =
      fun x ↦ (a 0 * a 1 * a 2 * a 3) * x 4 := by
    ext x
    rw [lieDeriv_iterate_succ_apply, h3, lieDeriv_const_mul_coord_apply, sixDimTestbedF_apply]
    change (a 0 * a 1 * a 2) * (a 3 * x 4) = (a 0 * a 1 * a 2 * a 3) * x 4
    ring
  have h5 : (lieDeriv (sixDimTestbedF a))^[5] (fun y : EuclideanSpace ℝ (Fin 6) ↦ y 0) =
      fun x ↦ (a 0 * a 1 * a 2 * a 3 * a 4) * x 5 := by
    ext x
    rw [lieDeriv_iterate_succ_apply, h4, lieDeriv_const_mul_coord_apply, sixDimTestbedF_apply]
    change (a 0 * a 1 * a 2 * a 3) * (a 4 * x 5) = (a 0 * a 1 * a 2 * a 3 * a 4) * x 5
    ring
  exact ⟨h0, h1, h2, h3, h4, h5⟩

/-- Explicit six-dimensional Brunovsky state transformation
`stateTransform (sixDimTestbedF a) 6 (fun x ↦ x 0) x` obtained by iterated Lie differentiation of
`h(x) = x₁`. -/
theorem sixDimTestbed_stateTransform (a : Fin 10 → ℝ) (x : EuclideanSpace ℝ (Fin 6)) :
    stateTransform (sixDimTestbedF a) 6 (fun y ↦ y 0) x =
      ![x 0, a 0 * x 1, (a 0 * a 1) * x 2, (a 0 * a 1 * a 2) * x 3,
        (a 0 * a 1 * a 2 * a 3) * x 4, (a 0 * a 1 * a 2 * a 3 * a 4) * x 5] := by
  rcases sixDimTestbed_lieDeriv_iter a with ⟨h0, h1, h2, h3, h4, h5⟩
  ext i
  rw [stateTransform_apply]
  fin_cases i
  · exact congrFun h0 x
  · exact congrFun h1 x
  · exact congrFun h2 x
  · exact congrFun h3 x
  · exact congrFun h4 x
  · exact congrFun h5 x

/-- Whenever the chain and input couplings `a 0`, `a 1`, `a 2`, `a 3`, `a 4`, and `a 9` are
nonzero, the first state coordinate `h(x) = x₁` has full relative degree `6` for
`(sixDimTestbedF a, sixDimTestbedG a)` on `{x ∈ ℝ⁶ | x₁² ≠ 1}`, confirming full-state feedback
linearizability. -/
theorem sixDimTestbed_hasRelativeDegreeOn {a : Fin 10 → ℝ}
    (ha0 : a 0 ≠ 0) (ha1 : a 1 ≠ 0) (ha2 : a 2 ≠ 0) (ha3 : a 3 ≠ 0) (ha4 : a 4 ≠ 0)
    (ha9 : a 9 ≠ 0) :
    HasRelativeDegreeOn (sixDimTestbedF a) (sixDimTestbedG a)
      {x : EuclideanSpace ℝ (Fin 6) | (x 0) ^ 2 ≠ 1} 6 (fun x ↦ x 0) := by
  rcases sixDimTestbed_lieDeriv_iter a with ⟨h0, h1, h2, h3, h4, h5⟩
  rw [hasRelativeDegreeOn_iff]
  refine ⟨by omega, ?_, ?_⟩
  · intro k hk x _
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl
    · rw [h0, lieDeriv_coord_apply, sixDimTestbedG_apply]; rfl
    · rw [h1, lieDeriv_const_mul_coord_apply, sixDimTestbedG_apply]
      change a 0 * (0 : ℝ) = 0; ring
    · rw [h2, lieDeriv_const_mul_coord_apply, sixDimTestbedG_apply]
      change (a 0 * a 1) * (0 : ℝ) = 0; ring
    · rw [h3, lieDeriv_const_mul_coord_apply, sixDimTestbedG_apply]
      change (a 0 * a 1 * a 2) * (0 : ℝ) = 0; ring
    · rw [h4, lieDeriv_const_mul_coord_apply, sixDimTestbedG_apply]
      change (a 0 * a 1 * a 2 * a 3) * (0 : ℝ) = 0; ring
  · intro x hx
    change lieDeriv (sixDimTestbedG a)
      ((lieDeriv (sixDimTestbedF a))^[5] (fun y ↦ y 0)) x ≠ 0
    rw [h5, lieDeriv_const_mul_coord_apply, sixDimTestbedG_apply]
    change (a 0 * a 1 * a 2 * a 3 * a 4) * (a 9 * (1 - (x 0) ^ 2)) ≠ 0
    have hchain : a 0 * a 1 * a 2 * a 3 * a 4 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha0 ha1) ha2) ha3) ha4
    have hgain : a 9 * (1 - (x 0) ^ 2) ≠ 0 :=
      mul_ne_zero ha9 (sub_ne_zero.mpr (Ne.symm hx))
    exact mul_ne_zero hchain hgain

end SixDimTestbed

end Papers.arxiv_2210_05046
