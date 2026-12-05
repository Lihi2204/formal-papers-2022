module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomás Godoy, Pablo Rocha, "A decay estimate
   for the Fourier transform of certain singular measures in $\mathbb{R}^{4}$ and applications",
   arXiv:2204.11347, https://arxiv.org/abs/2204.11347. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2204_11347.Defs
public import Papers.arxiv_2204_11347.FourierDecay
public import Papers.arxiv_2204_11347.Preliminaries
public import Papers.arxiv_2204_11347.RestrictionAndTypeSet
public import Papers.arxiv_2204_11347.RestrictionTheorem
public import Papers.arxiv_2204_11347.SpectralPreliminaries

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Section 5 Example: Nonisotropic Polynomial Map Satisfying H1--H4

This file formalizes Section 5 ("An example") of Godoy and Rocha (`arXiv:2204.11347`):
- Definition of $\varphi(x, y) = \left(-\frac{4}{132} x^{12} + \frac{1}{30} y^6, \,
  -\frac{3}{132} x^{12} + \frac{1}{30} y^6 + \frac{5}{90} x^6 y^3\right)$,
- Verification of real analyticity (H1) and nonisotropic homogeneity (H2) with $\alpha_1 = 1/2$,
  $\alpha_2 = 1$, and $m = 6$,
- Explicit formulas for $k_{11}(1, y)$, $k_{22}(1, y)$, $k_{12}(1, y)$, and $\det K(1, y)$,
- Positivity of $\det K(1, y)$ on $[97/100, 1)$ and simple zero at $y = 1$, establishing H3
  on $V^{0, 2}$ with $c = 97/99$, $d = 1$, and $\sigma = 1$,
- Verification of H4 with $n_1 = n_2 = 1$, joint satisfiability of H1--H4, eigenvalue
  degeneracy `HasEigenvalueDegeneracy`, and instantiation of Theorems 1--3, Corollary 1, and
  Proposition 1 on `examplePhi`,
- Concrete counterexample (`remark_lower_bound_missing_alpha1_sq_counterexample`) showing that
  Remark `\ref{lower bound}` `(iii)` requires the $\alpha_1^2 = 1/4$ prefactor.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_11347

open Set
open scoped ContDiff ENNReal InnerProductSpace Matrix

/-! ### Definition and coordinate evaluation of $\varphi$ -/

/-- The polynomial map $\varphi : \mathbb{R}^2 \to \mathbb{R}^2$ from Section 5 of Godoy and
Rocha:
$\varphi(x, y) = \left(-\frac{4}{132} x^{12} + \frac{1}{30} y^6, \,
-\frac{3}{132} x^{12} + \frac{1}{30} y^6 + \frac{5}{90} x^6 y^3\right)$. -/
noncomputable def examplePhi (x : R2) : R2 :=
  vec2 ((-4 / 132 : ℝ) * (x 0) ^ 12 + (1 / 30 : ℝ) * (x 1) ^ 6)
    ((-3 / 132 : ℝ) * (x 0) ^ 12 + (1 / 30 : ℝ) * (x 1) ^ 6 +
      (5 / 90 : ℝ) * (x 0) ^ 6 * (x 1) ^ 3)

theorem examplePhi_def (x : R2) :
    examplePhi x =
      vec2 ((-4 / 132 : ℝ) * (x 0) ^ 12 + (1 / 30 : ℝ) * (x 1) ^ 6)
        ((-3 / 132 : ℝ) * (x 0) ^ 12 + (1 / 30 : ℝ) * (x 1) ^ 6 +
          (5 / 90 : ℝ) * (x 0) ^ 6 * (x 1) ^ 3) := by
  rw [examplePhi]

@[simp]
theorem examplePhi_apply_zero (x : R2) :
    examplePhi x 0 = (-4 / 132 : ℝ) * (x 0) ^ 12 + (1 / 30 : ℝ) * (x 1) ^ 6 := by
  rw [examplePhi_def, vec2_apply_zero]

@[simp]
theorem examplePhi_apply_one (x : R2) :
    examplePhi x 1 =
      (-3 / 132 : ℝ) * (x 0) ^ 12 + (1 / 30 : ℝ) * (x 1) ^ 6 +
        (5 / 90 : ℝ) * (x 0) ^ 6 * (x 1) ^ 3 := by
  rw [examplePhi_def, vec2_apply_one]

/-! ### Real analyticity (H1) and nonisotropic homogeneity (H2) -/

private noncomputable def coord0 : R2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0

private noncomputable def coord1 : R2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1

private theorem coord0_apply (x : R2) : coord0 x = x 0 := rfl

private theorem coord1_apply (x : R2) : coord1 x = x 1 := rfl

/-- `examplePhi` is real analytic ($C^\omega$) on all of $\mathbb{R}^2$. -/
theorem contDiff_examplePhi : ContDiff ℝ ω examplePhi := by
  have hx₀ : ContDiff ℝ ω (fun x : R2 ↦ x 0) := coord0.contDiff
  have hx₁ : ContDiff ℝ ω (fun x : R2 ↦ x 1) := coord1.contDiff
  have hcomp0 : ContDiff ℝ ω (fun x : R2 ↦ examplePhi x 0) := by
    have heq : (fun x : R2 ↦ examplePhi x 0) =
        fun x : R2 ↦ (-4 / 132 : ℝ) * (x 0) ^ 12 + (1 / 30 : ℝ) * (x 1) ^ 6 := by
      ext x
      exact examplePhi_apply_zero x
    rw [heq]
    exact (contDiff_const.mul (hx₀.pow 12)).add (contDiff_const.mul (hx₁.pow 6))
  have hcomp1 : ContDiff ℝ ω (fun x : R2 ↦ examplePhi x 1) := by
    have heq : (fun x : R2 ↦ examplePhi x 1) =
        fun x : R2 ↦
          (-3 / 132 : ℝ) * (x 0) ^ 12 + (1 / 30 : ℝ) * (x 1) ^ 6 +
            (5 / 90 : ℝ) * (x 0) ^ 6 * (x 1) ^ 3 := by
      ext x
      exact examplePhi_apply_one x
    rw [heq]
    exact ((contDiff_const.mul (hx₀.pow 12)).add (contDiff_const.mul (hx₁.pow 6))).add
      ((contDiff_const.mul (hx₀.pow 6)).mul (hx₁.pow 3))
  have hpi : ContDiff ℝ ω (fun x : R2 ↦ (![examplePhi x 0, examplePhi x 1] : Fin 2 → ℝ)) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact hcomp0
    · exact hcomp1
  have hvec : examplePhi =
      fun x : R2 ↦
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
          ![examplePhi x 0, examplePhi x 1] := by
    ext x i
    fin_cases i <;> rfl
  rw [hvec]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp hpi

/-- Hypothesis H1 holds for `examplePhi` on any open sector $V^{a, b}$. -/
theorem examplePhi_hasHypH1_of_interval (a b : ℝ) : HasHypH1 examplePhi (1 / 2) 1 a b := by
  rw [hasHypH1_iff]
  exact contDiff_examplePhi.contDiffOn

/-- Hypothesis H1 holds for `examplePhi` on $V^{0, 2}$ with $\alpha_1 = 1/2$, $\alpha_2 = 1$. -/
theorem examplePhi_hasHypH1 : HasHypH1 examplePhi (1 / 2) 1 0 2 :=
  examplePhi_hasHypH1_of_interval 0 2

/-- Nonisotropic homogeneity $\varphi(t^{1/2} x_1, t x_2) = t^6 \varphi(x_1, x_2)$ for $t > 0$. -/
theorem examplePhi_anisoDil {t : ℝ} (ht : 0 < t) (x : R2) :
    examplePhi (anisoDil (1 / 2) 1 t x) = t ^ (6 : ℝ) • examplePhi x := by
  have hp12 : (t ^ (1 / 2 : ℝ)) ^ (12 : ℕ) = t ^ (6 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num
  have hp6 : (t ^ (1 / 2 : ℝ)) ^ (6 : ℕ) = t ^ (3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num
  have hq6 : t ^ (6 : ℕ) = t ^ (6 : ℝ) := by norm_cast
  have hq3 : t ^ (3 : ℕ) = t ^ (3 : ℝ) := by norm_cast
  have h33 : t ^ (3 : ℝ) * t ^ (3 : ℝ) = t ^ (6 : ℝ) := by
    rw [← Real.rpow_add ht]
    norm_num
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, examplePhi_apply_zero, anisoDil_apply_zero, anisoDil_apply_one,
      Real.rpow_one, PiLp.smul_apply, smul_eq_mul, mul_pow, hp12, hq6]
    ring
  · simp only [Fin.mk_one, examplePhi_apply_one, anisoDil_apply_zero, anisoDil_apply_one,
      Real.rpow_one, PiLp.smul_apply, smul_eq_mul, mul_pow, hp12, hp6, hq6, hq3]
    calc
      (-3 / 132 : ℝ) * (t ^ (6 : ℝ) * x 0 ^ 12) + (1 / 30 : ℝ) * (t ^ (6 : ℝ) * x 1 ^ 6) +
          (5 / 90 : ℝ) * (t ^ (3 : ℝ) * x 0 ^ 6) * (t ^ (3 : ℝ) * x 1 ^ 3)
          = (-3 / 132 : ℝ) * (t ^ (6 : ℝ) * x 0 ^ 12) + (1 / 30 : ℝ) * (t ^ (6 : ℝ) * x 1 ^ 6) +
              (5 / 90 : ℝ) * (t ^ (3 : ℝ) * t ^ (3 : ℝ)) * x 0 ^ 6 * x 1 ^ 3 := by ring
      _ = t ^ (6 : ℝ) *
            ((-3 / 132 : ℝ) * x 0 ^ 12 + (1 / 30 : ℝ) * x 1 ^ 6 +
              (5 / 90 : ℝ) * x 0 ^ 6 * x 1 ^ 3) := by
          rw [h33]
          ring

/-- Hypothesis H2 holds for `examplePhi` with $\alpha_1 = 1/2$, $\alpha_2 = 1$, $m = 6$, and
$V^{0, 2}$. -/
theorem examplePhi_hasHypH2 : HasHypH2 examplePhi (1 / 2) 1 6 0 2 := by
  rw [hasHypH2_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro x _ t ht
  exact examplePhi_anisoDil ht x

/-! ### Explicit partial derivatives, Hessian entries, and $\det K(1, y)$ -/

private theorem partial1_of_hasFDerivAt {f : R2 → ℝ} {L : R2 →L[ℝ] ℝ} {x : R2}
    (hf : HasFDerivAt f L x) : partial1 f x = L (vec2 1 0) := by
  rw [partial1_def, hf.fderiv]

private theorem partial2_of_hasFDerivAt {f : R2 → ℝ} {L : R2 →L[ℝ] ℝ} {x : R2}
    (hf : HasFDerivAt f L x) : partial2 f x = L (vec2 0 1) := by
  rw [partial2_def, hf.fderiv]

private theorem hasFDerivAt_coord0_pow (n : ℕ) (x : R2) :
    HasFDerivAt (fun y : R2 ↦ (y 0) ^ n) (((n : ℝ) * (x 0) ^ (n - 1)) • coord0) x := by
  have h := (coord0.hasFDerivAt (x := x)).pow n
  rw [nsmul_eq_mul] at h
  exact h

private theorem hasFDerivAt_coord1_pow (n : ℕ) (x : R2) :
    HasFDerivAt (fun y : R2 ↦ (y 1) ^ n) (((n : ℝ) * (x 1) ^ (n - 1)) • coord1) x := by
  have h := (coord1.hasFDerivAt (x := x)).pow n
  rw [nsmul_eq_mul] at h
  exact h

private theorem partial1_phi0 (x : R2) :
    partial1 (fun y ↦ examplePhi y 0) x = (-4 / 11 : ℝ) * (x 0) ^ 11 := by
  have heq : (fun y ↦ examplePhi y 0) =
      ((fun y : R2 ↦ (-4 / 132 : ℝ) * (y 0) ^ 12) +
        fun y : R2 ↦ (1 / 30 : ℝ) * (y 1) ^ 6) := by
    ext y
    exact examplePhi_apply_zero y
  rw [heq]
  have hd := ((hasFDerivAt_coord0_pow 12 x).const_mul (-4 / 132 : ℝ)).add
    ((hasFDerivAt_coord1_pow 6 x).const_mul (1 / 30 : ℝ))
  rw [partial1_of_hasFDerivAt hd]
  simp only [add_apply, smul_apply, smul_eq_mul,
    coord0_apply, coord1_apply, vec2_apply_zero, vec2_apply_one, Nat.cast_ofNat]
  ring

private theorem partial2_phi0 (x : R2) :
    partial2 (fun y ↦ examplePhi y 0) x = (1 / 5 : ℝ) * (x 1) ^ 5 := by
  have heq : (fun y ↦ examplePhi y 0) =
      ((fun y : R2 ↦ (-4 / 132 : ℝ) * (y 0) ^ 12) +
        fun y : R2 ↦ (1 / 30 : ℝ) * (y 1) ^ 6) := by
    ext y
    exact examplePhi_apply_zero y
  rw [heq]
  have hd := ((hasFDerivAt_coord0_pow 12 x).const_mul (-4 / 132 : ℝ)).add
    ((hasFDerivAt_coord1_pow 6 x).const_mul (1 / 30 : ℝ))
  rw [partial2_of_hasFDerivAt hd]
  simp only [add_apply, smul_apply, smul_eq_mul,
    coord0_apply, coord1_apply, vec2_apply_zero, vec2_apply_one, Nat.cast_ofNat]
  ring

private theorem partial11_phi0 (x : R2) :
    partial1 (partial1 fun y ↦ examplePhi y 0) x = -4 * (x 0) ^ 10 := by
  have heq : (partial1 fun y ↦ examplePhi y 0) = fun y : R2 ↦ (-4 / 11 : ℝ) * (y 0) ^ 11 := by
    ext y
    exact partial1_phi0 y
  rw [heq]
  have hd := (hasFDerivAt_coord0_pow 11 x).const_mul (-4 / 11 : ℝ)
  rw [partial1_of_hasFDerivAt hd]
  simp only [smul_apply, smul_eq_mul, coord0_apply, vec2_apply_zero, Nat.cast_ofNat]
  ring

private theorem partial12_phi0 (x : R2) :
    partial1 (partial2 fun y ↦ examplePhi y 0) x = 0 := by
  have heq : (partial2 fun y ↦ examplePhi y 0) = fun y : R2 ↦ (1 / 5 : ℝ) * (y 1) ^ 5 := by
    ext y
    exact partial2_phi0 y
  rw [heq]
  have hd := (hasFDerivAt_coord1_pow 5 x).const_mul (1 / 5 : ℝ)
  rw [partial1_of_hasFDerivAt hd]
  simp only [smul_apply, smul_eq_mul, coord1_apply, vec2_apply_one, mul_zero]

private theorem partial21_phi0 (x : R2) :
    partial2 (partial1 fun y ↦ examplePhi y 0) x = 0 := by
  have heq : (partial1 fun y ↦ examplePhi y 0) = fun y : R2 ↦ (-4 / 11 : ℝ) * (y 0) ^ 11 := by
    ext y
    exact partial1_phi0 y
  rw [heq]
  have hd := (hasFDerivAt_coord0_pow 11 x).const_mul (-4 / 11 : ℝ)
  rw [partial2_of_hasFDerivAt hd]
  simp only [smul_apply, smul_eq_mul, coord0_apply, vec2_apply_zero, mul_zero]

private theorem partial22_phi0 (x : R2) :
    partial2 (partial2 fun y ↦ examplePhi y 0) x = (x 1) ^ 4 := by
  have heq : (partial2 fun y ↦ examplePhi y 0) = fun y : R2 ↦ (1 / 5 : ℝ) * (y 1) ^ 5 := by
    ext y
    exact partial2_phi0 y
  rw [heq]
  have hd := (hasFDerivAt_coord1_pow 5 x).const_mul (1 / 5 : ℝ)
  rw [partial2_of_hasFDerivAt hd]
  simp only [smul_apply, smul_eq_mul, coord1_apply, vec2_apply_one, Nat.cast_ofNat]
  ring

private theorem partial1_phi1 (x : R2) :
    partial1 (fun y ↦ examplePhi y 1) x =
      (-3 / 11 : ℝ) * (x 0) ^ 11 + (1 / 3 : ℝ) * (x 0) ^ 5 * (x 1) ^ 3 := by
  have heq : (fun y ↦ examplePhi y 1) =
      (((fun y : R2 ↦ (-3 / 132 : ℝ) * (y 0) ^ 12) +
        fun y : R2 ↦ (1 / 30 : ℝ) * (y 1) ^ 6) +
        fun y : R2 ↦ (5 / 90 : ℝ) * ((fun z : R2 ↦ (z 0) ^ 6) * fun z : R2 ↦ (z 1) ^ 3) y) := by
    ext y
    simp only [Pi.add_apply, Pi.mul_apply, examplePhi_apply_one]
    ring
  rw [heq]
  have hd := (((hasFDerivAt_coord0_pow 12 x).const_mul (-3 / 132 : ℝ)).add
    ((hasFDerivAt_coord1_pow 6 x).const_mul (1 / 30 : ℝ))).add
    (((hasFDerivAt_coord0_pow 6 x).mul (hasFDerivAt_coord1_pow 3 x)).const_mul (5 / 90 : ℝ))
  rw [partial1_of_hasFDerivAt hd]
  simp only [add_apply, smul_apply, smul_eq_mul,
    coord0_apply, coord1_apply, vec2_apply_zero, vec2_apply_one, Nat.cast_ofNat]
  ring

private theorem partial2_phi1 (x : R2) :
    partial2 (fun y ↦ examplePhi y 1) x =
      (1 / 5 : ℝ) * (x 1) ^ 5 + (1 / 6 : ℝ) * (x 0) ^ 6 * (x 1) ^ 2 := by
  have heq : (fun y ↦ examplePhi y 1) =
      (((fun y : R2 ↦ (-3 / 132 : ℝ) * (y 0) ^ 12) +
        fun y : R2 ↦ (1 / 30 : ℝ) * (y 1) ^ 6) +
        fun y : R2 ↦ (5 / 90 : ℝ) * ((fun z : R2 ↦ (z 0) ^ 6) * fun z : R2 ↦ (z 1) ^ 3) y) := by
    ext y
    simp only [Pi.add_apply, Pi.mul_apply, examplePhi_apply_one]
    ring
  rw [heq]
  have hd := (((hasFDerivAt_coord0_pow 12 x).const_mul (-3 / 132 : ℝ)).add
    ((hasFDerivAt_coord1_pow 6 x).const_mul (1 / 30 : ℝ))).add
    (((hasFDerivAt_coord0_pow 6 x).mul (hasFDerivAt_coord1_pow 3 x)).const_mul (5 / 90 : ℝ))
  rw [partial2_of_hasFDerivAt hd]
  simp only [add_apply, smul_apply, smul_eq_mul,
    coord0_apply, coord1_apply, vec2_apply_zero, vec2_apply_one, Nat.cast_ofNat]
  ring

private theorem partial11_phi1 (x : R2) :
    partial1 (partial1 fun y ↦ examplePhi y 1) x =
      -3 * (x 0) ^ 10 + (5 / 3 : ℝ) * (x 0) ^ 4 * (x 1) ^ 3 := by
  have heq : (partial1 fun y ↦ examplePhi y 1) =
      ((fun y : R2 ↦ (-3 / 11 : ℝ) * (y 0) ^ 11) +
        fun y : R2 ↦ (1 / 3 : ℝ) * ((fun z : R2 ↦ (z 0) ^ 5) * fun z : R2 ↦ (z 1) ^ 3) y) := by
    ext y
    simp only [Pi.add_apply, Pi.mul_apply, partial1_phi1]
    ring
  rw [heq]
  have hd := ((hasFDerivAt_coord0_pow 11 x).const_mul (-3 / 11 : ℝ)).add
    (((hasFDerivAt_coord0_pow 5 x).mul (hasFDerivAt_coord1_pow 3 x)).const_mul (1 / 3 : ℝ))
  rw [partial1_of_hasFDerivAt hd]
  simp only [add_apply, smul_apply, smul_eq_mul,
    coord0_apply, coord1_apply, vec2_apply_zero, vec2_apply_one, Nat.cast_ofNat]
  ring

private theorem partial12_phi1 (x : R2) :
    partial1 (partial2 fun y ↦ examplePhi y 1) x = (x 0) ^ 5 * (x 1) ^ 2 := by
  have heq : (partial2 fun y ↦ examplePhi y 1) =
      ((fun y : R2 ↦ (1 / 5 : ℝ) * (y 1) ^ 5) +
        fun y : R2 ↦ (1 / 6 : ℝ) * ((fun z : R2 ↦ (z 0) ^ 6) * fun z : R2 ↦ (z 1) ^ 2) y) := by
    ext y
    simp only [Pi.add_apply, Pi.mul_apply, partial2_phi1]
    ring
  rw [heq]
  have hd := ((hasFDerivAt_coord1_pow 5 x).const_mul (1 / 5 : ℝ)).add
    (((hasFDerivAt_coord0_pow 6 x).mul (hasFDerivAt_coord1_pow 2 x)).const_mul (1 / 6 : ℝ))
  rw [partial1_of_hasFDerivAt hd]
  simp only [add_apply, smul_apply, smul_eq_mul,
    coord0_apply, coord1_apply, vec2_apply_zero, vec2_apply_one, Nat.cast_ofNat]
  ring

private theorem partial22_phi1 (x : R2) :
    partial2 (partial2 fun y ↦ examplePhi y 1) x =
      (x 1) ^ 4 + (1 / 3 : ℝ) * (x 0) ^ 6 * (x 1) := by
  have heq : (partial2 fun y ↦ examplePhi y 1) =
      ((fun y : R2 ↦ (1 / 5 : ℝ) * (y 1) ^ 5) +
        fun y : R2 ↦ (1 / 6 : ℝ) * ((fun z : R2 ↦ (z 0) ^ 6) * fun z : R2 ↦ (z 1) ^ 2) y) := by
    ext y
    simp only [Pi.add_apply, Pi.mul_apply, partial2_phi1]
    ring
  rw [heq]
  have hd := ((hasFDerivAt_coord1_pow 5 x).const_mul (1 / 5 : ℝ)).add
    (((hasFDerivAt_coord0_pow 6 x).mul (hasFDerivAt_coord1_pow 2 x)).const_mul (1 / 6 : ℝ))
  rw [partial2_of_hasFDerivAt hd]
  simp only [add_apply, smul_apply, smul_eq_mul,
    coord0_apply, coord1_apply, vec2_apply_zero, vec2_apply_one, Nat.cast_ofNat]
  ring

/-- Exact formula $k_{11}(1, y) = -4 y^4$ for the $(1, 1)$ entry of $K(1, y)$ from Section 5 of
Godoy and Rocha. -/
theorem k11_examplePhi_vec2_one (y : ℝ) : k11 examplePhi (vec2 1 y) = -4 * y ^ 4 := by
  simp only [k11_def, hessian2_apply_zero_zero, hessian2_apply_zero_one,
    hessian2_apply_one_zero, hessian2_apply_one_one, Matrix.det_fin_two,
    partial11_phi0, partial12_phi0, partial21_phi0, partial22_phi0,
    vec2_apply_zero, vec2_apply_one, one_pow]
  ring

/-- Exact formula for the $(2, 2)$ entry $k_{22}(1, y)$ of $K(1, y)$ for `examplePhi`. -/
theorem k22_examplePhi_vec2_one (y : ℝ) :
    k22 examplePhi (vec2 1 y) = (-3 + (5 / 3 : ℝ) * y ^ 3) * (y ^ 4 + y / 3) - y ^ 4 := by
  have h1 : ContDiffAt ℝ 2 (fun z ↦ examplePhi z 1) (vec2 1 y) :=
    (coord1.contDiff.comp contDiff_examplePhi).contDiffAt.of_le (by norm_num)
  have hsym : partial2 (partial1 fun z ↦ examplePhi z 1) (vec2 1 y) =
      partial1 (partial2 fun z ↦ examplePhi z 1) (vec2 1 y) :=
    partial2_partial1_eq h1
  simp only [k22_def, hessian2_apply_zero_zero, hessian2_apply_zero_one,
    hessian2_apply_one_zero, hessian2_apply_one_one, Matrix.det_fin_two, hsym,
    partial11_phi1, partial12_phi1, partial22_phi1,
    vec2_apply_zero, vec2_apply_one, one_pow]
  ring

/-- Exact formula for the off-diagonal entry $k_{12}(1, y)$ of $K(1, y)$ for `examplePhi`. -/
theorem k12_examplePhi_vec2_one (y : ℝ) :
    k12 examplePhi (vec2 1 y) =
      -(1 / 2 : ℝ) * (4 * (y ^ 4 + y / 3) + y ^ 4 * (3 - (5 / 3 : ℝ) * y ^ 3)) := by
  simp only [k12_def, partial11_phi0, partial12_phi0, partial22_phi0,
    partial11_phi1, partial12_phi1, partial22_phi1,
    vec2_apply_zero, vec2_apply_one, one_pow]
  ring

/-- Exact formula for $\det K(1, y)$ matching Section 5 of Godoy and Rocha:
$\det K(1, y) = -4 y^4 (-3 + \frac{5}{3} y^3)(y^4 + \frac{y}{3}) + 4 y^8
- \frac{1}{4}\left[4(y^4 + \frac{y}{3}) + y^4(3 - \frac{5}{3} y^3)\right]^2$. -/
theorem det_symMatrixK_examplePhi_vec2_one (y : ℝ) :
    (symMatrixK examplePhi (vec2 1 y)).det =
      -4 * y ^ 4 * (-3 + (5 / 3 : ℝ) * y ^ 3) * (y ^ 4 + y / 3) + 4 * y ^ 8 -
        (1 / 4 : ℝ) * (4 * (y ^ 4 + y / 3) + y ^ 4 * (3 - (5 / 3 : ℝ) * y ^ 3)) ^ 2 := by
  rw [Matrix.det_fin_two, symMatrixK_apply_zero_zero, symMatrixK_apply_one_one,
    symMatrixK_apply_zero_one, symMatrixK_apply_one_zero,
    k11_examplePhi_vec2_one, k22_examplePhi_vec2_one, k12_examplePhi_vec2_one]
  ring

/-- Polynomial factorization of $\det K(1, y)$ exhibiting the simple root at $y = 1$:
$\det K(1, y) = \frac{y^2 (1 - y^3)}{36} (25 y^9 + 55 y^6 - 40 y^3 - 16)$. -/
theorem det_symMatrixK_examplePhi_vec2_one_factored (y : ℝ) :
    (symMatrixK examplePhi (vec2 1 y)).det =
      (y ^ 2 * (1 - y ^ 3) / 36) * (25 * y ^ 9 + 55 * y ^ 6 - 40 * y ^ 3 - 16) := by
  rw [det_symMatrixK_examplePhi_vec2_one]
  ring

/-! ### Positivity on $[97/100, 1)$, simple zero at $y = 1$, and Hypothesis H3 -/

/-- $\det K(1, y) > 0$ for every $y \in [97/100, 1)$. -/
theorem det_symMatrixK_examplePhi_vec2_one_pos {y : ℝ} (hy : y ∈ Ico (97 / 100 : ℝ) 1) :
    0 < (symMatrixK examplePhi (vec2 1 y)).det := by
  rw [det_symMatrixK_examplePhi_vec2_one_factored]
  have hy0 : (0 : ℝ) < y := by linarith [hy.1]
  have hy1 : y < 1 := hy.2
  have hu_ge : (9 / 10 : ℝ) ≤ y ^ 3 := by
    have h97 : (97 / 100 : ℝ) ≤ y := hy.1
    nlinarith [sq_nonneg y]
  have hu_lt : y ^ 3 < 1 := by
    nlinarith [sq_nonneg y]
  have hcubic : 0 < 25 * y ^ 9 + 55 * y ^ 6 - 40 * y ^ 3 - 16 := by
    have heq : 25 * y ^ 9 + 55 * y ^ 6 - 40 * y ^ 3 - 16 =
        25 * (y ^ 3) ^ 3 + 55 * (y ^ 3) ^ 2 - 40 * (y ^ 3) - 16 := by ring
    rw [heq]
    nlinarith [sq_nonneg (y ^ 3 - 9 / 10)]
  have hpref : 0 < y ^ 2 * (1 - y ^ 3) / 36 := by
    have hy2 : 0 < y ^ 2 := sq_pos_of_pos hy0
    have h1u : 0 < 1 - y ^ 3 := sub_pos.mpr hu_lt
    positivity
  exact mul_pos hpref hcubic

/-- $\det K(1, 1) = 0$. -/
theorem det_symMatrixK_examplePhi_vec2_one_at_one :
    (symMatrixK examplePhi (vec2 1 1)).det = 0 := by
  rw [det_symMatrixK_examplePhi_vec2_one_factored]
  norm_num

/-- Exact derivative $\left.\frac{d}{dy} \det K(1, y)\right|_{y = 1} = -2$. -/
theorem deriv_det_symMatrixK_examplePhi_vec2_one_at_one :
    deriv (fun y : ℝ ↦ (symMatrixK examplePhi (vec2 1 y)).det) 1 = -2 := by
  have hfn : (fun y : ℝ ↦ (symMatrixK examplePhi (vec2 1 y)).det) =
      fun y : ℝ ↦ (1 - y) * ((y ^ 2 * (1 + y + y ^ 2) / 36) *
        (25 * y ^ 9 + 55 * y ^ 6 - 40 * y ^ 3 - 16)) := by
    ext y
    rw [det_symMatrixK_examplePhi_vec2_one_factored]
    ring
  rw [hfn]
  set q : ℝ → ℝ := fun y ↦ (y ^ 2 * (1 + y + y ^ 2) / 36) *
    (25 * y ^ 9 + 55 * y ^ 6 - 40 * y ^ 3 - 16)
  have hq_diff : DifferentiableAt ℝ q 1 := by
    dsimp only [q]
    fun_prop
  have h1_deriv : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) 1 := by
    have hsub := (hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (1 : ℝ))
    have heq : ((fun _ : ℝ ↦ (1 : ℝ)) - id) = fun y : ℝ ↦ 1 - y := rfl
    rw [heq] at hsub
    convert hsub using 1
    norm_num
  have hprod : HasDerivAt (fun y : ℝ ↦ (1 - y) * q y) (-1 * q 1 + (1 - 1) * deriv q 1) 1 :=
    h1_deriv.mul hq_diff.hasDerivAt
  rw [hprod.deriv]
  dsimp only [q]
  norm_num

/-- $\det K(1, y)$ has a simple zero at $y = 1$:
$\left.\frac{d}{dy} \det K(1, y)\right|_{y = 1} \neq 0$. -/
theorem deriv_det_symMatrixK_examplePhi_vec2_one_at_one_ne_zero :
    deriv (fun y : ℝ ↦ (symMatrixK examplePhi (vec2 1 y)).det) 1 ≠ 0 := by
  rw [deriv_det_symMatrixK_examplePhi_vec2_one_at_one]
  norm_num

private theorem k_entries_examplePhi_anisoDil {s t : ℝ} (ht : 0 < t) :
    k11 examplePhi (anisoDil (1 / 2) 1 t (vec2 1 s)) =
        t ^ (9 : ℕ) * k11 examplePhi (vec2 1 s) ∧
      k22 examplePhi (anisoDil (1 / 2) 1 t (vec2 1 s)) =
        t ^ (9 : ℕ) * k22 examplePhi (vec2 1 s) ∧
      k12 examplePhi (anisoDil (1 / 2) 1 t (vec2 1 s)) =
        t ^ (9 : ℕ) * k12 examplePhi (vec2 1 s) := by
  set u := anisoDil (1 / 2) 1 t (vec2 1 s) 0
  have hu_eq : u = t ^ (1 / 2 : ℝ) := by
    simp [u, anisoDil_apply_zero]
  have hx₁ : anisoDil (1 / 2) 1 t (vec2 1 s) 1 = t * s := by
    simp [anisoDil_apply_one, Real.rpow_one]
  have hu2 : u ^ 2 = t := by
    rw [hu_eq, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num
  have hu4 : u ^ 4 = t ^ 2 := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu2]
  have hu6 : u ^ 6 = t ^ 3 := by rw [show u ^ 6 = (u ^ 2) ^ 3 by ring, hu2]
  have hu10 : u ^ 10 = t ^ 5 := by rw [show u ^ 10 = (u ^ 2) ^ 5 by ring, hu2]
  have hk11 : k11 examplePhi (anisoDil (1 / 2) 1 t (vec2 1 s)) =
      t ^ (9 : ℕ) * k11 examplePhi (vec2 1 s) := by
    simp only [k11_def, hessian2_apply_zero_zero, hessian2_apply_zero_one,
      hessian2_apply_one_zero, hessian2_apply_one_one, Matrix.det_fin_two,
      partial11_phi0, partial12_phi0, partial21_phi0, partial22_phi0,
      hx₁, vec2_apply_zero, vec2_apply_one, one_pow]
    change -4 * u ^ 10 * (t * s) ^ 4 - 0 * 0 =
      t ^ 9 * (-4 * 1 * s ^ 4 - 0 * 0)
    rw [hu10]
    ring
  have h1_pt : ContDiffAt ℝ 2 (fun z ↦ examplePhi z 1) (anisoDil (1 / 2) 1 t (vec2 1 s)) :=
    (coord1.contDiff.comp contDiff_examplePhi).contDiffAt.of_le (by norm_num)
  have h1_base : ContDiffAt ℝ 2 (fun z ↦ examplePhi z 1) (vec2 1 s) :=
    (coord1.contDiff.comp contDiff_examplePhi).contDiffAt.of_le (by norm_num)
  have hsym_pt : partial2 (partial1 fun z ↦ examplePhi z 1) (anisoDil (1 / 2) 1 t (vec2 1 s)) =
      partial1 (partial2 fun z ↦ examplePhi z 1) (anisoDil (1 / 2) 1 t (vec2 1 s)) :=
    partial2_partial1_eq h1_pt
  have hsym_base : partial2 (partial1 fun z ↦ examplePhi z 1) (vec2 1 s) =
      partial1 (partial2 fun z ↦ examplePhi z 1) (vec2 1 s) :=
    partial2_partial1_eq h1_base
  have hk22 : k22 examplePhi (anisoDil (1 / 2) 1 t (vec2 1 s)) =
      t ^ (9 : ℕ) * k22 examplePhi (vec2 1 s) := by
    simp only [k22_def, hessian2_apply_zero_zero, hessian2_apply_zero_one,
      hessian2_apply_one_zero, hessian2_apply_one_one, Matrix.det_fin_two, hsym_pt, hsym_base,
      partial11_phi1, partial12_phi1, partial22_phi1,
      hx₁, vec2_apply_zero, vec2_apply_one, one_pow]
    change (-3 * u ^ 10 + (5 / 3 : ℝ) * u ^ 4 * (t * s) ^ 3) *
        ((t * s) ^ 4 + (1 / 3 : ℝ) * u ^ 6 * (t * s)) - (u ^ 5 * (t * s) ^ 2) *
        (u ^ 5 * (t * s) ^ 2) =
      t ^ 9 * ((-3 * 1 + (5 / 3 : ℝ) * 1 * s ^ 3) * (s ^ 4 + (1 / 3 : ℝ) * 1 * s) -
        (1 * s ^ 2) * (1 * s ^ 2))
    have hu5_sq : u ^ 5 * (t * s) ^ 2 * (u ^ 5 * (t * s) ^ 2) = u ^ 10 * (t * s) ^ 4 := by ring
    rw [hu5_sq, hu4, hu6, hu10]
    ring
  have hk12 : k12 examplePhi (anisoDil (1 / 2) 1 t (vec2 1 s)) =
      t ^ (9 : ℕ) * k12 examplePhi (vec2 1 s) := by
    simp only [k12_def, partial11_phi0, partial12_phi0, partial22_phi0,
      partial11_phi1, partial12_phi1, partial22_phi1,
      hx₁, vec2_apply_zero, vec2_apply_one, one_pow]
    change (1 / 2 : ℝ) * (-4 * u ^ 10 * ((t * s) ^ 4 + (1 / 3 : ℝ) * u ^ 6 * (t * s)) +
        (t * s) ^ 4 * (-3 * u ^ 10 + (5 / 3 : ℝ) * u ^ 4 * (t * s) ^ 3) -
        2 * 0 * (u ^ 5 * (t * s) ^ 2)) =
      t ^ 9 * ((1 / 2 : ℝ) * (-4 * 1 * (s ^ 4 + (1 / 3 : ℝ) * 1 * s) +
        s ^ 4 * (-3 * 1 + (5 / 3 : ℝ) * 1 * s ^ 3) - 2 * 0 * (1 * s ^ 2)))
    rw [hu4, hu6, hu10]
    ring
  exact ⟨hk11, hk22, hk12⟩

private theorem det_symMatrixK_examplePhi_anisoDil {s t : ℝ} (ht : 0 < t) :
    (symMatrixK examplePhi (anisoDil (1 / 2) 1 t (vec2 1 s))).det =
      t ^ (18 : ℕ) * (symMatrixK examplePhi (vec2 1 s)).det := by
  obtain ⟨hk11, hk22, hk12⟩ := k_entries_examplePhi_anisoDil ht
  rw [Matrix.det_fin_two, symMatrixK_apply_zero_zero, symMatrixK_apply_one_one,
    symMatrixK_apply_zero_one, symMatrixK_apply_one_zero, hk11, hk22, hk12,
    Matrix.det_fin_two, symMatrixK_apply_zero_zero, symMatrixK_apply_one_one,
    symMatrixK_apply_zero_one, symMatrixK_apply_one_zero]
  ring

private theorem eigenvalueK_examplePhi_anisoDil {s t : ℝ} (ht : 0 < t) :
    eigenvalueK1 examplePhi (anisoDil (1 / 2) 1 t (vec2 1 s)) =
        t ^ homDegBeta (1 / 2) 1 6 * eigenvalueK1 examplePhi (vec2 1 s) ∧
      eigenvalueK2 examplePhi (anisoDil (1 / 2) 1 t (vec2 1 s)) =
        t ^ homDegBeta (1 / 2) 1 6 * eigenvalueK2 examplePhi (vec2 1 s) := by
  obtain ⟨hk11, hk22, hk12⟩ := k_entries_examplePhi_anisoDil (s := s) ht
  have hbeta : homDegBeta (1 / 2) 1 6 = (9 : ℝ) := by rw [homDegBeta_def]; norm_num
  have hpow : t ^ homDegBeta (1 / 2) 1 6 = t ^ (9 : ℕ) := by
    rw [hbeta, ← Real.rpow_natCast t 9]; norm_num
  have hdisc : discriminantK examplePhi (anisoDil (1 / 2) 1 t (vec2 1 s)) =
      (t ^ (9 : ℕ)) ^ 2 * discriminantK examplePhi (vec2 1 s) := by
    simp only [discriminantK_def, hk11, hk22, hk12]
    ring
  have hsqrt : Real.sqrt (discriminantK examplePhi (anisoDil (1 / 2) 1 t (vec2 1 s))) =
      t ^ (9 : ℕ) * Real.sqrt (discriminantK examplePhi (vec2 1 s)) := by
    rw [hdisc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg ht.le 9)]
  rw [hpow]
  constructor
  · simp only [eigenvalueK1_def, hk11, hk22, hsqrt]; ring
  · simp only [eigenvalueK2_def, hk11, hk22, hsqrt]; ring

private theorem quadFormQ_eq_poly {φ : R2 → R2} {x : R2}
    (hφ : ContDiffAt ℝ 2 φ x) (ζ : R2) :
    quadFormQ φ x ζ =
      k11 φ x * ζ 0 ^ 2 + 2 * k12 φ x * ζ 0 * ζ 1 + k22 φ x * ζ 1 ^ 2 := by
  rw [quadFormQ_eq_inner_symMatrixK hφ]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial]
  change ζ 0 * (symMatrixK φ x *ᵥ (fun i ↦ ζ i)) 0 +
      ζ 1 * (symMatrixK φ x *ᵥ (fun i ↦ ζ i)) 1 = _
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    symMatrixK_apply_zero_zero, symMatrixK_apply_zero_one,
    symMatrixK_apply_one_zero, symMatrixK_apply_one_one]
  ring

private theorem isEllipticPoint_iff_det_symMatrixK_pos {φ : R2 → R2} {x : R2}
    (hφ : ContDiffAt ℝ 2 φ x) :
    IsEllipticPoint φ x ↔ 0 < (symMatrixK φ x).det := by
  have hdet_eq : (symMatrixK φ x).det = k11 φ x * k22 φ x - k12 φ x ^ 2 := by
    simp [Matrix.det_fin_two, symMatrixK_apply_zero_zero, symMatrixK_apply_one_one,
      symMatrixK_apply_zero_one, symMatrixK_apply_one_zero, sq]
  constructor
  · intro hell
    by_contra hle
    push Not at hle
    have hnonneg : 0 ≤ -(symMatrixK φ x).det := neg_nonneg.mpr hle
    set r := Real.sqrt (-(symMatrixK φ x).det)
    have hr_sq : r ^ 2 = -(symMatrixK φ x).det := Real.sq_sqrt hnonneg
    have hex_vec : ∃ v : R2, v ≠ 0 ∧
        k11 φ x * v 0 ^ 2 + 2 * k12 φ x * v 0 * v 1 + k22 φ x * v 1 ^ 2 = 0 := by
      by_cases hk11 : k11 φ x = 0
      · refine ⟨vec2 1 0, ?_, ?_⟩
        · intro h0
          have h1 := congrArg (fun u : R2 ↦ u 0) h0
          simp at h1
        · simp [hk11]
      · refine ⟨vec2 (-k12 φ x + r) (k11 φ x), ?_, ?_⟩
        · intro h0
          have h1 := congrArg (fun u : R2 ↦ u 1) h0
          simp [hk11] at h1
        · simp only [vec2_apply_zero, vec2_apply_one]
          have hcomp :
              k11 φ x * (k11 φ x * (-k12 φ x + r) ^ 2 +
                2 * k12 φ x * (-k12 φ x + r) * k11 φ x + k22 φ x * k11 φ x ^ 2) = 0 := by
            calc
              k11 φ x * (k11 φ x * (-k12 φ x + r) ^ 2 +
                  2 * k12 φ x * (-k12 φ x + r) * k11 φ x + k22 φ x * k11 φ x ^ 2)
                  = k11 φ x ^ 2 * (r ^ 2 + (k11 φ x * k22 φ x - k12 φ x ^ 2)) := by ring
              _ = k11 φ x ^ 2 * (-(symMatrixK φ x).det + (symMatrixK φ x).det) := by
                  rw [hr_sq, hdet_eq]
              _ = 0 := by ring
          exact (mul_eq_zero.mp hcomp).resolve_left hk11
    rcases hex_vec with ⟨v, hv_ne, hv_q⟩
    have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    set ζ : R2 := ‖v‖⁻¹ • v
    have hζ_mem : ζ ∈ unitCircle2 := by
      rw [mem_unitCircle2_iff]
      simp [ζ, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
    have hq0 : quadFormQ φ x ζ = 0 := by
      rw [quadFormQ_eq_poly hφ]
      simp only [ζ, PiLp.smul_apply, smul_eq_mul]
      calc
        k11 φ x * (‖v‖⁻¹ * v 0) ^ 2 + 2 * k12 φ x * (‖v‖⁻¹ * v 0) * (‖v‖⁻¹ * v 1) +
            k22 φ x * (‖v‖⁻¹ * v 1) ^ 2
            = (‖v‖⁻¹) ^ 2 *
                (k11 φ x * v 0 ^ 2 + 2 * k12 φ x * v 0 * v 1 + k22 φ x * v 1 ^ 2) := by ring
        _ = 0 := by rw [hv_q, mul_zero]
    exact (isEllipticPoint_iff φ x).mp hell ζ hζ_mem hq0
  · intro hdet
    rw [isEllipticPoint_iff]
    intro ζ hζ hq0
    rw [quadFormQ_eq_poly hφ] at hq0
    have hcomp_sq :
        (k11 φ x * ζ 0 + k12 φ x * ζ 1) ^ 2 + (symMatrixK φ x).det * ζ 1 ^ 2 = 0 := by
      rw [hdet_eq]
      linear_combination k11 φ x * hq0
    have hsq1 : 0 ≤ (k11 φ x * ζ 0 + k12 φ x * ζ 1) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (symMatrixK φ x).det * ζ 1 ^ 2 := mul_nonneg hdet.le (sq_nonneg _)
    have hterm2 : (symMatrixK φ x).det * ζ 1 ^ 2 = 0 := by linarith
    have hζ1 : ζ 1 = 0 := by
      rcases mul_eq_zero.mp hterm2 with h0 | h0
      · linarith
      · exact mul_self_eq_zero.mp (by simpa [sq] using h0)
    have hterm1 : (k11 φ x * ζ 0 + k12 φ x * ζ 1) ^ 2 = 0 := by linarith
    rw [hζ1, mul_zero, add_zero] at hterm1
    have hk11_ne : k11 φ x ≠ 0 := by
      intro hk0
      rw [hdet_eq, hk0, zero_mul, zero_sub] at hdet
      linarith [sq_nonneg (k12 φ x)]
    have hζ0 : ζ 0 = 0 :=
      (mul_eq_zero.mp (mul_self_eq_zero.mp (by simpa [sq] using hterm1))).resolve_left hk11_ne
    have hnorm := (mem_unitCircle2_iff ζ).mp hζ
    have hnsq : ‖ζ‖ ^ 2 = 1 := by rw [hnorm, one_pow]
    rw [← vec2_eta ζ, norm_sq_vec2, hζ0, hζ1] at hnsq
    norm_num at hnsq

/-- Characterization of elliptic points of `examplePhi` along rays $t \bullet (1, s)$ ($t > 0$):
$t \bullet (1, s)$ is elliptic iff $\det K(1, s) > 0$. -/
theorem isEllipticPoint_examplePhi_anisoDil_iff {s t : ℝ} (ht : 0 < t) :
    IsEllipticPoint examplePhi (anisoDil (1 / 2) 1 t (vec2 1 s)) ↔
      0 < (symMatrixK examplePhi (vec2 1 s)).det := by
  rw [isEllipticPoint_iff_det_symMatrixK_pos (contDiff_examplePhi.contDiffAt.of_le (by norm_num)),
    det_symMatrixK_examplePhi_anisoDil ht]
  exact mul_pos_iff_of_pos_left (pow_pos ht 18)

/-- Every point $t \bullet (1, s)$ with $s \in [97/100, 1)$ and $t > 0$ is elliptic for
`examplePhi`. -/
theorem isEllipticPoint_examplePhi_of_mem_Ico {s t : ℝ}
    (hs : s ∈ Ico (97 / 100 : ℝ) 1) (ht : 0 < t) :
    IsEllipticPoint examplePhi (anisoDil (1 / 2) 1 t (vec2 1 s)) :=
  (isEllipticPoint_examplePhi_anisoDil_iff ht).mpr (det_symMatrixK_examplePhi_vec2_one_pos hs)

/-- Every point on the ray $t \bullet (1, 1)$ ($t > 0$) is nonelliptic for `examplePhi`. -/
theorem not_isEllipticPoint_examplePhi_ray_one {t : ℝ} (ht : 0 < t) :
    ¬ IsEllipticPoint examplePhi (anisoDil (1 / 2) 1 t (vec2 1 1)) := by
  rw [isEllipticPoint_examplePhi_anisoDil_iff ht, det_symMatrixK_examplePhi_vec2_one_at_one]
  exact lt_irrefl 0

/-- Hypothesis H3 holds for `examplePhi` on $V^{0, 2}$ with $c = 97/99$, $d = 1$, and
$\sigma = 1$. -/
theorem examplePhi_hasHypH3 : HasHypH3 examplePhi (1 / 2) 1 0 2 (97 / 99) 1 1 := by
  rw [hasHypH3_iff]
  refine ⟨by norm_num, by norm_num, le_rfl, by norm_num, ?_⟩
  ext x
  simp only [mem_sectorVClosed_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨s, hs, t, ht, rfl⟩, hnot⟩
    by_cases hs1 : s = 1
    · subst hs1
      exact ⟨t, ht, rfl⟩
    · exfalso
      apply hnot
      have hs_ico : s ∈ Ico (97 / 100 : ℝ) 1 :=
        ⟨by linarith [hs.1], lt_of_le_of_ne hs.2 hs1⟩
      exact isEllipticPoint_examplePhi_of_mem_Ico hs_ico ht
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨1, ⟨by norm_num, le_rfl⟩, t, ht, rfl⟩, ?_⟩
    exact not_isEllipticPoint_examplePhi_ray_one ht

/-! ### Hypothesis H4 and joint satisfaction of H1--H4 -/

/-- Hypothesis H4 holds for $\alpha_1 = 1/2$, $\alpha_2 = 1$, $m = 6$, and $n_1 = n_2 = 1$, since
$\max \{1, 1\} = 1 < \frac{12}{3/2} - 3 = 5$. -/
theorem examplePhi_hasHypH4 : HasHypH4 (1 / 2) 1 6 1 1 := by
  rw [hasHypH4_iff]
  refine ⟨le_rfl, le_rfl, ?_⟩
  norm_num

/-- All four hypotheses H1--H4 hold simultaneously for `examplePhi` with $\alpha_1 = 1/2$,
$\alpha_2 = 1$, $m = 6$, $a = 0$, $b = 2$, $c = 97/99$, $d = 1$, $\sigma = 1$, and
$n_1 = n_2 = 1$. -/
theorem examplePhi_satisfies_H1_H4 :
    HasHypH1 examplePhi (1 / 2) 1 0 2 ∧
      HasHypH2 examplePhi (1 / 2) 1 6 0 2 ∧
      HasHypH3 examplePhi (1 / 2) 1 0 2 (97 / 99) 1 1 ∧
      HasHypH4 (1 / 2) 1 6 1 1 :=
  ⟨examplePhi_hasHypH1, examplePhi_hasHypH2, examplePhi_hasHypH3, examplePhi_hasHypH4⟩

/-! ### Eigenvalue degeneracy and instantiations of Theorems 1--3, Corollary 1, and Prop. 1 -/

private theorem abs_eigenvalueK_examplePhi_le_twelve {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |eigenvalueK1 examplePhi (vec2 1 s)| ≤ 12 ∧
      |eigenvalueK2 examplePhi (vec2 1 s)| ≤ 12 := by
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have hs3_nn : 0 ≤ s ^ 3 := pow_nonneg hs0 3
  have hs3_le : s ^ 3 ≤ 1 := pow_le_one₀ hs0 hs1
  have hs4_nn : 0 ≤ s ^ 4 := pow_nonneg hs0 4
  have hs4_le : s ^ 4 ≤ 1 := pow_le_one₀ hs0 hs1
  have hk11_bd : |k11 examplePhi (vec2 1 s)| ≤ 4 := by
    rw [k11_examplePhi_vec2_one]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hk22_bd : |k22 examplePhi (vec2 1 s)| ≤ 5 := by
    rw [k22_examplePhi_vec2_one]
    have hprod_lo : (-4 : ℝ) ≤ (-3 + (5 / 3 : ℝ) * s ^ 3) * (s ^ 4 + s / 3) := by nlinarith
    have hprod_hi : (-3 + (5 / 3 : ℝ) * s ^ 3) * (s ^ 4 + s / 3) ≤ 0 := by nlinarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hk12_bd : |k12 examplePhi (vec2 1 s)| ≤ 5 := by
    rw [k12_examplePhi_vec2_one]
    have hprod_nn : 0 ≤ s ^ 4 * (3 - (5 / 3 : ℝ) * s ^ 3) := by nlinarith
    have hprod_le : s ^ 4 * (3 - (5 / 3 : ℝ) * s ^ 3) ≤ 3 := by nlinarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hk11_abs := abs_le.mp hk11_bd
  have hk22_abs := abs_le.mp hk22_bd
  have hk12_abs := abs_le.mp hk12_bd
  have hdisc_le : discriminantK examplePhi (vec2 1 s) ≤ 196 := by
    rw [discriminantK_def]
    have hk12_sq : k12 examplePhi (vec2 1 s) ^ 2 ≤ 25 := by nlinarith
    have hkdiff_sq : (k11 examplePhi (vec2 1 s) - k22 examplePhi (vec2 1 s)) ^ 2 ≤ 81 := by
      nlinarith
    linarith
  have hsqrt_le : Real.sqrt (discriminantK examplePhi (vec2 1 s)) ≤ 14 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hsqrt_nn : 0 ≤ Real.sqrt (discriminantK examplePhi (vec2 1 s)) :=
    Real.sqrt_nonneg _
  rw [eigenvalueK1_def, eigenvalueK2_def]
  constructor <;> exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem det_symMatrixK_examplePhi_ge_half_one_sub {s : ℝ}
    (hs : s ∈ Ico (97 / 100 : ℝ) 1) :
    (1 / 2 : ℝ) * (1 - s) ≤ (symMatrixK examplePhi (vec2 1 s)).det := by
  have hs0 : (0 : ℝ) ≤ s := by linarith [hs.1]
  have hs3_ge : (97 / 100 : ℝ) ^ 3 ≤ s ^ 3 := by
    have hdiff : s ^ 3 - (97 / 100 : ℝ) ^ 3 =
        (s - 97 / 100) * (s ^ 2 + (97 / 100 : ℝ) * s + (97 / 100 : ℝ) ^ 2) := by ring
    nlinarith [hs.1, sq_nonneg s]
  set v : ℝ := s ^ 3 - 9 / 10
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hpoly : 25 * s ^ 9 + 55 * s ^ 6 - 40 * s ^ 3 - 16 =
      25 * v ^ 3 + (245 / 2 : ℝ) * v ^ 2 + (479 / 4 : ℝ) * v + (431 / 40 : ℝ) := by
    dsimp only [v]; ring
  have hcubic_ge : (10 : ℝ) ≤ 25 * s ^ 9 + 55 * s ^ 6 - 40 * s ^ 3 - 16 := by
    rw [hpoly]
    have hv3 : 0 ≤ v ^ 3 := pow_nonneg hv 3
    have hv2 : 0 ≤ v ^ 2 := sq_nonneg v
    linarith
  have hquad_ge : (2 : ℝ) ≤ s ^ 2 * (1 + s + s ^ 2) := by
    have hs9 : (9 / 10 : ℝ) ≤ s := by linarith [hs.1]
    have hs2 : (81 / 100 : ℝ) ≤ s ^ 2 := by nlinarith
    have hsum : (271 / 100 : ℝ) ≤ 1 + s + s ^ 2 := by linarith
    nlinarith
  have hfact_ge : (1 / 2 : ℝ) ≤ (s ^ 2 * (1 + s + s ^ 2) / 36) *
      (25 * s ^ 9 + 55 * s ^ 6 - 40 * s ^ 3 - 16) := by
    nlinarith
  have hdet_eq : (symMatrixK examplePhi (vec2 1 s)).det =
      (1 - s) * ((s ^ 2 * (1 + s + s ^ 2) / 36) *
        (25 * s ^ 9 + 55 * s ^ 6 - 40 * s ^ 3 - 16)) := by
    rw [det_symMatrixK_examplePhi_vec2_one_factored]
    ring
  rw [hdet_eq]
  nlinarith [hs.2]

/-- Explicit eigenvalue degeneracy (`HasEigenvalueDegeneracy`) for `examplePhi` on $[97/99, 1]$
around $\sigma = 1$ with orders $n_1 = n_2 = 1$, $D = 1/24$, and $\delta_0 = 2/99$. -/
theorem examplePhi_hasEigenvalueDegeneracy :
    HasEigenvalueDegeneracy examplePhi (1 / 2) 1 6 (97 / 99) 1 1 1 1 := by
  rw [hasEigenvalueDegeneracy_iff]
  refine ⟨1 / 24, 2 / 99, by norm_num, by norm_num, fun δ _ hδle ↦ ⟨?_, ?_⟩⟩
  · intro _ s hs t ht
    have hs_ico : s ∈ Ico (97 / 100 : ℝ) 1 :=
      ⟨by linarith [hs.1, hδle], hs.2⟩
    have hs_01 : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs_ico.1], hs_ico.2.le⟩
    obtain ⟨he1_le, he2_le⟩ := abs_eigenvalueK_examplePhi_le_twelve hs_01
    have hdet_ge := det_symMatrixK_examplePhi_ge_half_one_sub hs_ico
    have hdet_pos := det_symMatrixK_examplePhi_vec2_one_pos hs_ico
    have hprod_ge : (1 / 2 : ℝ) * |s - 1| ≤
        |eigenvalueK1 examplePhi (vec2 1 s)| * |eigenvalueK2 examplePhi (vec2 1 s)| := by
      rw [← abs_mul, eigenvalueK1_mul_eigenvalueK2, abs_of_pos hdet_pos,
        abs_of_neg (sub_neg.mpr hs.2), neg_sub]
      exact hdet_ge
    have h1_ge : (1 / 24 : ℝ) * |s - 1| ≤ |eigenvalueK1 examplePhi (vec2 1 s)| := by
      have h12 : |eigenvalueK1 examplePhi (vec2 1 s)| *
            |eigenvalueK2 examplePhi (vec2 1 s)| ≤
          |eigenvalueK1 examplePhi (vec2 1 s)| * 12 :=
        mul_le_mul_of_nonneg_left he2_le (abs_nonneg _)
      linarith
    have h2_ge : (1 / 24 : ℝ) * |s - 1| ≤ |eigenvalueK2 examplePhi (vec2 1 s)| := by
      have h12 : |eigenvalueK1 examplePhi (vec2 1 s)| *
            |eigenvalueK2 examplePhi (vec2 1 s)| ≤
          12 * |eigenvalueK2 examplePhi (vec2 1 s)| :=
        mul_le_mul_of_nonneg_right he1_le (abs_nonneg _)
      linarith
    have hmin_ge : (1 / 24 : ℝ) * |s - 1| ≤
        min |eigenvalueK1 examplePhi (vec2 1 s)| |eigenvalueK2 examplePhi (vec2 1 s)| :=
      le_min h1_ge h2_ge
    obtain ⟨hlam1, hlam2⟩ := eigenvalueK_examplePhi_anisoDil (s := s) ht
    have htβ_nn : 0 ≤ t ^ homDegBeta (1 / 2) 1 6 :=
      (Real.rpow_pos_of_pos ht (homDegBeta (1 / 2) 1 6)).le
    rw [hlam1, hlam2, abs_mul, abs_mul, abs_of_nonneg htβ_nn, ← mul_min_of_nonneg _ _ htβ_nn,
      pow_one]
    calc (1 / 24 : ℝ) * t ^ homDegBeta (1 / 2) 1 6 * |s - 1|
        = t ^ homDegBeta (1 / 2) 1 6 * ((1 / 24 : ℝ) * |s - 1|) := by ring
      _ ≤ t ^ homDegBeta (1 / 2) 1 6 *
            min |eigenvalueK1 examplePhi (vec2 1 s)| |eigenvalueK2 examplePhi (vec2 1 s)| :=
          mul_le_mul_of_nonneg_left hmin_ge htβ_nn
  · intro hlt
    exact absurd hlt (lt_irrefl 1)

/-- Instantiation of Theorem 1 (`\ref{muhat estimate}`) on `examplePhi`: the singular measure on
$\Sigma = \{(x, \varphi(x)) : x \in V_1^{97/99, 1}\}$ satisfies
$\|\widehat{\mu}(\xi', \xi'')\| \le C \|\xi''\|^{-1/4}$. -/
theorem examplePhi_fourier_decay :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ' ξ'' : R2, ξ'' ≠ 0 →
      ‖fourierMeasureUnnorm (singularMeasure examplePhi (1 / 2) 1 (97 / 99) 1)
          (joinR2 ξ' ξ'')‖ ≤
        C * ‖ξ''‖ ^ (-(1 / 4 : ℝ)) := by
  have hdec := exists_fourierMeasureUnnorm_singularMeasure_bound examplePhi_hasHypH1
    examplePhi_hasHypH2 examplePhi_hasHypH3 examplePhi_hasEigenvalueDegeneracy examplePhi_hasHypH4
  have hexp : -((1 / 2 : ℝ) + 1) / 6 = -(1 / 4 : ℝ) := by norm_num
  rwa [hexp] at hdec

/-- Instantiation of Theorem 2 (`\ref{Restrict thm}`) on `examplePhi`: for $1 \le p \le \infty$,
$\mathcal{R} : L^p(\mathbb{R}^4) \to L^2(\Sigma, d\mu)$ is bounded iff
$17/18 \le 1/p \le 1$. -/
theorem examplePhi_restriction_theorem {p : ℝ≥0∞} (hp1 : 1 ≤ p) :
    HasRestrictionBound examplePhi (sectorV1 (1 / 2) 1 (97 / 99) 1) p 2 ↔
      (17 / 18 : ℝ) ≤ (p⁻¹).toReal ∧ (p⁻¹).toReal ≤ 1 := by
  have hres := restriction_theorem (by norm_num : (97 / 99 : ℝ) < 1) examplePhi_hasHypH1
    examplePhi_hasHypH2 examplePhi_hasHypH3 examplePhi_hasEigenvalueDegeneracy
    examplePhi_hasHypH4 hp1
  have hnum : ((1 / 2 : ℝ) + 1 + 4 * 6) / (2 * ((1 / 2 : ℝ) + 1 + 2 * 6)) = 17 / 18 := by
    norm_num
  rwa [hnum] at hres

/-- Instantiation of Corollary 1 on `examplePhi`: $\mathcal{R} : L^p(\mathbb{R}^4) \to
L^q(\Sigma, d\mu)$ is bounded for every $(1/p, 1/q)$ in the closed quadrilateral with vertices
$(1, 0)$, $(1, 1)$, $(17/18, 1)$, and $(17/18, 1/2)$. -/
theorem examplePhi_restriction_quadrilateral {invP invQ : ℝ}
    (hmem : (invP, invQ) ∈ convexHull ℝ ({(1, 0), (1, 1),
      (17 / 18, 1), (17 / 18, 1 / 2)} : Set (ℝ × ℝ))) :
    HasRestrictionBound examplePhi (sectorV1 (1 / 2) 1 (97 / 99) 1)
      (ENNReal.ofReal invP)⁻¹ (ENNReal.ofReal invQ)⁻¹ := by
  have hnum : ((1 / 2 : ℝ) + 1 + 4 * 6) / (2 * ((1 / 2 : ℝ) + 1 + 2 * 6)) = 17 / 18 := by
    norm_num
  refine restriction_quadrilateral (by norm_num : (97 / 99 : ℝ) < 1) examplePhi_hasHypH1
    examplePhi_hasHypH2 examplePhi_hasHypH3 examplePhi_hasEigenvalueDegeneracy
    examplePhi_hasHypH4 ?_
  rw [hnum]
  exact hmem

/-- Instantiation of Proposition 1 (`\ref{prop restrict mu}`) on `examplePhi`: every
$(1/p, 1/q) \in E_\mu$ satisfies $1/q \ge 1/p - 1/9$. -/
theorem examplePhi_prop_restrict_mu {invP invQ : ℝ}
    (hmem : (invP, invQ) ∈ typeSetE (singularMeasure examplePhi (1 / 2) 1 (97 / 99) 1)) :
    invP - 1 / 9 ≤ invQ := by
  have hnec := prop_restrict_mu (by norm_num : (0 : ℝ) < 97 / 99)
    (by norm_num : (97 / 99 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
    examplePhi_hasHypH1 examplePhi_hasHypH2 hmem
  have hnum : ((1 / 2 : ℝ) + 1) / ((1 / 2 : ℝ) + 1 + 2 * 6) = 1 / 9 := by norm_num
  linarith

/-- Instantiation of Theorem 3 (`\ref{Type set thm}`) on `examplePhi`: the closed triangle with
vertices $(0, 0)$, $(1, 1)$, and $(5/9, 4/9)$ is contained in $E_\mu$, with
$(5/9, 4/9) \in \partial E_\mu$. -/
theorem examplePhi_type_set_theorem :
    convexHull ℝ ({(0, 0), (1, 1), (5 / 9, 4 / 9)} : Set (ℝ × ℝ)) ⊆
        typeSetE (singularMeasure examplePhi (1 / 2) 1 (97 / 99) 1) ∧
      (5 / 9, 4 / 9) ∈ frontier (typeSetE (singularMeasure examplePhi (1 / 2) 1 (97 / 99) 1)) := by
  have hts := type_set_theorem (by norm_num : (97 / 99 : ℝ) < 1) examplePhi_hasHypH1
    examplePhi_hasHypH2 examplePhi_hasHypH3 examplePhi_hasEigenvalueDegeneracy examplePhi_hasHypH4
  dsimp only at hts
  have hnum1 : ((1 / 2 : ℝ) + 1 + 6) / ((1 / 2 : ℝ) + 1 + 2 * 6) = 5 / 9 := by norm_num
  have hnum2 : (1 : ℝ) - 5 / 9 = 4 / 9 := by norm_num
  rw [hnum1, hnum2] at hts
  exact hts

/-! ### Counterexample to Remark `\ref{lower bound}` `(iii)` without the $\alpha_1^2$ factor -/

/-- Counterexample showing that Remark `\ref{lower bound}` `(iii)` (`main.tex` line 370) is false
without the $\alpha_1^2$ factor from Lemma `\ref{Gs}`: for `examplePhi` ($\alpha_1 = 1/2$) on the
compact interval $I = [97/99, 98/99] \subseteq [97/99, 1] \setminus \{1\}$, the sharp positive
constant $\tilde{D} = \min_{s \in I} \min(|\Lambda_1(1, s)|, |\Lambda_2(1, s)|)$ satisfies
Lemma `\ref{eigen functions}` `(iv)`, yet at a minimizer $s_0 \in I$ and $\zeta_0 \in S^1$,
$|H(\zeta_0, s_0)| = \alpha_1^2 \tilde{D} = \frac{1}{4} \tilde{D} < \tilde{D}$. -/
theorem remark_lower_bound_missing_alpha1_sq_counterexample :
    let I : Set ℝ := Icc (97 / 99 : ℝ) (98 / 99)
    I ⊆ Icc (97 / 99 : ℝ) 1 \ {1} ∧ IsCompact I ∧
      ∃ D_tilde : ℝ, 0 < D_tilde ∧
        (∀ s ∈ I, ∀ t : ℝ, 0 < t →
          D_tilde * t ^ homDegBeta (1 / 2) 1 6 ≤
            min |eigenvalueK1 examplePhi (anisoDil (1 / 2) 1 t (vec2 1 s))|
              |eigenvalueK2 examplePhi (anisoDil (1 / 2) 1 t (vec2 1 s))|) ∧
        ∃ s₀ ∈ I, ∃ ζ₀ ∈ unitCircle2,
          |sliceH examplePhi (1 / 2) 1 6 ζ₀ s₀| = (1 / 4 : ℝ) * D_tilde ∧
          |sliceH examplePhi (1 / 2) 1 6 ζ₀ s₀| < D_tilde := by
  dsimp only
  let I : Set ℝ := Icc (97 / 99 : ℝ) (98 / 99)
  have hI_sub : I ⊆ Icc (97 / 99 : ℝ) 1 \ {1} := by
    intro s hs
    refine ⟨⟨hs.1, by linarith [hs.2]⟩, fun h1 ↦ ?_⟩
    rw [mem_singleton_iff] at h1
    linarith [hs.2]
  refine ⟨hI_sub, isCompact_Icc, ?_⟩
  let g : ℝ → ℝ := fun s ↦
    min |eigenvalueK1 examplePhi (vec2 1 s)| |eigenvalueK2 examplePhi (vec2 1 s)|
  have hg_cont : Continuous g := by
    have hk11_c : Continuous fun s : ℝ ↦ k11 examplePhi (vec2 1 s) := by
      simp_rw [k11_examplePhi_vec2_one]; fun_prop
    have hk22_c : Continuous fun s : ℝ ↦ k22 examplePhi (vec2 1 s) := by
      simp_rw [k22_examplePhi_vec2_one]; fun_prop
    have hk12_c : Continuous fun s : ℝ ↦ k12 examplePhi (vec2 1 s) := by
      simp_rw [k12_examplePhi_vec2_one]; fun_prop
    have hdisc_c : Continuous fun s : ℝ ↦ discriminantK examplePhi (vec2 1 s) := by
      simp_rw [discriminantK_def]
      exact (continuous_const.mul (hk12_c.pow 2)).add ((hk11_c.sub hk22_c).pow 2)
    have hlam1_c : Continuous fun s : ℝ ↦ eigenvalueK1 examplePhi (vec2 1 s) := by
      simp_rw [eigenvalueK1_def]
      exact continuous_const.mul ((hk11_c.add hk22_c).sub hdisc_c.sqrt)
    have hlam2_c : Continuous fun s : ℝ ↦ eigenvalueK2 examplePhi (vec2 1 s) := by
      simp_rw [eigenvalueK2_def]
      exact continuous_const.mul ((hk11_c.add hk22_c).add hdisc_c.sqrt)
    exact hlam1_c.abs.min hlam2_c.abs
  have hIne : I.Nonempty := ⟨97 / 99, le_rfl, by norm_num⟩
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn hIne hg_cont.continuousOn
  let D_tilde : ℝ := g s₀
  have hs₀_ab : s₀ ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩
  have hs₀_ico : s₀ ∈ Ico (97 / 100 : ℝ) 1 := ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩
  have hx₀_mem : vec2 1 s₀ ∈ sectorV (1 / 2) 1 0 2 := by
    simpa [anisoDil_one] using anisoDil_vec2_mem_sectorV hs₀_ab zero_lt_one
  have hell : IsEllipticPoint examplePhi (vec2 1 s₀) := by
    simpa [anisoDil_one] using isEllipticPoint_examplePhi_of_mem_Ico hs₀_ico zero_lt_one
  have hφ_at : ContDiffAt ℝ 2 examplePhi (vec2 1 s₀) :=
    contDiff_examplePhi.contDiffAt.of_le (by norm_num)
  obtain ⟨hsign, hinf_eq⟩ := elliptic_point_eigenvalueK1_eigenvalueK2 hx₀_mem hφ_at hell
  have hD_pos : 0 < D_tilde := by
    dsimp only [D_tilde, g]
    rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact lt_min (abs_pos.mpr h1.ne') (abs_pos.mpr h2.ne')
    · exact lt_min (abs_pos.mpr h1.ne) (abs_pos.mpr h2.ne)
  refine ⟨D_tilde, hD_pos, fun s hs t ht ↦ ?_, s₀, hs₀, ?_⟩
  · obtain ⟨hlam1, hlam2⟩ := eigenvalueK_examplePhi_anisoDil (s := s) ht
    have htβ_nn : 0 ≤ t ^ homDegBeta (1 / 2) 1 6 :=
      (Real.rpow_pos_of_pos ht (homDegBeta (1 / 2) 1 6)).le
    rw [hlam1, hlam2, abs_mul, abs_mul, abs_of_nonneg htβ_nn, ← mul_min_of_nonneg _ _ htβ_nn,
      mul_comm D_tilde]
    exact mul_le_mul_of_nonneg_left (hmin hs) htβ_nn
  · have hcont_Q : Continuous fun ζ : R2 ↦ |quadFormQ examplePhi (vec2 1 s₀) ζ| := by
      refine Continuous.abs ?_
      have hfn : quadFormQ examplePhi (vec2 1 s₀) = fun ζ : R2 ↦
          Matrix.det (ζ 0 • hessian2 (fun y ↦ examplePhi y 0) (vec2 1 s₀) +
            ζ 1 • hessian2 (fun y ↦ examplePhi y 1) (vec2 1 s₀)) := by
        ext ζ; rw [quadFormQ_def]
      rw [hfn]
      simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have h0 : Continuous fun ζ : R2 ↦ ζ 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
      have h1 : Continuous fun ζ : R2 ↦ ζ 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
      fun_prop
    have hcomp : IsCompact ((fun ζ : R2 ↦ |quadFormQ examplePhi (vec2 1 s₀) ζ|) '' unitCircle2) :=
      isCompact_unitCircle2.image hcont_Q
    obtain ⟨ζ₀, hζ₀, hζ₀_eq⟩ := hcomp.sInf_mem (nonempty_unitCircle2.image _)
    dsimp only at hζ₀_eq
    have hQ_eq : |quadFormQ examplePhi (vec2 1 s₀) ζ₀| = D_tilde := by
      rw [hζ₀_eq, hinf_eq]
    have hH_eq : |sliceH examplePhi (1 / 2) 1 6 ζ₀ s₀| = (1 / 4 : ℝ) * D_tilde := by
      rw [← alpha_one_sq_mul_quadFormQ_eq examplePhi_hasHypH1 examplePhi_hasHypH2 hζ₀ hs₀_ab,
        abs_mul, hQ_eq]
      norm_num
    exact ⟨ζ₀, hζ₀, hH_eq, by linarith⟩

end Papers.arxiv_2204_11347

end
