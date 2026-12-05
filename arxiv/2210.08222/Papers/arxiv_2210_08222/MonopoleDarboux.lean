/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vaclav Zatloukal and Simon Vedl, "The role of shape operator in gauge theories",
arXiv:2210.08222, https://arxiv.org/abs/2210.08222, DOI: 10.1142/S0219887824502712.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Determinant.Pfaffian
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2210_08222.Examples
public import TauCeti.Analysis.Normed.Module.Alternating.Bilinear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.Calculus.DifferentialForm.Stokes

/-!
# Dirac Magnetic Monopole and Universal Rotating Blade via Darboux Coordinates

This module formalizes Section 4.2 (*Example: Magnetic monopole*, Eqs. (34)–(36) and footnote 7)
and Appendix A (*Rotating blade for electromagnetism*, Eqs. (A1)–(A6)) of Zatloukal and Vedl
(`arXiv:2210.08222`):

* **Section 4.2 (Dirac magnetic monopole, Eqs. (34)–(36) & footnote 7)**:
  For the Cartesian radial monopole magnetic field $\mathbf{B} = g\mathbf{x}/r^3$ and its flux
  $2$-form $B_x\,dy \wedge dz + B_y\,dz \wedge dx + B_z\,dx \wedge dy$ on $\mathbb{R}^3 \setminus
  \{0\}$, pulling back to spherical coordinates $(r, \theta, \varphi)$ yields $g\sin\theta\,
  d\theta \wedge d\varphi$ (matching the curvature $F_{\theta\varphi} = g\sin\theta$ of the
  Wu-Yang frames $V^{(\pm)}$) with total spherical flux $4\pi g$, and hence (footnote 7) no
  global $C^2$ potential $1$-form $A$ on $\mathbb{R}^3 \setminus \{0\}$ can satisfy $dA = F$ when
  $g \ne 0$. On the overlap, $V^{(+)}$ and $V^{(-)}$ produce the **single** rotating blade
  $$R^{(+)} = R^{(-)} = \begin{pmatrix} \cos\theta & e^{-2ig\varphi} \sin\theta \\
    e^{2ig\varphi} \sin\theta & -\cos\theta \end{pmatrix}.$$
  When Dirac's quantization condition $2g = n \in \mathbb{Z}$ holds, $R$ descends to a
  single-valued continuous Hermitian involution `monopoleCartesianBlade n` defined everywhere on
  $\mathbb{R}^3 \setminus \{0\}$ (with algebraic minimal-monopole formula at $n = 1$).
* **Appendix A (Universal rotating blade for $U(1)$ via Darboux representation, Eqs. (A1)–(A6))**:
  After locally rescaling Darboux coordinates $(\pi_k, \phi_k) \mapsto (c \pi_k, c^{-1} \phi_k)$
  so that $|c \pi_k| < 1$ on an open neighborhood without altering $\sum_k \pi_k \partial_\mu
  \phi_k$, stacking $r + 1$ two-component building blocks $V_k$ with prefactor $1/\sqrt{r + 1}$
  produces a normalized $2(r + 1)$-component frame $V$ ($V^\dagger V = 1$, $N = 4$ in 4D
  spacetime for $r = 1$). With the repaired scaling $\alpha_k = -\beta_k = (r + 1)\phi_k$ and
  $\rho_k = \tfrac{1}{2}\arccos\pi_k$, $V$ solves $V^\dagger \partial_\mu V = i A_\mu$ for
  $A_\mu = \sum_{k=0}^r \pi_k \partial_\mu \phi_k$ and realizes a 4D Faraday tensor with nonzero
  canonical Pfaffian ($F \wedge F \ne 0$), removing the $N = 2$ decomposability obstruction. We
  also prove the counterexample for the unscaled Eq. (A6) choice when $r \ge 1$.

## Main declarations

* `Papers.arxiv_2210_08222.Examples.monopoleBField`,
  `Papers.arxiv_2210_08222.Examples.monopoleFluxForm`,
  `Papers.arxiv_2210_08222.Examples.sphericalToCartesian`,
  `Papers.arxiv_2210_08222.Examples.monopoleFluxForm_pullback_spherical`,
  `Papers.arxiv_2210_08222.Examples.monopole_flux_integral_eq_four_pi_mul`,
  `Papers.arxiv_2210_08222.Examples.not_exists_global_monopole_potential`:
  Eq. (34), spherical flux pullback, $4\pi g$ integral, and footnote 7 Stokes
  obstruction to a global potential on $\mathbb{R}^3 \setminus \{0\}$.
* `Papers.arxiv_2210_08222.Examples.monopoleFramePlus`,
  `Papers.arxiv_2210_08222.Examples.monopoleFrameMinus`,
  `Papers.arxiv_2210_08222.Examples.monopoleFrame_overlap`,
  `Papers.arxiv_2210_08222.Examples.monopole_blade_eq`,
  `Papers.arxiv_2210_08222.Examples.monopole_pot_plus`,
  `Papers.arxiv_2210_08222.Examples.monopole_pot_minus`,
  `Papers.arxiv_2210_08222.Examples.monopole_pot_overlap`,
  `Papers.arxiv_2210_08222.Examples.monopole_fieldStrength_theta_phi`,
  `Papers.arxiv_2210_08222.Examples.monopole_blade_quantized_periodic`,
  `Papers.arxiv_2210_08222.Examples.monopole_blade_at_poles`,
  `Papers.arxiv_2210_08222.Examples.monopoleCartesianBlade`,
  `Papers.arxiv_2210_08222.Examples.monopoleCartesianBlade_spherical_eq`,
  `Papers.arxiv_2210_08222.Examples.continuousOn_monopoleCartesianBlade`:
  Eqs. (35)–(36) and global quantized rotating blade on $\mathbb{R}^3 \setminus \{0\}$.
* `Papers.arxiv_2210_08222.Examples.darboux_local_rescaling_exists`,
  `Papers.arxiv_2210_08222.Examples.darbouxStackedFrame`,
  `Papers.arxiv_2210_08222.Examples.darbouxStackedFrame_iso`,
  `Papers.arxiv_2210_08222.Examples.darbouxStackedFrame_potOfFrame`,
  `Papers.arxiv_2210_08222.Examples.darbouxStackedFrame_potOfFrame_repaired`,
  `Papers.arxiv_2210_08222.Examples.darbouxStackedFrame_four_nondecomposable_witness`,
  `Papers.arxiv_2210_08222.Examples.darbouxStackedFrame_unscaled_counterexample`:
  Appendix A, Eqs. (A1)–(A6), local rescaling, $N = 4$ non-decomposable ($F \wedge F \ne 0$)
  realization, and unscaled counterexample.

## Source correspondence

* `ShapeOp.tex` (Section 4.2 `\label{sec:Monopole}`,
  Eqs. `\label{MonB}`, (35)–(36), footnote 7; Appendix A `\label{sec:RotBladeExistence}`,
  Eqs. `\label{Acan}`, (A2)–(A6)).

## Formalization Notes

* Appendix A, Eqs. (A3)–(A6): stacking $r + 1$ unit vectors with the prefactor $1/\sqrt{r + 1}$
  averages their potentials by $\frac{1}{r + 1}$. With $\alpha_k = -\beta_k = \phi_k$ and
  $\rho_k = \frac{1}{2}\arccos\pi_k$, $V^\dagger \partial_\mu V = \frac{i}{r + 1} A_\mu$
  rather than $i A_\mu$ for $r \ge 1$. Rescaling $\alpha_k = -\beta_k = (r + 1)\phi_k$
  restores $V^\dagger \partial_\mu V = i A_\mu$. See `README.md#formalization-notes`.
-/

@[expose] public section

open Matrix Complex Real
open scoped Matrix Matrix.Norms.Elementwise ContDiff

namespace Papers.arxiv_2210_08222.Examples

open Papers.arxiv_2210_08222.YangMills

variable {d : ℕ}

/-! ### Section 4.2: Dirac magnetic monopole (Eqs. 34–36 & footnote 7) -/

section MagneticMonopole

/-- Radial Cartesian magnetic monopole field `B(x) = g x / r^3` on `ℝ^3`, where
`r = √(x_0^2 + x_1^2 + x_2^2)`. -/
noncomputable def monopoleBField (g : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ g * x i / Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 3

/-- Definitional unfolding of `monopoleBField`. -/
theorem monopoleBField_def (g : ℝ) (x : Fin 3 → ℝ) :
    monopoleBField g x =
      fun i ↦ g * x i / Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 3 := rfl

@[simp]
theorem monopoleBField_apply (g : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    monopoleBField g x i = g * x i / Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 3 := rfl

/-- Magnetic monopole flux `2`-form `B_x dy ∧ dz + B_y dz ∧ dx + B_z dx ∧ dy` on `ℝ^3`. -/
noncomputable def monopoleFluxForm (g : ℝ) (x : Fin 3 → ℝ) :
    (Fin 3 → ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
  let proj (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  let wedge (i j : Fin 3) : (Fin 3 → ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
    TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM ℝ (Fin 3 → ℝ) ℝ
      ((proj i).smulRight (proj j))
  monopoleBField g x 0 • wedge 1 2 +
    monopoleBField g x 1 • wedge 2 0 +
    monopoleBField g x 2 • wedge 0 1

@[simp]
theorem monopoleFluxForm_apply_pair (g : ℝ) (x u v : Fin 3 → ℝ) :
    monopoleFluxForm g x ![u, v] =
      monopoleBField g x 0 * (u 1 * v 2 - u 2 * v 1) +
        monopoleBField g x 1 * (u 2 * v 0 - u 0 * v 2) +
        monopoleBField g x 2 * (u 0 * v 1 - u 1 * v 0) := by
  simp [monopoleFluxForm, TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM_apply]
  ring

/-- Spherical-to-Cartesian coordinate map
`(r, θ, φ) ↦ (r sin θ cos φ, r sin θ sin φ, r cos θ)`. -/
noncomputable def sphericalToCartesian (s : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![s 0 * Real.sin (s 1) * Real.cos (s 2),
    s 0 * Real.sin (s 1) * Real.sin (s 2),
    s 0 * Real.cos (s 1)]

/-- Definitional unfolding of `sphericalToCartesian`. -/
theorem sphericalToCartesian_def (s : Fin 3 → ℝ) :
    sphericalToCartesian s =
      ![s 0 * Real.sin (s 1) * Real.cos (s 2),
        s 0 * Real.sin (s 1) * Real.sin (s 2),
        s 0 * Real.cos (s 1)] := rfl

private theorem sphericalToCartesian_norm_sq (s : Fin 3 → ℝ) :
    (sphericalToCartesian s 0) ^ 2 + (sphericalToCartesian s 1) ^ 2 +
      (sphericalToCartesian s 2) ^ 2 = s 0 ^ 2 := by
  simp only [sphericalToCartesian, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have hφ := Real.cos_sq_add_sin_sq (s 2)
  have hθ := Real.cos_sq_add_sin_sq (s 1)
  linear_combination s 0 ^ 2 * Real.sin (s 1) ^ 2 * hφ + s 0 ^ 2 * hθ

private theorem contDiff_sphericalToCartesian {n : ℕ∞ω} :
    ContDiff ℝ n sphericalToCartesian := by
  rw [contDiff_pi]
  intro i
  have hp0 : ContDiff ℝ n (fun y : Fin 3 → ℝ ↦ y 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).contDiff
  have hp1 : ContDiff ℝ n (fun y : Fin 3 → ℝ ↦ y 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).contDiff
  have hp2 : ContDiff ℝ n (fun y : Fin 3 → ℝ ↦ y 2) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).contDiff
  fin_cases i
  · exact (hp0.mul (Real.contDiff_sin.comp hp1)).mul (Real.contDiff_cos.comp hp2)
  · exact (hp0.mul (Real.contDiff_sin.comp hp1)).mul (Real.contDiff_sin.comp hp2)
  · exact hp0.mul (Real.contDiff_cos.comp hp1)

private theorem hasFDerivAt_sphericalToCartesian (s : Fin 3 → ℝ) :
    let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
    let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
    let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
    HasFDerivAt sphericalToCartesian
      (ContinuousLinearMap.pi fun i : Fin 3 ↦
        match i with
        | ⟨0, _⟩ =>
            (Real.sin (s 1) * Real.cos (s 2)) • p0 +
              (s 0 * Real.cos (s 1) * Real.cos (s 2)) • p1 +
              (-(s 0 * Real.sin (s 1) * Real.sin (s 2))) • p2
        | ⟨1, _⟩ =>
            (Real.sin (s 1) * Real.sin (s 2)) • p0 +
              (s 0 * Real.cos (s 1) * Real.sin (s 2)) • p1 +
              (s 0 * Real.sin (s 1) * Real.cos (s 2)) • p2
        | ⟨2, _⟩ =>
            Real.cos (s 1) • p0 + (-(s 0 * Real.sin (s 1))) • p1) s := by
  intro p0 p1 p2
  have h0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 0) p0 s := p0.hasFDerivAt
  have hs1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.sin (y 1)) (Real.cos (s 1) • p1) s :=
    p1.hasFDerivAt.sin
  have hc1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.cos (y 1)) (-Real.sin (s 1) • p1) s :=
    p1.hasFDerivAt.cos
  have hs2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.sin (y 2)) (Real.cos (s 2) • p2) s :=
    p2.hasFDerivAt.sin
  have hc2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.cos (y 2)) (-Real.sin (s 2) • p2) s :=
    p2.hasFDerivAt.cos
  rw [hasFDerivAt_pi]
  intro i
  fin_cases i
  · refine ((h0.fun_mul hs1).fun_mul hc2).congr_fderiv ?_
    ext v; simp [p0, p1, p2]; ring
  · refine ((h0.fun_mul hs1).fun_mul hs2).congr_fderiv ?_
    ext v; simp [p0, p1, p2]; ring
  · refine (h0.fun_mul hc1).congr_fderiv ?_
    ext v; simp [p0, p1]; ring

private theorem fderiv_sphericalToCartesian_apply (s v : Fin 3 → ℝ) :
    fderiv ℝ sphericalToCartesian s v 0 =
        Real.sin (s 1) * Real.cos (s 2) * v 0 +
          s 0 * Real.cos (s 1) * Real.cos (s 2) * v 1 -
          s 0 * Real.sin (s 1) * Real.sin (s 2) * v 2 ∧
      fderiv ℝ sphericalToCartesian s v 1 =
        Real.sin (s 1) * Real.sin (s 2) * v 0 +
          s 0 * Real.cos (s 1) * Real.sin (s 2) * v 1 +
          s 0 * Real.sin (s 1) * Real.cos (s 2) * v 2 ∧
      fderiv ℝ sphericalToCartesian s v 2 =
        Real.cos (s 1) * v 0 - s 0 * Real.sin (s 1) * v 1 := by
  rw [(hasFDerivAt_sphericalToCartesian s).fderiv]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring

/-- For `r = s_0 > 0`, pulling back the Cartesian monopole flux `2`-form `monopoleFluxForm g`
along `sphericalToCartesian` at `s = (r, θ, φ)` gives `g sin θ` on `(∂_θ, ∂_φ)` and `0` on
`(∂_r, ∂_θ)` and `(∂_r, ∂_φ)`. -/
theorem monopoleFluxForm_pullback_spherical (g : ℝ) {s : Fin 3 → ℝ} (hr : 0 < s 0) :
    let pb := (monopoleFluxForm g (sphericalToCartesian s)).compContinuousLinearMap
      (fderiv ℝ sphericalToCartesian s)
    pb ![Pi.single 1 1, Pi.single 2 1] = g * Real.sin (s 1) ∧
    pb ![Pi.single 0 1, Pi.single 1 1] = 0 ∧
    pb ![Pi.single 0 1, Pi.single 2 1] = 0 := by
  intro pb
  have hsqrt : Real.sqrt ((sphericalToCartesian s 0) ^ 2 +
      (sphericalToCartesian s 1) ^ 2 + (sphericalToCartesian s 2) ^ 2) = s 0 := by
    rw [sphericalToCartesian_norm_sq, Real.sqrt_sq hr.le]
  have hB : ∀ i : Fin 3,
      monopoleBField g (sphericalToCartesian s) i = g * sphericalToCartesian s i / s 0 ^ 3 := by
    intro i; rw [monopoleBField_apply, hsqrt]
  have hr3 : s 0 ^ 3 ≠ 0 := pow_ne_zero 3 hr.ne'
  obtain ⟨hd0_0, hd0_1, hd0_2⟩ := fderiv_sphericalToCartesian_apply s (Pi.single 0 1)
  obtain ⟨hd1_0, hd1_1, hd1_2⟩ := fderiv_sphericalToCartesian_apply s (Pi.single 1 1)
  obtain ⟨hd2_0, hd2_1, hd2_2⟩ := fderiv_sphericalToCartesian_apply s (Pi.single 2 1)
  refine ⟨?_, ?_, ?_⟩
  · simp only [pb, ContinuousAlternatingMap.compContinuousLinearMap_apply_vecCons_two,
      monopoleFluxForm_apply_pair, hB, hd1_0, hd1_1, hd1_2, hd2_0, hd2_1, hd2_2]
    simp only [sphericalToCartesian, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.isValue, Pi.single_eq_same,
      Pi.single_eq_of_ne, Ne, not_false_eq_true, Fin.reduceEq]
    have hφ := Real.cos_sq_add_sin_sq (s 2)
    have hθ := Real.cos_sq_add_sin_sq (s 1)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
      ← add_div, ← add_div, div_eq_iff hr3]
    linear_combination
      g * s 0 ^ 3 * Real.sin (s 1) * (Real.cos (s 1) ^ 2 + Real.sin (s 1) ^ 2) * hφ +
        g * s 0 ^ 3 * Real.sin (s 1) * hθ
  · simp only [pb, ContinuousAlternatingMap.compContinuousLinearMap_apply_vecCons_two,
      monopoleFluxForm_apply_pair, hB, hd0_0, hd0_1, hd0_2, hd1_0, hd1_1, hd1_2]
    simp only [sphericalToCartesian, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.isValue, Pi.single_eq_same,
      Pi.single_eq_of_ne, Ne, not_false_eq_true, Fin.reduceEq]
    field_simp [hr3]
    ring
  · simp only [pb, ContinuousAlternatingMap.compContinuousLinearMap_apply_vecCons_two,
      monopoleFluxForm_apply_pair, hB, hd0_0, hd0_1, hd0_2, hd2_0, hd2_1, hd2_2]
    simp only [sphericalToCartesian, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.isValue, Pi.single_eq_same,
      Pi.single_eq_of_ne, Ne, not_false_eq_true, Fin.reduceEq]
    field_simp [hr3]
    ring

/-- The total spherical magnetic flux of a monopole of strength `g` over `(θ, φ) ∈ [0, π] ×
[0, 2π]` equals `4π g`. -/
theorem monopole_flux_integral_eq_four_pi_mul (g : ℝ) :
    (∫ _φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi, g * Real.sin θ) =
      4 * Real.pi * g := by
  have hinner : (∫ θ in (0 : ℝ)..Real.pi, g * Real.sin θ) = 2 * g := by
    rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi]
    ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-- Global-potential obstruction for a magnetic monopole of nonzero strength `g ≠ 0`: there is no
`C^2` differential `1`-form `A` on `ℝ^3 \ {0}` whose exterior derivative `extDeriv A` equals
`monopoleFluxForm g` on `ℝ^3 \ {0}`. -/
theorem not_exists_global_monopole_potential {g : ℝ} (hg : g ≠ 0) :
    ¬ ∃ A : (Fin 3 → ℝ) → (Fin 3 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ,
      ContDiffOn ℝ 2 A {x | x ≠ 0} ∧
        ∀ x : Fin 3 → ℝ, x ≠ 0 → extDeriv A x = monopoleFluxForm g x := by
  rintro ⟨A, hA, hdA⟩
  let L : (ℝ × ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Pi.single 1 (1 : ℝ)) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Pi.single 2 (1 : ℝ))
  let ι : ℝ × ℝ → (Fin 3 → ℝ) := fun z ↦ Pi.single 0 (1 : ℝ) + L z
  let σ : ℝ × ℝ → (Fin 3 → ℝ) := fun z ↦ sphericalToCartesian (ι z)
  have hι_eq : ∀ z : ℝ × ℝ, ι z = ![1, z.1, z.2] := by
    intro z; ext i; fin_cases i <;> simp [ι, L]
  have hι_fderiv : ∀ z : ℝ × ℝ, HasFDerivAt ι L z := fun z ↦
    L.hasFDerivAt.const_add (Pi.single 0 (1 : ℝ))
  have hσ_contDiff (n : ℕ∞ω) : ContDiff ℝ n σ :=
    contDiff_sphericalToCartesian.comp (contDiff_const.add L.contDiff)
  have hσ_fderiv : ∀ z : ℝ × ℝ,
      fderiv ℝ σ z = (fderiv ℝ sphericalToCartesian ![1, z.1, z.2]).comp L := by
    intro z
    have hcomp : HasFDerivAt σ ((fderiv ℝ sphericalToCartesian (ι z)).comp L) z :=
      ((contDiff_sphericalToCartesian (n := 1)).differentiable (by simp) (ι z)).hasFDerivAt.comp z
        (hι_fderiv z)
    rw [hcomp.fderiv, hι_eq]
  have hL10 : L (1, 0) = Pi.single 1 1 := by
    ext i; fin_cases i <;> simp [L]
  have hL01 : L (0, 1) = Pi.single 2 1 := by
    ext i; fin_cases i <;> simp [L]
  have hσ_ne : ∀ z : ℝ × ℝ, σ z ≠ 0 := by
    intro z h0
    have hsq := sphericalToCartesian_norm_sq (ι z)
    change (σ z 0) ^ 2 + (σ z 1) ^ 2 + (σ z 2) ^ 2 = (ι z 0) ^ 2 at hsq
    rw [h0, hι_eq] at hsq
    norm_num at hsq
  have hopen : IsOpen {x : Fin 3 → ℝ | x ≠ 0} := isOpen_compl_singleton
  let η : ℝ × ℝ → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
    fun z ↦ (A (σ z)).compContinuousLinearMap (fderiv ℝ σ z)
  have hη_reg : ∀ z : ℝ × ℝ, ContDiffAt ℝ 1 η z := by
    intro z
    have hAz : ContDiffAt ℝ 1 A (σ z) :=
      (hA.contDiffAt (hopen.mem_nhds (hσ_ne z))).of_le (by simp)
    exact (hσ_contDiff ((1 : WithTop ℕ∞) + 1)).contDiffAt.differentialForm_pullback hAz
  have hdη : ∀ z : ℝ × ℝ, extDeriv η z ![(1, 0), (0, 1)] = g * Real.sin z.1 := by
    intro z
    have hAdiff : DifferentiableAt ℝ A (σ z) :=
      (hA.contDiffAt (hopen.mem_nhds (hσ_ne z))).differentiableAt (by simp)
    have hpb := extDeriv_pullback (r := 2) hAdiff
      (hσ_contDiff 2).contDiffAt (by simp)
    change extDeriv η z = (extDeriv A (σ z)).compContinuousLinearMap (fderiv ℝ σ z) at hpb
    rw [hpb, hdA (σ z) (hσ_ne z),
      ContinuousAlternatingMap.compContinuousLinearMap_apply_vecCons_two,
      hσ_fderiv z, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      hL10, hL01]
    have hs0 : (0 : ℝ) < (![1, z.1, z.2] : Fin 3 → ℝ) 0 := by simp
    have hpull := (monopoleFluxForm_pullback_spherical g hs0).1
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply_vecCons_two,
      Matrix.cons_val_one, Matrix.cons_val_zero] at hpull
    simpa only [σ, hι_eq] using hpull
  have hpole0 : ∀ t : ℝ, η (0, t) (fun _ ↦ (0, 1)) = 0 := by
    intro t
    have hdf0 : fderiv ℝ σ (0, t) (0, 1) = 0 := by
      rw [hσ_fderiv (0, t), ContinuousLinearMap.comp_apply, hL01]
      obtain ⟨h0, h1, h2⟩ := fderiv_sphericalToCartesian_apply ![1, 0, t] (Pi.single 2 1)
      ext i; fin_cases i <;> simp_all
    change A (σ (0, t)) (fun _ ↦ fderiv ℝ σ (0, t) (0, 1)) = 0
    exact (A (σ (0, t))).toMultilinearMap.map_coord_zero (0 : Fin 1) hdf0
  have hpoleπ : ∀ t : ℝ, η (Real.pi, t) (fun _ ↦ (0, 1)) = 0 := by
    intro t
    have hdfπ : fderiv ℝ σ (Real.pi, t) (0, 1) = 0 := by
      rw [hσ_fderiv (Real.pi, t), ContinuousLinearMap.comp_apply, hL01]
      obtain ⟨h0, h1, h2⟩ := fderiv_sphericalToCartesian_apply ![1, Real.pi, t] (Pi.single 2 1)
      ext i; fin_cases i <;> simp_all
    change A (σ (Real.pi, t)) (fun _ ↦ fderiv ℝ σ (Real.pi, t) (0, 1)) = 0
    exact (A (σ (Real.pi, t))).toMultilinearMap.map_coord_zero (0 : Fin 1) hdfπ
  have hper : ∀ s : ℝ, η (s, 2 * Real.pi) = η (s, 0) := by
    intro s
    have hσ_eq : σ (s, 2 * Real.pi) = σ (s, 0) := by
      simp only [σ, hι_eq, sphericalToCartesian]
      ext i; fin_cases i <;> simp [Real.sin_two_pi, Real.cos_two_pi]
    have hdf_eq : fderiv ℝ σ (s, 2 * Real.pi) = fderiv ℝ σ (s, 0) := by
      rw [hσ_fderiv (s, 2 * Real.pi), hσ_fderiv (s, 0)]
      congr 1
      ext v i
      obtain ⟨ha0, ha1, ha2⟩ := fderiv_sphericalToCartesian_apply ![1, s, 2 * Real.pi] v
      obtain ⟨hb0, hb1, hb2⟩ := fderiv_sphericalToCartesian_apply ![1, s, 0] v
      fin_cases i <;> simp_all [Real.sin_two_pi, Real.cos_two_pi]
    simp only [η, hσ_eq, hdf_eq]
  have hstokes := TauCeti.integral2_extDeriv
    (a₁ := (0 : ℝ)) (b₁ := Real.pi) (a₂ := (0 : ℝ)) (b₂ := 2 * Real.pi)
    (fun z _ ↦ hη_reg z)
  simp only [hdη, hpoleπ, hpole0, hper, intervalIntegral.integral_zero, sub_self] at hstokes
  have hval : (∫ s in (0 : ℝ)..Real.pi, ∫ _ in (0 : ℝ)..(2 * Real.pi), g * Real.sin s) =
      4 * Real.pi * g := by
    have hconst : ∀ s : ℝ,
        (∫ _ in (0 : ℝ)..(2 * Real.pi), g * Real.sin s) = 2 * Real.pi * g * Real.sin s := by
      intro s
      simp [intervalIntegral.integral_const]
      ring
    simp_rw [hconst]
    rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi]
    ring
  rw [hval] at hstokes
  have hne : 4 * Real.pi * g ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hg
  exact hne hstokes

/-- Northern-patch (`+`) monopole frame `V^{(+)}` with `α^{(+)} = 0`, `β^{(+)} = 2g φ`,
`ρ^{(+)} = θ / 2` in spherical coordinates `s = (r, θ, φ)`. -/
noncomputable def monopoleFramePlus (g : ℝ) (s : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 1) ℂ :=
  emFrame (fun _ ↦ 0) (fun y ↦ 2 * g * y 2) (fun y ↦ y 1 / 2) s

/-- Definitional unfolding of `monopoleFramePlus`. -/
theorem monopoleFramePlus_def (g : ℝ) (s : Fin 3 → ℝ) :
    monopoleFramePlus g s =
      emFrame (fun _ ↦ 0) (fun y ↦ 2 * g * y 2) (fun y ↦ y 1 / 2) s := rfl

/-- Southern-patch (`-`) monopole frame `V^{(-)}` with `α^{(-)} = -2g φ`, `β^{(-)} = 0`,
`ρ^{(-)} = θ / 2` in spherical coordinates `s = (r, θ, φ)`. -/
noncomputable def monopoleFrameMinus (g : ℝ) (s : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 1) ℂ :=
  emFrame (fun y ↦ -(2 * g * y 2)) (fun _ ↦ 0) (fun y ↦ y 1 / 2) s

/-- Definitional unfolding of `monopoleFrameMinus`. -/
theorem monopoleFrameMinus_def (g : ℝ) (s : Fin 3 → ℝ) :
    monopoleFrameMinus g s =
      emFrame (fun y ↦ -(2 * g * y 2)) (fun _ ↦ 0) (fun y ↦ y 1 / 2) s := rfl

/-- On the overlap, `V^{(+)} = e^{2 i g φ} V^{(-)}` (the `U(1)` gauge transformation relating
the two Wu-Yang patches). -/
theorem monopoleFrame_overlap (g : ℝ) (s : Fin 3 → ℝ) :
    monopoleFramePlus g s =
      Complex.exp ((I : ℂ) * ((2 * g * s 2 : ℝ) : ℂ)) • monopoleFrameMinus g s := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [monopoleFramePlus, monopoleFrameMinus, emFrame_def, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    rw [← mul_assoc, ← Complex.exp_add]
    have h0 : (I : ℂ) * ((2 * g * s 2 : ℝ) : ℂ) +
        (I : ℂ) * ((-(2 * g * s 2) : ℝ) : ℂ) = 0 := by
      push_cast; ring
    rw [h0, Complex.exp_zero, one_mul]
  · simp [monopoleFramePlus, monopoleFrameMinus, emFrame_def]

/-- Both Wu-Yang frames yield the exact same rotating blade
`R^{(+)} = R^{(-)} = [[cos θ, e^{-2 i g φ} sin θ], [e^{2 i g φ} sin θ, -cos θ]]`. -/
theorem monopole_blade_eq (g : ℝ) (s : Fin 3 → ℝ) :
    rotatingBlade (monopoleFramePlus g) s = rotatingBlade (monopoleFrameMinus g) s ∧
    rotatingBlade (monopoleFramePlus g) s =
      Matrix.of fun i j ↦
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => (Real.cos (s 1) : ℂ)
        | ⟨0, _⟩, ⟨1, _⟩ =>
            Complex.exp (-(I : ℂ) * ((2 * g * s 2 : ℝ) : ℂ)) * (Real.sin (s 1) : ℂ)
        | ⟨1, _⟩, ⟨0, _⟩ =>
            Complex.exp ((I : ℂ) * ((2 * g * s 2 : ℝ) : ℂ)) * (Real.sin (s 1) : ℂ)
        | ⟨1, _⟩, ⟨1, _⟩ => -(Real.cos (s 1) : ℂ) := by
  have hP : monopoleFramePlus g =
      emFrame (fun _ ↦ 0) (fun y ↦ 2 * g * y 2) (fun y ↦ y 1 / 2) := rfl
  have hM : monopoleFrameMinus g =
      emFrame (fun y ↦ -(2 * g * y 2)) (fun _ ↦ 0) (fun y ↦ y 1 / 2) := rfl
  rw [hP, hM, emFrame_rotatingBlade, emFrame_rotatingBlade]
  have h1 : (0 : ℝ) - 2 * g * s 2 = -(2 * g * s 2) - 0 := by ring
  constructor
  · simp only [emBladeMatrix_def, h1]
  · ext i j
    have h2 : 2 * (s 1 / 2) = s 1 := by ring
    fin_cases i <;> fin_cases j <;>
      simp only [emBladeMatrix_def, Matrix.of_apply, h2, zero_sub, Complex.ofReal_neg, mul_neg,
        neg_mul, neg_neg]

/-- Northern-patch gauge potential components: `A^{(+)}_r = 0`, `A^{(+)}_θ = 0`,
`A^{(+)}_φ = g (1 - cos θ)`. -/
theorem monopole_pot_plus (g : ℝ) (s : Fin 3 → ℝ) :
    potOfFrame (monopoleFramePlus g) 0 s 0 0 = 0 ∧
    potOfFrame (monopoleFramePlus g) 1 s 0 0 = 0 ∧
    potOfFrame (monopoleFramePlus g) 2 s 0 0 = ((g * (1 - Real.cos (s 1)) : ℝ) : ℂ) := by
  have hP : monopoleFramePlus g =
      emFrame (fun _ ↦ 0) (fun y ↦ 2 * g * y 2) (fun y ↦ y 1 / 2) := rfl
  have hα : DifferentiableAt ℝ (fun _ : Fin 3 → ℝ ↦ (0 : ℝ)) s := differentiableAt_const 0
  have hp2 : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y 2) s :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).differentiableAt
  have hβ : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ 2 * g * y 2) s := hp2.const_mul _
  have hp1 : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y 1) s :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).differentiableAt
  have hg : DifferentiableAt ℝ (fun t : ℝ ↦ t / 2) (s 1) := differentiableAt_id.div_const (2 : ℝ)
  have heq := fun μ ↦ emFrame_potOfFrame hα hβ (hg.comp s hp1) μ
  dsimp only [Function.comp_def] at heq
  have hdβ : ∀ μ : Fin 3, partialDeriv μ (fun y : Fin 3 → ℝ ↦ 2 * g * y 2) s =
      if (2 : Fin 3) = μ then 2 * g else 0 := fun μ ↦ by
    have h : partialDeriv μ (fun y : Fin 3 → ℝ ↦ 2 * g * y 2) s =
        (2 * g) * partialDeriv μ (fun y : Fin 3 → ℝ ↦ y 2) s :=
      partialDeriv_const_smul (2 * g) hp2 μ
    rw [h, partialDeriv_coord]
    split_ifs <;> ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hP, heq 0, partialDeriv_const, hdβ 0]
    simp
  · rw [hP, heq 1, partialDeriv_const, hdβ 1]
    simp
  · rw [hP, heq 2, partialDeriv_const, hdβ 2]
    simp only [ite_true, mul_zero, zero_add]
    congr 1
    have hcos : Real.cos (s 1) = 1 - 2 * Real.sin (s 1 / 2) ^ 2 := by
      have := Real.cos_two_mul' (s 1 / 2)
      have hsq := Real.cos_sq_add_sin_sq (s 1 / 2)
      have h2 : 2 * (s 1 / 2) = s 1 := by ring
      rw [h2] at this
      linarith
    rw [hcos]; ring

/-- Southern-patch gauge potential components: `A^{(-)}_r = 0`, `A^{(-)}_θ = 0`,
`A^{(-)}_φ = g (-1 - cos θ)`. -/
theorem monopole_pot_minus (g : ℝ) (s : Fin 3 → ℝ) :
    potOfFrame (monopoleFrameMinus g) 0 s 0 0 = 0 ∧
    potOfFrame (monopoleFrameMinus g) 1 s 0 0 = 0 ∧
    potOfFrame (monopoleFrameMinus g) 2 s 0 0 = ((g * (-1 - Real.cos (s 1)) : ℝ) : ℂ) := by
  have hM : monopoleFrameMinus g =
      emFrame (fun y ↦ -(2 * g * y 2)) (fun _ ↦ 0) (fun y ↦ y 1 / 2) := rfl
  have hp1 : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y 1) s :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).differentiableAt
  have hp2 : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y 2) s :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).differentiableAt
  have hα : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ -(2 * g * y 2)) s := (hp2.const_mul _).neg
  have hβ : DifferentiableAt ℝ (fun _ : Fin 3 → ℝ ↦ (0 : ℝ)) s := differentiableAt_const 0
  have hg : DifferentiableAt ℝ (fun t : ℝ ↦ t / 2) (s 1) := differentiableAt_id.div_const (2 : ℝ)
  have heq := fun μ ↦ emFrame_potOfFrame hα hβ (hg.comp s hp1) μ
  dsimp only [Function.comp_def] at heq
  have hdα : ∀ μ : Fin 3, partialDeriv μ (fun y : Fin 3 → ℝ ↦ -(2 * g * y 2)) s =
      if (2 : Fin 3) = μ then -(2 * g) else 0 := fun μ ↦ by
    rw [partialDeriv_neg]
    have h : partialDeriv μ (fun y : Fin 3 → ℝ ↦ 2 * g * y 2) s =
        (2 * g) * partialDeriv μ (fun y : Fin 3 → ℝ ↦ y 2) s :=
      partialDeriv_const_smul (2 * g) hp2 μ
    rw [h, partialDeriv_coord]
    split_ifs <;> ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hM, heq 0, partialDeriv_const, hdα 0]
    simp
  · rw [hM, heq 1, partialDeriv_const, hdα 1]
    simp
  · rw [hM, heq 2, partialDeriv_const, hdα 2]
    simp only [ite_true, mul_zero, add_zero]
    congr 1
    have hcos : Real.cos (s 1) = 2 * Real.cos (s 1 / 2) ^ 2 - 1 := by
      have := Real.cos_two_mul (s 1 / 2)
      have h2 : 2 * (s 1 / 2) = s 1 := by ring
      rw [h2] at this
      exact this
    rw [hcos]; ring

/-- Overlap gauge relation `A^{(+)}_φ = A^{(-)}_φ + 2g` between northern and southern Wu-Yang
potentials. -/
theorem monopole_pot_overlap (g : ℝ) (s : Fin 3 → ℝ) :
    potOfFrame (monopoleFramePlus g) 2 s 0 0 =
      potOfFrame (monopoleFrameMinus g) 2 s 0 0 + ((2 * g : ℝ) : ℂ) := by
  rw [(monopole_pot_plus g s).2.2, (monopole_pot_minus g s).2.2]
  push_cast; ring

/-- Spherical Faraday curvature component `F_{θφ} = g sin θ` of `monopoleFramePlus`. -/
theorem monopole_fieldStrength_theta_phi (g : ℝ) (s : Fin 3 → ℝ) :
    fieldStrength (potOfFrame (monopoleFramePlus g)) 1 2 s 0 0 =
      ((g * Real.sin (s 1) : ℝ) : ℂ) := by
  have h1 : ∀ y : Fin 3 → ℝ, potOfFrame (monopoleFramePlus g) 1 y = 0 := fun y ↦ by
    ext i j; fin_cases i; fin_cases j; exact (monopole_pot_plus g y).2.1
  have h2 : ∀ y : Fin 3 → ℝ, potOfFrame (monopoleFramePlus g) 2 y =
      Matrix.of fun _ _ ↦ ((g * (1 - Real.cos (y 1)) : ℝ) : ℂ) := fun y ↦ by
    ext i j; fin_cases i; fin_cases j; exact (monopole_pot_plus g y).2.2
  simp only [fieldStrength_def, matComm_def, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero, mul_comm,
    sub_self, smul_zero, add_zero]
  have hd1 : partialDeriv 2 (potOfFrame (monopoleFramePlus g) 1) s 0 0 = 0 := by
    have : potOfFrame (monopoleFramePlus g) 1 = fun _ ↦ 0 := funext h1
    rw [this, partialDeriv_const]; rfl
  let p1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
  have hp : DifferentiableAt ℝ p1 s := p1.differentiableAt
  have hreal_diff : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ g * (1 - Real.cos (y 1))) s :=
    ((differentiableAt_const (1 : ℝ)).fun_sub hp.cos).const_mul g
  have hdiff2 : DifferentiableAt ℝ (potOfFrame (monopoleFramePlus g) 2) s := by
    rw [show potOfFrame (monopoleFramePlus g) 2 =
        fun y ↦ Matrix.of fun _ _ ↦ ((g * (1 - Real.cos (y 1)) : ℝ) : ℂ) from funext h2,
      differentiableAt_matrix_iff]
    intro _ _
    exact Complex.ofRealCLM.differentiableAt.comp s hreal_diff
  rw [hd1, sub_zero, partialDeriv_matrix_apply hdiff2 1 0 0]
  have hfun : (fun y ↦ potOfFrame (monopoleFramePlus g) 2 y 0 0) =
      (fun y ↦ ((g * (1 - Real.cos (p1 y)) : ℝ) : ℂ)) :=
    funext fun y ↦ (monopole_pot_plus g y).2.2
  rw [hfun]
  have hg : HasDerivAt (fun t : ℝ ↦ ((g * (1 - Real.cos t) : ℝ) : ℂ))
      ((g * Real.sin (s 1) : ℝ) : ℂ) (p1 s) := by
    have hR : HasDerivAt (fun t : ℝ ↦ g * (1 - Real.cos t)) (g * Real.sin (s 1)) (s 1) := by
      have hsub :=
        ((hasDerivAt_const (s 1) (1 : ℝ)).fun_sub (Real.hasDerivAt_cos (s 1))).const_mul g
      simpa only [zero_sub, neg_neg, mul_comm] using hsub
    exact hR.ofReal_comp
  rw [partialDeriv_comp_real hg hp 1]
  change (partialDeriv 1 (fun y : Fin 3 → ℝ ↦ y 1) s : ℝ) • ((g * Real.sin (s 1) : ℝ) : ℂ) = _
  rw [partialDeriv_coord]
  simp

/-- Under Dirac's quantization condition `2g = k ∈ ℤ`, the monopole rotating blade is
`2π`-periodic in the azimuthal angle `φ`. -/
theorem monopole_blade_quantized_periodic {g : ℝ} {k : ℤ} (hq : 2 * g = (k : ℝ))
    (r θ φ : ℝ) :
    rotatingBlade (monopoleFramePlus g) ![r, θ, φ + 2 * Real.pi] =
      rotatingBlade (monopoleFramePlus g) ![r, θ, φ] := by
  rw [(monopole_blade_eq g _).2, (monopole_blade_eq g _).2]
  ext i j
  have hperP : Complex.exp ((I : ℂ) * ((2 * g * (φ + 2 * Real.pi) : ℝ) : ℂ)) =
      Complex.exp ((I : ℂ) * ((2 * g * φ : ℝ) : ℂ)) := by
    rw [hq]
    have hsplit : (I : ℂ) * (((k : ℝ) * (φ + 2 * Real.pi) : ℝ) : ℂ) =
        (I : ℂ) * (((k : ℝ) * φ : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * I) := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hperM : Complex.exp (-(I : ℂ) * ((2 * g * (φ + 2 * Real.pi) : ℝ) : ℂ)) =
      Complex.exp (-(I : ℂ) * ((2 * g * φ : ℝ) : ℂ)) := by
    rw [hq]
    have hsplit : -(I : ℂ) * (((k : ℝ) * (φ + 2 * Real.pi) : ℝ) : ℂ) =
        -(I : ℂ) * (((k : ℝ) * φ : ℝ) : ℂ) + ((-k : ℤ) : ℂ) * (2 * Real.pi * I) := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, hperP, hperM]

/-- Pole independence of the monopole rotating blade: at `θ = 0` (`R = diag(1, -1)`) and
`θ = π` (`R = diag(-1, 1)`), the blade does not depend on `φ`. -/
theorem monopole_blade_at_poles (g r φ : ℝ) :
    rotatingBlade (monopoleFramePlus g) ![r, 0, φ] =
      Matrix.of (fun i j : Fin 2 ↦ match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => (1 : ℂ) | ⟨1, _⟩, ⟨1, _⟩ => -1 | _, _ => 0) ∧
    rotatingBlade (monopoleFramePlus g) ![r, Real.pi, φ] =
      Matrix.of (fun i j : Fin 2 ↦ match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => (-1 : ℂ) | ⟨1, _⟩, ⟨1, _⟩ => 1 | _, _ => 0) := by
  constructor
  · rw [(monopole_blade_eq g _).2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero, mul_zero]
  · rw [(monopole_blade_eq g _).2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.cos_pi, Real.sin_pi, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero,
        mul_zero, neg_neg]

/-- Unit complex azimuthal factor `(x_0 + i x_1) / √(x_0^2 + x_1^2)` away from the `z`-axis,
extended by `1` on the `z`-axis so that `‖unitAzimuth x‖ = 1` everywhere on `ℝ^3`. -/
noncomputable def unitAzimuth (x : Fin 3 → ℝ) : ℂ :=
  if x 0 = 0 ∧ x 1 = 0 then 1
  else ((x 0 : ℂ) + I * (x 1 : ℂ)) / (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) : ℂ)

/-- Definitional unfolding of `unitAzimuth`. -/
theorem unitAzimuth_def (x : Fin 3 → ℝ) :
    unitAzimuth x =
      if x 0 = 0 ∧ x 1 = 0 then 1
      else ((x 0 : ℂ) + I * (x 1 : ℂ)) / (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) : ℂ) := rfl

private theorem xy_sq_pos_of_not_both_zero {x : Fin 3 → ℝ} (h : ¬ (x 0 = 0 ∧ x 1 = 0)) :
    0 < x 0 ^ 2 + x 1 ^ 2 := by
  by_contra hle
  push Not at hle
  have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  exact h ⟨hx0, hx1⟩

private theorem norm_unitAzimuth (x : Fin 3 → ℝ) : ‖unitAzimuth x‖ = 1 := by
  rw [unitAzimuth_def]
  split_ifs with h
  · simp
  · have hpos := xy_sq_pos_of_not_both_zero h
    have hsqrt_pos : 0 < Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := Real.sqrt_pos.mpr hpos
    rw [norm_div, Complex.norm_def, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le]
    have hnsq : Complex.normSq ((x 0 : ℂ) + I * (x 1 : ℂ)) = x 0 ^ 2 + x 1 ^ 2 := by
      simp [Complex.normSq_apply]
      ring
    rw [hnsq, div_self hsqrt_pos.ne']

private theorem unitAzimuth_ne_zero (x : Fin 3 → ℝ) : unitAzimuth x ≠ 0 := by
  intro h0
  have := norm_unitAzimuth x
  rw [h0, norm_zero] at this
  norm_num at this

private theorem star_unitAzimuth (x : Fin 3 → ℝ) :
    star (unitAzimuth x) = (unitAzimuth x)⁻¹ := by
  have hmul : unitAzimuth x * star (unitAzimuth x) = 1 := by
    rw [unitAzimuth_def]
    split_ifs with h
    · simp
    · have hpos := xy_sq_pos_of_not_both_zero h
      have hne : (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
      have hsq : (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) : ℂ) ^ 2 =
          ((x 0 ^ 2 + x 1 ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt hpos.le]
      have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
      simp only [star_div₀, star_add, star_mul', Complex.star_def, Complex.conj_ofReal,
        Complex.conj_I]
      field_simp [hne]
      rw [hsq]
      push_cast
      linear_combination -(x 1 : ℂ) ^ 2 * hI2
  exact (inv_eq_of_mul_eq_one_right hmul).symm

/-- Global single-valued Cartesian monopole rotating blade on `ℝ^3 \ {0}` for quantized magnetic
charge `2g = n ∈ ℤ`. -/
noncomputable def monopoleCartesianBlade (n : ℤ) (x : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let r := Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)
  let ρxy := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => ((x 2 / r : ℝ) : ℂ)
    | ⟨0, _⟩, ⟨1, _⟩ => (unitAzimuth x) ^ (-n) * ((ρxy / r : ℝ) : ℂ)
    | ⟨1, _⟩, ⟨0, _⟩ => (unitAzimuth x) ^ n * ((ρxy / r : ℝ) : ℂ)
    | ⟨1, _⟩, ⟨1, _⟩ => -((x 2 / r : ℝ) : ℂ)

/-- Definitional unfolding of `monopoleCartesianBlade`. -/
theorem monopoleCartesianBlade_def (n : ℤ) (x : Fin 3 → ℝ) :
    monopoleCartesianBlade n x =
      let r := Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)
      let ρxy := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
      Matrix.of fun i j ↦
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => ((x 2 / r : ℝ) : ℂ)
        | ⟨0, _⟩, ⟨1, _⟩ => (unitAzimuth x) ^ (-n) * ((ρxy / r : ℝ) : ℂ)
        | ⟨1, _⟩, ⟨0, _⟩ => (unitAzimuth x) ^ n * ((ρxy / r : ℝ) : ℂ)
        | ⟨1, _⟩, ⟨1, _⟩ => -((x 2 / r : ℝ) : ℂ) := rfl

/-- Hermiticity `(monopoleCartesianBlade n x)ᴴ = monopoleCartesianBlade n x`. -/
theorem monopoleCartesianBlade_hermitian (n : ℤ) (x : Fin 3 → ℝ) :
    (monopoleCartesianBlade n x)ᴴ = monopoleCartesianBlade n x := by
  ext i j
  have hstar_pos : (starRingEnd ℂ) (unitAzimuth x ^ n) = unitAzimuth x ^ (-n) := by
    rw [← Complex.star_def, star_zpow₀, star_unitAzimuth, _root_.inv_zpow, _root_.zpow_neg]
  have hstar_neg : (starRingEnd ℂ) (unitAzimuth x ^ (-n)) = unitAzimuth x ^ n := by
    rw [← Complex.star_def, star_zpow₀, star_unitAzimuth, _root_.inv_zpow, ← _root_.zpow_neg,
      neg_neg]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.conjTranspose_apply, monopoleCartesianBlade_def, Matrix.of_apply,
      Complex.star_def, map_mul, Complex.conj_ofReal, hstar_pos, hstar_neg, mul_comm, map_neg]

/-- Involution identity `(monopoleCartesianBlade n x)^2 = I_2` on `ℝ^3 \ {0}`. -/
theorem monopoleCartesianBlade_sq (n : ℤ) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    monopoleCartesianBlade n x * monopoleCartesianBlade n x = 1 := by
  have hr2_pos : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    apply hx
    ext i; fin_cases i <;> assumption
  have hz_pos : unitAzimuth x ^ (-n) * unitAzimuth x ^ n = 1 := by
    rw [← zpow_add₀ (unitAzimuth_ne_zero x), neg_add_cancel, zpow_zero]
  have hz_neg : unitAzimuth x ^ n * unitAzimuth x ^ (-n) = 1 := by
    rw [← zpow_add₀ (unitAzimuth_ne_zero x), add_neg_cancel, zpow_zero]
  have hdiag : ((x 2 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) ^ 2 +
      (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) / Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) ^ 2 : ℝ) = 1 := by
    rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (by positivity),
      Real.sq_sqrt hr2_pos.le]
    have hsum : x 2 ^ 2 + (x 0 ^ 2 + x 1 ^ 2) = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by ring
    rw [hsum, div_self hr2_pos.ne']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [monopoleCartesianBlade_def, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
      Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ite_true, ite_false]
  · calc _ = ((x 2 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) : ℝ) : ℂ) ^ 2 +
          (unitAzimuth x ^ (-n) * unitAzimuth x ^ n) *
            ((Real.sqrt (x 0 ^ 2 + x 1 ^ 2) /
              Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) : ℝ) : ℂ) ^ 2 := by ring
      _ = 1 := by
          rw [hz_pos, one_mul, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
            hdiag, Complex.ofReal_one]
  · ring
  · ring
  · calc _ = ((x 2 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) : ℝ) : ℂ) ^ 2 +
          (unitAzimuth x ^ n * unitAzimuth x ^ (-n)) *
            ((Real.sqrt (x 0 ^ 2 + x 1 ^ 2) /
              Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) : ℝ) : ℂ) ^ 2 := by ring
      _ = 1 := by
          rw [hz_neg, one_mul, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
            hdiag, Complex.ofReal_one]

/-- When `2g = n ∈ ℤ`, evaluating the global Cartesian blade `monopoleCartesianBlade n` on
`sphericalToCartesian ![r, θ, φ]` (`r > 0`, `θ ∈ [0, π]`) recovers the spherical monopole blade
`rotatingBlade (monopoleFramePlus g) ![r, θ, φ]`. -/
theorem monopoleCartesianBlade_spherical_eq {g r θ : ℝ} {n : ℤ}
    (hq : 2 * g = (n : ℝ)) (hr : 0 < r) (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) (φ : ℝ) :
    monopoleCartesianBlade n (sphericalToCartesian ![r, θ, φ]) =
      rotatingBlade (monopoleFramePlus g) ![r, θ, φ] := by
  let x := sphericalToCartesian ![r, θ, φ]
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ
  have hr_eq : Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) = r := by
    have hsq := sphericalToCartesian_norm_sq ![r, θ, φ]
    simp only [Matrix.cons_val_zero] at hsq
    change x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = r ^ 2 at hsq
    rw [hsq, Real.sqrt_sq hr.le]
  have hxy_sq : x 0 ^ 2 + x 1 ^ 2 = (r * Real.sin θ) ^ 2 := by
    simp only [x, sphericalToCartesian, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    have hφ := Real.cos_sq_add_sin_sq φ
    linear_combination (r * Real.sin θ) ^ 2 * hφ
  have hρxy_eq : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) = r * Real.sin θ := by
    rw [hxy_sq, Real.sqrt_sq (mul_nonneg hr.le hsin_nn)]
  have hx2 : x 2 / r = Real.cos θ := by
    simp [x, sphericalToCartesian, mul_div_cancel_left₀ _ hr.ne']
  have hρ_div : (r * Real.sin θ) / r = Real.sin θ := mul_div_cancel_left₀ _ hr.ne'
  rw [(monopole_blade_eq g ![r, θ, φ]).2]
  change monopoleCartesianBlade n x = _
  rw [monopoleCartesianBlade_def]
  simp only [hr_eq, hρxy_eq, hx2, hρ_div, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  by_cases hsin0 : Real.sin θ = 0
  · ext i j; fin_cases i <;> fin_cases j <;> simp [hsin0]
  · have hsin_pos : 0 < Real.sin θ := lt_of_le_of_ne hsin_nn (Ne.symm hsin0)
    have hr_ne_c : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hsin_ne_c : (Real.sin θ : ℂ) ≠ 0 := by exact_mod_cast hsin_pos.ne'
    have hrsin_ne : ((r * Real.sin θ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos hr hsin_pos).ne'
    have hnot0 : ¬ (x 0 = 0 ∧ x 1 = 0) := by
      rintro ⟨h0, h1⟩
      have := hxy_sq
      rw [h0, h1] at this
      nlinarith [mul_pos hr hsin_pos]
    have hu : unitAzimuth x = Complex.exp ((I : ℂ) * (φ : ℂ)) := by
      rw [unitAzimuth_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot0, hρxy_eq]
      simp only [x, sphericalToCartesian, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      have heul : Complex.exp ((I : ℂ) * (φ : ℂ)) =
          (Real.cos φ : ℂ) + (I : ℂ) * (Real.sin φ : ℂ) := by
        rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
        ring
      rw [heul]
      simp only [Complex.ofReal_mul]
      field_simp [hr_ne_c, hsin_ne_c]
    have hpowP : unitAzimuth x ^ n = Complex.exp ((I : ℂ) * ((2 * g * φ : ℝ) : ℂ)) := by
      rw [hu, ← Complex.exp_int_mul, hq]
      congr 1; push_cast; ring
    have hpowM : unitAzimuth x ^ (-n) = Complex.exp (-(I : ℂ) * ((2 * g * φ : ℝ) : ℂ)) := by
      rw [hu, ← Complex.exp_int_mul, hq]
      congr 1; push_cast; ring
    ext i j; fin_cases i <;> fin_cases j <;> simp [hpowP, hpowM]

/-- For the minimal Dirac monopole `n = 1` (`g = 1/2`), `monopoleCartesianBlade 1` simplifies
everywhere on `ℝ^3` to the smooth rational-in-`r` formula
`[[x_2 / r, (x_0 - i x_1) / r], [(x_0 + i x_1) / r, -x_2 / r]]`. -/
theorem monopoleCartesianBlade_one_eq (x : Fin 3 → ℝ) :
    let r := (Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) : ℂ)
    monopoleCartesianBlade 1 x =
      Matrix.of fun i j ↦
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => (x 2 : ℂ) / r
        | ⟨0, _⟩, ⟨1, _⟩ => ((x 0 : ℂ) - I * (x 1 : ℂ)) / r
        | ⟨1, _⟩, ⟨0, _⟩ => ((x 0 : ℂ) + I * (x 1 : ℂ)) / r
        | ⟨1, _⟩, ⟨1, _⟩ => -((x 2 : ℂ) / r) := by
  intro r
  by_cases h : x 0 = 0 ∧ x 1 = 0
  · obtain ⟨h0, h1⟩ := h
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [monopoleCartesianBlade_def, unitAzimuth_def, h0, h1, r]
  · have hpos := xy_sq_pos_of_not_both_zero h
    have hρ_ne : (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
    have hinv : unitAzimuth x ^ (-1 : ℤ) =
        (((x 0 : ℂ) - I * (x 1 : ℂ)) / (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) : ℂ)) := by
      rw [_root_.zpow_neg_one, ← star_unitAzimuth, unitAzimuth_def,
        ite_eq_right_iff.mpr fun hh ↦ absurd hh h]
      simp [star_div₀, sub_eq_add_neg]
    have h1 : unitAzimuth x ^ (1 : ℤ) =
        (((x 0 : ℂ) + I * (x 1 : ℂ)) / (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) : ℂ)) := by
      rw [zpow_one, unitAzimuth_def, ite_eq_right_iff.mpr fun hh ↦ absurd hh h]
    ext i j
    fin_cases i <;> fin_cases j
    · simp [monopoleCartesianBlade_def, r]
    · simp only [monopoleCartesianBlade_def, Matrix.of_apply, hinv, Complex.ofReal_div]
      exact div_mul_div_cancel₀ hρ_ne
    · simp only [monopoleCartesianBlade_def, Matrix.of_apply, h1, Complex.ofReal_div]
      exact div_mul_div_cancel₀ hρ_ne
    · simp [monopoleCartesianBlade_def, r]

/-- Continuity of `monopoleCartesianBlade n` on all of `ℝ^3 \ {0}` for every integer charge
`n = 2g ∈ ℤ` (including across both poles of the `z`-axis). -/
theorem continuousOn_monopoleCartesianBlade (n : ℤ) :
    ContinuousOn (monopoleCartesianBlade n) {x : Fin 3 → ℝ | x ≠ 0} := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  have hr2_pos : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    apply hx
    ext i; fin_cases i <;> assumption
  have hr_ne : Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hr2_pos).ne'
  have hr_cont : Continuous fun y : Fin 3 → ℝ ↦ Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) :=
    Real.continuous_sqrt.comp
      ((((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).add
        ((continuous_apply 2).pow 2))
  have hρ_cont : Continuous fun y : Fin 3 → ℝ ↦ Real.sqrt (y 0 ^ 2 + y 1 ^ 2) :=
    Real.continuous_sqrt.comp (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2))
  have hoff : ∀ m : ℤ, ContinuousAt
      (fun y : Fin 3 → ℝ ↦
        unitAzimuth y ^ m *
          ((Real.sqrt (y 0 ^ 2 + y 1 ^ 2) /
            Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) : ℝ) : ℂ)) x := by
    intro m
    by_cases hz : x 0 = 0 ∧ x 1 = 0
    · obtain ⟨hx0, hx1⟩ := hz
      have hval : unitAzimuth x ^ m *
          ((Real.sqrt (x 0 ^ 2 + x 1 ^ 2) /
            Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) : ℝ) : ℂ) = 0 := by
        simp [hx0, hx1]
      rw [ContinuousAt, hval, tendsto_zero_iff_norm_tendsto_zero]
      have hnorm_eq : (fun y : Fin 3 → ℝ ↦
          ‖unitAzimuth y ^ m *
            ((Real.sqrt (y 0 ^ 2 + y 1 ^ 2) /
              Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) : ℝ) : ℂ)‖) =
          fun y : Fin 3 → ℝ ↦
            |Real.sqrt (y 0 ^ 2 + y 1 ^ 2) / Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)| := by
        funext y
        rw [norm_mul, norm_zpow, norm_unitAzimuth, _root_.one_zpow, one_mul, Complex.norm_real,
          Real.norm_eq_abs]
      rw [hnorm_eq]
      have hcont_abs : ContinuousAt
          (fun y : Fin 3 → ℝ ↦
            |Real.sqrt (y 0 ^ 2 + y 1 ^ 2) / Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)|) x :=
        (hρ_cont.continuousAt.div hr_cont.continuousAt hr_ne).abs
      simpa [hx0, hx1] using hcont_abs.tendsto
    · have hpos := xy_sq_pos_of_not_both_zero hz
      have hopen : IsOpen {y : Fin 3 → ℝ | 0 < y 0 ^ 2 + y 1 ^ 2} :=
        isOpen_lt continuous_const (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2))
      have hev : unitAzimuth =ᶠ[nhds x] fun y : Fin 3 → ℝ ↦
          ((y 0 : ℂ) + I * (y 1 : ℂ)) / (Real.sqrt (y 0 ^ 2 + y 1 ^ 2) : ℂ) := by
        filter_upwards [hopen.mem_nhds hpos] with y hy
        have hny : ¬ (y 0 = 0 ∧ y 1 = 0) := by
          rintro ⟨hy0, hy1⟩; rw [hy0, hy1] at hy; norm_num at hy
        rw [unitAzimuth_def, ite_eq_right_iff.mpr fun hh ↦ absurd hh hny]
      have hu_cont : ContinuousAt unitAzimuth x := by
        rw [continuousAt_congr hev]
        have hnum : ContinuousAt (fun y : Fin 3 → ℝ ↦ (y 0 : ℂ) + I * (y 1 : ℂ)) x :=
          (Complex.continuous_ofReal.comp (continuous_apply 0)).continuousAt.add
            (continuousAt_const.mul
              (Complex.continuous_ofReal.comp (continuous_apply 1)).continuousAt)
        have hden : ContinuousAt
            (fun y : Fin 3 → ℝ ↦ (Real.sqrt (y 0 ^ 2 + y 1 ^ 2) : ℂ)) x :=
          (Complex.continuous_ofReal.comp hρ_cont).continuousAt
        have hden_ne : (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
        exact hnum.div hden hden_ne
      have hpow : ContinuousAt (fun y : Fin 3 → ℝ ↦ unitAzimuth y ^ m) x :=
        hu_cont.zpow₀ m (.inl (unitAzimuth_ne_zero x))
      have hrat : ContinuousAt
          (fun y : Fin 3 → ℝ ↦
            ((Real.sqrt (y 0 ^ 2 + y 1 ^ 2) /
              Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) : ℝ) : ℂ)) x :=
        Complex.continuous_ofReal.continuousAt.comp
          (hρ_cont.continuousAt.div hr_cont.continuousAt hr_ne)
      exact hpow.mul hrat
  have hdiag : ContinuousAt
      (fun y : Fin 3 → ℝ ↦
        ((y 2 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) : ℝ) : ℂ)) x :=
    Complex.continuous_ofReal.continuousAt.comp
      ((continuous_apply 2).continuousAt.div hr_cont.continuousAt hr_ne)
  refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j
  · exact hdiag
  · exact hoff (-n)
  · exact hoff n
  · exact hdiag.neg

end MagneticMonopole

/-! ### Appendix A: Universal rotating blade for electromagnetism via Darboux coordinates -/

section AppendixADarboux

/-- Local Darboux rescaling without loss of generality: for continuous functions `p_k` and
differentiable functions `φ_k` around `x₀`, there exist `c > 0` and an open neighborhood
`U ∋ x₀` such that the rescaled Darboux pair `(c p_k, c⁻¹ φ_k)` satisfies `|c p_k(y)| < 1` for
all `y ∈ U` while preserving every product `(c p_k) ∂_μ (c⁻¹ φ_k) = p_k ∂_μ φ_k`. -/
theorem darboux_local_rescaling_exists (r : ℕ)
    {p φ : Fin (r + 1) → (Fin d → ℝ) → ℝ} (x₀ : Fin d → ℝ)
    (hp : ∀ k, Continuous (p k)) (hφ : ∀ k, Differentiable ℝ (φ k)) :
    ∃ (c : ℝ) (U : Set (Fin d → ℝ)), 0 < c ∧ IsOpen U ∧ x₀ ∈ U ∧
      (∀ y ∈ U, ∀ k, |c * p k y| < 1) ∧
      ∀ (k : Fin (r + 1)) (μ : Fin d) (y : Fin d → ℝ),
        (c * p k y) * partialDeriv μ (fun z ↦ c⁻¹ * φ k z) y =
          p k y * partialDeriv μ (φ k) y := by
  let M : ℝ := 2 + ∑ k : Fin (r + 1), |p k x₀|
  have hsum_nonneg : 0 ≤ ∑ k : Fin (r + 1), |p k x₀| :=
    Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  have hM_pos : 0 < M := by linarith
  let c : ℝ := M⁻¹
  let U : Set (Fin d → ℝ) := ⋂ k : Fin (r + 1), {y | |p k y| < M}
  refine ⟨c, U, inv_pos.mpr hM_pos, ?_, ?_, ?_, ?_⟩
  · exact isOpen_iInter_of_finite fun k ↦ isOpen_lt (hp k).abs continuous_const
  · rw [Set.mem_iInter]
    intro k
    have hle : |p k x₀| ≤ ∑ j : Fin (r + 1), |p j x₀| :=
      Finset.single_le_sum (f := fun j ↦ |p j x₀|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ k)
    change |p k x₀| < 2 + ∑ j : Fin (r + 1), |p j x₀|
    linarith
  · intro y hy k
    have hyk : |p k y| < M := Set.mem_iInter.mp hy k
    rw [abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
    calc M⁻¹ * |p k y| < M⁻¹ * M := mul_lt_mul_of_pos_left hyk (inv_pos.mpr hM_pos)
      _ = 1 := inv_mul_cancel₀ hM_pos.ne'
  · intro k μ y
    have hd : partialDeriv μ (fun z ↦ c⁻¹ * φ k z) y = c⁻¹ * partialDeriv μ (φ k) y := by
      simpa only [smul_eq_mul] using partialDeriv_const_smul c⁻¹ (hφ k y) μ
    have hc_ne : c ≠ 0 := (inv_pos.mpr hM_pos).ne'
    rw [hd]
    field_simp [hc_ne]

/-- Stacked `2(r + 1) × 1` frame `V = (1 / √(r + 1)) (V_0, ..., V_r)^T` built from `r + 1`
two-component building blocks `V_k = emFrame (α k) (β k) (ρ k)`. -/
noncomputable def darbouxStackedFrame (r : ℕ) (α β ρ : Fin (r + 1) → (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : Matrix (Fin (r + 1) × Fin 2) (Fin 1) ℂ :=
  Matrix.of fun ij _ ↦
    ((1 / Real.sqrt (r + 1 : ℝ) : ℝ) : ℂ) * emFrame (α ij.1) (β ij.1) (ρ ij.1) x ij.2 0

/-- Definitional unfolding of `darbouxStackedFrame`. -/
theorem darbouxStackedFrame_def (r : ℕ) (α β ρ : Fin (r + 1) → (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    darbouxStackedFrame r α β ρ x =
      Matrix.of fun ij _ ↦
        ((1 / Real.sqrt (r + 1 : ℝ) : ℝ) : ℂ) *
          emFrame (α ij.1) (β ij.1) (ρ ij.1) x ij.2 0 := rfl

/-- The stacked frame `darbouxStackedFrame` satisfies the normalization constraint
`V† V = I_1`. -/
theorem darbouxStackedFrame_iso (r : ℕ) (α β ρ : Fin (r + 1) → (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    (darbouxStackedFrame r α β ρ x)ᴴ * darbouxStackedFrame r α β ρ x = 1 := by
  ext i j; fin_cases i; fin_cases j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    darbouxStackedFrame, Matrix.of_apply, Fintype.sum_prod_type, Complex.star_def, map_mul,
    Complex.conj_ofReal]
  have hblock : ∀ k : Fin (r + 1),
      ∑ b : Fin 2,
        ((1 / Real.sqrt (r + 1 : ℝ) : ℝ) : ℂ) *
            (starRingEnd ℂ) (emFrame (α k) (β k) (ρ k) x b 0) *
          (((1 / Real.sqrt (r + 1 : ℝ) : ℝ) : ℂ) * emFrame (α k) (β k) (ρ k) x b 0) =
      ((1 / (r + 1 : ℝ) : ℝ) : ℂ) := by
    intro k
    have hV := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0)
      (emFrame_iso (α k) (β k) (ρ k) x)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hV
    have hpos : (0 : ℝ) ≤ (r + 1 : ℝ) := by positivity
    have hsq : ((1 / Real.sqrt (r + 1 : ℝ) : ℝ) : ℂ) *
        ((1 / Real.sqrt (r + 1 : ℝ) : ℝ) : ℂ) = ((1 / (r + 1 : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hpos]
    calc ∑ b : Fin 2,
          ((1 / Real.sqrt (r + 1 : ℝ) : ℝ) : ℂ) *
              (starRingEnd ℂ) (emFrame (α k) (β k) (ρ k) x b 0) *
            (((1 / Real.sqrt (r + 1 : ℝ) : ℝ) : ℂ) * emFrame (α k) (β k) (ρ k) x b 0)
        = (((1 / Real.sqrt (r + 1 : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (r + 1 : ℝ) : ℝ) : ℂ)) *
            ∑ b : Fin 2,
              star (emFrame (α k) (β k) (ρ k) x b 0) * emFrame (α k) (β k) (ρ k) x b 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ by rw [← Complex.star_def]; ring
      _ = ((1 / (r + 1 : ℝ) : ℝ) : ℂ) := by rw [hsq, hV, mul_one]
  simp_rw [hblock]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hne : ((r : ℂ) + 1) ≠ 0 := by exact_mod_cast (show (r + 1 : ℝ) ≠ 0 by positivity)
  push_cast
  field_simp

/-- Exact induced potential formula for `darbouxStackedFrame`:
`(-i) V† ∂_μ V = (1 / (r + 1)) ∑_{k=0}^r (cos^2 ρ_k ∂_μ α_k + sin^2 ρ_k ∂_μ β_k)`. -/
theorem darbouxStackedFrame_potOfFrame (r : ℕ) {α β ρ : Fin (r + 1) → (Fin d → ℝ) → ℝ}
    {x : Fin d → ℝ}
    (hα : ∀ k, DifferentiableAt ℝ (α k) x)
    (hβ : ∀ k, DifferentiableAt ℝ (β k) x)
    (hρ : ∀ k, DifferentiableAt ℝ (ρ k) x) (μ : Fin d) :
    ((-I : ℂ) • ((darbouxStackedFrame r α β ρ x)ᴴ *
        partialDeriv μ (darbouxStackedFrame r α β ρ) x)) 0 0 =
      ((1 / (r + 1 : ℝ) * ∑ k : Fin (r + 1),
        (Real.cos (ρ k x) ^ 2 * partialDeriv μ (α k) x +
         Real.sin (ρ k x) ^ 2 * partialDeriv μ (β k) x) : ℝ) : ℂ) := by
  have hVdiff : DifferentiableAt ℝ (darbouxStackedFrame r α β ρ) x := by
    rw [differentiableAt_matrix_iff]
    intro ij _
    exact ((differentiableAt_matrix_iff.mp
      (emFrame_differentiableAt (hα ij.1) (hβ ij.1) (hρ ij.1))) ij.2 0).const_mul _
  have hd_entry : ∀ (k : Fin (r + 1)) (b : Fin 2),
      partialDeriv μ (darbouxStackedFrame r α β ρ) x (k, b) 0 =
        ((1 / Real.sqrt (r + 1 : ℝ) : ℝ) : ℂ) *
          partialDeriv μ (emFrame (α k) (β k) (ρ k)) x b 0 := by
    intro k b
    rw [partialDeriv_matrix_apply hVdiff μ (k, b) 0,
      partialDeriv_matrix_apply (emFrame_differentiableAt (hα k) (hβ k) (hρ k)) μ b 0]
    change partialDeriv μ (fun y ↦ ((1 / Real.sqrt (r + 1 : ℝ) : ℝ) : ℂ) *
      emFrame (α k) (β k) (ρ k) y b 0) x = _
    simpa only [smul_eq_mul] using
      partialDeriv_const_smul ((1 / Real.sqrt (r + 1 : ℝ) : ℝ) : ℂ)
        ((differentiableAt_matrix_iff.mp
          (emFrame_differentiableAt (hα k) (hβ k) (hρ k))) b 0) μ
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, smul_eq_mul, hd_entry, darbouxStackedFrame, Matrix.of_apply,
    Complex.star_def, map_mul, Complex.conj_ofReal]
  have hpos : (0 : ℝ) ≤ (r + 1 : ℝ) := by positivity
  have hsq : ((1 / Real.sqrt (r + 1 : ℝ) : ℝ) : ℂ) *
      ((1 / Real.sqrt (r + 1 : ℝ) : ℝ) : ℂ) = ((1 / (r + 1 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hpos]
  rw [Finset.mul_sum]
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_pow]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := emFrame_potOfFrame (hα k) (hβ k) (hρ k) μ
  simp only [potOfFrame_def, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow] at hk
  have hfactor : (-I : ℂ) * ∑ b : Fin 2,
      ((1 / Real.sqrt (r + 1 : ℝ) : ℝ) : ℂ) *
          (starRingEnd ℂ) (emFrame (α k) (β k) (ρ k) x b 0) *
        (((1 / Real.sqrt (r + 1 : ℝ) : ℝ) : ℂ) *
          partialDeriv μ (emFrame (α k) (β k) (ρ k)) x b 0) =
      ((1 / (r + 1 : ℝ) : ℝ) : ℂ) *
        ((-I : ℂ) * ∑ b : Fin 2,
          star (emFrame (α k) (β k) (ρ k) x b 0) *
            partialDeriv μ (emFrame (α k) (β k) (ρ k)) x b 0) := by
    rw [← hsq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by rw [← Complex.star_def]; ring
  rw [hfactor, hk]

/-- For `|p| ≤ 1` and `ρ = (1/2) arccos p`, `cos^2 ρ - sin^2 ρ = cos(2 ρ) = p`. -/
theorem cos_sq_sub_sin_sq_half_arccos {p : ℝ} (hp1 : -1 ≤ p) (hp2 : p ≤ 1) :
    Real.cos (Real.arccos p / 2) ^ 2 - Real.sin (Real.arccos p / 2) ^ 2 = p := by
  rw [← Real.cos_two_mul', show 2 * (Real.arccos p / 2) = Real.arccos p by ring,
    Real.cos_arccos hp1 hp2]

/-- Single two-component building block identity (Eqs. (A4)–(A6)): for `|p(x)| < 1`, setting
`α = φ`, `β = -φ`, and `ρ = (1/2) arccos p` solves `cos^2 ρ ∂_μ α + sin^2 ρ ∂_μ β = p ∂_μ φ`,
so `potOfFrame (emFrame φ (-φ) (arccos p / 2)) μ x 0 0 = p(x) ∂_μ φ(x)`. -/
theorem darbouxBuildingBlock_potOfFrame {p φ : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hp : DifferentiableAt ℝ p x) (hφ : DifferentiableAt ℝ φ x) (hp_lt : |p x| < 1)
    (μ : Fin d) :
    potOfFrame (emFrame φ (fun y ↦ -φ y) (fun y ↦ Real.arccos (p y) / 2)) μ x 0 0 =
      ((p x * partialDeriv μ φ x : ℝ) : ℂ) := by
  have hlt := abs_lt.mp hp_lt
  have harc : DifferentiableAt ℝ Real.arccos (p x) :=
    Real.differentiableAt_arccos.mpr ⟨ne_of_gt hlt.1, ne_of_lt hlt.2⟩
  have hcomp : DifferentiableAt ℝ (fun y ↦ Real.arccos (p y)) x := harc.comp x hp
  have hg : DifferentiableAt ℝ (fun t : ℝ ↦ t / 2) (Real.arccos (p x)) :=
    differentiableAt_id.div_const (2 : ℝ)
  have hβ : DifferentiableAt ℝ (fun y ↦ -φ y) x := hφ.neg
  have heq := emFrame_potOfFrame hφ hβ (hg.comp x hcomp) μ
  dsimp only [Function.comp_def] at heq
  rw [heq, partialDeriv_neg]
  congr 1
  have htrig := cos_sq_sub_sin_sq_half_arccos (le_of_lt hlt.1) (le_of_lt hlt.2)
  linear_combination partialDeriv μ φ x * htrig

/-- Given a local Darboux representation `A_μ = ∑_{k=0}^r p_k ∂_μ φ_k` with `|p_k(x)| < 1`,
setting `α_k = (r + 1) φ_k`, `β_k = -(r + 1) φ_k`, `ρ_k = (1/2) arccos p_k` yields a normalized
`2(r + 1)`-component frame satisfying `(-i) V† ∂_μ V = A_μ` at `x`. -/
theorem darbouxStackedFrame_potOfFrame_repaired (r : ℕ)
    {p φ : Fin (r + 1) → (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hp : ∀ k, DifferentiableAt ℝ (p k) x)
    (hφ : ∀ k, DifferentiableAt ℝ (φ k) x)
    (hp_lt : ∀ k, |p k x| < 1) (μ : Fin d) :
    let α : Fin (r + 1) → (Fin d → ℝ) → ℝ := fun k y ↦ (r + 1 : ℝ) * φ k y
    let β : Fin (r + 1) → (Fin d → ℝ) → ℝ := fun k y ↦ -((r + 1 : ℝ) * φ k y)
    let ρ : Fin (r + 1) → (Fin d → ℝ) → ℝ := fun k y ↦ Real.arccos (p k y) / 2
    ((-I : ℂ) • ((darbouxStackedFrame r α β ρ x)ᴴ *
        partialDeriv μ (darbouxStackedFrame r α β ρ) x)) 0 0 =
      ((∑ k : Fin (r + 1), p k x * partialDeriv μ (φ k) x : ℝ) : ℂ) := by
  intro α β ρ
  have hα : ∀ k, DifferentiableAt ℝ (α k) x := fun k ↦ (hφ k).const_mul (r + 1 : ℝ)
  have hβ : ∀ k, DifferentiableAt ℝ (β k) x := fun k ↦ ((hφ k).const_mul (r + 1 : ℝ)).neg
  have hρ : ∀ k, DifferentiableAt ℝ (ρ k) x := fun k ↦ by
    have hlt := abs_lt.mp (hp_lt k)
    have harc : DifferentiableAt ℝ Real.arccos (p k x) :=
      Real.differentiableAt_arccos.mpr ⟨ne_of_gt hlt.1, ne_of_lt hlt.2⟩
    have hcomp : DifferentiableAt ℝ (fun y ↦ Real.arccos (p k y)) x := harc.comp x (hp k)
    exact (differentiableAt_id.div_const (2 : ℝ)).comp x hcomp
  rw [darbouxStackedFrame_potOfFrame r hα hβ hρ μ]
  congr 1
  have hterm : ∀ k : Fin (r + 1),
      Real.cos (ρ k x) ^ 2 * partialDeriv μ (α k) x +
        Real.sin (ρ k x) ^ 2 * partialDeriv μ (β k) x =
      (r + 1 : ℝ) * (p k x * partialDeriv μ (φ k) x) := by
    intro k
    have hdα : partialDeriv μ (α k) x = (r + 1 : ℝ) * partialDeriv μ (φ k) x := by
      simpa only [smul_eq_mul] using partialDeriv_const_smul (r + 1 : ℝ) (hφ k) μ
    have hdβ : partialDeriv μ (β k) x = -((r + 1 : ℝ) * partialDeriv μ (φ k) x) := by
      change partialDeriv μ (fun y ↦ -(α k y)) x = _
      rw [partialDeriv_neg, hdα]
    have hlt := abs_lt.mp (hp_lt k)
    have htrig := cos_sq_sub_sin_sq_half_arccos (le_of_lt hlt.1) (le_of_lt hlt.2)
    rw [hdα, hdβ]
    change Real.cos (Real.arccos (p k x) / 2) ^ 2 *
        ((r + 1 : ℝ) * partialDeriv μ (φ k) x) +
      Real.sin (Real.arccos (p k x) / 2) ^ 2 *
        -((r + 1 : ℝ) * partialDeriv μ (φ k) x) = _
    linear_combination (r + 1 : ℝ) * partialDeriv μ (φ k) x * htrig
  simp_rw [hterm, ← Finset.mul_sum]
  have hne : (r + 1 : ℝ) ≠ 0 := by positivity
  field_simp

/-- Passing from `N = 2` to `N = 4` (`r = 1` in `4 = 2 * 2` dimensions) removes the `F ∧ F = 0`
decomposability obstruction: the repaired `4`-component Darboux frame for
`A = (1/2) x_0 dx_1 + (1/2) x_2 dx_3` has canonical Pfaffian `pfaffian = 1/4 ≠ 0` at `x = 0`. -/
theorem darbouxStackedFrame_four_nondecomposable_witness :
    let p : Fin 2 → (Fin (2 * 2) → ℝ) → ℝ :=
      fun k y ↦ if k = 0 then (1 / 2 : ℝ) * y 0 else (1 / 2 : ℝ) * y 2
    let φ : Fin 2 → (Fin (2 * 2) → ℝ) → ℝ := fun k y ↦ if k = 0 then y 1 else y 3
    let α : Fin 2 → (Fin (2 * 2) → ℝ) → ℝ := fun k y ↦ (1 + 1 : ℝ) * φ k y
    let β : Fin 2 → (Fin (2 * 2) → ℝ) → ℝ := fun k y ↦ -((1 + 1 : ℝ) * φ k y)
    let ρ : Fin 2 → (Fin (2 * 2) → ℝ) → ℝ := fun k y ↦ Real.arccos (p k y) / 2
    let V := darbouxStackedFrame 1 α β ρ
    let hAlt := abelian_fieldStrength_isAlternating (potOfFrame V) (0 : Fin (2 * 2) → ℝ)
    (V 0)ᴴ * V 0 = 1 ∧ hAlt.pfaffian = (1 / 4 : ℂ) ∧ hAlt.pfaffian ≠ 0 := by
  intro p φ α β ρ V hAlt
  let x₀ : Fin (2 * 2) → ℝ := 0
  have hopen : IsOpen {y : Fin (2 * 2) → ℝ | |y 0| < 2 ∧ |y 2| < 2} :=
    (isOpen_lt (continuous_apply 0).abs continuous_const).inter
      (isOpen_lt (continuous_apply 2).abs continuous_const)
  have hmem0 : x₀ ∈ {y : Fin (2 * 2) → ℝ | |y 0| < 2 ∧ |y 2| < 2} := by
    simp [x₀]
  have hAev : ∀ μ : Fin (2 * 2),
      (fun y : Fin (2 * 2) → ℝ ↦ potOfFrame V μ y 0 0) =ᶠ[nhds x₀]
        fun y : Fin (2 * 2) → ℝ ↦
          ((∑ k : Fin 2, p k y * partialDeriv μ (φ k) y : ℝ) : ℂ) := by
    intro μ
    filter_upwards [hopen.mem_nhds hmem0] with y ⟨hy0, hy2⟩
    have hpy : ∀ k : Fin 2, DifferentiableAt ℝ (p k) y := fun k ↦ by
      fin_cases k
      · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * 2) ↦ ℝ)
          0).differentiableAt).const_mul _
      · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * 2) ↦ ℝ)
          2).differentiableAt).const_mul _
    have hφy : ∀ k : Fin 2, DifferentiableAt ℝ (φ k) y := fun k ↦ by
      fin_cases k
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * 2) ↦ ℝ) 1).differentiableAt
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * 2) ↦ ℝ) 3).differentiableAt
    have hlt : ∀ k : Fin 2, |p k y| < 1 := fun k ↦ by
      fin_cases k
      · change |(1 / 2 : ℝ) * y 0| < 1
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith
      · change |(1 / 2 : ℝ) * y 2| < 1
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith
    have hrep := darbouxStackedFrame_potOfFrame_repaired 1 hpy hφy hlt μ
    simpa only [V, α, β, ρ, potOfFrame_def, Nat.cast_one] using hrep
  have hdφ : ∀ (k : Fin 2) (μ : Fin (2 * 2)) (y : Fin (2 * 2) → ℝ),
      partialDeriv μ (φ k) y =
        if k = 0 then (if (1 : Fin (2 * 2)) = μ then 1 else 0)
        else (if (3 : Fin (2 * 2)) = μ then 1 else 0) := by
    intro k μ y
    fin_cases k <;> simp [φ, partialDeriv_coord]
  have hA0 : (fun y : Fin (2 * 2) → ℝ ↦ potOfFrame V 0 y) =ᶠ[nhds x₀] fun _ ↦ 0 := by
    filter_upwards [hAev 0] with y hy
    ext i j; fin_cases i; fin_cases j
    change potOfFrame V 0 y 0 0 = 0
    rw [hy]; simp [hdφ]
  have hA2 : (fun y : Fin (2 * 2) → ℝ ↦ potOfFrame V 2 y) =ᶠ[nhds x₀] fun _ ↦ 0 := by
    filter_upwards [hAev 2] with y hy
    ext i j; fin_cases i; fin_cases j
    change potOfFrame V 2 y 0 0 = 0
    rw [hy]; simp [hdφ]
  have hA1 : (fun y : Fin (2 * 2) → ℝ ↦ potOfFrame V 1 y) =ᶠ[nhds x₀]
      fun y ↦ Matrix.of fun _ _ ↦ (((1 / 2 : ℝ) * y 0 : ℝ) : ℂ) := by
    filter_upwards [hAev 1] with y hy
    ext i j; fin_cases i; fin_cases j
    change potOfFrame V 1 y 0 0 = (((1 / 2 : ℝ) * y 0 : ℝ) : ℂ)
    rw [hy]; simp [hdφ, p]
  have hA3 : (fun y : Fin (2 * 2) → ℝ ↦ potOfFrame V 3 y) =ᶠ[nhds x₀]
      fun y ↦ Matrix.of fun _ _ ↦ (((1 / 2 : ℝ) * y 2 : ℝ) : ℂ) := by
    filter_upwards [hAev 3] with y hy
    ext i j; fin_cases i; fin_cases j
    change potOfFrame V 3 y 0 0 = (((1 / 2 : ℝ) * y 2 : ℝ) : ℂ)
    rw [hy]; simp [Fin.sum_univ_two, hdφ, p]
  have hd_lin : ∀ (a γ : Fin (2 * 2)),
      partialDeriv γ
        (fun y : Fin (2 * 2) → ℝ ↦ Matrix.of fun _ _ : Fin 1 ↦ (((1 / 2 : ℝ) * y a : ℝ) : ℂ))
        x₀ 0 0 =
      if a = γ then (1 / 2 : ℂ) else 0 := by
    intro a γ
    let pa := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * 2) ↦ ℝ) a
    have hp : DifferentiableAt ℝ (fun y : Fin (2 * 2) → ℝ ↦ y a) x₀ := pa.differentiableAt
    have hdiff : DifferentiableAt ℝ
        (fun y : Fin (2 * 2) → ℝ ↦ Matrix.of fun _ _ : Fin 1 ↦ (((1 / 2 : ℝ) * y a : ℝ) : ℂ))
        x₀ := by
      rw [differentiableAt_matrix_iff]
      intro _ _
      exact Complex.ofRealCLM.differentiableAt.comp x₀ (hp.const_mul (1 / 2 : ℝ))
    rw [partialDeriv_matrix_apply hdiff γ 0 0]
    simp only [Matrix.of_apply]
    change partialDeriv γ (fun y ↦ Complex.ofRealCLM ((1 / 2 : ℝ) * y a)) x₀ = _
    rw [partialDeriv_comp_clm Complex.ofRealCLM (hp.const_mul (1 / 2 : ℝ)) γ]
    have hsm : partialDeriv γ (fun y : Fin (2 * 2) → ℝ ↦ (1 / 2 : ℝ) * y a) x₀ =
        (1 / 2 : ℝ) * partialDeriv γ (fun y : Fin (2 * 2) → ℝ ↦ y a) x₀ :=
      partialDeriv_const_smul (1 / 2 : ℝ) hp γ
    change ((partialDeriv γ (fun y : Fin (2 * 2) → ℝ ↦ (1 / 2 : ℝ) * y a) x₀ : ℝ) : ℂ) = _
    rw [hsm, partialDeriv_coord]
    split_ifs <;> norm_num
  have hF01 : fieldStrength (potOfFrame V) 0 1 x₀ 0 0 = (1 / 2 : ℂ) := by
    rw [fieldStrength_fin1, partialDeriv_congr_of_eventuallyEq hA1 0,
      partialDeriv_congr_of_eventuallyEq hA0 1, partialDeriv_const, hd_lin 0 0]
    simp
  have hF23 : fieldStrength (potOfFrame V) 2 3 x₀ 0 0 = (1 / 2 : ℂ) := by
    rw [fieldStrength_fin1, partialDeriv_congr_of_eventuallyEq hA3 2,
      partialDeriv_congr_of_eventuallyEq hA2 3, partialDeriv_const, hd_lin 2 2]
    simp
  have hF02 : fieldStrength (potOfFrame V) 0 2 x₀ 0 0 = 0 := by
    rw [fieldStrength_fin1, partialDeriv_congr_of_eventuallyEq hA2 0,
      partialDeriv_congr_of_eventuallyEq hA0 2, partialDeriv_const]
    simp
  have hF03 : fieldStrength (potOfFrame V) 0 3 x₀ 0 0 = 0 := by
    rw [fieldStrength_fin1, partialDeriv_congr_of_eventuallyEq hA3 0,
      partialDeriv_congr_of_eventuallyEq hA0 3, partialDeriv_const, hd_lin 2 0]
    simp
  have hpf : hAlt.pfaffian = (1 / 4 : ℂ) := by
    rw [Matrix.IsAlternating.pfaffian_two]
    simp only [Matrix.of_apply]
    change fieldStrength (potOfFrame V) 0 1 x₀ 0 0 * fieldStrength (potOfFrame V) 2 3 x₀ 0 0 -
      fieldStrength (potOfFrame V) 0 2 x₀ 0 0 * fieldStrength (potOfFrame V) 1 3 x₀ 0 0 +
      fieldStrength (potOfFrame V) 0 3 x₀ 0 0 * fieldStrength (potOfFrame V) 1 2 x₀ 0 0 = 1 / 4
    rw [hF01, hF23, hF02, hF03]
    norm_num
  exact ⟨darbouxStackedFrame_iso 1 α β ρ x₀, hpf, by rw [hpf]; norm_num⟩

/-- Unscaled Darboux stacking counterexample in 4D spacetime (`d = 4`, `r = 1`, `N = 4`): for
`A = p_0 dφ_0 + p_1 dφ_1` with `p_0(x) = (1/2) x_0`, `φ_0(x) = x_1`, `p_1(x) = (1/2) x_2`,
`φ_1(x) = x_3` at `x = (1, 0, 1, 0)`, the unscaled choice `α_k = -β_k = φ_k` with prefactor
`1 / √(r + 1)` gives `(-i) V† ∂_1 V = 1/4 ≠ 1/2 = A_1(x)`. -/
theorem darbouxStackedFrame_unscaled_counterexample :
    let p : Fin 2 → (Fin 4 → ℝ) → ℝ :=
      fun k y ↦ if k = 0 then (1 / 2 : ℝ) * y 0 else (1 / 2 : ℝ) * y 2
    let φ : Fin 2 → (Fin 4 → ℝ) → ℝ := fun k y ↦ if k = 0 then y 1 else y 3
    let α : Fin 2 → (Fin 4 → ℝ) → ℝ := φ
    let β : Fin 2 → (Fin 4 → ℝ) → ℝ := fun k y ↦ -φ k y
    let ρ : Fin 2 → (Fin 4 → ℝ) → ℝ := fun k y ↦ Real.arccos (p k y) / 2
    let x : Fin 4 → ℝ := ![1, 0, 1, 0]
    ((-I : ℂ) • ((darbouxStackedFrame 1 α β ρ x)ᴴ *
        partialDeriv 1 (darbouxStackedFrame 1 α β ρ) x)) 0 0 ≠
      ((∑ k : Fin 2, p k x * partialDeriv 1 (φ k) x : ℝ) : ℂ) := by
  intro p φ α β ρ x
  have hp : ∀ k : Fin 2, DifferentiableAt ℝ (p k) x := fun k ↦ by
    fin_cases k
    · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ)
        0).differentiableAt).const_mul _
    · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ)
        2).differentiableAt).const_mul _
  have hφ : ∀ k : Fin 2, DifferentiableAt ℝ (φ k) x := fun k ↦ by
    fin_cases k
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).differentiableAt
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3).differentiableAt
  have hα : ∀ k : Fin 2, DifferentiableAt ℝ (α k) x := hφ
  have hβ : ∀ k : Fin 2, DifferentiableAt ℝ (β k) x := fun k ↦ (hφ k).neg
  have hρ : ∀ k : Fin 2, DifferentiableAt ℝ (ρ k) x := fun k ↦ by
    have hval : p k x = 1 / 2 := by fin_cases k <;> simp [p, x]
    have harc : DifferentiableAt ℝ Real.arccos (p k x) :=
      Real.differentiableAt_arccos.mpr ⟨by rw [hval]; norm_num, by rw [hval]; norm_num⟩
    have hcomp : DifferentiableAt ℝ (fun y ↦ Real.arccos (p k y)) x := harc.comp x (hp k)
    exact (differentiableAt_id.div_const (2 : ℝ)).comp x hcomp
  rw [darbouxStackedFrame_potOfFrame 1 hα hβ hρ 1]
  have hdφ0 : partialDeriv 1 (φ 0) x = 1 := by
    change partialDeriv 1 (fun y : Fin 4 → ℝ ↦ y 1) x = 1
    rw [partialDeriv_coord]; simp
  have hdφ1 : partialDeriv 1 (φ 1) x = 0 := by
    change partialDeriv 1 (fun y : Fin 4 → ℝ ↦ y 3) x = 0
    rw [partialDeriv_coord]; simp
  have hdβ0 : partialDeriv 1 (β 0) x = -1 := by
    change partialDeriv 1 (fun y ↦ -φ 0 y) x = -1
    rw [partialDeriv_neg, hdφ0]
  have hdβ1 : partialDeriv 1 (β 1) x = 0 := by
    change partialDeriv 1 (fun y ↦ -φ 1 y) x = 0
    rw [partialDeriv_neg, hdφ1, neg_zero]
  have hp0 : p 0 x = 1 / 2 := by simp [p, x]
  have htrig0 : Real.cos (ρ 0 x) ^ 2 - Real.sin (ρ 0 x) ^ 2 = 1 / 2 := by
    change Real.cos (Real.arccos (p 0 x) / 2) ^ 2 -
      Real.sin (Real.arccos (p 0 x) / 2) ^ 2 = 1 / 2
    rw [hp0, cos_sq_sub_sin_sq_half_arccos (by norm_num) (by norm_num)]
  intro heq
  have hR : (1 / (1 + 1 : ℝ)) * ∑ k : Fin 2,
      (Real.cos (ρ k x) ^ 2 * partialDeriv 1 (α k) x +
       Real.sin (ρ k x) ^ 2 * partialDeriv 1 (β k) x) =
      ∑ k : Fin 2, p k x * partialDeriv 1 (φ k) x := by
    exact_mod_cast heq
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at hR
  simp only [α, hdφ0, hdφ1, hdβ0, hdβ1, hp0, mul_one, mul_zero, add_zero, mul_neg] at hR
  linarith [htrig0, hR]

end AppendixADarboux

end Papers.arxiv_2210_08222.Examples
