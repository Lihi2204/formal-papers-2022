/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengliang Yang, "3D fictitious wave domain
   CSEM inversion by adjoint source estimation", arXiv:2211.16665,
   https://arxiv.org/abs/2211.16665, DOI: https://doi.org/10.1016/j.cageo.2023.105441. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16665.AdjointSensitivity
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Time-Domain Lagrangian Functional and Appendix Variational Foundations

This module formalizes the setup of Appendix A (`\label{sec:appendix}`, lines 617–637 of
`CSEM_inversion.tex`) of Pengliang Yang's *3D fictitious wave
domain CSEM inversion by adjoint source estimation* (`arXiv:2211.16665`) on a bounded 3D box
$X = [a, b] \subset \mathbb{R}^3$ and fictitious time interval $[0, T_{\max}]$:

* Exact reciprocal Mittet identity `sqrt_neg_two_omega0_div_I_omega_eq_inv_mittetMagneticScale`.
* Concrete bounded-box spatial restriction operator `spatialSensorOp` and its proved
  $L^2([a, b]; \mathbb{C}^3)$-adjoint `spatialSensorOpAdjoint`
  (`sum_hermitianDot_spatialSensorOp_eq`).
* Fundamental lemmas of the calculus of variations on 3D boxes and 3D space-time boxes
  (`integral_box_re_hermitianDot_eq_zero_iff`, `integral_box_dotProduct_eq_zero_iff`,
  `integral_box_time_dotProduct_eq_zero_iff`).
* Full space-frequency-time constrained Lagrangian functional `timeDomainLagrangian` on real
  time-domain fields embedded into $\mathbb{C}^3$ via `realToComplexVec` inside the DTFT
  (stationarity equations and chain-rule sensitivity are formalized in `TimeDomainAdjoint`).

## Main declarations

* `sqrt_neg_two_omega0_div_I_omega_eq_inv_mittetMagneticScale`, `spatialSensorOp`,
  `spatialSensorOpAdjoint`, `sum_hermitianDot_spatialSensorOp_eq`.
* `IsBoxTimeC1`, `integral_box_re_hermitianDot_eq_zero_iff`,
  `integral_box_dotProduct_eq_zero_iff`, `integral_box_time_dotProduct_eq_zero_iff`.
* `electricAdjointResidual`, `magneticAdjointResidual`, `timeDomainLagrangian`.

## Source correspondence

Corresponds to `CSEM_inversion.tex` (`arXiv:2211.16665`):
* Appendix A Lagrangian functional (lines 620–637):
  `sqrt_neg_two_omega0_div_I_omega_eq_inv_mittetMagneticScale`, `spatialSensorOp`,
  `spatialSensorOpAdjoint`, `sum_hermitianDot_spatialSensorOp_eq`, `timeDomainLagrangian`.
* Adjoint residual expressions `\label{eq:lambda1}` & `\label{eq:lambda2}` (lines 644, 647):
  `electricAdjointResidual`, `magneticAdjointResidual`.
-/

@[expose] public section

namespace Papers.arxiv_2211_16665

open Electromagnetism MeasureTheory Matrix Set Filter Topology
open scoped Matrix ComplexConjugate

/-! ### Square-Root Identity and Continuous Spatial Sensor Operator -/

section SensorAndSqrt

/-- Exact reciprocal identity for the Mittet magnetic scale factor appearing in Appendix A
(lines 631, 653): for $\omega_k, \omega_0 > 0$,
$\sqrt{-2\omega_0 / (i\omega_k)} = \bigl(\sqrt{-i\omega_k / (2\omega_0)}\bigr)^{-1}$. -/
theorem sqrt_neg_two_omega0_div_I_omega_eq_inv_mittetMagneticScale {ω_k ω₀ : ℝ}
    (hω : 0 < ω_k) (hω₀ : 0 < ω₀) :
    Complex.sqrt (-(2 * (ω₀ : ℂ)) / (Complex.I * (ω_k : ℂ))) =
      (mittetMagneticScale ω_k ω₀)⁻¹ := by
  let b : ℂ := -(2 * (ω₀ : ℂ)) / (Complex.I * (ω_k : ℂ))
  have hb_eq : b = ((2 * ω₀ / ω_k : ℝ) : ℂ) * Complex.I := by
    have hωC : (ω_k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
    dsimp [b]
    rw [div_eq_iff (mul_ne_zero Complex.I_ne_zero hωC)]
    push_cast
    calc -(2 * (ω₀ : ℂ))
        = (2 * (ω₀ : ℂ)) * (-1 : ℂ) := by ring
      _ = (2 * (ω₀ : ℂ)) * (Complex.I * Complex.I) := by rw [Complex.I_mul_I]
      _ = ((2 * (ω₀ : ℂ) / (ω_k : ℂ)) * Complex.I) * (Complex.I * (ω_k : ℂ)) := by
          field_simp [hωC]
  have hb_re : b.re = 0 := by rw [hb_eq, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  have hb_im : b.im = 2 * ω₀ / ω_k := by rw [hb_eq, Complex.mul_I_im, Complex.ofReal_re]
  have hb_im_nonneg : 0 ≤ b.im := by
    rw [hb_im]; exact div_nonneg (mul_nonneg zero_le_two hω₀.le) hω.le
  have hb_norm : ‖b‖ = 2 * ω₀ / ω_k := by
    have hpos : 0 < 2 * ω₀ / ω_k := div_pos (mul_pos two_pos hω₀) hω
    rw [hb_eq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  have hsqrt_b : Complex.sqrt b = ((1 + Complex.I) / Real.sqrt 2) *
      (Real.sqrt (2 * ω₀ / ω_k) : ℂ) := by
    rw [Complex.sqrt_eq_real_add_ite]
    rw [hb_re, hb_norm, add_zero, sub_zero]
    simp only [hb_im_nonneg, ↓reduceIte, one_mul]
    have hdiv : 2 * ω₀ / ω_k / 2 = (2 * ω₀ / ω_k) * (1 / 2) := by ring
    rw [hdiv, Real.sqrt_mul (div_pos (mul_pos two_pos hω₀) hω).le, Real.sqrt_div zero_le_one,
      Real.sqrt_one]
    push_cast; ring
  have hmittet : mittetMagneticScale ω_k ω₀ =
      ((1 - Complex.I) / 2) * (Real.sqrt (ω_k / ω₀) : ℂ) :=
    mittetMagneticScale_eq hω hω₀
  have hprod : (((1 + Complex.I) / Real.sqrt 2) * (Real.sqrt (2 * ω₀ / ω_k) : ℂ)) *
      (((1 - Complex.I) / 2) * (Real.sqrt (ω_k / ω₀) : ℂ)) = 1 := by
    have hc : (1 + Complex.I) * (1 - Complex.I) = 2 := by
      calc (1 + Complex.I) * (1 - Complex.I) = 1 - Complex.I ^ 2 := by ring
        _ = 2 := by rw [Complex.I_sq]; norm_num
    have hrt : Real.sqrt (2 * ω₀ / ω_k) * Real.sqrt (ω_k / ω₀) = Real.sqrt 2 := by
      rw [← Real.sqrt_mul (div_pos (mul_pos two_pos hω₀) hω).le]
      have hsimp : (2 * ω₀ / ω_k) * (ω_k / ω₀) = 2 := by field_simp [hω.ne', hω₀.ne']
      rw [hsimp]
    have hrt2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
    calc (((1 + Complex.I) / Real.sqrt 2) * (Real.sqrt (2 * ω₀ / ω_k) : ℂ)) *
          (((1 - Complex.I) / 2) * (Real.sqrt (ω_k / ω₀) : ℂ))
        = (((1 + Complex.I) * (1 - Complex.I)) / (2 * (Real.sqrt 2 : ℂ))) *
            ((Real.sqrt (2 * ω₀ / ω_k) * Real.sqrt (ω_k / ω₀) : ℝ) : ℂ) := by
            push_cast; ring
      _ = (2 / (2 * (Real.sqrt 2 : ℂ))) * (Real.sqrt 2 : ℂ) := by rw [hc, hrt]
      _ = 1 := by field_simp [hrt2]
  change Complex.sqrt b = (mittetMagneticScale ω_k ω₀)⁻¹
  rw [hsqrt_b, hmittet]
  exact eq_inv_of_mul_eq_one_left hprod

/-- Mollified spatial receiver sampling operator $R : (X \to \mathbb{C}^3) \to (\mathrm{Rec} \to
\mathbb{C}^3)$ on a box $[a, b] \subset \mathbb{R}^3$,
$(R u)(r) = \int_{[a, b]} \chi_r(x) u(x) \, \mathrm{d}x$, modeling physical receiver antennas
with continuous spatial support weights $\chi_r : \mathbb{R}^3 \to \mathbb{R}$. -/
noncomputable def spatialSensorOp {Rec : Type*} (a b : Vec3R) (χ : Rec → Vec3R → ℝ)
    (u : Vec3R → Vec3C) (r : Rec) : Vec3C :=
  ∫ x in Set.Icc a b, χ r x • u x

theorem spatialSensorOp_def {Rec : Type*} (a b : Vec3R) (χ : Rec → Vec3R → ℝ)
    (u : Vec3R → Vec3C) (r : Rec) :
    spatialSensorOp a b χ u r = ∫ x in Set.Icc a b, χ r x • u x := rfl

/-- Exact $L^2([a, b]; \mathbb{C}^3)$-adjoint of `spatialSensorOp`:
$(R^\dagger d)(x) = \sum_{r \in \mathrm{Rec}} \chi_r(x) d_r$. -/
noncomputable def spatialSensorOpAdjoint {Rec : Type*} [Fintype Rec] (χ : Rec → Vec3R → ℝ)
    (d : Rec → Vec3C) (x : Vec3R) : Vec3C :=
  ∑ r : Rec, χ r x • d r

theorem spatialSensorOpAdjoint_def {Rec : Type*} [Fintype Rec] (χ : Rec → Vec3R → ℝ)
    (d : Rec → Vec3C) (x : Vec3R) :
    spatialSensorOpAdjoint χ d x = ∑ r : Rec, χ r x • d r := rfl

private lemma continuousOn_hermitianDot {X : Type*} [TopologicalSpace X] {u v : X → Vec3C}
    {s : Set X} (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (fun x ↦ hermitianDot (u x) (v x)) s := by
  have hc : ∀ i : Fin 3, ContinuousOn (fun x ↦ star (u x i) * v x i) s := fun i ↦
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).continuous.comp_continuousOn
      ((continuous_apply i).comp_continuousOn hu)).mul ((continuous_apply i).comp_continuousOn hv)
  simp only [hermitianDot_def, Fin.sum_univ_three]
  exact ((hc 0).add (hc 1)).add (hc 2)

private lemma continuousOn_dotProductR {X : Type*} [TopologicalSpace X] {u v : X → Vec3R}
    {s : Set X} (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (fun x ↦ u x ⬝ᵥ v x) s := by
  have hc : ∀ i : Fin 3, ContinuousOn (fun x ↦ u x i * v x i) s := fun i ↦
    ((continuous_apply i).comp_continuousOn hu).mul ((continuous_apply i).comp_continuousOn hv)
  simp only [dotProduct, Fin.sum_univ_three]
  exact ((hc 0).add (hc 1)).add (hc 2)

private lemma real_smul_vec3C (c : ℝ) (v : Vec3C) : c • v = (c : ℂ) • v := by
  ext i; simp [Complex.real_smul]

/-- **Exact $L^2$-adjointness theorem for `spatialSensorOp`**: for any receiver weight family
$\chi$ continuous on $[a, b]$ and any field $u$ continuous on $[a, b]$,
$$\sum_r \langle d_r, R u(r) \rangle_{\mathbb{C}^3} =
\int_{[a, b]} \langle R^\dagger d(x), u(x) \rangle_{\mathbb{C}^3} \, \mathrm{d}x.$$ -/
theorem sum_hermitianDot_spatialSensorOp_eq {Rec : Type*} [Fintype Rec]
    {a b : Vec3R} (χ : Rec → Vec3R → ℝ) (hχ : ∀ r : Rec, ContinuousOn (χ r) (Set.Icc a b))
    (u : Vec3R → Vec3C) (hu : ContinuousOn u (Set.Icc a b)) (d : Rec → Vec3C) :
    (∑ r : Rec, hermitianDot (d r) (spatialSensorOp a b χ u r)) =
      ∫ x in Set.Icc a b, hermitianDot (spatialSensorOpAdjoint χ d x) (u x) := by
  classical
  have hterm : ∀ r : Rec,
      hermitianDot (d r) (spatialSensorOp a b χ u r) =
        ∫ x in Set.Icc a b, hermitianDot (χ r x • d r) (u x) := by
    intro r
    have hint : IntegrableOn (fun x ↦ χ r x • u x) (Set.Icc a b) :=
      ((hχ r).smul hu).integrableOn_Icc
    let L : Vec3C →L[ℝ] ℂ :=
      { toFun := fun v ↦ hermitianDot (d r) v
        map_add' := fun v₁ v₂ ↦ hermitianDot_add_right (d r) v₁ v₂
        map_smul' := fun c v ↦ by
          dsimp
          rw [real_smul_vec3C, hermitianDot_smul_right]
        cont := by
          change Continuous fun v : Vec3C ↦ ∑ i : Fin 3, star (d r i) * v i
          simp only [Fin.sum_univ_three]
          exact ((continuous_const.mul (continuous_apply 0)).add
            (continuous_const.mul (continuous_apply 1))).add
            (continuous_const.mul (continuous_apply 2)) }
    have hcomm := L.integral_comp_comm hint
    dsimp [L] at hcomm
    rw [spatialSensorOp_def, ← hcomm]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
    rw [real_smul_vec3C, real_smul_vec3C, hermitianDot_smul_right, hermitianDot_smul_left,
      Complex.star_def, Complex.conj_ofReal]
  have hint_r : ∀ r : Rec,
      IntegrableOn (fun x ↦ hermitianDot (χ r x • d r) (u x)) (Set.Icc a b) := fun r ↦
    (continuousOn_hermitianDot ((hχ r).smul continuousOn_const) hu).integrableOn_Icc
  simp_rw [hterm]
  have hsum_int : ∀ s : Finset Rec,
      ContinuousOn (fun x ↦ ∑ r ∈ s, hermitianDot (χ r x • d r) (u x)) (Set.Icc a b) ∧
      (∑ r ∈ s, ∫ x in Set.Icc a b, hermitianDot (χ r x • d r) (u x)) =
        ∫ x in Set.Icc a b, ∑ r ∈ s, hermitianDot (χ r x • d r) (u x) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, continuousOn_const, true_and]
      rw [integral_zero]
    | @insert r₀ s' hr₀ ih =>
      have hterm_cont : ContinuousOn (fun x ↦ hermitianDot (χ r₀ x • d r₀) (u x)) (Set.Icc a b) :=
        continuousOn_hermitianDot ((hχ r₀).smul continuousOn_const) hu
      have hins_cont : ContinuousOn (fun x ↦ ∑ r ∈ insert r₀ s', hermitianDot (χ r x • d r) (u x))
          (Set.Icc a b) := by
        convert hterm_cont.add ih.1 using 1
        ext x
        rw [Finset.sum_insert hr₀]
        rfl
      refine ⟨hins_cont, ?_⟩
      rw [Finset.sum_insert hr₀, ih.2, ← integral_add (hint_r r₀) ih.1.integrableOn_Icc]
      refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
      rw [Finset.sum_insert hr₀]
  rw [(hsum_int Finset.univ).2]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
  simp only [spatialSensorOpAdjoint_def, hermitianDot_def, Finset.sum_apply, Pi.smul_apply,
    star_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Linearity of `spatialSensorOp` in linear field perturbations $u + \tau \delta$. -/
theorem spatialSensorOp_add_smul {Rec : Type*} {a b : Vec3R}
    {χ : Rec → Vec3R → ℝ} (hχ : ∀ r : Rec, ContinuousOn (χ r) (Set.Icc a b))
    {u δ : Vec3R → Vec3C} (hu : ContinuousOn u (Set.Icc a b))
    (hδ : ContinuousOn δ (Set.Icc a b)) (τ : ℝ) (r : Rec) :
    spatialSensorOp a b χ (fun x ↦ u x + τ • δ x) r =
      spatialSensorOp a b χ u r + τ • spatialSensorOp a b χ δ r := by
  have h1 : IntegrableOn (fun x ↦ χ r x • u x) (Set.Icc a b) :=
    ((hχ r).smul hu).integrableOn_Icc
  have h2_cont : ContinuousOn (fun x ↦ τ • (χ r x • δ x)) (Set.Icc a b) :=
    ContinuousOn.smul (continuousOn_const (c := τ)) (ContinuousOn.smul (hχ r) hδ)
  have h2 : IntegrableOn (fun x ↦ τ • (χ r x • δ x)) (Set.Icc a b) :=
    h2_cont.integrableOn_Icc
  rw [spatialSensorOp_def, spatialSensorOp_def, spatialSensorOp_def]
  have hfun : (fun x ↦ χ r x • (u x + τ • δ x)) = fun x ↦ χ r x • u x + τ • (χ r x • δ x) := by
    ext x i; simp [smul_add, mul_left_comm]
  rw [hfun, integral_add h1 h2, integral_smul]

end SensorAndSqrt

/-! ### Fundamental Lemmas of Calculus of Variations on 3D and Space-Time Boxes -/

section VariationalLemmas

/-- Space-time $C^1$ regularity of a real 3D vector field on a box $[a, b] \times [0, T_{\max}]$:
continuous field, spatial differentiability on the open box, continuous spatial curl,
time differentiability on $[a, b] \times [0, T_{\max}]$, and continuous time derivative. -/
def IsBoxTimeC1 (a b : Vec3R) (T_max : ℝ) (u : Vec3R → ℝ → Vec3R) : Prop :=
  ContinuousOn (fun p : Vec3R × ℝ ↦ u p.1 p.2) (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) T_max, ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)),
    DifferentiableAt ℝ (fun y ↦ u y t) x) ∧
  ContinuousOn (fun p : Vec3R × ℝ ↦ curl3DR (fun y ↦ u y p.2) p.1)
    (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) ∧
  (∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc (0 : ℝ) T_max, DifferentiableAt ℝ (u x) t) ∧
  ContinuousOn (fun p : Vec3R × ℝ ↦ deriv (u p.1) p.2) (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max)

theorem isBoxTimeC1_def (a b : Vec3R) (T_max : ℝ) (u : Vec3R → ℝ → Vec3R) :
    IsBoxTimeC1 a b T_max u ↔
      ContinuousOn (fun p : Vec3R × ℝ ↦ u p.1 p.2) (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T_max, ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)),
        DifferentiableAt ℝ (fun y ↦ u y t) x) ∧
      ContinuousOn (fun p : Vec3R × ℝ ↦ curl3DR (fun y ↦ u y p.2) p.1)
        (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) ∧
      (∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc (0 : ℝ) T_max, DifferentiableAt ℝ (u x) t) ∧
      ContinuousOn (fun p : Vec3R × ℝ ↦ deriv (u p.1) p.2)
        (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) := Iff.rfl

@[simp, grind =]
theorem isBoxTimeC1_iff {a b : Vec3R} {T_max : ℝ} {u : Vec3R → ℝ → Vec3R} :
    IsBoxTimeC1 a b T_max u ↔
      ContinuousOn (fun p : Vec3R × ℝ ↦ u p.1 p.2) (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T_max, ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)),
        DifferentiableAt ℝ (fun y ↦ u y t) x) ∧
      ContinuousOn (fun p : Vec3R × ℝ ↦ curl3DR (fun y ↦ u y p.2) p.1)
        (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) ∧
      (∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc (0 : ℝ) T_max, DifferentiableAt ℝ (u x) t) ∧
      ContinuousOn (fun p : Vec3R × ℝ ↦ deriv (u p.1) p.2)
        (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) := Iff.rfl

private def quarticBump (c ρ s : ℝ) : ℝ :=
  (max 0 (ρ ^ 2 - (s - c) ^ 2)) ^ 2

private def quarticBumpDeriv (c ρ s : ℝ) : ℝ :=
  -4 * (s - c) * max 0 (ρ ^ 2 - (s - c) ^ 2)

private lemma continuous_quarticBump (c ρ : ℝ) : Continuous (quarticBump c ρ) :=
  (continuous_const.max (continuous_const.sub ((continuous_id.sub continuous_const).pow 2))).pow 2

private lemma continuous_quarticBumpDeriv (c ρ : ℝ) : Continuous (quarticBumpDeriv c ρ) :=
  (continuous_const.mul (continuous_id.sub continuous_const)).mul
    (continuous_const.max (continuous_const.sub ((continuous_id.sub continuous_const).pow 2)))

private lemma quarticBump_nonneg (c ρ s : ℝ) : 0 ≤ quarticBump c ρ s :=
  sq_nonneg _

private lemma quarticBump_pos {c ρ s : ℝ} (hρ : 0 < ρ) (hs : |s - c| < ρ) :
    0 < quarticBump c ρ s := by
  have hsq : (s - c) ^ 2 < ρ ^ 2 := by
    rw [← sq_abs (s - c)]
    exact sq_lt_sq' (by linarith [abs_nonneg (s - c)]) hs
  have hpos : 0 < ρ ^ 2 - (s - c) ^ 2 := sub_pos.mpr hsq
  rw [quarticBump, max_eq_right hpos.le]
  exact sq_pos_of_pos hpos

private lemma quarticBump_eq_zero_of_le {c ρ s : ℝ} (hρ : 0 < ρ) (hs : ρ ≤ |s - c|) :
    quarticBump c ρ s = 0 := by
  have hsq : ρ ^ 2 ≤ (s - c) ^ 2 := by
    rw [← sq_abs (s - c)]
    exact sq_le_sq' (by linarith [abs_nonneg (s - c)]) hs
  rw [quarticBump, max_eq_left (sub_nonpos.mpr hsq), zero_pow two_ne_zero]

private lemma hasDerivAt_quarticBump {c ρ : ℝ} (hρ : 0 < ρ) (s : ℝ) :
    HasDerivAt (quarticBump c ρ) (quarticBumpDeriv c ρ s) s := by
  rcases lt_trichotomy |s - c| ρ with hlt | heq | hgt
  · have hopen : IsOpen {y : ℝ | |y - c| < ρ} :=
      isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
    have hev : quarticBump c ρ =ᶠ[𝓝 s] fun y ↦ (ρ ^ 2 - (y - c) ^ 2) ^ 2 := by
      refine Filter.eventually_of_mem (hopen.mem_nhds hlt) fun y hy ↦ ?_
      have hsq : (y - c) ^ 2 < ρ ^ 2 := by
        rw [← sq_abs (y - c)]
        exact sq_lt_sq' (by linarith [abs_nonneg (y - c)]) hy
      simp [quarticBump, max_eq_right (sub_pos.mpr hsq).le]
    have hpoly : HasDerivAt (fun y : ℝ ↦ (ρ ^ 2 - (y - c) ^ 2) ^ 2)
        (-4 * (s - c) * (ρ ^ 2 - (s - c) ^ 2)) s := by
      have h1 : HasDerivAt (fun y : ℝ ↦ y - c) 1 s := (hasDerivAt_id s).sub_const c
      have h2 : HasDerivAt (fun y : ℝ ↦ (y - c) ^ 2) (2 * (s - c)) s := by
        simpa using h1.fun_pow 2
      have h3 : HasDerivAt (fun y : ℝ ↦ ρ ^ 2 - (y - c) ^ 2) (-(2 * (s - c))) s := by
        simpa using (hasDerivAt_const s (ρ ^ 2)).fun_sub h2
      have h4 := h3.fun_pow 2
      convert h4 using 1; ring
    have hsq : (s - c) ^ 2 < ρ ^ 2 := by
      rw [← sq_abs (s - c)]
      exact sq_lt_sq' (by linarith [abs_nonneg (s - c)]) hlt
    have hderiv_eq : quarticBumpDeriv c ρ s = -4 * (s - c) * (ρ ^ 2 - (s - c) ^ 2) := by
      simp [quarticBumpDeriv, max_eq_right (sub_pos.mpr hsq).le]
    rw [hderiv_eq]
    exact hpoly.congr_of_eventuallyEq hev
  · have hval0 : quarticBump c ρ s = 0 := quarticBump_eq_zero_of_le hρ heq.ge
    have hd0 : quarticBumpDeriv c ρ s = 0 := by
      have hsq : (s - c) ^ 2 = ρ ^ 2 := by rw [← sq_abs (s - c), heq]
      simp [quarticBumpDeriv, hsq]
    rw [hd0, hasDerivAt_iff_tendsto]
    simp only [hval0, sub_zero, smul_zero]
    refine squeeze_zero (fun y ↦ by positivity) (fun y ↦ ?_)
      (by simpa using (tendsto_norm_sub_self s).const_mul ((2 * ρ) ^ 2))
    by_cases hy : |y - c| < ρ
    · have hsq : (y - c) ^ 2 < ρ ^ 2 := by
        rw [← sq_abs (y - c)]
        exact sq_lt_sq' (by linarith [abs_nonneg (y - c)]) hy
      have hdiff_le : ρ - |y - c| ≤ ‖y - s‖ := by
        rw [← heq, Real.norm_eq_abs]
        have htri := abs_sub_abs_le_abs_sub (s - c) (y - c)
        have hsub : (s - c) - (y - c) = -(y - s) := by ring
        rw [hsub, abs_neg] at htri
        exact htri
      have hprod_le : ρ ^ 2 - (y - c) ^ 2 ≤ 2 * ρ * ‖y - s‖ := by
        have hfac : ρ ^ 2 - (y - c) ^ 2 = (ρ - |y - c|) * (ρ + |y - c|) := by
          rw [← sq_abs (y - c)]; ring
        rw [hfac]
        have h1 : 0 ≤ ρ - |y - c| := sub_nonneg.mpr hy.le
        have h2 : ρ + |y - c| ≤ 2 * ρ := by linarith
        nlinarith
      have hnorm : ‖quarticBump c ρ y‖ ≤ (2 * ρ) ^ 2 * ‖y - s‖ ^ 2 := by
        rw [quarticBump, max_eq_right (sub_pos.mpr hsq).le, Real.norm_of_nonneg (sq_nonneg _)]
        have h0 : 0 ≤ ρ ^ 2 - (y - c) ^ 2 := (sub_pos.mpr hsq).le
        nlinarith
      by_cases hys : ‖y - s‖ = 0
      · rw [hys] at hnorm
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          norm_le_zero_iff] at hnorm
        simp only [hnorm, norm_zero, mul_zero]
        positivity
      · calc ‖y - s‖⁻¹ * ‖quarticBump c ρ y‖
            ≤ ‖y - s‖⁻¹ * ((2 * ρ) ^ 2 * ‖y - s‖ ^ 2) := by gcongr
          _ = (2 * ρ) ^ 2 * ‖y - s‖ := by field_simp [hys]
    · rw [quarticBump_eq_zero_of_le hρ (not_lt.mp hy), norm_zero, mul_zero]
      positivity
  · have hopen : IsOpen {y : ℝ | ρ < |y - c|} :=
      isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
    have hev : quarticBump c ρ =ᶠ[𝓝 s] 0 := by
      refine Filter.eventually_of_mem (hopen.mem_nhds hgt) fun y hy ↦ ?_
      exact quarticBump_eq_zero_of_le hρ hy.le
    have hd0 : quarticBumpDeriv c ρ s = 0 := by
      have hsq : ρ ^ 2 ≤ (s - c) ^ 2 := by
        rw [← sq_abs (s - c)]
        exact sq_le_sq' (by linarith [abs_nonneg (s - c)]) hgt.le
      simp [quarticBumpDeriv, max_eq_left (sub_nonpos.mpr hsq)]
    rw [hd0]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev

private lemma integral_pos_of_nonneg_of_continuousOn_of_pos_at {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [Measure.IsOpenPosMeasure μ] {K U : Set X} {g : X → ℝ}
    (hK_meas : MeasurableSet K) (hU_open : IsOpen U) (hUK : U ⊆ K)
    (hg_cont : ContinuousOn g K) (hg_int : IntegrableOn g K μ)
    (hg_nn : ∀ p ∈ K, 0 ≤ g p) {p₀ : X} (hp₀ : p₀ ∈ U) (hpos : 0 < g p₀) :
    0 < ∫ p in K, g p ∂μ := by
  have hnonneg : 0 ≤ ∫ p in K, g p ∂μ :=
    setIntegral_nonneg hK_meas hg_nn
  refine lt_of_le_of_ne hnonneg (Ne.symm fun hint0 ↦ ?_)
  have hae : g =ᵐ[μ.restrict K] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_mem hK_meas).mono hg_nn) hg_int).mp hint0
  have hcont_U : ContinuousOn g U := hg_cont.mono hUK
  have hlt_nhd : ∀ᶠ p in 𝓝 p₀, p ∈ U ∧ 0 < g p :=
    Filter.Eventually.and (IsOpen.mem_nhds hU_open hp₀)
      ((hcont_U.continuousAt (IsOpen.mem_nhds hU_open hp₀)).eventually (lt_mem_nhds hpos))
  rcases eventually_nhds_iff.mp hlt_nhd with ⟨W, hW_prop, hW_open, hp₀W⟩
  have hW_sub : W ⊆ K := fun p hp ↦ hUK (hW_prop p hp).1
  have hW_pos : 0 < μ.restrict K W := by
    rw [Measure.restrict_apply hW_open.measurableSet, Set.inter_eq_left.mpr hW_sub]
    exact hW_open.measure_pos μ ⟨p₀, hp₀W⟩
  have hW_zero : μ.restrict K W = 0 := by
    refine measure_mono_null (fun p hp ↦ ?_) hae
    exact ((hW_prop p hp).2).ne'
  exact hW_pos.ne' hW_zero

private lemma seq_box_interior_tendsto {a b : Vec3R} (hopen : ∀ i : Fin 3, a i < b i)
    {x : Vec3R} (hx : x ∈ Set.Icc a b) :
    let seq : ℕ → Vec3R := fun n i ↦
      (1 - 1 / ((n : ℝ) + 2)) * x i + (1 / ((n : ℝ) + 2)) * ((a i + b i) / 2)
    (∀ n : ℕ, seq n ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i))) ∧
      Tendsto seq atTop (𝓝 x) := by
  intro seq
  refine ⟨fun n i _ ↦ ?_, ?_⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hθ_pos : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hn_pos
    have hθ_lt : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one hn_pos]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hmid : a i < (a i + b i) / 2 ∧ (a i + b i) / 2 < b i :=
      ⟨by linarith [hopen i], by linarith [hopen i]⟩
    have hxa : a i ≤ x i := hx.1 i
    have hxb : x i ≤ b i := hx.2 i
    constructor <;> dsimp [seq] <;> nlinarith
  · rw [tendsto_pi_nhds]
    intro i
    have ht0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) =
          (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) ∘ fun a : ℕ ↦ a + 1 := by
        ext n
        dsimp [Function.comp]
        push_cast
        ring
      rw [heq]
      exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have ht1 : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) * x i +
        (1 / ((n : ℝ) + 2)) * ((a i + b i) / 2)) atTop
        (𝓝 ((1 - 0) * x i + 0 * ((a i + b i) / 2))) :=
      ((tendsto_const_nhds.sub ht0).mul tendsto_const_nhds).add (ht0.mul tendsto_const_nhds)
    simpa [seq] using ht1

private lemma box_eq_zero_of_interior {α : Type*} [TopologicalSpace α] [T2Space α] [Zero α]
    {a b : Vec3R} (hopen : ∀ i : Fin 3, a i < b i) {r : Vec3R → α}
    (hr : ContinuousOn r (Set.Icc a b))
    (hIoo : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), r x = 0) :
    ∀ x ∈ Set.Icc a b, r x = 0 := by
  intro x hx
  rcases seq_box_interior_tendsto hopen hx with ⟨hmem, htend⟩
  have hmem_Icc : ∀ n : ℕ,
      (fun i ↦ (1 - 1 / ((n : ℝ) + 2)) * x i + (1 / ((n : ℝ) + 2)) * ((a i + b i) / 2)) ∈
        Set.Icc a b := fun n ↦
    ⟨fun i ↦ (hmem n i (Set.mem_univ i)).1.le, fun i ↦ (hmem n i (Set.mem_univ i)).2.le⟩
  have ht_nhds : Tendsto (fun n : ℕ ↦ r (fun i ↦
      (1 - 1 / ((n : ℝ) + 2)) * x i + (1 / ((n : ℝ) + 2)) * ((a i + b i) / 2))) atTop (𝓝 (r x)) :=
    (hr.continuousWithinAt hx).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ htend (Filter.Eventually.of_forall hmem_Icc))
  have ht_zero : Tendsto (fun n : ℕ ↦ r (fun i ↦
      (1 - 1 / ((n : ℝ) + 2)) * x i + (1 / ((n : ℝ) + 2)) * ((a i + b i) / 2))) atTop (𝓝 0) := by
    simp_rw [fun n ↦ hIoo _ (hmem n)]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique ht_nhds ht_zero

/-- Fundamental lemma of the calculus of variations on a non-degenerate 3D box $[a, b]$ for
complex vector fields tested against real parts of Hermitian inner products. -/
theorem integral_box_re_hermitianDot_eq_zero_iff {a b : Vec3R}
    (hopen : ∀ i : Fin 3, a i < b i) {r : Vec3R → Vec3C}
    (hr : ContinuousOn r (Set.Icc a b)) :
    (∀ δ : Vec3R → Vec3C, ContinuousOn δ (Set.Icc a b) →
      (∀ i : Fin 3, ∀ x ∈ Set.Icc a b, (x i = a i ∨ x i = b i) → δ x = 0) →
      (∫ x in Set.Icc a b, Complex.re (hermitianDot (δ x) (r x))) = 0) ↔
    (∀ x ∈ Set.Icc a b, r x = 0) := by
  constructor
  · intro hδ
    let φ : Vec3R → ℝ := fun x ↦
      ((x 0 - a 0) * (b 0 - x 0)) * ((x 1 - a 1) * (b 1 - x 1)) * ((x 2 - a 2) * (b 2 - x 2))
    have hφ_cont : Continuous φ := by
      have hf : ∀ i : Fin 3, Continuous fun x : Vec3R ↦ (x i - a i) * (b i - x i) := fun i ↦
        ((continuous_apply i).sub continuous_const).mul
          (continuous_const.sub (continuous_apply i))
      exact ((hf 0).mul (hf 1)).mul (hf 2)
    have hφ_nn : ∀ x ∈ Set.Icc a b, 0 ≤ φ x := fun x hx ↦
      mul_nonneg (mul_nonneg
        (mul_nonneg (sub_nonneg.mpr (hx.1 0)) (sub_nonneg.mpr (hx.2 0)))
        (mul_nonneg (sub_nonneg.mpr (hx.1 1)) (sub_nonneg.mpr (hx.2 1))))
        (mul_nonneg (sub_nonneg.mpr (hx.1 2)) (sub_nonneg.mpr (hx.2 2)))
    have hφ_pos : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), 0 < φ x := fun x hx ↦
      mul_pos (mul_pos
        (mul_pos (sub_pos.mpr (hx 0 (Set.mem_univ 0)).1) (sub_pos.mpr (hx 0 (Set.mem_univ 0)).2))
        (mul_pos (sub_pos.mpr (hx 1 (Set.mem_univ 1)).1) (sub_pos.mpr (hx 1 (Set.mem_univ 1)).2)))
        (mul_pos (sub_pos.mpr (hx 2 (Set.mem_univ 2)).1) (sub_pos.mpr (hx 2 (Set.mem_univ 2)).2))
    have hφ_bdy : ∀ i : Fin 3, ∀ x ∈ Set.Icc a b, (x i = a i ∨ x i = b i) → φ x = 0 := by
      intro i x _ hxb
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hxb <;>
        rcases hxb with h | h <;> simp [φ, h]
    let δ₀ : Vec3R → Vec3C := fun x ↦ φ x • r x
    have hδ₀_cont : ContinuousOn δ₀ (Set.Icc a b) := hφ_cont.continuousOn.smul hr
    have hδ₀_bdy : ∀ i : Fin 3, ∀ x ∈ Set.Icc a b, (x i = a i ∨ x i = b i) → δ₀ x = 0 := by
      intro i x hx hxb; simp [δ₀, hφ_bdy i x hx hxb]
    have hint0 := hδ δ₀ hδ₀_cont hδ₀_bdy
    have h_eq : ∀ x ∈ Set.Icc a b,
        Complex.re (hermitianDot (δ₀ x) (r x)) = φ x * complexVecNormSq (r x) := fun x _ ↦ by
      dsimp [δ₀]
      rw [real_smul_vec3C, hermitianDot_smul_left, Complex.star_def, Complex.conj_ofReal,
        hermitianDot_self, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hnn : ∀ x ∈ Set.Icc a b, 0 ≤ Complex.re (hermitianDot (δ₀ x) (r x)) := fun x hx ↦ by
      rw [h_eq x hx]; exact mul_nonneg (hφ_nn x hx) (complexVecNormSq_nonneg (r x))
    have hcont_re : ContinuousOn (fun x ↦ Complex.re (hermitianDot (δ₀ x) (r x))) (Set.Icc a b) :=
      Complex.continuous_re.comp_continuousOn (continuousOn_hermitianDot hδ₀_cont hr)
    let U : Set Vec3R := Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i))
    have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
    have hU_sub : U ⊆ Set.Icc a b := fun y hy ↦
      ⟨fun i ↦ (hy i (Set.mem_univ i)).1.le, fun i ↦ (hy i (Set.mem_univ i)).2.le⟩
    have hIoo : ∀ x ∈ U, r x = 0 := fun x hx ↦ by
      by_contra hne
      have hrnorm : 0 < complexVecNormSq (r x) :=
        lt_of_le_of_ne (complexVecNormSq_nonneg _)
          (Ne.symm (mt (complexVecNormSq_eq_zero_iff (r x)).mp hne))
      have hpos : 0 < Complex.re (hermitianDot (δ₀ x) (r x)) := by
        rw [h_eq x (hU_sub hx)]; exact mul_pos (hφ_pos x hx) hrnorm
      exact (integral_pos_of_nonneg_of_continuousOn_of_pos_at measurableSet_Icc hU_open hU_sub
        hcont_re hcont_re.integrableOn_Icc hnn hx hpos).ne' hint0
    exact box_eq_zero_of_interior hopen hr hIoo
  · intro hr0 δ _ _
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    simp [hr0 x hx]

/-- Fundamental lemma of the calculus of variations on a non-degenerate 3D box $[a, b]$ for real
3D vector fields. -/
theorem integral_box_dotProduct_eq_zero_iff {a b : Vec3R}
    (hopen : ∀ i : Fin 3, a i < b i) {r : Vec3R → Vec3R}
    (hr : ContinuousOn r (Set.Icc a b)) :
    (∀ δ : Vec3R → Vec3R, ContinuousOn δ (Set.Icc a b) →
      (∀ i : Fin 3, ∀ x ∈ Set.Icc a b, (x i = a i ∨ x i = b i) → δ x = 0) →
      (∫ x in Set.Icc a b, r x ⬝ᵥ δ x) = 0) ↔
    (∀ x ∈ Set.Icc a b, r x = 0) := by
  constructor
  · intro hδ
    let φ : Vec3R → ℝ := fun x ↦
      ((x 0 - a 0) * (b 0 - x 0)) * ((x 1 - a 1) * (b 1 - x 1)) * ((x 2 - a 2) * (b 2 - x 2))
    have hφ_cont : Continuous φ := by
      have hf : ∀ i : Fin 3, Continuous fun x : Vec3R ↦ (x i - a i) * (b i - x i) := fun i ↦
        ((continuous_apply i).sub continuous_const).mul
          (continuous_const.sub (continuous_apply i))
      exact ((hf 0).mul (hf 1)).mul (hf 2)
    have hφ_nn : ∀ x ∈ Set.Icc a b, 0 ≤ φ x := fun x hx ↦
      mul_nonneg (mul_nonneg
        (mul_nonneg (sub_nonneg.mpr (hx.1 0)) (sub_nonneg.mpr (hx.2 0)))
        (mul_nonneg (sub_nonneg.mpr (hx.1 1)) (sub_nonneg.mpr (hx.2 1))))
        (mul_nonneg (sub_nonneg.mpr (hx.1 2)) (sub_nonneg.mpr (hx.2 2)))
    have hφ_pos : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), 0 < φ x := fun x hx ↦
      mul_pos (mul_pos
        (mul_pos (sub_pos.mpr (hx 0 (Set.mem_univ 0)).1) (sub_pos.mpr (hx 0 (Set.mem_univ 0)).2))
        (mul_pos (sub_pos.mpr (hx 1 (Set.mem_univ 1)).1) (sub_pos.mpr (hx 1 (Set.mem_univ 1)).2)))
        (mul_pos (sub_pos.mpr (hx 2 (Set.mem_univ 2)).1) (sub_pos.mpr (hx 2 (Set.mem_univ 2)).2))
    have hφ_bdy : ∀ i : Fin 3, ∀ x ∈ Set.Icc a b, (x i = a i ∨ x i = b i) → φ x = 0 := by
      intro i x _ hxb
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hxb <;>
        rcases hxb with h | h <;> simp [φ, h]
    let δ₀ : Vec3R → Vec3R := fun x ↦ φ x • r x
    have hδ₀_cont : ContinuousOn δ₀ (Set.Icc a b) := hφ_cont.continuousOn.smul hr
    have hδ₀_bdy : ∀ i : Fin 3, ∀ x ∈ Set.Icc a b, (x i = a i ∨ x i = b i) → δ₀ x = 0 := by
      intro i x hx hxb; simp [δ₀, hφ_bdy i x hx hxb]
    have hint0 := hδ δ₀ hδ₀_cont hδ₀_bdy
    have h_eq : ∀ x ∈ Set.Icc a b, r x ⬝ᵥ δ₀ x = φ x * normSqR (r x) := fun x _ ↦ by
      dsimp [δ₀]; rw [dotProduct_smul, smul_eq_mul, normSqR_def]
    have hnn : ∀ x ∈ Set.Icc a b, 0 ≤ r x ⬝ᵥ δ₀ x := fun x hx ↦ by
      rw [h_eq x hx]; exact mul_nonneg (hφ_nn x hx) (normSqR_nonneg (r x))
    have hcont : ContinuousOn (fun x ↦ r x ⬝ᵥ δ₀ x) (Set.Icc a b) :=
      continuousOn_dotProductR hr hδ₀_cont
    let U : Set Vec3R := Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i))
    have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
    have hU_sub : U ⊆ Set.Icc a b := fun y hy ↦
      ⟨fun i ↦ (hy i (Set.mem_univ i)).1.le, fun i ↦ (hy i (Set.mem_univ i)).2.le⟩
    have hIoo : ∀ x ∈ U, r x = 0 := fun x hx ↦ by
      by_contra hne
      have hpos : 0 < r x ⬝ᵥ δ₀ x := by
        rw [h_eq x (hU_sub hx)]; exact mul_pos (hφ_pos x hx) (normSqR_pos hne)
      exact (integral_pos_of_nonneg_of_continuousOn_of_pos_at measurableSet_Icc hU_open hU_sub
        hcont hcont.integrableOn_Icc hnn hx hpos).ne' hint0
    exact box_eq_zero_of_interior hopen hr hIoo
  · intro hr0 δ _ _
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    simp [hr0 x hx]

private def bumpBoxTime (p₀ : Vec3R × ℝ) (ρ : ℝ) (v : Vec3R) (x : Vec3R) (t : ℝ) : Vec3R :=
  (quarticBump (p₀.1 0) ρ (x 0) * quarticBump (p₀.1 1) ρ (x 1) *
    quarticBump (p₀.1 2) ρ (x 2) * quarticBump p₀.2 ρ t) • v

private lemma bumpBoxTime_isBoxTimeC1 (a b : Vec3R) (T_max : ℝ) (p₀ : Vec3R × ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (v : Vec3R) : IsBoxTimeC1 a b T_max (bumpBoxTime p₀ ρ v) := by
  let ψx : Vec3R → ℝ := fun x ↦
    quarticBump (p₀.1 0) ρ (x 0) * quarticBump (p₀.1 1) ρ (x 1) * quarticBump (p₀.1 2) ρ (x 2)
  have hψx_cont : Continuous ψx :=
    (((continuous_quarticBump _ _).comp (continuous_apply 0)).mul
      ((continuous_quarticBump _ _).comp (continuous_apply 1))).mul
      ((continuous_quarticBump _ _).comp (continuous_apply 2))
  have hψt_cont : Continuous (quarticBump p₀.2 ρ) := continuous_quarticBump _ _
  have hc_diff : ∀ (j : Fin 3) (x : Vec3R),
      HasFDerivAt (fun y : Vec3R ↦ quarticBump (p₀.1 j) ρ (y j))
        (quarticBumpDeriv (p₀.1 j) ρ (x j) •
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) j) x := fun j x ↦ by
    have hp : HasFDerivAt (fun y : Vec3R ↦ y j)
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) j) x :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) j).hasFDerivAt
    exact (hasDerivAt_quarticBump hρ (x j)).comp_hasFDerivAt x hp
  have hψx_fderiv : ∀ x : Vec3R,
      HasFDerivAt ψx
        ((quarticBump (p₀.1 0) ρ (x 0) * quarticBump (p₀.1 1) ρ (x 1)) •
            (quarticBumpDeriv (p₀.1 2) ρ (x 2) •
              ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 2) +
          quarticBump (p₀.1 2) ρ (x 2) •
            (quarticBump (p₀.1 0) ρ (x 0) •
              (quarticBumpDeriv (p₀.1 1) ρ (x 1) •
                ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 1) +
            quarticBump (p₀.1 1) ρ (x 1) •
              (quarticBumpDeriv (p₀.1 0) ρ (x 0) •
                ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 0))) x :=
    fun x ↦ ((hc_diff 0 x).mul (hc_diff 1 x)).mul (hc_diff 2 x)
  have hψx_pderiv : ∀ (i : Fin 3) (x : Vec3R),
      partialDerivC i ψx x =
        if i = 0 then quarticBumpDeriv (p₀.1 0) ρ (x 0) * quarticBump (p₀.1 1) ρ (x 1) *
            quarticBump (p₀.1 2) ρ (x 2)
        else if i = 1 then quarticBump (p₀.1 0) ρ (x 0) * quarticBumpDeriv (p₀.1 1) ρ (x 1) *
            quarticBump (p₀.1 2) ρ (x 2)
        else quarticBump (p₀.1 0) ρ (x 0) * quarticBump (p₀.1 1) ρ (x 1) *
            quarticBumpDeriv (p₀.1 2) ρ (x 2) := fun i x ↦ by
    rw [partialDerivC_def, (hψx_fderiv x).fderiv]
    fin_cases i <;> simp [stdBasisR_apply] <;> ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ((hψx_cont.comp continuous_fst).mul
      (hψt_cont.comp continuous_snd)).continuousOn.smul continuousOn_const
  · intro t _ x _
    refine differentiableAt_pi.mpr fun j ↦ ?_
    exact (((hψx_fderiv x).differentiableAt.mul_const (quarticBump p₀.2 ρ t)).mul_const (v j))
  · have hpd : ∀ (i j : Fin 3), Continuous fun p : Vec3R × ℝ ↦
        partialDerivC i (fun y ↦ bumpBoxTime p₀ ρ v y p.2 j) p.1 := fun i j ↦ by
      have heq : (fun p : Vec3R × ℝ ↦ partialDerivC i (fun y ↦ bumpBoxTime p₀ ρ v y p.2 j) p.1) =
          fun p ↦ (quarticBump p₀.2 ρ p.2 * v j) * partialDerivC i ψx p.1 := by
        ext p
        have hfun : (fun y ↦ bumpBoxTime p₀ ρ v y p.2 j) =
            fun y ↦ (quarticBump p₀.2 ρ p.2 * v j) * ψx y := by
          ext y; simp [bumpBoxTime]; ring
        rw [hfun]
        exact partialDerivC_smul_real (quarticBump p₀.2 ρ p.2 * v j) ψx p.1 i
      rw [heq]
      refine ((hψt_cont.comp continuous_snd).mul continuous_const).mul ?_
      have hpc : Continuous fun x : Vec3R ↦ partialDerivC i ψx x := by
        simp_rw [hψx_pderiv i]
        fin_cases i
        · exact (((continuous_quarticBumpDeriv _ _).comp (continuous_apply 0)).mul
            ((continuous_quarticBump _ _).comp (continuous_apply 1))).mul
            ((continuous_quarticBump _ _).comp (continuous_apply 2))
        · exact (((continuous_quarticBump _ _).comp (continuous_apply 0)).mul
            ((continuous_quarticBumpDeriv _ _).comp (continuous_apply 1))).mul
            ((continuous_quarticBump _ _).comp (continuous_apply 2))
        · exact (((continuous_quarticBump _ _).comp (continuous_apply 0)).mul
            ((continuous_quarticBump _ _).comp (continuous_apply 1))).mul
            ((continuous_quarticBumpDeriv _ _).comp (continuous_apply 2))
      exact hpc.comp continuous_fst
    exact (continuous_pi fun j ↦ by
      fin_cases j <;> exact (hpd _ _).sub (hpd _ _)).continuousOn
  · intro x _ t _
    exact differentiableAt_pi.mpr fun j ↦
      (((hasDerivAt_quarticBump hρ t).differentiableAt.const_mul (ψx x)).mul_const (v j))
  · have heq : (fun p : Vec3R × ℝ ↦ deriv (bumpBoxTime p₀ ρ v p.1) p.2) =
        fun p ↦ (ψx p.1 * quarticBumpDeriv p₀.2 ρ p.2) • v := by
      ext p j
      have hdt : HasDerivAt (bumpBoxTime p₀ ρ v p.1)
          ((ψx p.1 * quarticBumpDeriv p₀.2 ρ p.2) • v) p.2 :=
        ((hasDerivAt_quarticBump hρ p.2).const_mul (ψx p.1)).smul_const v
      rw [hdt.deriv]
    rw [heq]
    exact ((hψx_cont.comp continuous_fst).mul
      ((continuous_quarticBumpDeriv _ _).comp continuous_snd)).continuousOn.smul
      continuousOn_const

/-- Fundamental lemma of the calculus of variations on a non-degenerate space-time box
$[a, b] \times [0, T_{\max}]$ for real 3D vector fields tested against space-time $C^1$
variations vanishing on the spatial boundary and at $t = 0, T_{\max}$. -/
theorem integral_box_time_dotProduct_eq_zero_iff {a b : Vec3R} {T_max : ℝ}
    (hopen : ∀ i : Fin 3, a i < b i) (hT : 0 < T_max) {r : Vec3R → ℝ → Vec3R}
    (hr : ContinuousOn (fun p : Vec3R × ℝ ↦ r p.1 p.2) (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max)) :
    (∀ δ : Vec3R → ℝ → Vec3R, IsBoxTimeC1 a b T_max δ →
      (∀ t ∈ Set.Icc (0 : ℝ) T_max, ∀ i : Fin 3, ∀ x ∈ Set.Icc a b,
        (x i = a i ∨ x i = b i) → δ x t = 0) →
      (∀ x ∈ Set.Icc a b, δ x 0 = 0) →
      (∀ x ∈ Set.Icc a b, δ x T_max = 0) →
      (∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max, r p.1 p.2 ⬝ᵥ δ p.1 p.2) = 0) ↔
    (∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc (0 : ℝ) T_max, r x t = 0) := by
  let K : Set (Vec3R × ℝ) := Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max
  let U : Set (Vec3R × ℝ) := Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)) ×ˢ Set.Ioo (0 : ℝ) T_max
  have hK_meas : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hU_open : IsOpen U := (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).prod isOpen_Ioo
  have hU_sub : U ⊆ K := fun p hp ↦
    ⟨⟨fun i ↦ (hp.1 i (Set.mem_univ i)).1.le, fun i ↦ (hp.1 i (Set.mem_univ i)).2.le⟩,
      ⟨hp.2.1.le, hp.2.2.le⟩⟩
  constructor
  · intro hδ
    have hIoo : ∀ p ∈ U, r p.1 p.2 = 0 := by
      intro p₀ hp₀
      by_contra hne
      let v : Vec3R := r p₀.1 p₀.2
      have hv_pos : 0 < r p₀.1 p₀.2 ⬝ᵥ v := by
        simpa [v, normSqR_def] using normSqR_pos hne
      have hrv_cont : ContinuousOn (fun p : Vec3R × ℝ ↦ r p.1 p.2 ⬝ᵥ v) U :=
        (continuousOn_dotProductR hr continuousOn_const).mono hU_sub
      have hnhd : ∀ᶠ p in 𝓝 p₀, p ∈ U ∧ 0 < r p.1 p.2 ⬝ᵥ v :=
        Filter.Eventually.and (IsOpen.mem_nhds hU_open hp₀)
          ((hrv_cont.continuousAt (IsOpen.mem_nhds hU_open hp₀)).eventually (lt_mem_nhds hv_pos))
      rw [Metric.eventually_nhds_iff] at hnhd
      rcases hnhd with ⟨ε₀, hε₀, hball⟩
      let m_x : ℝ := min (min (min (p₀.1 0 - a 0) (b 0 - p₀.1 0))
        (min (p₀.1 1 - a 1) (b 1 - p₀.1 1))) (min (p₀.1 2 - a 2) (b 2 - p₀.1 2))
      let m_t : ℝ := min p₀.2 (T_max - p₀.2)
      let ρ : ℝ := min (min m_x m_t) (ε₀ / 2)
      have hm_x_pos : 0 < m_x := by
        have h0 := hp₀.1 0 (Set.mem_univ 0)
        have h1 := hp₀.1 1 (Set.mem_univ 1)
        have h2 := hp₀.1 2 (Set.mem_univ 2)
        exact lt_min (lt_min (lt_min (sub_pos.mpr h0.1) (sub_pos.mpr h0.2))
          (lt_min (sub_pos.mpr h1.1) (sub_pos.mpr h1.2)))
          (lt_min (sub_pos.mpr h2.1) (sub_pos.mpr h2.2))
      have hm_t_pos : 0 < m_t := lt_min hp₀.2.1 (sub_pos.mpr hp₀.2.2)
      have hρ_pos : 0 < ρ := lt_min (lt_min hm_x_pos hm_t_pos) (half_pos hε₀)
      have hρ_le_x : ∀ i : Fin 3, ρ ≤ p₀.1 i - a i ∧ ρ ≤ b i - p₀.1 i := fun i ↦ by
        have hm : ρ ≤ m_x := (min_le_left _ _).trans (min_le_left _ _)
        fin_cases i
        · exact ⟨hm.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
            hm.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))⟩
        · exact ⟨hm.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
            hm.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
        · exact ⟨hm.trans ((min_le_right _ _).trans (min_le_left _ _)),
            hm.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
      have hρ_le_t0 : ρ ≤ p₀.2 :=
        (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have hρ_le_tT : ρ ≤ T_max - p₀.2 :=
        (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have hρ_lt_ε : ρ < ε₀ := (min_le_right _ _).trans_lt (half_lt_self hε₀)
      have hδ₀_bdy : ∀ t ∈ Set.Icc (0 : ℝ) T_max, ∀ i : Fin 3, ∀ x ∈ Set.Icc a b,
          (x i = a i ∨ x i = b i) → bumpBoxTime p₀ ρ v x t = 0 := by
        intro t _ i x _ hxb
        have hle : ρ ≤ |x i - p₀.1 i| := by
          rcases hxb with hxa | hxb
          · rw [hxa, abs_sub_comm, abs_of_nonneg (by linarith [(hρ_le_x i).1])]
            exact (hρ_le_x i).1
          · rw [hxb, abs_of_nonneg (by linarith [(hρ_le_x i).2])]
            exact (hρ_le_x i).2
        have hq0 : quarticBump (p₀.1 i) ρ (x i) = 0 := quarticBump_eq_zero_of_le hρ_pos hle
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hq0 <;>
          simp [bumpBoxTime, hq0]
      have hδ₀_0 : ∀ x ∈ Set.Icc a b, bumpBoxTime p₀ ρ v x 0 = 0 := fun x _ ↦ by
        have hle : ρ ≤ |0 - p₀.2| := by
          rw [zero_sub, abs_neg, abs_of_nonneg (by linarith)]; exact hρ_le_t0
        simp [bumpBoxTime, quarticBump_eq_zero_of_le hρ_pos hle]
      have hδ₀_T : ∀ x ∈ Set.Icc a b, bumpBoxTime p₀ ρ v x T_max = 0 := fun x _ ↦ by
        have hle : ρ ≤ |T_max - p₀.2| := by
          rw [abs_of_nonneg (by linarith)]; exact hρ_le_tT
        simp [bumpBoxTime, quarticBump_eq_zero_of_le hρ_pos hle]
      have hint0 := hδ (bumpBoxTime p₀ ρ v)
        (bumpBoxTime_isBoxTimeC1 a b T_max p₀ hρ_pos v) hδ₀_bdy hδ₀_0 hδ₀_T
      have hnn : ∀ p ∈ K, 0 ≤ r p.1 p.2 ⬝ᵥ bumpBoxTime p₀ ρ v p.1 p.2 := fun p _ ↦ by
        dsimp [bumpBoxTime]
        rw [dotProduct_smul, smul_eq_mul]
        by_cases hin : (∀ i : Fin 3, |p.1 i - p₀.1 i| < ρ) ∧ |p.2 - p₀.2| < ρ
        · have hdist : dist p p₀ < ε₀ := by
            rw [Prod.dist_eq, max_lt_iff]
            refine ⟨?_, ?_⟩
            · rw [dist_pi_lt_iff hε₀]
              intro i
              rw [Real.dist_eq]
              exact (hin.1 i).trans hρ_lt_ε
            · rw [Real.dist_eq]
              exact hin.2.trans hρ_lt_ε
          have hpos_rv : 0 < r p.1 p.2 ⬝ᵥ v := (hball hdist).2
          have hψ_nn : 0 ≤ quarticBump (p₀.1 0) ρ (p.1 0) * quarticBump (p₀.1 1) ρ (p.1 1) *
              quarticBump (p₀.1 2) ρ (p.1 2) * quarticBump p₀.2 ρ p.2 :=
            mul_nonneg (mul_nonneg (mul_nonneg (quarticBump_nonneg _ _ _)
              (quarticBump_nonneg _ _ _)) (quarticBump_nonneg _ _ _)) (quarticBump_nonneg _ _ _)
          exact mul_nonneg hψ_nn hpos_rv.le
        · have hzero : quarticBump (p₀.1 0) ρ (p.1 0) * quarticBump (p₀.1 1) ρ (p.1 1) *
              quarticBump (p₀.1 2) ρ (p.1 2) * quarticBump p₀.2 ρ p.2 = 0 := by
            by_cases h1 : ∀ i : Fin 3, |p.1 i - p₀.1 i| < ρ
            · have h2 : ρ ≤ |p.2 - p₀.2| := not_lt.mp fun h ↦ hin ⟨h1, h⟩
              simp [quarticBump_eq_zero_of_le hρ_pos h2]
            · push Not at h1
              rcases h1 with ⟨i, hi⟩
              have hq0 := quarticBump_eq_zero_of_le hρ_pos hi
              fin_cases i <;>
                simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hq0 <;>
                simp [hq0]
          rw [hzero, zero_mul]
      have hpos_at : 0 < r p₀.1 p₀.2 ⬝ᵥ bumpBoxTime p₀ ρ v p₀.1 p₀.2 := by
        dsimp [bumpBoxTime]
        rw [dotProduct_smul, smul_eq_mul]
        have hq : ∀ c : ℝ, 0 < quarticBump c ρ c := fun c ↦
          quarticBump_pos hρ_pos (by simp [hρ_pos])
        exact mul_pos (mul_pos (mul_pos (mul_pos (hq _) (hq _)) (hq _)) (hq _)) hv_pos
      have hcont_g : ContinuousOn (fun p : Vec3R × ℝ ↦ r p.1 p.2 ⬝ᵥ bumpBoxTime p₀ ρ v p.1 p.2) K :=
        continuousOn_dotProductR hr
          (bumpBoxTime_isBoxTimeC1 a b T_max p₀ hρ_pos v).1
      exact (integral_pos_of_nonneg_of_continuousOn_of_pos_at hK_meas hU_open hU_sub
        hcont_g (hcont_g.integrableOn_compact hK_comp) hnn hp₀ hpos_at).ne' hint0
    intro x hx t ht
    rcases seq_box_interior_tendsto hopen hx with ⟨hmem_x, htend_x⟩
    rcases seq_box_interior_tendsto (a := fun _ ↦ 0) (b := fun _ ↦ T_max) (fun _ ↦ hT)
      (x := fun _ ↦ t) ⟨fun _ ↦ ht.1, fun _ ↦ ht.2⟩ with ⟨hmem_t, htend_t⟩
    have ht_seq : ∀ n : ℕ, (1 - 1 / ((n : ℝ) + 2)) * t + (1 / ((n : ℝ) + 2)) * (T_max / 2) ∈
        Set.Ioo (0 : ℝ) T_max := fun n ↦ by
      simpa using hmem_t n 0 (Set.mem_univ 0)
    have ht_tend : Tendsto (fun n : ℕ ↦
        (1 - 1 / ((n : ℝ) + 2)) * t + (1 / ((n : ℝ) + 2)) * (T_max / 2)) atTop (𝓝 t) := by
      have h0 := (tendsto_pi_nhds.mp htend_t) 0
      simpa using h0
    let seqP : ℕ → Vec3R × ℝ := fun n ↦
      ((fun i ↦ (1 - 1 / ((n : ℝ) + 2)) * x i + (1 / ((n : ℝ) + 2)) * ((a i + b i) / 2)),
       (1 - 1 / ((n : ℝ) + 2)) * t + (1 / ((n : ℝ) + 2)) * (T_max / 2))
    have hseq_U : ∀ n : ℕ, seqP n ∈ U := fun n ↦ ⟨hmem_x n, ht_seq n⟩
    have hseq_K : ∀ n : ℕ, seqP n ∈ K := fun n ↦ hU_sub (hseq_U n)
    have hseq_tend : Tendsto seqP atTop (𝓝 (x, t)) := htend_x.prodMk_nhds ht_tend
    have h_nhds : Tendsto (fun n : ℕ ↦ r (seqP n).1 (seqP n).2) atTop (𝓝 (r x t)) :=
      (hr.continuousWithinAt ⟨hx, ht⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
          (Filter.Eventually.of_forall hseq_K))
    have h_zero : Tendsto (fun n : ℕ ↦ r (seqP n).1 (seqP n).2) atTop (𝓝 0) := by
      simp_rw [fun n ↦ hIoo (seqP n) (hseq_U n)]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique h_nhds h_zero
  · intro hr0 δ _ _ _ _
    refine setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ ?_
    simp [hr0 p.1 hp.1 p.2 hp.2]

end VariationalLemmas

/-! ### Time-Domain Lagrangian Functional and Frequency-Domain Stationarity -/

section TimeDomainLagrangianDefs

/-- Weighted electric adjoint residual
$R^\dagger \mathbf{W}_1^\dagger \mathbf{W}_1 (E^{\mathrm{obs}} - R E)$ from `\label{eq:lambda1}`
(line 644). -/
noncomputable def electricAdjointResidual {Rec : Type*} [Fintype Rec]
    (a b : Vec3R) (χ : Rec → Vec3R → ℝ) (W₁ : Rec → Mat3C)
    (E_obs : Rec → Vec3C) (E : Vec3R → Vec3C) : Vec3R → Vec3C :=
  spatialSensorOpAdjoint χ fun r ↦
    (W₁ r)ᴴ *ᵥ (W₁ r *ᵥ (E_obs r - spatialSensorOp a b χ E r))

theorem electricAdjointResidual_def {Rec : Type*} [Fintype Rec]
    (a b : Vec3R) (χ : Rec → Vec3R → ℝ) (W₁ : Rec → Mat3C)
    (E_obs : Rec → Vec3C) (E : Vec3R → Vec3C) :
    electricAdjointResidual a b χ W₁ E_obs E =
      spatialSensorOpAdjoint χ fun r ↦
        (W₁ r)ᴴ *ᵥ (W₁ r *ᵥ (E_obs r - spatialSensorOp a b χ E r)) := rfl

/-- Weighted magnetic adjoint residual
$R^\dagger \mathbf{W}_2^\dagger \mathbf{W}_2 (H^{\mathrm{obs}} - R H)$ from `\label{eq:lambda2}`
(line 647). -/
noncomputable def magneticAdjointResidual {Rec : Type*} [Fintype Rec]
    (a b : Vec3R) (χ : Rec → Vec3R → ℝ) (W₂ : Rec → Mat3C)
    (H_obs : Rec → Vec3C) (H : Vec3R → Vec3C) : Vec3R → Vec3C :=
  spatialSensorOpAdjoint χ fun r ↦
    (W₂ r)ᴴ *ᵥ (W₂ r *ᵥ (H_obs r - spatialSensorOp a b χ H r))

theorem magneticAdjointResidual_def {Rec : Type*} [Fintype Rec]
    (a b : Vec3R) (χ : Rec → Vec3R → ℝ) (W₂ : Rec → Mat3C)
    (H_obs : Rec → Vec3C) (H : Vec3R → Vec3C) :
    magneticAdjointResidual a b χ W₂ H_obs H =
      spatialSensorOpAdjoint χ fun r ↦
        (W₂ r)ᴴ *ᵥ (W₂ r *ᵥ (H_obs r - spatialSensorOp a b χ H r)) := rfl

/-- Full space-frequency-time constrained Lagrangian functional $\mathcal{L}$ of Appendix A
(lines 626–636) evaluated directly on the medium tensors, sources, frequency-domain fields, real
time-domain fields (embedded into $\mathbb{C}^3$ via `realToComplexVec` inside the DTFT), and
frequency/time Lagrange multipliers. -/
noncomputable def timeDomainLagrangian {Src Rec : Type*} [Fintype Src] [Fintype Rec] {N_ω : ℕ}
    (a b : Vec3R) (T_max ω₀ : ℝ) (ω : Fin N_ω → ℝ)
    (ε μ : Vec3R → Mat3R) (χ : Rec → Vec3R → ℝ)
    (W₁ W₂ : Fin N_ω → Rec → Mat3C)
    (E_obs H_obs : Src → Fin N_ω → Rec → Vec3C)
    (J' M' : Src → Vec3R → ℝ → Vec3R)
    (E H : Src → Fin N_ω → Vec3R → Vec3C)
    (E' H' : Src → Vec3R → ℝ → Vec3R)
    (lambda₁ lambda₂ : Src → Fin N_ω → Vec3R → Vec3C)
    (E_adj' H_adj' : Src → Vec3R → ℝ → Vec3R) : ℝ :=
  ((1 / 2 : ℝ) * ∑ s : Src, ∑ k : Fin N_ω, ∑ r : Rec,
      (complexVecNormSq (W₁ k r *ᵥ (E_obs s k r - spatialSensorOp a b χ (E s k) r)) +
        complexVecNormSq (W₂ k r *ᵥ (H_obs s k r - spatialSensorOp a b χ (H s k) r)))) +
    (∑ s : Src, ∑ k : Fin N_ω,
      Complex.re (∫ x in Set.Icc a b,
        hermitianDot (lambda₁ s k x)
          (E s k x - fictitiousWaveDTFT T_max ω₀ (ω k)
            (fun t ↦ realToComplexVec (E' s x t))))) +
    (∑ s : Src, ∑ k : Fin N_ω,
      Complex.re (∫ x in Set.Icc a b,
        hermitianDot (lambda₂ s k x)
          (H s k x - (mittetMagneticScale (ω k) ω₀)⁻¹ •
            fictitiousWaveDTFT T_max ω₀ (ω k) (fun t ↦ realToComplexVec (H' s x t))))) +
    (∑ s : Src, ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
      H_adj' s p.1 p.2 ⬝ᵥ
        (curl3DR (fun y ↦ E' s y p.2) p.1 + μ p.1 *ᵥ deriv (H' s p.1) p.2 - M' s p.1 p.2)) +
    (∑ s : Src, ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
      E_adj' s p.1 p.2 ⬝ᵥ
        (curl3DR (fun y ↦ H' s y p.2) p.1 - ε p.1 *ᵥ deriv (E' s p.1) p.2 - J' s p.1 p.2))

theorem timeDomainLagrangian_def {Src Rec : Type*} [Fintype Src] [Fintype Rec] {N_ω : ℕ}
    (a b : Vec3R) (T_max ω₀ : ℝ) (ω : Fin N_ω → ℝ)
    (ε μ : Vec3R → Mat3R) (χ : Rec → Vec3R → ℝ)
    (W₁ W₂ : Fin N_ω → Rec → Mat3C)
    (E_obs H_obs : Src → Fin N_ω → Rec → Vec3C)
    (J' M' : Src → Vec3R → ℝ → Vec3R)
    (E H : Src → Fin N_ω → Vec3R → Vec3C)
    (E' H' : Src → Vec3R → ℝ → Vec3R)
    (lambda₁ lambda₂ : Src → Fin N_ω → Vec3R → Vec3C)
    (E_adj' H_adj' : Src → Vec3R → ℝ → Vec3R) :
    timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H E' H'
        lambda₁ lambda₂ E_adj' H_adj' =
      ((1 / 2 : ℝ) * ∑ s : Src, ∑ k : Fin N_ω, ∑ r : Rec,
          (complexVecNormSq (W₁ k r *ᵥ (E_obs s k r - spatialSensorOp a b χ (E s k) r)) +
            complexVecNormSq (W₂ k r *ᵥ (H_obs s k r - spatialSensorOp a b χ (H s k) r)))) +
        (∑ s : Src, ∑ k : Fin N_ω,
          Complex.re (∫ x in Set.Icc a b,
            hermitianDot (lambda₁ s k x)
              (E s k x - fictitiousWaveDTFT T_max ω₀ (ω k)
                (fun t ↦ realToComplexVec (E' s x t))))) +
        (∑ s : Src, ∑ k : Fin N_ω,
          Complex.re (∫ x in Set.Icc a b,
            hermitianDot (lambda₂ s k x)
              (H s k x - (mittetMagneticScale (ω k) ω₀)⁻¹ •
                fictitiousWaveDTFT T_max ω₀ (ω k) (fun t ↦ realToComplexVec (H' s x t))))) +
        (∑ s : Src, ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
          H_adj' s p.1 p.2 ⬝ᵥ
            (curl3DR (fun y ↦ E' s y p.2) p.1 + μ p.1 *ᵥ deriv (H' s p.1) p.2 - M' s p.1 p.2)) +
        (∑ s : Src, ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
          E_adj' s p.1 p.2 ⬝ᵥ
            (curl3DR (fun y ↦ H' s y p.2) p.1 - ε p.1 *ᵥ deriv (E' s p.1) p.2 -
              J' s p.1 p.2)) := rfl

end TimeDomainLagrangianDefs

end Papers.arxiv_2211_16665
