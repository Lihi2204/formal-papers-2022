module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Østergaard, "Stabilizing Error
   Correction Codes for Controlling LTI Systems over Erasure Channels", arXiv:2201.05488 (v1),
   https://arxiv.org/abs/2201.05488. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.RatFunc.Degree
public import TauCeti.Analysis.Fourier.Hardy.Basic
public import TauCeti.Analysis.Fourier.Hardy.DiskFunction
public import TauCeti.Analysis.Fourier.Hardy.ReproducingKernel

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Discrete-Time LTI Feedback Systems and Hardy $\mathcal{H}_2$ Foundations

This module formalizes discrete-time rational linear time-invariant (LTI) plants and
encoder-decoder feedback loops, well-posedness, Schur (discrete-time) stability, the canonical
isometric embedding of discrete-time stable rational transfer functions into the boundary Hardy
Hilbert space $\mathcal{H}_2$, internal stability, linear Gaussian systems with additive channel
coding noise, the Szegő reproducing-kernel sensitivity lower bound for unstable poles, and a
concrete open-loop unstable plant witness.

## Main declarations

* `Papers.arxiv_2201_05488.delayOp`, `Papers.arxiv_2201_05488.Plant`,
  `Papers.arxiv_2201_05488.Plant.evalOutput`, `Papers.arxiv_2201_05488.Plant.evalSensor`,
  `Papers.arxiv_2201_05488.Controller`, `Papers.arxiv_2201_05488.sensitivity`,
  `Papers.arxiv_2201_05488.feedbackController`, `Papers.arxiv_2201_05488.IsWellPosed`,
  `Papers.arxiv_2201_05488.transferWFromD`, `Papers.arxiv_2201_05488.transferWFromQ`,
  `Papers.arxiv_2201_05488.transferVFromQ`, `Papers.arxiv_2201_05488.transferEFromD`,
  `Papers.arxiv_2201_05488.transferEFromQ`,
  `Papers.arxiv_2201_05488.closedLoop_equations_solve`,
  `Papers.arxiv_2201_05488.transferEFromD_eq_feedback`: rational LTI plant, feedback loop,
  closed-loop transfer functions, and controller elimination.
* `Papers.arxiv_2201_05488.IsProper`, `Papers.arxiv_2201_05488.IsDiscreteStable`,
  `Papers.arxiv_2201_05488.recipNum`, `Papers.arxiv_2201_05488.recipDenom`,
  `Papers.arxiv_2201_05488.toHardySpace`, `Papers.arxiv_2201_05488.diskFunction_toHardySpace`,
  `Papers.arxiv_2201_05488.norm_toHardySpace_add_one_sq`, `Papers.arxiv_2201_05488.h2NormSq`,
  `Papers.arxiv_2201_05488.h2NormSq_add_one_eq_four_add_h2NormSq_sub_one`: discrete-time Schur
  stability, canonical Hardy $\mathcal{H}_2$ embedding, and squared $\mathcal{H}_2$ norm.
* `Papers.arxiv_2201_05488.IsInternallyStable`, `Papers.arxiv_2201_05488.LinearGaussianSystem`,
  `Papers.arxiv_2201_05488.signalVar`, `Papers.arxiv_2201_05488.snr`,
  `Papers.arxiv_2201_05488.codingRate`, `Papers.arxiv_2201_05488.performance`,
  `Papers.arxiv_2201_05488.snr_eq`, `Papers.arxiv_2201_05488.signalVar_eq_of_snr_gt`,
  `Papers.arxiv_2201_05488.performance_eq_transferEFromD`: internal stability and linear
  Gaussian system quantities.
* `Papers.arxiv_2201_05488.h2NormSq_sub_one_ge_of_disk_zero`,
  `Papers.arxiv_2201_05488.optSensitivityTwo`,
  `Papers.arxiv_2201_05488.h2NormSq_optSensitivityTwo_sub_one`,
  `Papers.arxiv_2201_05488.h2NormSq_optSensitivityTwo_add_one`: Szegő kernel sensitivity lower
  bound and optimal sensitivity witness for an unstable pole at $z = 2$.
* `Papers.arxiv_2201_05488.example1Plant`, `Papers.arxiv_2201_05488.example1Controller`,
  `Papers.arxiv_2201_05488.example1_isInternallyStable`,
  `Papers.arxiv_2201_05488.example1LinearGaussianSystem`: concrete open-loop unstable plant and
  internally stabilizing controller witness.

## Source correspondence

Corresponds to `stabilizing_codes_cdc_2021.tex`
(`arXiv:2201.05488v1`):
* Section II (Background, , , ): `Plant`,
  `Controller`, `delayOp`, `sensitivity`, `feedbackController`, `IsWellPosed`,
  `closedLoop_equations_solve`, `transferEFromD_eq_feedback`, `IsProper`, `IsDiscreteStable`,
  `toHardySpace`, `h2NormSq`, `IsInternallyStable`, `LinearGaussianSystem`, `signalVar`, `snr`,
  `codingRate`, `performance`, `snr_eq`, `performance_eq_transferEFromD`.
* Section IV-A: `signalVar_eq_of_snr_gt`,
  `h2NormSq_add_one_eq_four_add_h2NormSq_sub_one`.
* Section IV-B (Example 1): `h2NormSq_sub_one_ge_of_disk_zero`, `optSensitivityTwo`,
  `h2NormSq_optSensitivityTwo_sub_one`, `h2NormSq_optSensitivityTwo_add_one`, `example1Plant`,
  `example1Controller`, `example1_isInternallyStable`, `example1LinearGaussianSystem`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2201_05488

open scoped ENNReal InnerProductSpace NNReal Polynomial

/-! ### Section 1: Rational LTI Plant and Feedback Loop -/

section FeedbackLoop

/-- One-step discrete-time delay operator $z^{-1}$ in the field of real rational functions. -/
def delayOp : RatFunc ℝ := (RatFunc.X : RatFunc ℝ)⁻¹

theorem delayOp_def : delayOp = (RatFunc.X : RatFunc ℝ)⁻¹ := rfl

@[simp]
theorem delayOp_ne_zero : delayOp ≠ 0 := inv_ne_zero RatFunc.X_ne_zero

@[simp]
theorem X_mul_delayOp : (RatFunc.X : RatFunc ℝ) * delayOp = 1 :=
  mul_inv_cancel₀ RatFunc.X_ne_zero

@[simp]
theorem delayOp_mul_X : delayOp * (RatFunc.X : RatFunc ℝ) = 1 :=
  inv_mul_cancel₀ RatFunc.X_ne_zero

/-- Two-input two-output discrete-time LTI plant with scalar disturbance $d$, scalar control
input $u$, scalar performance output $e$, and scalar sensor output $y$. -/
@[ext]
structure Plant where
  /-- Transfer function $P_{11}$ from disturbance $d$ to performance output $e$. -/
  p11 : RatFunc ℝ
  /-- Transfer function $P_{12}$ from control input $u$ to performance output $e$. -/
  p12 : RatFunc ℝ
  /-- Transfer function $P_{21}$ from disturbance $d$ to sensor output $y$. -/
  p21 : RatFunc ℝ
  /-- Transfer function $P_{22}$ from control input $u$ to sensor output $y$. -/
  p22 : RatFunc ℝ

/-- Performance output $e = P_{11} d + P_{12} u$ of plant $P$. -/
def Plant.evalOutput (P : Plant) (d u : RatFunc ℝ) : RatFunc ℝ := P.p11 * d + P.p12 * u

theorem Plant.evalOutput_def (P : Plant) (d u : RatFunc ℝ) :
    P.evalOutput d u = P.p11 * d + P.p12 * u := rfl

@[simp]
theorem Plant.evalOutput_zero (P : Plant) : P.evalOutput 0 0 = 0 := by simp [Plant.evalOutput_def]

/-- Sensor output $y = P_{21} d + P_{22} u$ of plant $P$. -/
def Plant.evalSensor (P : Plant) (d u : RatFunc ℝ) : RatFunc ℝ := P.p21 * d + P.p22 * u

theorem Plant.evalSensor_def (P : Plant) (d u : RatFunc ℝ) :
    P.evalSensor d u = P.p21 * d + P.p22 * u := rfl

@[simp]
theorem Plant.evalSensor_zero (P : Plant) : P.evalSensor 0 0 = 0 := by simp [Plant.evalSensor_def]

/-- Linear encoder-decoder feedback controller $(F, L)$ with decoder filter $F$ and encoder
filter pair $L = [L_w, L_y]$. -/
@[ext]
structure Controller where
  /-- Decoder transfer function $F$ mapping channel output $w$ to control input $u$. -/
  F : RatFunc ℝ
  /-- Encoder feedback transfer function $L_w$ acting on delayed channel output $z^{-1} w$. -/
  Lw : RatFunc ℝ
  /-- Encoder sensor transfer function $L_y$ acting on sensor output $y$. -/
  Ly : RatFunc ℝ

/-- Sensitivity transfer function $S = (1 - L_w z^{-1} - P_{22} F L_y)^{-1}$ of the closed-loop
feedback interconnection $(P, C)$. -/
def sensitivity (P : Plant) (C : Controller) : RatFunc ℝ :=
  (1 - C.Lw * delayOp - P.p22 * C.F * C.Ly)⁻¹

theorem sensitivity_def (P : Plant) (C : Controller) :
    sensitivity P C = (1 - C.Lw * delayOp - P.p22 * C.F * C.Ly)⁻¹ := rfl

/-- Equivalent single-loop feedback controller $K = F L_y (1 - L_w z^{-1})^{-1}$. -/
def feedbackController (C : Controller) : RatFunc ℝ := C.F * C.Ly * (1 - C.Lw * delayOp)⁻¹

theorem feedbackController_def (C : Controller) :
    feedbackController C = C.F * C.Ly * (1 - C.Lw * delayOp)⁻¹ := rfl

/-- Well-posedness of the feedback interconnection $(P, C)$: both $1 - L_w z^{-1}$ and
$1 - L_w z^{-1} - P_{22} F L_y$ are nonzero in $\mathbb{R}(z)$. -/
def IsWellPosed (P : Plant) (C : Controller) : Prop :=
  1 - C.Lw * delayOp ≠ 0 ∧ 1 - C.Lw * delayOp - P.p22 * C.F * C.Ly ≠ 0

theorem isWellPosed_def (P : Plant) (C : Controller) :
    IsWellPosed P C ↔ 1 - C.Lw * delayOp ≠ 0 ∧ 1 - C.Lw * delayOp - P.p22 * C.F * C.Ly ≠ 0 :=
  Iff.rfl

theorem isWellPosed_iff (P : Plant) (C : Controller) :
    IsWellPosed P C ↔ 1 - C.Lw * delayOp ≠ 0 ∧ 1 - C.Lw * delayOp - P.p22 * C.F * C.Ly ≠ 0 :=
  Iff.rfl

/-- Closed-loop transfer function $S L_y P_{21}$ from disturbance $d$ to channel output $w$
(and to encoder output $v$). -/
def transferWFromD (P : Plant) (C : Controller) : RatFunc ℝ := sensitivity P C * C.Ly * P.p21

theorem transferWFromD_def (P : Plant) (C : Controller) :
    transferWFromD P C = sensitivity P C * C.Ly * P.p21 := rfl

theorem transferWFromD_eq (P : Plant) (C : Controller) :
    transferWFromD P C = C.Ly * P.p21 * sensitivity P C := by rw [transferWFromD_def]; ring

/-- Closed-loop transfer function $S$ from channel noise $q$ to channel output $w$. -/
def transferWFromQ (P : Plant) (C : Controller) : RatFunc ℝ := sensitivity P C

theorem transferWFromQ_def (P : Plant) (C : Controller) :
    transferWFromQ P C = sensitivity P C := rfl

/-- Closed-loop transfer function $S - 1$ from channel noise $q$ to encoder output $v$. -/
def transferVFromQ (P : Plant) (C : Controller) : RatFunc ℝ := sensitivity P C - 1

theorem transferVFromQ_def (P : Plant) (C : Controller) :
    transferVFromQ P C = sensitivity P C - 1 := rfl

/-- Closed-loop transfer function $P_{11} + P_{12} F S L_y P_{21}$ from disturbance $d$ to
performance output $e$. -/
def transferEFromD (P : Plant) (C : Controller) : RatFunc ℝ :=
  P.p11 + P.p12 * C.F * sensitivity P C * C.Ly * P.p21

theorem transferEFromD_def (P : Plant) (C : Controller) :
    transferEFromD P C = P.p11 + P.p12 * C.F * sensitivity P C * C.Ly * P.p21 := rfl

/-- Closed-loop transfer function $P_{12} F S$ from channel noise $q$ to performance output $e$. -/
def transferEFromQ (P : Plant) (C : Controller) : RatFunc ℝ := P.p12 * C.F * sensitivity P C

theorem transferEFromQ_def (P : Plant) (C : Controller) :
    transferEFromQ P C = P.p12 * C.F * sensitivity P C := rfl

/-- Exact algebraic solution of the closed-loop feedback equations $u = F w$, $w = v + q$,
$v = L_w z^{-1} w + L_y (P_{21} d + P_{22} u)$, and $e = P_{11} d + P_{12} u$ under
well-posedness. -/
theorem closedLoop_equations_solve (P : Plant) (C : Controller) (hwp : IsWellPosed P C)
    (d q u w v e : RatFunc ℝ)
    (hu : u = C.F * w) (hw : w = v + q)
    (hv : v = C.Lw * delayOp * w + C.Ly * P.evalSensor d u)
    (he : e = P.evalOutput d u) :
    w = transferWFromD P C * d + transferWFromQ P C * q ∧
      v = transferWFromD P C * d + transferVFromQ P C * q ∧
      e = transferEFromD P C * d + transferEFromQ P C * q := by
  have hw_eq : (1 - C.Lw * delayOp - P.p22 * C.F * C.Ly) * w = C.Ly * P.p21 * d + q := by
    calc
      (1 - C.Lw * delayOp - P.p22 * C.F * C.Ly) * w
          = w - C.Lw * delayOp * w - P.p22 * C.F * C.Ly * w := by ring
      _ = (v + q) - C.Lw * delayOp * w - P.p22 * C.F * C.Ly * w := by nth_rw 1 [hw]
      _ = (C.Lw * delayOp * w + C.Ly * (P.p21 * d + P.p22 * (C.F * w)) + q) -
            C.Lw * delayOp * w - P.p22 * C.F * C.Ly * w := by rw [hv, hu, Plant.evalSensor_def]
      _ = C.Ly * P.p21 * d + q := by ring
  have hw_sol : w = transferWFromD P C * d + transferWFromQ P C * q := by
    have hmul := congrArg (fun x => sensitivity P C * x) hw_eq
    rw [← mul_assoc, sensitivity_def, inv_mul_cancel₀ hwp.2, one_mul] at hmul
    rw [hmul, transferWFromD_def, transferWFromQ_def, sensitivity_def]
    ring
  refine ⟨hw_sol, ?_, ?_⟩
  · have hv_eq : v = w - q := by rw [hw]; ring
    rw [hv_eq, hw_sol, transferVFromQ_def, transferWFromQ_def]; ring
  · rw [he, Plant.evalOutput_def, hu, hw_sol, transferEFromD_def, transferWFromD_def,
      transferEFromQ_def, transferWFromQ_def]; ring

/-- Controller-elimination identity relating the closed-loop disturbance-to-error transfer
function to the equivalent single-loop feedback controller $K = F L_y (1 - L_w z^{-1})^{-1}$. -/
theorem transferEFromD_eq_feedback (P : Plant) (C : Controller) (hwp : IsWellPosed P C) :
    1 - P.p22 * feedbackController C ≠ 0 ∧
      P.p11 + P.p12 * feedbackController C * (1 - P.p22 * feedbackController C)⁻¹ * P.p21 =
        transferEFromD P C := by
  have hA : 1 - C.Lw * delayOp ≠ 0 := hwp.1
  have hloop :
      1 - P.p22 * feedbackController C =
        (1 - C.Lw * delayOp - P.p22 * C.F * C.Ly) * (1 - C.Lw * delayOp)⁻¹ := by
    rw [feedbackController_def]; nth_rw 1 [← mul_inv_cancel₀ hA]; ring
  refine ⟨by rw [hloop]; exact mul_ne_zero hwp.2 (inv_ne_zero hA), ?_⟩
  have hinv :
      (1 - P.p22 * feedbackController C)⁻¹ = (1 - C.Lw * delayOp) * sensitivity P C := by
    rw [hloop, mul_inv, inv_inv, sensitivity_def]; ring
  rw [hinv, feedbackController_def, transferEFromD_def]
  calc
    P.p11 + P.p12 * (C.F * C.Ly * (1 - C.Lw * delayOp)⁻¹) *
        ((1 - C.Lw * delayOp) * sensitivity P C) * P.p21
        = P.p11 + P.p12 * C.F * C.Ly *
            ((1 - C.Lw * delayOp)⁻¹ * (1 - C.Lw * delayOp)) * sensitivity P C * P.p21 := by ring
    _ = P.p11 + P.p12 * C.F * sensitivity P C * C.Ly * P.p21 := by
          rw [inv_mul_cancel₀ hA]; ring

end FeedbackLoop

/-! ### Section 2: Properness and Discrete-Time Stability -/

section DiscreteStability

/-- A real rational function $H \in \mathbb{R}(z)$ is proper if the degree of its reduced
numerator does not exceed the degree of its reduced denominator. -/
def IsProper (H : RatFunc ℝ) : Prop := H.num.degree ≤ H.denom.degree

theorem isProper_def (H : RatFunc ℝ) : IsProper H ↔ H.num.degree ≤ H.denom.degree := Iff.rfl

theorem isProper_iff_natDegree (H : RatFunc ℝ) :
    IsProper H ↔ H.num.natDegree ≤ H.denom.natDegree := by
  rw [isProper_def]
  by_cases hH : H = 0
  · subst hH; simp
  · rw [Polynomial.degree_eq_natDegree (RatFunc.num_ne_zero hH),
      Polynomial.degree_eq_natDegree (RatFunc.denom_ne_zero H)]
    exact Nat.cast_le

private theorem isProper_div {p q : ℝ[X]} (hq : q ≠ 0) (hdeg : p.natDegree ≤ q.natDegree) :
    IsProper (algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q) := by
  by_cases hp : p = 0
  · subst hp; simp [isProper_def]
  · set H := algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q
    have hH : H ≠ 0 :=
      div_ne_zero (RatFunc.algebraMap_ne_zero hp) (RatFunc.algebraMap_ne_zero hq)
    have hmul : H.num * q = p * H.denom := (RatFunc.num_mul_eq_mul_denom_iff hq).mpr rfl
    have hdeg_eq := congrArg Polynomial.natDegree hmul
    rw [Polynomial.natDegree_mul (RatFunc.num_ne_zero hH) hq,
      Polynomial.natDegree_mul hp (RatFunc.denom_ne_zero H)] at hdeg_eq
    exact (isProper_iff_natDegree H).mpr (by omega)

private theorem natDegree_le_of_isProper_eq_div {H : RatFunc ℝ} (hH : IsProper H)
    {p q : ℝ[X]} (hq : q ≠ 0)
    (heq : H = algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q) :
    p.natDegree ≤ q.natDegree := by
  by_cases hp : p = 0
  · subst hp; simp
  · have hH0 : H ≠ 0 := by
      rw [heq]; exact div_ne_zero (RatFunc.algebraMap_ne_zero hp) (RatFunc.algebraMap_ne_zero hq)
    have hdeg_eq := congrArg Polynomial.natDegree ((RatFunc.num_mul_eq_mul_denom_iff hq).mpr heq)
    rw [Polynomial.natDegree_mul (RatFunc.num_ne_zero hH0) hq,
      Polynomial.natDegree_mul hp (RatFunc.denom_ne_zero H)] at hdeg_eq
    have hprop := (isProper_iff_natDegree H).mp hH
    omega

private theorem ratFunc_add_eq_div (H₁ H₂ : RatFunc ℝ) :
    H₁ + H₂ =
      algebraMap ℝ[X] (RatFunc ℝ) (H₁.num * H₂.denom + H₁.denom * H₂.num) /
        algebraMap ℝ[X] (RatFunc ℝ) (H₁.denom * H₂.denom) := by
  conv_lhs => rw [← RatFunc.num_div_denom H₁, ← RatFunc.num_div_denom H₂]
  rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero H₁))
    (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero H₂)),
    map_mul, map_add, map_mul, map_mul]

private theorem ratFunc_mul_eq_div (H₁ H₂ : RatFunc ℝ) :
    H₁ * H₂ =
      algebraMap ℝ[X] (RatFunc ℝ) (H₁.num * H₂.num) /
        algebraMap ℝ[X] (RatFunc ℝ) (H₁.denom * H₂.denom) := by
  conv_lhs => rw [← RatFunc.num_div_denom H₁, ← RatFunc.num_div_denom H₂]
  rw [div_mul_div_comm, map_mul, map_mul]

@[simp]
theorem isProper_zero : IsProper 0 := by simp [isProper_def]

@[simp]
theorem isProper_one : IsProper 1 := by simp [isProper_def]

@[simp]
theorem isProper_C (c : ℝ) : IsProper (RatFunc.C c) := by
  rw [isProper_iff_natDegree]; simp

@[simp]
theorem isProper_delayOp : IsProper delayOp := by
  rw [delayOp_def, show (RatFunc.X : RatFunc ℝ)⁻¹ =
    algebraMap ℝ[X] (RatFunc ℝ) 1 / algebraMap ℝ[X] (RatFunc ℝ) Polynomial.X by
      rw [map_one, RatFunc.algebraMap_X, one_div]]
  exact isProper_div Polynomial.X_ne_zero (by simp)

theorem isProper_neg {H : RatFunc ℝ} (hH : IsProper H) : IsProper (-H) := by
  rw [show -H = algebraMap ℝ[X] (RatFunc ℝ) (-H.num) / algebraMap ℝ[X] (RatFunc ℝ) H.denom by
    rw [map_neg, neg_div, RatFunc.num_div_denom]]
  refine isProper_div (RatFunc.denom_ne_zero H) ?_
  rw [Polynomial.natDegree_neg]
  exact (isProper_iff_natDegree H).mp hH

theorem isProper_add {H₁ H₂ : RatFunc ℝ} (h₁ : IsProper H₁) (h₂ : IsProper H₂) :
    IsProper (H₁ + H₂) := by
  have hq₁ := RatFunc.denom_ne_zero H₁
  have hq₂ := RatFunc.denom_ne_zero H₂
  rw [ratFunc_add_eq_div]
  refine isProper_div (mul_ne_zero hq₁ hq₂) ?_
  have hd₁ := (isProper_iff_natDegree H₁).mp h₁
  have hd₂ := (isProper_iff_natDegree H₂).mp h₂
  rw [Polynomial.natDegree_mul hq₁ hq₂]
  exact (Polynomial.natDegree_add_le _ _).trans (max_le
    (Polynomial.natDegree_mul_le.trans (by omega))
    (Polynomial.natDegree_mul_le.trans (by omega)))

theorem isProper_sub {H₁ H₂ : RatFunc ℝ} (h₁ : IsProper H₁) (h₂ : IsProper H₂) :
    IsProper (H₁ - H₂) := by
  rw [sub_eq_add_neg]; exact isProper_add h₁ (isProper_neg h₂)

theorem isProper_mul {H₁ H₂ : RatFunc ℝ} (h₁ : IsProper H₁) (h₂ : IsProper H₂) :
    IsProper (H₁ * H₂) := by
  have hq₁ := RatFunc.denom_ne_zero H₁
  have hq₂ := RatFunc.denom_ne_zero H₂
  rw [ratFunc_mul_eq_div]
  refine isProper_div (mul_ne_zero hq₁ hq₂) ?_
  have hd₁ := (isProper_iff_natDegree H₁).mp h₁
  have hd₂ := (isProper_iff_natDegree H₂).mp h₂
  rw [Polynomial.natDegree_mul hq₁ hq₂]
  exact Polynomial.natDegree_mul_le.trans (by omega)

theorem isProper_smul (c : ℝ) {H : RatFunc ℝ} (hH : IsProper H) : IsProper (c • H) := by
  rw [RatFunc.smul_eq_C_mul]; exact isProper_mul (isProper_C c) hH

/-- A real rational function $H \in \mathbb{R}(z)$ is discrete-time stable (Schur stable) if it is
proper and all complex roots of its reduced denominator lie strictly inside the open unit disk
$\{z \in \mathbb{C} : \|z\| < 1\}$. -/
def IsDiscreteStable (H : RatFunc ℝ) : Prop :=
  IsProper H ∧ ∀ z : ℂ, Polynomial.aeval z H.denom = 0 → ‖z‖ < 1

theorem isDiscreteStable_def (H : RatFunc ℝ) :
    IsDiscreteStable H ↔ IsProper H ∧ ∀ z : ℂ, Polynomial.aeval z H.denom = 0 → ‖z‖ < 1 :=
  Iff.rfl

theorem isDiscreteStable_iff (H : RatFunc ℝ) :
    IsDiscreteStable H ↔ IsProper H ∧ ∀ z : ℂ, Polynomial.aeval z H.denom = 0 → ‖z‖ < 1 :=
  Iff.rfl

private theorem isDiscreteStable_div {p q : ℝ[X]} (hq : q ≠ 0) (hdeg : p.natDegree ≤ q.natDegree)
    (hroots : ∀ z : ℂ, Polynomial.aeval z q = 0 → ‖z‖ < 1) :
    IsDiscreteStable (algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q) :=
  ⟨isProper_div hq hdeg, fun z hz =>
    hroots z (Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (RatFunc.denom_div_dvd p q) hz)⟩

@[simp]
theorem isDiscreteStable_zero : IsDiscreteStable 0 := ⟨isProper_zero, fun _ hz => by simp at hz⟩

@[simp]
theorem isDiscreteStable_one : IsDiscreteStable 1 := ⟨isProper_one, fun _ hz => by simp at hz⟩

@[simp]
theorem isDiscreteStable_C (c : ℝ) : IsDiscreteStable (RatFunc.C c) :=
  ⟨isProper_C c, fun _ hz => by simp at hz⟩

@[simp]
theorem isDiscreteStable_delayOp : IsDiscreteStable delayOp := by
  rw [delayOp_def, show (RatFunc.X : RatFunc ℝ)⁻¹ =
    algebraMap ℝ[X] (RatFunc ℝ) 1 / algebraMap ℝ[X] (RatFunc ℝ) Polynomial.X by
      rw [map_one, RatFunc.algebraMap_X, one_div]]
  refine isDiscreteStable_div Polynomial.X_ne_zero (by simp) fun z hz => ?_
  rw [Polynomial.aeval_X] at hz; simp [hz]

theorem isDiscreteStable_neg {H : RatFunc ℝ} (hH : IsDiscreteStable H) :
    IsDiscreteStable (-H) := by
  rw [show -H = algebraMap ℝ[X] (RatFunc ℝ) (-H.num) / algebraMap ℝ[X] (RatFunc ℝ) H.denom by
    rw [map_neg, neg_div, RatFunc.num_div_denom]]
  refine isDiscreteStable_div (RatFunc.denom_ne_zero H) ?_ hH.2
  rw [Polynomial.natDegree_neg]; exact (isProper_iff_natDegree H).mp hH.1

theorem isDiscreteStable_add {H₁ H₂ : RatFunc ℝ} (h₁ : IsDiscreteStable H₁)
    (h₂ : IsDiscreteStable H₂) : IsDiscreteStable (H₁ + H₂) := by
  have hq₁₂ := mul_ne_zero (RatFunc.denom_ne_zero H₁) (RatFunc.denom_ne_zero H₂)
  rw [ratFunc_add_eq_div]
  refine isDiscreteStable_div hq₁₂
    (natDegree_le_of_isProper_eq_div (isProper_add h₁.1 h₂.1) hq₁₂ (ratFunc_add_eq_div H₁ H₂))
    fun z hz => ?_
  rw [map_mul, mul_eq_zero] at hz
  exact hz.elim (h₁.2 z) (h₂.2 z)

theorem isDiscreteStable_sub {H₁ H₂ : RatFunc ℝ} (h₁ : IsDiscreteStable H₁)
    (h₂ : IsDiscreteStable H₂) : IsDiscreteStable (H₁ - H₂) := by
  rw [sub_eq_add_neg]; exact isDiscreteStable_add h₁ (isDiscreteStable_neg h₂)

theorem isDiscreteStable_mul {H₁ H₂ : RatFunc ℝ} (h₁ : IsDiscreteStable H₁)
    (h₂ : IsDiscreteStable H₂) : IsDiscreteStable (H₁ * H₂) := by
  have hq₁₂ := mul_ne_zero (RatFunc.denom_ne_zero H₁) (RatFunc.denom_ne_zero H₂)
  rw [ratFunc_mul_eq_div]
  refine isDiscreteStable_div hq₁₂
    (natDegree_le_of_isProper_eq_div (isProper_mul h₁.1 h₂.1) hq₁₂ (ratFunc_mul_eq_div H₁ H₂))
    fun z hz => ?_
  rw [map_mul, mul_eq_zero] at hz
  exact hz.elim (h₁.2 z) (h₂.2 z)

theorem isDiscreteStable_smul (c : ℝ) {H : RatFunc ℝ} (hH : IsDiscreteStable H) :
    IsDiscreteStable (c • H) := by
  rw [RatFunc.smul_eq_C_mul]; exact isDiscreteStable_mul (isDiscreteStable_C c) hH

end DiscreteStability

/-! ### Section 3: Canonical Hardy $\mathcal{H}_2$ Embedding -/

section HardyEmbedding

/-- Reciprocal numerator polynomial
$\tilde{p}(w) = \sum_{k=0}^d H.\mathrm{num}.\mathrm{coeff}(d-k) w^k$ where
$d = H.\mathrm{denom}.\mathrm{natDegree}$. -/
def recipNum (H : RatFunc ℝ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (H.denom.natDegree + 1),
    Polynomial.monomial k ((H.num.coeff (H.denom.natDegree - k) : ℝ) : ℂ)

theorem recipNum_def (H : RatFunc ℝ) :
    recipNum H = ∑ k ∈ Finset.range (H.denom.natDegree + 1),
      Polynomial.monomial k ((H.num.coeff (H.denom.natDegree - k) : ℝ) : ℂ) := rfl

/-- Reciprocal denominator polynomial
$\tilde{q}(w) = \sum_{k=0}^d H.\mathrm{denom}.\mathrm{coeff}(d-k) w^k$ where
$d = H.\mathrm{denom}.\mathrm{natDegree}$. -/
def recipDenom (H : RatFunc ℝ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (H.denom.natDegree + 1),
    Polynomial.monomial k ((H.denom.coeff (H.denom.natDegree - k) : ℝ) : ℂ)

theorem recipDenom_def (H : RatFunc ℝ) :
    recipDenom H = ∑ k ∈ Finset.range (H.denom.natDegree + 1),
      Polynomial.monomial k ((H.denom.coeff (H.denom.natDegree - k) : ℝ) : ℂ) := rfl

private theorem eval_recipNum (H : RatFunc ℝ) (w : ℂ) :
    (recipNum H).eval w =
      ∑ k ∈ Finset.range (H.denom.natDegree + 1),
        (H.num.coeff (H.denom.natDegree - k) : ℂ) * w ^ k := by
  rw [recipNum_def, ← Polynomial.coe_evalRingHom, map_sum]
  exact Finset.sum_congr rfl fun k _ => by simp [Polynomial.eval_monomial]

private theorem eval_recipDenom (H : RatFunc ℝ) (w : ℂ) :
    (recipDenom H).eval w =
      ∑ k ∈ Finset.range (H.denom.natDegree + 1),
        (H.denom.coeff (H.denom.natDegree - k) : ℂ) * w ^ k := by
  rw [recipDenom_def, ← Polynomial.coe_evalRingHom, map_sum]
  exact Finset.sum_congr rfl fun k _ => by simp [Polynomial.eval_monomial]

private theorem eval_recipDenom_zero (H : RatFunc ℝ) : (recipDenom H).eval 0 = 1 := by
  rw [eval_recipDenom, Finset.sum_eq_single 0]
  · simp [RatFunc.monic_denom H]
  · intro k _ hk; simp [hk]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h0

private theorem sum_recip_eq_mul_aeval {f : ℝ[X]} {d : ℕ} (hf : f.natDegree ≤ d) {w : ℂ}
    (hw : w ≠ 0) :
    (∑ k ∈ Finset.range (d + 1), (f.coeff (d - k) : ℂ) * w ^ k) =
      w ^ d * Polynomial.aeval w⁻¹ f := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hf), Finset.mul_sum, Nat.succ_eq_add_one]
  simp_rw [Algebra.smul_def, Complex.coe_algebraMap]
  rw [← Finset.sum_range_reflect (fun k => (f.coeff (d - k) : ℂ) * w ^ k) (d + 1)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hjd]
  rw [pow_sub₀ w hw hjd, inv_pow]
  ring

private theorem eval_recipNum_eq_mul_aeval {H : RatFunc ℝ} (hH : IsProper H) {w : ℂ}
    (hw : w ≠ 0) :
    (recipNum H).eval w = w ^ H.denom.natDegree * Polynomial.aeval w⁻¹ H.num := by
  rw [eval_recipNum]; exact sum_recip_eq_mul_aeval ((isProper_iff_natDegree H).mp hH) hw

private theorem eval_recipDenom_eq_mul_aeval (H : RatFunc ℝ) {w : ℂ} (hw : w ≠ 0) :
    (recipDenom H).eval w = w ^ H.denom.natDegree * Polynomial.aeval w⁻¹ H.denom := by
  rw [eval_recipDenom]; exact sum_recip_eq_mul_aeval le_rfl hw

private theorem norm_gt_one_of_aeval_inv_denom_eq_zero {H : RatFunc ℝ}
    (hH : IsDiscreteStable H) {w : ℂ} (hw : w ≠ 0)
    (h0 : Polynomial.aeval w⁻¹ H.denom = 0) : 1 < ‖w‖ := by
  have hlt := hH.2 w⁻¹ h0
  rw [norm_inv] at hlt
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hmul := mul_lt_mul_of_pos_left hlt hwpos
  rwa [mul_inv_cancel₀ hwpos.ne', mul_one] at hmul

private theorem aeval_inv_denom_ne_zero {H : RatFunc ℝ} (hH : IsDiscreteStable H) {w : ℂ}
    (hw0 : w ≠ 0) (hw : ‖w‖ < 1) : Polynomial.aeval w⁻¹ H.denom ≠ 0 :=
  fun h0 => by linarith [norm_gt_one_of_aeval_inv_denom_eq_zero hH hw0 h0]

private theorem eval_recipDenom_ne_zero_of_norm_le_one {H : RatFunc ℝ} (hH : IsDiscreteStable H)
    {w : ℂ} (hw : ‖w‖ ≤ 1) : (recipDenom H).eval w ≠ 0 := by
  by_cases hw0 : w = 0
  · subst hw0; rw [eval_recipDenom_zero]; exact one_ne_zero
  · intro heval
    rw [eval_recipDenom_eq_mul_aeval H hw0, mul_eq_zero] at heval
    rcases heval with hpow | haeval
    · exact pow_ne_zero _ hw0 hpow
    · linarith [norm_gt_one_of_aeval_inv_denom_eq_zero hH hw0 haeval]

private theorem continuous_eval_poly (p : ℂ[X]) : Continuous (fun w : ℂ => p.eval w) := by
  have heq : (fun w : ℂ => p.eval w) =
      fun w => ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * w ^ i :=
    funext fun w => Polynomial.eval_eq_sum_range w
  rw [heq]
  classical
  refine Finset.induction_on (Finset.range (p.natDegree + 1)) ?_ ?_
  · simpa using (continuous_const : Continuous fun _ : ℂ => (0 : ℂ))
  · intro a s ha ih
    simp_rw [Finset.sum_insert ha]
    exact (continuous_const.mul (continuous_pow a)).add ih

private theorem exists_radius_gt_one_recipDenom_ne_zero {H : RatFunc ℝ}
    (hH : IsDiscreteStable H) :
    ∃ R : ℝ≥0, 1 < R ∧ ∀ w ∈ Metric.closedBall (0 : ℂ) (R : ℝ), (recipDenom H).eval w ≠ 0 := by
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  have hopen : IsOpen {w : ℂ | (recipDenom H).eval w ≠ 0} :=
    isOpen_ne.preimage (continuous_eval_poly (recipDenom H))
  have hsub : Metric.closedBall (0 : ℂ) 1 ⊆ {w : ℂ | (recipDenom H).eval w ≠ 0} := fun w hw =>
    eval_recipDenom_ne_zero_of_norm_le_one hH (by simpa [Metric.mem_closedBall] using hw)
  obtain ⟨δ, hδ, hthick⟩ := hcomp.exists_thickening_subset_open hopen hsub
  refine ⟨⟨1 + δ / 2, by positivity⟩, Subtype.mk_lt_mk.mpr (by linarith), fun w hw => ?_⟩
  apply hthick
  rw [Metric.mem_closedBall, dist_zero_right] at hw
  change ‖w‖ ≤ 1 + δ / 2 at hw
  by_cases hw1 : ‖w‖ ≤ 1
  · exact Metric.self_subset_thickening hδ _ (by simpa [Metric.mem_closedBall] using hw1)
  · push Not at hw1
    have hwpos : 0 < ‖w‖ := zero_lt_one.trans hw1
    let z : ℂ := (‖w‖⁻¹ : ℝ) • w
    have hz_mem : z ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hwpos), inv_mul_cancel₀ hwpos.ne']
    have hdist : dist w z < δ := by
      rw [dist_eq_norm, show w - z = (1 - ‖w‖⁻¹) • w by dsimp [z]; push_cast; ring,
        norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hw1)),
        sub_mul, one_mul, inv_mul_cancel₀ hwpos.ne']
      linarith
    exact Metric.mem_thickening_iff.mpr ⟨z, hz_mem, hdist⟩

private def hardyRadius {H : RatFunc ℝ} (hH : IsDiscreteStable H) : ℝ≥0 :=
  Classical.choose (exists_radius_gt_one_recipDenom_ne_zero hH)

private theorem one_lt_hardyRadius {H : RatFunc ℝ} (hH : IsDiscreteStable H) :
    1 < hardyRadius hH :=
  (Classical.choose_spec (exists_radius_gt_one_recipDenom_ne_zero hH)).1

private theorem eval_recipDenom_ne_zero_on_closedBall {H : RatFunc ℝ} (hH : IsDiscreteStable H) :
    ∀ w ∈ Metric.closedBall (0 : ℂ) (hardyRadius hH : ℝ), (recipDenom H).eval w ≠ 0 :=
  (Classical.choose_spec (exists_radius_gt_one_recipDenom_ne_zero hH)).2

private def hardyRationalFun (H : RatFunc ℝ) (w : ℂ) : ℂ :=
  (recipNum H).eval w / (recipDenom H).eval w

private theorem differentiableOn_hardyRationalFun {H : RatFunc ℝ} (hH : IsDiscreteStable H) :
    DifferentiableOn ℂ (hardyRationalFun H) (Metric.closedBall (0 : ℂ) (hardyRadius hH : ℝ)) :=
  ((recipNum H).differentiable.differentiableOn).div
    ((recipDenom H).differentiable.differentiableOn) (eval_recipDenom_ne_zero_on_closedBall hH)

private theorem hasFPowerSeriesOnBall_hardyRationalFun {H : RatFunc ℝ}
    (hH : IsDiscreteStable H) :
    HasFPowerSeriesOnBall (hardyRationalFun H)
      (cauchyPowerSeries (hardyRationalFun H) 0 (hardyRadius hH)) 0 (hardyRadius hH) :=
  (differentiableOn_hardyRationalFun hH).hasFPowerSeriesOnBall
    (zero_lt_one.trans (one_lt_hardyRadius hH))

private def hardyTaylorCoeff {H : RatFunc ℝ} (hH : IsDiscreteStable H) (n : ℕ) : ℂ :=
  cauchyPowerSeries (hardyRationalFun H) 0 (hardyRadius hH) n fun _ => 1

private theorem cauchyPowerSeries_hardyRationalFun_apply {H : RatFunc ℝ}
    (hH : IsDiscreteStable H) (n : ℕ) (w : ℂ) :
    (cauchyPowerSeries (hardyRationalFun H) 0 (hardyRadius hH) n fun _ => w) =
      hardyTaylorCoeff hH n * w ^ n := by
  dsimp [hardyTaylorCoeff, cauchyPowerSeries]
  simp only [Finset.prod_const_one, Finset.prod_const, Finset.card_fin, one_mul, mul_comm (w ^ n)]

private theorem summable_norm_hardyTaylorCoeff {H : RatFunc ℝ} (hH : IsDiscreteStable H) :
    Summable fun n : ℕ => ‖hardyTaylorCoeff hH n‖ := by
  have hrad : (1 : ℝ≥0∞) < (cauchyPowerSeries (hardyRationalFun H) 0 (hardyRadius hH)).radius :=
    lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr (one_lt_hardyRadius hH))
      (le_radius_cauchyPowerSeries (hardyRationalFun H) 0 (hardyRadius hH))
  have hsum := FormalMultilinearSeries.summable_norm_mul_pow
    (cauchyPowerSeries (hardyRationalFun H) 0 (hardyRadius hH)) hrad
  simp only [NNReal.coe_one, one_pow, mul_one] at hsum
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum
  have hle := ContinuousMultilinearMap.le_opNorm
    (cauchyPowerSeries (hardyRationalFun H) 0 (hardyRadius hH) n) (fun _ : Fin n => (1 : ℂ))
  simp [hardyTaylorCoeff] at hle ⊢

private theorem memℓp_hardyTaylorCoeff {H : RatFunc ℝ} (hH : IsDiscreteStable H) :
    Memℓp (hardyTaylorCoeff hH) 2 :=
  Memℓp.of_exponent_ge (memℓp_gen (by simpa using summable_norm_hardyTaylorCoeff hH))
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)

/-- Canonical isometric embedding of a discrete-time stable rational transfer function
$H \in \mathbb{R}(z)$ into the boundary Hardy Hilbert space $\mathcal{H}_2$, defined via the
Taylor series of $\tilde{p}(w) / \tilde{q}(w)$ at $w = z^{-1} = 0$. -/
@[no_expose] def toHardySpace (H : RatFunc ℝ) (hH : IsDiscreteStable H) : TauCeti.HardySpace :=
  TauCeti.hardyBasis.repr.symm ⟨hardyTaylorCoeff hH, memℓp_hardyTaylorCoeff hH⟩

/-- On the open unit disk $\|w\| < 1$, the holomorphic disk function of `toHardySpace H hH`
agrees with $\tilde{p}(w) / \tilde{q}(w)$. -/
theorem diskFunction_toHardySpace (H : RatFunc ℝ) (hH : IsDiscreteStable H) {w : ℂ}
    (hw : ‖w‖ < 1) :
    (toHardySpace H hH).diskFunction w =
      Polynomial.eval w (recipNum H) / Polynomial.eval w (recipDenom H) := by
  have hball : w ∈ Metric.eball (0 : ℂ) (hardyRadius hH) := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans (one_lt_hardyRadius hH))).mpr
      (hw.trans (one_lt_hardyRadius hH))
  have hsum1 := (hasFPowerSeriesOnBall_hardyRationalFun hH).hasSum hball
  simp only [zero_add, cauchyPowerSeries_hardyRationalFun_apply hH] at hsum1
  have hsum2 := (toHardySpace H hH).hasSum_diskFunction hw
  have hcoeff : ∀ n : ℕ,
      fourierCoeff ((toHardySpace H hH : TauCeti.HardySpace) :
        MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) n =
        hardyTaylorCoeff hH n := by
    intro n
    rw [← TauCeti.hardyBasis_repr, toHardySpace, LinearIsometryEquiv.apply_symm_apply]
  simp_rw [hcoeff] at hsum2
  exact hsum2.unique hsum1

/-- On the punctured open unit disk $0 < \|w\| < 1$, the disk function of `toHardySpace H hH`
equals $H(w^{-1}) = H.\mathrm{num}(w^{-1}) / H.\mathrm{denom}(w^{-1})$. -/
theorem diskFunction_toHardySpace_of_ne_zero (H : RatFunc ℝ) (hH : IsDiscreteStable H) {w : ℂ}
    (hw0 : w ≠ 0) (hw : ‖w‖ < 1) :
    (toHardySpace H hH).diskFunction w =
      Polynomial.aeval w⁻¹ H.num / Polynomial.aeval w⁻¹ H.denom := by
  rw [diskFunction_toHardySpace H hH hw,
    eval_recipNum_eq_mul_aeval hH.1 hw0, eval_recipDenom_eq_mul_aeval H hw0,
    mul_div_mul_left _ _ (pow_ne_zero _ hw0)]

private theorem diskFunction_toHardySpace_of_eq_div {H : RatFunc ℝ} (hH : IsDiscreteStable H)
    {p q : ℝ[X]} (hq : q ≠ 0)
    (heq : H = algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q)
    {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ < 1) (hqw : Polynomial.aeval w⁻¹ q ≠ 0) :
    (toHardySpace H hH).diskFunction w =
      Polynomial.aeval w⁻¹ p / Polynomial.aeval w⁻¹ q := by
  rw [diskFunction_toHardySpace_of_ne_zero H hH hw0 hw]
  have hmul : H.num * q = p * H.denom := (RatFunc.num_mul_eq_mul_denom_iff hq).mpr heq
  have haeval : Polynomial.aeval w⁻¹ H.num * Polynomial.aeval w⁻¹ q =
      Polynomial.aeval w⁻¹ p * Polynomial.aeval w⁻¹ H.denom := by
    simpa only [map_mul] using congrArg (Polynomial.aeval w⁻¹) hmul
  exact (div_eq_div_iff (aeval_inv_denom_ne_zero hH hw0 hw) hqw).mpr haeval

private theorem eq_of_diskFunction_eqOn_ne_zero {x y : TauCeti.HardySpace}
    (h : ∀ w : ℂ, w ≠ 0 → ‖w‖ < 1 → x.diskFunction w = y.diskFunction w) : x = y := by
  rw [← sub_eq_zero, ← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
  intro w hw
  have hw_norm : ‖w‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hw
  have hsub : (x - y).diskFunction w = x.diskFunction w - y.diskFunction w := by
    rw [sub_eq_add_neg, TauCeti.HardySpace.diskFunction_add x (-y) hw_norm]
    have hneg : (-y).diskFunction w = -y.diskFunction w := by
      simpa using TauCeti.HardySpace.diskFunction_smul y (-1 : ℂ) (w := w)
    rw [hneg, sub_eq_add_neg]
  rw [hsub, Pi.zero_apply, sub_eq_zero]
  by_cases hw0 : w = 0
  · subst hw0
    let u : ℕ → ℂ := fun n => (((n + 2 : ℝ) : ℂ))⁻¹
    have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds 0) := by
      have hreal : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hcomp := (Complex.continuous_ofReal.tendsto 0).comp hreal
      simpa [u, Function.comp_def] using hcomp
    have hx_cont : ContinuousAt x.diskFunction 0 :=
      x.differentiableOn_diskFunction.continuousOn.continuousAt
        (Metric.ball_mem_nhds 0 zero_lt_one)
    have hy_cont : ContinuousAt y.diskFunction 0 :=
      y.differentiableOn_diskFunction.continuousOn.continuousAt
        (Metric.ball_mem_nhds 0 zero_lt_one)
    refine tendsto_nhds_unique (hx_cont.tendsto.comp hu_tendsto) ?_
    refine (hy_cont.tendsto.comp hu_tendsto).congr fun n => ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hun0 : u n ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne')
    have hun_norm : ‖u n‖ < 1 := by
      dsimp [u]
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn_pos]
      exact inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact (h (u n) hun0 hun_norm).symm
  · exact h w hw0 hw_norm

@[simp]
theorem toHardySpace_zero (h : IsDiscreteStable 0 := isDiscreteStable_zero) :
    toHardySpace 0 h = 0 := by
  rw [← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
  intro w hw
  have hw_norm : ‖w‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hw
  rw [diskFunction_toHardySpace 0 h hw_norm]
  simp [recipNum_def]

@[simp]
theorem toHardySpace_one (h : IsDiscreteStable 1 := isDiscreteStable_one) :
    toHardySpace 1 h = TauCeti.hardyBasis 0 := by
  refine eq_of_diskFunction_eqOn_ne_zero fun w _ hw => ?_
  rw [diskFunction_toHardySpace 1 h hw, TauCeti.HardySpace.diskFunction_hardyBasis]
  simp [recipNum_def, recipDenom_def]

theorem toHardySpace_neg {H : RatFunc ℝ} (hH : IsDiscreteStable H)
    (hneg : IsDiscreteStable (-H)) : toHardySpace (-H) hneg = -toHardySpace H hH := by
  refine eq_of_diskFunction_eqOn_ne_zero fun w hw0 hw => ?_
  have heq : -H = algebraMap ℝ[X] (RatFunc ℝ) (-H.num) / algebraMap ℝ[X] (RatFunc ℝ) H.denom := by
    rw [map_neg, neg_div, RatFunc.num_div_denom]
  rw [diskFunction_toHardySpace_of_eq_div hneg (RatFunc.denom_ne_zero H) heq hw0 hw
      (aeval_inv_denom_ne_zero hH hw0 hw),
    map_neg, neg_div, ← diskFunction_toHardySpace_of_ne_zero H hH hw0 hw]
  simpa using (TauCeti.HardySpace.diskFunction_smul (toHardySpace H hH) (-1 : ℂ) (w := w)).symm

theorem toHardySpace_add {H₁ H₂ : RatFunc ℝ} (h₁ : IsDiscreteStable H₁)
    (h₂ : IsDiscreteStable H₂) (hadd : IsDiscreteStable (H₁ + H₂)) :
    toHardySpace (H₁ + H₂) hadd = toHardySpace H₁ h₁ + toHardySpace H₂ h₂ := by
  refine eq_of_diskFunction_eqOn_ne_zero fun w hw0 hw => ?_
  have hq₁₂ := mul_ne_zero (RatFunc.denom_ne_zero H₁) (RatFunc.denom_ne_zero H₂)
  have hd₁ := aeval_inv_denom_ne_zero h₁ hw0 hw
  have hd₂ := aeval_inv_denom_ne_zero h₂ hw0 hw
  have hd₁₂ : Polynomial.aeval w⁻¹ (H₁.denom * H₂.denom) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hd₁ hd₂
  rw [diskFunction_toHardySpace_of_eq_div hadd hq₁₂ (ratFunc_add_eq_div H₁ H₂) hw0 hw hd₁₂,
    TauCeti.HardySpace.diskFunction_add (toHardySpace H₁ h₁) (toHardySpace H₂ h₂) hw,
    diskFunction_toHardySpace_of_ne_zero H₁ h₁ hw0 hw,
    diskFunction_toHardySpace_of_ne_zero H₂ h₂ hw0 hw]
  simp only [map_add, map_mul]
  exact (div_add_div _ _ hd₁ hd₂).symm

theorem toHardySpace_sub {H₁ H₂ : RatFunc ℝ} (h₁ : IsDiscreteStable H₁)
    (h₂ : IsDiscreteStable H₂) (hsub : IsDiscreteStable (H₁ - H₂)) :
    toHardySpace (H₁ - H₂) hsub = toHardySpace H₁ h₁ - toHardySpace H₂ h₂ := by
  have heq : H₁ - H₂ = H₁ + (-H₂) := sub_eq_add_neg H₁ H₂
  have hadd : IsDiscreteStable (H₁ + (-H₂)) := heq ▸ hsub
  have h1 : toHardySpace (H₁ - H₂) hsub = toHardySpace (H₁ + (-H₂)) hadd := by congr 1
  rw [h1, toHardySpace_add h₁ (isDiscreteStable_neg h₂) hadd,
    toHardySpace_neg h₂ (isDiscreteStable_neg h₂), sub_eq_add_neg]

theorem toHardySpace_smul (c : ℝ) {H : RatFunc ℝ} (hH : IsDiscreteStable H)
    (hsmul : IsDiscreteStable (c • H)) :
    toHardySpace (c • H) hsmul = (c : ℂ) • toHardySpace H hH := by
  refine eq_of_diskFunction_eqOn_ne_zero fun w hw0 hw => ?_
  have heq : c • H =
      algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C c * H.num) /
        algebraMap ℝ[X] (RatFunc ℝ) H.denom := by
    rw [RatFunc.smul_eq_C_mul]
    conv_lhs => rw [← RatFunc.num_div_denom H]
    rw [← RatFunc.algebraMap_C c, ← mul_div_assoc, map_mul]
  rw [diskFunction_toHardySpace_of_eq_div hsmul (RatFunc.denom_ne_zero H) heq hw0 hw
      (aeval_inv_denom_ne_zero hH hw0 hw),
    TauCeti.HardySpace.diskFunction_smul (toHardySpace H hH) (c : ℂ),
    diskFunction_toHardySpace_of_ne_zero H hH hw0 hw]
  simp [mul_div_assoc]

/-- For a discrete-time stable sensitivity function $S$ normalized at infinity by $S(\infty) = 1$,
the squared Hardy $\mathcal{H}_2$ norms satisfy $\|S + 1\|_2^2 = 4 + \|S - 1\|_2^2$. -/
theorem norm_toHardySpace_add_one_sq {S : RatFunc ℝ} (hS : IsDiscreteStable S)
    (hinf : (toHardySpace S hS).diskFunction 0 = 1) :
    ‖toHardySpace S hS + TauCeti.hardyBasis 0‖ ^ 2 =
      4 + ‖toHardySpace S hS - TauCeti.hardyBasis 0‖ ^ 2 := by
  have hinner : ⟪toHardySpace S hS, TauCeti.hardyBasis 0⟫_ℂ = 1 := by
    rw [← inner_conj_symm, ← HilbertBasis.repr_apply_apply, TauCeti.hardyBasis_repr]
    have h0 := (toHardySpace S hS).diskFunction_apply_zero
    rw [hinf] at h0
    rw [Nat.cast_zero, ← h0, map_one]
  have he₀ : ‖TauCeti.hardyBasis 0‖ = 1 := TauCeti.hardyBasis.orthonormal.1 0
  have hadd := norm_add_sq (𝕜 := ℂ) (toHardySpace S hS) (TauCeti.hardyBasis 0)
  have hsub := norm_sub_sq (𝕜 := ℂ) (toHardySpace S hS) (TauCeti.hardyBasis 0)
  rw [hinner, he₀] at hadd hsub
  simp only [RCLike.re_to_complex, Complex.one_re, mul_one, one_pow] at hadd hsub
  linarith

/-- Squared Hardy $\mathcal{H}_2$ norm $\|H\|_2^2$ of a discrete-time stable rational transfer
function $H \in \mathbb{R}(z)$, extended by $0$ outside the stable locus. -/
def h2NormSq (H : RatFunc ℝ) : ℝ := by
  classical
  exact if h : IsDiscreteStable H then ‖toHardySpace H h‖ ^ 2 else 0

theorem h2NormSq_def (H : RatFunc ℝ) :
    h2NormSq H = by classical exact if h : IsDiscreteStable H then ‖toHardySpace H h‖ ^ 2 else 0 :=
  rfl

@[simp]
theorem h2NormSq_of_isDiscreteStable {H : RatFunc ℝ} (hH : IsDiscreteStable H) :
    h2NormSq H = ‖toHardySpace H hH‖ ^ 2 := by
  rw [h2NormSq_def]; split_ifs; rfl

theorem h2NormSq_nonneg (H : RatFunc ℝ) : 0 ≤ h2NormSq H := by
  rw [h2NormSq_def]; split_ifs
  · exact sq_nonneg _
  · exact le_rfl

theorem h2NormSq_zero : h2NormSq 0 = 0 := by
  rw [h2NormSq_of_isDiscreteStable isDiscreteStable_zero, toHardySpace_zero, norm_zero, sq,
    zero_mul]

theorem h2NormSq_one : h2NormSq 1 = 1 := by
  rw [h2NormSq_of_isDiscreteStable isDiscreteStable_one, toHardySpace_one,
    TauCeti.hardyBasis.orthonormal.1 0, one_pow]

theorem h2NormSq_pos_of_ne_zero {H : RatFunc ℝ} (hH : IsDiscreteStable H) (hne : H ≠ 0) :
    0 < h2NormSq H := by
  rw [h2NormSq_of_isDiscreteStable hH]
  refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 => ?_)
  have hp : H.num.map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero (RatFunc.num_ne_zero hne)
  have hroots : ∀ n : ℕ, ((n + 2 : ℝ) : ℂ) ∈ (H.num.map (algebraMap ℝ ℂ)).roots := by
    intro n
    rw [Polynomial.mem_roots hp, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
    let w : ℂ := (((n + 2 : ℝ) : ℂ))⁻¹
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hw0 : w ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne')
    have hw_norm : ‖w‖ < 1 := by
      dsimp [w]
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn_pos]
      exact inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hdisk := diskFunction_toHardySpace_of_ne_zero H hH hw0 hw_norm
    rw [h0, TauCeti.HardySpace.diskFunction_zero] at hdisk
    have hnum0 : Polynomial.aeval w⁻¹ H.num = 0 :=
      (div_eq_zero_iff.mp hdisk.symm).resolve_right (aeval_inv_denom_ne_zero hH hw0 hw_norm)
    simpa [w] using hnum0
  have hinj : Function.Injective (fun n : ℕ => ((n + 2 : ℝ) : ℂ)) := fun m n hmn =>
    Nat.cast_injective (add_right_cancel (Complex.ofReal_injective hmn))
  refine (Set.infinite_range_of_injective hinj)
    ((H.num.map (algebraMap ℝ ℂ)).roots.toFinset.finite_toSet.subset ?_)
  rintro _ ⟨n, rfl⟩
  exact Multiset.mem_toFinset.mpr (hroots n)

theorem h2NormSq_add_one_eq_four_add_h2NormSq_sub_one {S : RatFunc ℝ} (hS : IsDiscreteStable S)
    (hinf : (toHardySpace S hS).diskFunction 0 = 1) :
    h2NormSq (S + 1) = 4 + h2NormSq (S - 1) := by
  have hadd : IsDiscreteStable (S + 1) := isDiscreteStable_add hS isDiscreteStable_one
  have hsub : IsDiscreteStable (S - 1) := isDiscreteStable_sub hS isDiscreteStable_one
  rw [h2NormSq_of_isDiscreteStable hadd, h2NormSq_of_isDiscreteStable hsub,
    toHardySpace_add hS isDiscreteStable_one hadd,
    toHardySpace_sub hS isDiscreteStable_one hsub, toHardySpace_one]
  exact norm_toHardySpace_add_one_sq hS hinf

end HardyEmbedding

/-! ### Section 4: Internal Stability and Linear Gaussian Systems -/

section LinearGaussian

/-- Internal stability of the closed-loop interconnection $(P, C)$: the loop is well-posed and
all closed-loop transfer functions are discrete-time stable. -/
def IsInternallyStable (P : Plant) (C : Controller) : Prop :=
  IsWellPosed P C ∧
    IsDiscreteStable (sensitivity P C) ∧
    IsDiscreteStable (sensitivity P C - 1) ∧
    IsDiscreteStable (C.Ly * P.p21 * sensitivity P C) ∧
    IsDiscreteStable (P.p12 * C.F * sensitivity P C) ∧
    IsDiscreteStable (transferEFromD P C) ∧
    IsDiscreteStable (C.F * sensitivity P C) ∧
    IsDiscreteStable (P.p22 * C.F * sensitivity P C)

theorem isInternallyStable_def (P : Plant) (C : Controller) :
    IsInternallyStable P C ↔
      IsWellPosed P C ∧ IsDiscreteStable (sensitivity P C) ∧
        IsDiscreteStable (sensitivity P C - 1) ∧
        IsDiscreteStable (C.Ly * P.p21 * sensitivity P C) ∧
        IsDiscreteStable (P.p12 * C.F * sensitivity P C) ∧
        IsDiscreteStable (transferEFromD P C) ∧
        IsDiscreteStable (C.F * sensitivity P C) ∧
        IsDiscreteStable (P.p22 * C.F * sensitivity P C) := Iff.rfl

theorem isInternallyStable_iff (P : Plant) (C : Controller) :
    IsInternallyStable P C ↔
      IsWellPosed P C ∧ IsDiscreteStable (sensitivity P C) ∧
        IsDiscreteStable (sensitivity P C - 1) ∧
        IsDiscreteStable (C.Ly * P.p21 * sensitivity P C) ∧
        IsDiscreteStable (P.p12 * C.F * sensitivity P C) ∧
        IsDiscreteStable (transferEFromD P C) ∧
        IsDiscreteStable (C.F * sensitivity P C) ∧
        IsDiscreteStable (P.p22 * C.F * sensitivity P C) := Iff.rfl

/-- Linear Gaussian feedback control system $(F, L, P, \gamma)$ with internally stabilizing
controller $C = (F, L_w, L_y)$ and positive additive coding-noise variance $\sigma_q^2 > 0$. -/
@[ext]
structure LinearGaussianSystem where
  /-- LTI plant $P$. -/
  plant : Plant
  /-- Feedback encoder-decoder controller $C = (F, L_w, L_y)$. -/
  controller : Controller
  /-- Additive white Gaussian coding-noise variance $\sigma_q^2$. -/
  noiseVar : ℝ
  /-- Internal stability of the closed-loop interconnection $(P, C)$. -/
  internallyStable : IsInternallyStable plant controller
  /-- Positivity of the coding-noise variance $\sigma_q^2 > 0$. -/
  noiseVar_pos : 0 < noiseVar

/-- Variance $\sigma_v^2 = \|S - 1\|_2^2 \sigma_q^2 + \|L_y P_{21} S\|_2^2$ of the encoder
output signal $v$. -/
def signalVar (sys : LinearGaussianSystem) : ℝ :=
  h2NormSq (sensitivity sys.plant sys.controller - 1) * sys.noiseVar +
    h2NormSq (sys.controller.Ly * sys.plant.p21 * sensitivity sys.plant sys.controller)

theorem signalVar_def (sys : LinearGaussianSystem) :
    signalVar sys =
      h2NormSq (sensitivity sys.plant sys.controller - 1) * sys.noiseVar +
        h2NormSq (sys.controller.Ly * sys.plant.p21 * sensitivity sys.plant sys.controller) := rfl

theorem signalVar_nonneg (sys : LinearGaussianSystem) : 0 ≤ signalVar sys :=
  add_nonneg (mul_nonneg (h2NormSq_nonneg _) sys.noiseVar_pos.le) (h2NormSq_nonneg _)

/-- Channel signal-to-noise ratio $\gamma = \sigma_v^2 / \sigma_q^2$. -/
def snr (sys : LinearGaussianSystem) : ℝ := signalVar sys / sys.noiseVar

theorem snr_def (sys : LinearGaussianSystem) : snr sys = signalVar sys / sys.noiseVar := rfl

theorem snr_nonneg (sys : LinearGaussianSystem) : 0 ≤ snr sys :=
  div_nonneg (signalVar_nonneg sys) sys.noiseVar_pos.le

/-- Minimal Gaussian coding rate $R = \frac{1}{2} \log_2(1 + \gamma)$ in bits per sample. -/
def codingRate (sys : LinearGaussianSystem) : ℝ := (1 / 2 : ℝ) * Real.logb 2 (1 + snr sys)

theorem codingRate_def (sys : LinearGaussianSystem) :
    codingRate sys = (1 / 2 : ℝ) * Real.logb 2 (1 + snr sys) := rfl

theorem codingRate_nonneg (sys : LinearGaussianSystem) : 0 ≤ codingRate sys :=
  mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) (by linarith [snr_nonneg sys]))

/-- Closed-loop output variance performance $D = \sigma_e^2$. -/
def performance (sys : LinearGaussianSystem) : ℝ :=
  h2NormSq (sys.plant.p11 +
    sys.plant.p12 * feedbackController sys.controller *
      (1 - sys.plant.p22 * feedbackController sys.controller)⁻¹ * sys.plant.p21) +
    h2NormSq (sys.plant.p12 * sys.controller.F * sensitivity sys.plant sys.controller) *
      sys.noiseVar

theorem performance_def (sys : LinearGaussianSystem) :
    performance sys =
      h2NormSq (sys.plant.p11 +
        sys.plant.p12 * feedbackController sys.controller *
          (1 - sys.plant.p22 * feedbackController sys.controller)⁻¹ * sys.plant.p21) +
        h2NormSq (sys.plant.p12 * sys.controller.F * sensitivity sys.plant sys.controller) *
          sys.noiseVar := rfl

theorem performance_nonneg (sys : LinearGaussianSystem) : 0 ≤ performance sys :=
  add_nonneg (h2NormSq_nonneg _) (mul_nonneg (h2NormSq_nonneg _) sys.noiseVar_pos.le)

/-- Explicit expression $\gamma = \|S - 1\|_2^2 + \frac{1}{\sigma_q^2} \|L_y P_{21} S\|_2^2$
for the channel signal-to-noise ratio. -/
theorem snr_eq (sys : LinearGaussianSystem) :
    snr sys =
      h2NormSq (sensitivity sys.plant sys.controller - 1) +
        (1 / sys.noiseVar) *
          h2NormSq (sys.controller.Ly * sys.plant.p21 * sensitivity sys.plant sys.controller) := by
  have hpos : sys.noiseVar ≠ 0 := sys.noiseVar_pos.ne'
  rw [snr_def, signalVar_def]; field_simp [hpos]

/-- The channel signal-to-noise ratio is always at least $\|S - 1\|_2^2$. -/
theorem snr_ge_sensitivity_sub_one_sq (sys : LinearGaussianSystem) :
    h2NormSq (sensitivity sys.plant sys.controller - 1) ≤ snr sys := by
  rw [snr_eq]
  exact le_add_of_nonneg_right
    (mul_nonneg (one_div_nonneg.mpr sys.noiseVar_pos.le) (h2NormSq_nonneg _))

/-- Strict inequality $\gamma > \|S - 1\|_2^2$ whenever $\|L_y P_{21} S\|_2^2 > 0$. -/
theorem snr_gt_sensitivity_sub_one_sq (sys : LinearGaussianSystem)
    (hpos :
      0 < h2NormSq (sys.controller.Ly * sys.plant.p21 * sensitivity sys.plant sys.controller)) :
    h2NormSq (sensitivity sys.plant sys.controller - 1) < snr sys := by
  rw [snr_eq]
  exact lt_add_of_pos_right _ (mul_pos (one_div_pos.mpr sys.noiseVar_pos) hpos)

theorem signalVar_eq_snr_mul_noiseVar (sys : LinearGaussianSystem) :
    signalVar sys = snr sys * sys.noiseVar := by
  rw [snr_def, div_mul_cancel₀ _ sys.noiseVar_pos.ne']

/-- Signal variance formula $\sigma_v^2 = \gamma (\gamma - \|S - 1\|_2^2)^{-1} \|L_y P_{21} S\|_2^2$
when $\gamma > \|S - 1\|_2^2$. -/
theorem signalVar_eq_of_snr_gt (sys : LinearGaussianSystem)
    (hgt : h2NormSq (sensitivity sys.plant sys.controller - 1) < snr sys) :
    signalVar sys =
      snr sys * (snr sys - h2NormSq (sensitivity sys.plant sys.controller - 1))⁻¹ *
        h2NormSq (sys.controller.Ly * sys.plant.p21 * sensitivity sys.plant sys.controller) := by
  have hsub_ne : snr sys - h2NormSq (sensitivity sys.plant sys.controller - 1) ≠ 0 :=
    (sub_pos.mpr hgt).ne'
  have hvar_ne : sys.noiseVar ≠ 0 := sys.noiseVar_pos.ne'
  have hdiff :
      snr sys - h2NormSq (sensitivity sys.plant sys.controller - 1) =
        (1 / sys.noiseVar) *
          h2NormSq (sys.controller.Ly * sys.plant.p21 * sensitivity sys.plant sys.controller) := by
    rw [snr_eq]; ring
  rw [hdiff, signalVar_eq_snr_mul_noiseVar]
  have hLy_ne :
      h2NormSq (sys.controller.Ly * sys.plant.p21 * sensitivity sys.plant sys.controller) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hdiff; exact hsub_ne hdiff
  field_simp [hvar_ne, hLy_ne]

/-- Equivalence between the controller-eliminated performance formula and the closed-loop
disturbance-to-error transfer function `transferEFromD`. -/
theorem performance_eq_transferEFromD (sys : LinearGaussianSystem) :
    performance sys =
      h2NormSq (transferEFromD sys.plant sys.controller) +
        h2NormSq (sys.plant.p12 * sys.controller.F * sensitivity sys.plant sys.controller) *
          sys.noiseVar := by
  rw [performance_def, (transferEFromD_eq_feedback sys.plant sys.controller
    sys.internallyStable.1).2]

end LinearGaussian

/-! ### Section 5: Szegő Kernel Sensitivity Lower Bound and Optimal Sensitivity Witness -/

section SzegoBound

/-- Szegő reproducing-kernel sensitivity lower bound: if $S \in \mathbb{R}(z)$ is discrete-time
stable with $S(\infty) = 1$ and $S(w^{-1}) = 0$ at a nonzero point $w$ in the open unit disk,
then $\|S - 1\|_2^2 \ge \|w\|^{-2} - 1$. -/
theorem h2NormSq_sub_one_ge_of_disk_zero {S : RatFunc ℝ} (hS : IsDiscreteStable S)
    (hinf : (toHardySpace S hS).diskFunction 0 = 1)
    (w : Metric.ball (0 : ℂ) 1) (hw : (w : ℂ) ≠ 0)
    (hzero : (toHardySpace S hS).diskFunction w = 0) :
    ‖(w : ℂ)‖⁻¹ ^ 2 - 1 ≤ h2NormSq (S - 1) := by
  have hsub : IsDiscreteStable (S - 1) := isDiscreteStable_sub hS isDiscreteStable_one
  rw [h2NormSq_of_isDiscreteStable hsub, toHardySpace_sub hS isDiscreteStable_one hsub,
    toHardySpace_one]
  let x := toHardySpace S hS
  let e₀ := TauCeti.hardyBasis 0
  let kw := TauCeti.HardySpace.reproducingKernel w
  have hw_ball : ‖(w : ℂ)‖ < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using w.property
  have hinner_e₀_x : ⟪e₀, x⟫_ℂ = 1 := by
    rw [← HilbertBasis.repr_apply_apply, TauCeti.hardyBasis_repr]
    have h0 := x.diskFunction_apply_zero
    rw [hinf] at h0; exact h0.symm
  have hinner_e₀_y : ⟪e₀, x - e₀⟫_ℂ = 0 := by
    rw [inner_sub_right, hinner_e₀_x,
      inner_self_eq_one_of_norm_eq_one (TauCeti.hardyBasis.orthonormal.1 0), sub_self]
  have hy_disk : (x - e₀).diskFunction w = -1 := by
    have hadd_disk := TauCeti.HardySpace.diskFunction_add (x - e₀) e₀ hw_ball
    rw [sub_add_cancel x e₀, hzero, TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero]
      at hadd_disk
    linear_combination -hadd_disk
  have hinner_diff : ⟪kw - e₀, x - e₀⟫_ℂ = -1 := by
    rw [inner_sub_left, TauCeti.HardySpace.inner_reproducingKernel, hy_disk, hinner_e₀_y, sub_zero]
  have hcs : 1 ≤ ‖kw - e₀‖ * ‖x - e₀‖ := by
    have hnorm := norm_inner_le_norm (𝕜 := ℂ) (kw - e₀) (x - e₀)
    rw [hinner_diff, norm_neg, norm_one] at hnorm; exact hnorm
  have hcs_sq : 1 ≤ ‖kw - e₀‖ ^ 2 * ‖x - e₀‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ zero_le_one hcs 2
  have hkw_sub_sq : ‖kw - e₀‖ ^ 2 = (1 - ‖(w : ℂ)‖ ^ 2)⁻¹ - 1 := by
    have h := norm_sub_sq (𝕜 := ℂ) kw e₀
    rw [TauCeti.HardySpace.norm_reproducingKernel_sq w,
      TauCeti.HardySpace.inner_reproducingKernel,
      TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero,
      TauCeti.hardyBasis.orthonormal.1 0] at h
    simp only [RCLike.re_to_complex, Complex.one_re, mul_one, one_pow] at h
    linarith
  have hw2_pos : 0 < ‖(w : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
  have hdefect_pos : 0 < 1 - ‖(w : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (w : ℂ)]
  have hkw_eq : ‖kw - e₀‖ ^ 2 = ‖(w : ℂ)‖ ^ 2 / (1 - ‖(w : ℂ)‖ ^ 2) := by
    rw [hkw_sub_sq]; field_simp [hdefect_pos.ne']; ring
  rw [hkw_eq] at hcs_sq
  rw [inv_pow, show (‖(w : ℂ)‖ ^ 2)⁻¹ - 1 = (1 - ‖(w : ℂ)‖ ^ 2) / ‖(w : ℂ)‖ ^ 2 by
    field_simp [hw2_pos.ne']]
  have h2 := mul_le_mul_of_nonneg_left hcs_sq
    (div_pos hdefect_pos hw2_pos).le
  have hcancel : ((1 - ‖(w : ℂ)‖ ^ 2) / ‖(w : ℂ)‖ ^ 2) *
      (‖(w : ℂ)‖ ^ 2 / (1 - ‖(w : ℂ)‖ ^ 2) * ‖x - e₀‖ ^ 2) = ‖x - e₀‖ ^ 2 := by
    field_simp [hw2_pos.ne', hdefect_pos.ne']
  linarith

/-- Specialization of the Szegő kernel bound to an unstable plant pole at $z = 2$ ($w = 1/2$):
any discrete-time stable sensitivity $S$ with $S(\infty) = 1$ and $S(2) = 0$ satisfies
$\|S - 1\|_2^2 \ge 3$. -/
theorem three_le_h2NormSq_sub_one_of_disk_half_zero {S : RatFunc ℝ} (hS : IsDiscreteStable S)
    (hinf : (toHardySpace S hS).diskFunction 0 = 1)
    (hzero : (toHardySpace S hS).diskFunction (1 / 2 : ℂ) = 0) :
    3 ≤ h2NormSq (S - 1) := by
  let w : Metric.ball (0 : ℂ) 1 := ⟨(1 / 2 : ℂ), by
    rw [Metric.mem_ball, dist_zero_right]; norm_num⟩
  have hbound := h2NormSq_sub_one_ge_of_disk_zero hS hinf w (by dsimp [w]; norm_num) hzero
  have hval : ‖(w : ℂ)‖⁻¹ ^ 2 - 1 = 3 := by dsimp [w]; norm_num
  linarith

/-- Optimal discrete-time stable sensitivity function $S(z) = \frac{z - 2}{z - 1/2}$ achieving
the minimum squared $\mathcal{H}_2$ norm $\|S - 1\|_2^2 = 3$ for an unstable pole at $z = 2$. -/
def optSensitivityTwo : RatFunc ℝ := (RatFunc.X - 2) / (RatFunc.X - 1 / 2)

theorem optSensitivityTwo_def : optSensitivityTwo = (RatFunc.X - 2) / (RatFunc.X - 1 / 2) := rfl

private theorem optSensitivityTwo_eq_div :
    optSensitivityTwo =
      algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X - Polynomial.C 2) /
        algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X - Polynomial.C (1 / 2)) := by
  rw [optSensitivityTwo_def]
  simp only [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_ofNat, map_div₀, map_one]

private theorem optSensitivityTwo_sub_one_eq_div :
    optSensitivityTwo - 1 =
      algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C (-3 / 2)) /
        algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X - Polynomial.C (1 / 2)) := by
  rw [optSensitivityTwo_eq_div]
  have hq : algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X - Polynomial.C (1 / 2)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero fun h0 => by
      have hev := congrArg (Polynomial.eval 0) h0; simp at hev
  rw [div_sub_one hq]
  congr 1
  simp only [map_sub, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  rw [sub_sub_sub_cancel_left, ← map_sub]; congr 1; norm_num

theorem isDiscreteStable_optSensitivityTwo : IsDiscreteStable optSensitivityTwo := by
  rw [optSensitivityTwo_eq_div]
  have hq : Polynomial.X - Polynomial.C (1 / 2 : ℝ) ≠ 0 := fun h0 => by
    have hev := congrArg (Polynomial.eval 0) h0; simp at hev
  refine isDiscreteStable_div hq ?_ fun z hz => ?_
  · rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  · simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Complex.coe_algebraMap] at hz
    rw [sub_eq_zero.mp hz]; norm_num

private def halfDiskPt : Metric.ball (0 : ℂ) 1 :=
  ⟨(1 / 2 : ℂ), by rw [Metric.mem_ball, dist_zero_right]; norm_num⟩

private def optSensitivityTwoSubOneHardy : TauCeti.HardySpace :=
  (-3 : ℂ) • TauCeti.HardySpace.reproducingKernel halfDiskPt + (3 : ℂ) • TauCeti.hardyBasis 0

private theorem toHardySpace_optSensitivityTwo_sub_one_eq
    (hsub : IsDiscreteStable (optSensitivityTwo - 1)) :
    toHardySpace (optSensitivityTwo - 1) hsub = optSensitivityTwoSubOneHardy := by
  refine eq_of_diskFunction_eqOn_ne_zero fun w hw0 hw => ?_
  have hq : Polynomial.X - Polynomial.C (1 / 2 : ℝ) ≠ 0 := fun h0 => by
    have hev := congrArg (Polynomial.eval 0) h0; simp at hev
  have hwinv_norm : 1 < ‖w⁻¹‖ := by
    rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hw0)).mpr hw
  have hqw : Polynomial.aeval w⁻¹ (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) ≠ 0 := by
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Complex.coe_algebraMap]
    intro h0; rw [sub_eq_zero.mp h0] at hwinv_norm; norm_num at hwinv_norm
  rw [diskFunction_toHardySpace_of_eq_div hsub hq optSensitivityTwo_sub_one_eq_div hw0 hw hqw]
  dsimp [optSensitivityTwoSubOneHardy]
  rw [TauCeti.HardySpace.diskFunction_add _ _ hw,
    TauCeti.HardySpace.diskFunction_smul _ (-3 : ℂ),
    TauCeti.HardySpace.diskFunction_smul _ (3 : ℂ),
    TauCeti.HardySpace.diskFunction_reproducingKernel _ hw,
    TauCeti.HardySpace.diskFunction_hardyBasis]
  simp only [Polynomial.aeval_C, map_sub, Polynomial.aeval_X, Complex.coe_algebraMap,
    Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_one,
    pow_zero, mul_one, halfDiskPt, starRingEnd_apply, star_div₀, star_one, star_ofNat]
  have h1 : (1 : ℂ) - (1 / 2 : ℂ) * w ≠ 0 := fun h0 => by
    have hw_eq : w = 2 := by linear_combination 2 * (sub_eq_zero.mp h0).symm
    rw [hw_eq] at hw; norm_num at hw
  have h2 : w⁻¹ - (1 / 2 : ℂ) ≠ 0 := fun h0 => by
    rw [sub_eq_zero.mp h0] at hwinv_norm; norm_num at hwinv_norm
  have h3 : (2 : ℂ) - w ≠ 0 := fun h0 => by
    have hw_eq : w = 2 := (sub_eq_zero.mp h0).symm
    rw [hw_eq] at hw; norm_num at hw
  field_simp [hw0, h1, h2, h3]; ring

theorem h2NormSq_optSensitivityTwo_sub_one : h2NormSq (optSensitivityTwo - 1) = 3 := by
  have hsub : IsDiscreteStable (optSensitivityTwo - 1) :=
    isDiscreteStable_sub isDiscreteStable_optSensitivityTwo isDiscreteStable_one
  rw [h2NormSq_of_isDiscreteStable hsub, toHardySpace_optSensitivityTwo_sub_one_eq hsub]
  have hinner :
      ⟪(-3 : ℂ) • TauCeti.HardySpace.reproducingKernel halfDiskPt,
        (3 : ℂ) • TauCeti.hardyBasis 0⟫_ℂ = -9 := by
    rw [inner_smul_left, inner_smul_right,
      TauCeti.HardySpace.inner_reproducingKernel halfDiskPt (TauCeti.hardyBasis 0),
      TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero]
    simp only [starRingEnd_apply]; norm_num
  have hk_norm : ‖(-3 : ℂ) • TauCeti.HardySpace.reproducingKernel halfDiskPt‖ ^ 2 = 12 := by
    rw [norm_smul, mul_pow, TauCeti.HardySpace.norm_reproducingKernel_sq halfDiskPt]
    dsimp [halfDiskPt]; norm_num
  have he_norm : ‖(3 : ℂ) • TauCeti.hardyBasis 0‖ ^ 2 = 9 := by
    rw [norm_smul, mul_pow, TauCeti.hardyBasis.orthonormal.1 0]; norm_num
  calc
    ‖optSensitivityTwoSubOneHardy‖ ^ 2
        = ‖(-3 : ℂ) • TauCeti.HardySpace.reproducingKernel halfDiskPt +
            (3 : ℂ) • TauCeti.hardyBasis 0‖ ^ 2 := rfl
    _ = ‖(-3 : ℂ) • TauCeti.HardySpace.reproducingKernel halfDiskPt‖ ^ 2 +
          2 * RCLike.re ⟪(-3 : ℂ) • TauCeti.HardySpace.reproducingKernel halfDiskPt,
            (3 : ℂ) • TauCeti.hardyBasis 0⟫_ℂ +
          ‖(3 : ℂ) • TauCeti.hardyBasis 0‖ ^ 2 :=
        norm_add_sq (𝕜 := ℂ) _ _
    _ = 12 + 2 * (-9) + 9 := by
        rw [hk_norm, hinner, he_norm]
        simp only [RCLike.re_to_complex, Complex.neg_re, Complex.re_ofNat]
    _ = 3 := by norm_num

theorem h2NormSq_optSensitivityTwo_add_one : h2NormSq (optSensitivityTwo + 1) = 7 := by
  have hS := isDiscreteStable_optSensitivityTwo
  have hsub : IsDiscreteStable (optSensitivityTwo - 1) :=
    isDiscreteStable_sub hS isDiscreteStable_one
  have hdecomp : optSensitivityTwo = (optSensitivityTwo - 1) + 1 := (sub_add_cancel _ _).symm
  have hadd_eq : toHardySpace optSensitivityTwo hS =
      toHardySpace (optSensitivityTwo - 1) hsub + toHardySpace 1 isDiscreteStable_one := by
    have h := toHardySpace_add hsub isDiscreteStable_one (hdecomp ▸ hS)
    convert h using 2
  have hinf : (toHardySpace optSensitivityTwo hS).diskFunction 0 = 1 := by
    rw [hadd_eq, TauCeti.HardySpace.diskFunction_add _ _ (by norm_num),
      toHardySpace_optSensitivityTwo_sub_one_eq hsub, toHardySpace_one]
    dsimp [optSensitivityTwoSubOneHardy]
    rw [TauCeti.HardySpace.diskFunction_add _ _ (by norm_num),
      TauCeti.HardySpace.diskFunction_smul _ (-3 : ℂ),
      TauCeti.HardySpace.diskFunction_smul _ (3 : ℂ),
      TauCeti.HardySpace.diskFunction_reproducingKernel _ (by norm_num),
      TauCeti.HardySpace.diskFunction_hardyBasis]
    norm_num
  rw [h2NormSq_add_one_eq_four_add_h2NormSq_sub_one hS hinf, h2NormSq_optSensitivityTwo_sub_one]
  norm_num

end SzegoBound

/-! ### Section 6: Concrete Benchmark Plant and Stabilizing Controller Witness -/

section Example1Witness

private def example1NumPoly : ℝ[X] := Polynomial.C 0.165

private def example1DenomPoly : ℝ[X] :=
  (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 0.5789)

private def example1CtrlNumPoly : ℝ[X] :=
  Polynomial.C ((2 * 0.5789 - (2 + 0.5789) ^ 2) / 0.165) * Polynomial.X +
    Polynomial.C ((2 * 0.5789 * (2 + 0.5789)) / 0.165)

private def example1CtrlDenomPoly : ℝ[X] := Polynomial.X + Polynomial.C (2 + 0.5789)

private theorem example1DenomPoly_ne_zero : example1DenomPoly ≠ 0 := fun h0 => by
  have hev := congrArg (Polynomial.eval 0) h0; simp [example1DenomPoly] at hev; norm_num at hev

private theorem example1CtrlDenomPoly_ne_zero : example1CtrlDenomPoly ≠ 0 := fun h0 => by
  have hev := congrArg (Polynomial.eval 0) h0
  simp [example1CtrlDenomPoly] at hev; norm_num at hev

private theorem example1_bezout_poly :
    example1DenomPoly * example1CtrlDenomPoly - example1NumPoly * example1CtrlNumPoly =
      Polynomial.X ^ 3 := by
  apply Polynomial.funext; intro x
  simp only [example1DenomPoly, example1CtrlDenomPoly, example1NumPoly, example1CtrlNumPoly,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_pow]
  have hc : (0.165 : ℝ) ≠ 0 := by norm_num
  field_simp [hc]; ring

private theorem isDiscreteStable_div_X_cube {p : ℝ[X]} (hdeg : p.natDegree ≤ 3) :
    IsDiscreteStable
      (algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X ^ 3)) := by
  have hq : (Polynomial.X : ℝ[X]) ^ 3 ≠ 0 := pow_ne_zero 3 (Polynomial.X_ne_zero (R := ℝ))
  refine isDiscreteStable_div hq (by simpa using hdeg) fun z hz => ?_
  rw [map_pow, Polynomial.aeval_X, pow_eq_zero_iff (by norm_num : 3 ≠ 0)] at hz
  simp [hz]

/-- Benchmark open-loop unstable plant $P_{ij}(z) = \frac{0.165}{(z - 2)(z - 0.5789)}$ with
unstable pole at $z = 2$ and stable pole at $z = 0.5789$. -/
def example1Plant : Plant :=
  let g := RatFunc.C 0.165 / ((RatFunc.X - 2) * (RatFunc.X - RatFunc.C 0.5789))
  { p11 := g, p12 := g, p21 := g, p22 := g }

/-- Explicit proper rational feedback controller stabilizing `example1Plant` by placing all
closed-loop poles at the origin $z = 0$. -/
def example1Controller : Controller where
  F := 1
  Lw := 0
  Ly :=
    (RatFunc.C ((2 * 0.5789 - (2 + 0.5789) ^ 2) / 0.165) * RatFunc.X +
      RatFunc.C ((2 * 0.5789 * (2 + 0.5789)) / 0.165)) /
      (RatFunc.X + RatFunc.C (2 + 0.5789))

private theorem example1_plant_eq_div :
    example1Plant.p22 =
      algebraMap ℝ[X] (RatFunc ℝ) example1NumPoly /
        algebraMap ℝ[X] (RatFunc ℝ) example1DenomPoly := by
  dsimp [example1Plant, example1NumPoly, example1DenomPoly]
  simp only [map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_ofNat]

private theorem example1_Ly_eq_div :
    example1Controller.Ly =
      algebraMap ℝ[X] (RatFunc ℝ) example1CtrlNumPoly /
        algebraMap ℝ[X] (RatFunc ℝ) example1CtrlDenomPoly := by
  dsimp [example1Controller, example1CtrlNumPoly, example1CtrlDenomPoly]
  simp only [map_add, map_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C]

theorem example1Controller_F_proper : IsProper example1Controller.F := isProper_one

theorem example1Controller_Lw_proper : IsProper example1Controller.Lw := isProper_zero

private theorem example1_ctrlNum_natDegree_le_one : example1CtrlNumPoly.natDegree ≤ 1 := by
  dsimp [example1CtrlNumPoly]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
  simpa using Polynomial.natDegree_C_mul_X_pow_le
    ((2 * 0.5789 - (2 + 0.5789) ^ 2) / 0.165) 1

private theorem example1_ctrlDenom_natDegree : example1CtrlDenomPoly.natDegree = 1 :=
  Polynomial.natDegree_X_add_C _

theorem example1Controller_Ly_proper : IsProper example1Controller.Ly := by
  rw [example1_Ly_eq_div]
  refine isProper_div example1CtrlDenomPoly_ne_zero ?_
  rw [example1_ctrlDenom_natDegree]
  exact example1_ctrlNum_natDegree_le_one

private theorem example1_sensitivity_eq_div :
    sensitivity example1Plant example1Controller =
      algebraMap ℝ[X] (RatFunc ℝ) (example1DenomPoly * example1CtrlDenomPoly) /
        algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X ^ 3) := by
  have hQ := RatFunc.algebraMap_ne_zero example1DenomPoly_ne_zero
  have hD := RatFunc.algebraMap_ne_zero example1CtrlDenomPoly_ne_zero
  have hbez := congrArg (algebraMap ℝ[X] (RatFunc ℝ)) example1_bezout_poly
  simp only [map_sub, map_mul] at hbez
  have hLw : example1Controller.Lw = 0 := rfl
  have hF : example1Controller.F = 1 := rfl
  rw [sensitivity_def, hLw, hF, example1_plant_eq_div, example1_Ly_eq_div,
    zero_mul, sub_zero, mul_one, div_mul_div_comm, one_sub_div (mul_ne_zero hQ hD),
    hbez, inv_div, map_mul]

private theorem example1_transferWFromD_eq_div :
    example1Controller.Ly * example1Plant.p21 *
        sensitivity example1Plant example1Controller =
      algebraMap ℝ[X] (RatFunc ℝ) (example1NumPoly * example1CtrlNumPoly) /
        algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X ^ 3) := by
  have hQ := RatFunc.algebraMap_ne_zero example1DenomPoly_ne_zero
  have hD := RatFunc.algebraMap_ne_zero example1CtrlDenomPoly_ne_zero
  have hX3 := RatFunc.algebraMap_ne_zero (pow_ne_zero 3 (Polynomial.X_ne_zero (R := ℝ)))
  have hp21 : example1Plant.p21 = example1Plant.p22 := rfl
  rw [hp21, example1_Ly_eq_div, example1_plant_eq_div, example1_sensitivity_eq_div,
    div_mul_div_comm, div_mul_div_comm, map_mul, map_mul,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero hD hQ) hX3) hX3]
  ring

private theorem example1_transferEFromQ_eq_div :
    example1Plant.p12 * example1Controller.F *
        sensitivity example1Plant example1Controller =
      algebraMap ℝ[X] (RatFunc ℝ) (example1NumPoly * example1CtrlDenomPoly) /
        algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X ^ 3) := by
  have hQ := RatFunc.algebraMap_ne_zero example1DenomPoly_ne_zero
  have hX3 := RatFunc.algebraMap_ne_zero (pow_ne_zero 3 (Polynomial.X_ne_zero (R := ℝ)))
  have hp12 : example1Plant.p12 = example1Plant.p22 := rfl
  have hF : example1Controller.F = 1 := rfl
  rw [hp12, hF, example1_plant_eq_div, example1_sensitivity_eq_div, mul_one,
    div_mul_div_comm, map_mul, map_mul, div_eq_div_iff (mul_ne_zero hQ hX3) hX3]
  ring

/-- The benchmark plant and controller form an internally stable closed-loop system. -/
theorem example1_isInternallyStable : IsInternallyStable example1Plant example1Controller := by
  have hQ := RatFunc.algebraMap_ne_zero example1DenomPoly_ne_zero
  have hD := RatFunc.algebraMap_ne_zero example1CtrlDenomPoly_ne_zero
  have hX3 := RatFunc.algebraMap_ne_zero (pow_ne_zero 3 (Polynomial.X_ne_zero (R := ℝ)))
  have hwp : IsWellPosed example1Plant example1Controller := by
    refine ⟨by dsimp [example1Controller]; norm_num, fun h0 => ?_⟩
    have hinv := congrArg Inv.inv h0
    rw [← sensitivity_def, example1_sensitivity_eq_div, inv_zero] at hinv
    exact div_ne_zero (RatFunc.algebraMap_ne_zero
      (mul_ne_zero example1DenomPoly_ne_zero example1CtrlDenomPoly_ne_zero)) hX3 hinv
  have hS : IsDiscreteStable (sensitivity example1Plant example1Controller) := by
    rw [example1_sensitivity_eq_div]
    refine isDiscreteStable_div_X_cube (Polynomial.natDegree_mul_le.trans ?_)
    have hdeg_q : example1DenomPoly.natDegree ≤ 2 := by
      dsimp [example1DenomPoly]
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
    have hdeg_d := example1_ctrlDenom_natDegree
    omega
  have hLyP21S :
      IsDiscreteStable
        (example1Controller.Ly * example1Plant.p21 *
          sensitivity example1Plant example1Controller) := by
    rw [example1_transferWFromD_eq_div]
    refine isDiscreteStable_div_X_cube (Polynomial.natDegree_mul_le.trans ?_)
    have hdeg_p : example1NumPoly.natDegree = 0 := Polynomial.natDegree_C _
    have hdeg_n := example1_ctrlNum_natDegree_le_one
    omega
  have hP12FS :
      IsDiscreteStable
        (example1Plant.p12 * example1Controller.F *
          sensitivity example1Plant example1Controller) := by
    rw [example1_transferEFromQ_eq_div]
    refine isDiscreteStable_div_X_cube (Polynomial.natDegree_mul_le.trans ?_)
    have hdeg_p : example1NumPoly.natDegree = 0 := Polynomial.natDegree_C _
    have hdeg_d := example1_ctrlDenom_natDegree
    omega
  have hEd : IsDiscreteStable (transferEFromD example1Plant example1Controller) := by
    have hbez := congrArg (algebraMap ℝ[X] (RatFunc ℝ)) example1_bezout_poly
    simp only [map_sub, map_mul] at hbez
    have hEd_eq :
        transferEFromD example1Plant example1Controller =
          algebraMap ℝ[X] (RatFunc ℝ) (example1NumPoly * example1CtrlDenomPoly) /
            algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X ^ 3) := by
      have hp11 : example1Plant.p11 = example1Plant.p22 := rfl
      have hp21 : example1Plant.p21 = example1Plant.p22 := rfl
      rw [transferEFromD_def, mul_assoc (example1Plant.p12 * example1Controller.F *
          sensitivity example1Plant example1Controller), example1_transferEFromQ_eq_div,
        hp11, hp21, example1_Ly_eq_div, example1_plant_eq_div, div_mul_div_comm,
        div_mul_div_comm, map_mul, div_add_div _ _ hQ (mul_ne_zero hX3 (mul_ne_zero hD hQ)),
        div_eq_div_iff (mul_ne_zero hQ (mul_ne_zero hX3 (mul_ne_zero hD hQ))) hX3]
      linear_combination -(algebraMap ℝ[X] (RatFunc ℝ) example1NumPoly *
        algebraMap ℝ[X] (RatFunc ℝ) example1DenomPoly *
        algebraMap ℝ[X] (RatFunc ℝ) example1CtrlDenomPoly *
        algebraMap ℝ[X] (RatFunc ℝ) ((Polynomial.X : ℝ[X]) ^ 3)) * hbez
    rw [hEd_eq, ← example1_transferEFromQ_eq_div]; exact hP12FS
  refine ⟨hwp, hS, isDiscreteStable_sub hS isDiscreteStable_one, hLyP21S, hP12FS, hEd, ?_, ?_⟩
  · have hF : example1Controller.F = 1 := rfl; rw [hF, one_mul]; exact hS
  · have hp12 : example1Plant.p12 = example1Plant.p22 := rfl; rw [← hp12]; exact hP12FS

theorem example1_transferWFromD_h2NormSq_pos :
    0 < h2NormSq
      (example1Controller.Ly * example1Plant.p21 *
        sensitivity example1Plant example1Controller) := by
  refine h2NormSq_pos_of_ne_zero example1_isInternallyStable.2.2.2.1 ?_
  rw [example1_transferWFromD_eq_div]
  refine div_ne_zero (RatFunc.algebraMap_ne_zero fun h0 => ?_)
    (RatFunc.algebraMap_ne_zero (pow_ne_zero 3 (Polynomial.X_ne_zero (R := ℝ))))
  have hev := congrArg (Polynomial.eval 0) h0
  simp [example1NumPoly, example1CtrlNumPoly] at hev; norm_num at hev

theorem example1_transferEFromQ_h2NormSq_pos :
    0 < h2NormSq
      (example1Plant.p12 * example1Controller.F *
        sensitivity example1Plant example1Controller) := by
  refine h2NormSq_pos_of_ne_zero example1_isInternallyStable.2.2.2.2.1 ?_
  rw [example1_transferEFromQ_eq_div]
  refine div_ne_zero (RatFunc.algebraMap_ne_zero fun h0 => ?_)
    (RatFunc.algebraMap_ne_zero (pow_ne_zero 3 (Polynomial.X_ne_zero (R := ℝ))))
  have hev := congrArg (Polynomial.eval 0) h0
  simp [example1NumPoly, example1CtrlDenomPoly] at hev; norm_num at hev

/-- Concrete linear Gaussian system witness built from `example1Plant`, `example1Controller`,
and unit coding-noise variance $\sigma_q^2 = 1$. -/
def example1LinearGaussianSystem : LinearGaussianSystem where
  plant := example1Plant
  controller := example1Controller
  noiseVar := 1
  internallyStable := example1_isInternallyStable
  noiseVar_pos := zero_lt_one

end Example1Witness

end Papers.arxiv_2201_05488
