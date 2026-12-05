/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin J. Gander, Hui Zhang, "Schwarz
   methods by domain truncation", arXiv:2207.09791v1, https://arxiv.org/abs/2207.09791, DOI:
   https://doi.org/10.1017/s0962492922000034. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09791.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stretched PML Sturm–Liouville Eigenproblems and Coordinate Rescaling Invariance

Stretched-coordinate PML Sturm–Liouville eigenfrequencies and eigenfunctions on `[-D, Y + D]` and
Remark 3.1 coordinate rescaling invariance from Section 3 of M. J. Gander and H. Zhang (2022),
*Schwarz methods by domain truncation* (`arXiv:2207.09791v1`), formalized under standard Lean
axioms.

## Main declarations

* Stretched PML Sturm–Liouville eigenproblem: `pmlExtProfile`, `pmlStretchY`, `pmlCoordY`,
  `pmlSturmFreq`, `pmlCosineMode`, `pmlSineMode`, `pmlStretchY_eq_ode_pmlStretch_bottom`,
  `pmlCoordY_top`, `pmlCosineMode_sturmLiouville`, `pmlSineMode_sturmLiouville`.
* Coordinate rescaling invariance: `rescale2D`, `partialX_rescale2D`, `laplacian2D_rescale2D`,
  `ellipticOp_rescale2D`, `ellipticOp_rescale2D_eq_zero_iff`, `ellipticOp_rescale2D_rectDomain_iff`,
  `robinLeftOp_rescale2D`, `robinRightOp_rescale2D`, `ventcellRightOp_rescale2D`.
* Concrete witnesses: `rescale2D_invariance_witness_positive`,
  `rescale2D_invariance_witness_negative`, `pmlSturmLiouville_witness_positive`,
  `pmlSturmLiouville_witness_negative`.

## Source correspondence

Read against `paper.tex` (`arXiv:2207.09791v1`):
* Sec. 3, Remark 3.1 (lines 1854–1887): `rescale2D`, `ellipticOp_rescale2D`,
  `ellipticOp_rescale2D_eq_zero_iff`, `ellipticOp_rescale2D_rectDomain_iff`,
  `robinLeftOp_rescale2D`, `robinRightOp_rescale2D`, `ventcellRightOp_rescale2D`.
* Sec. 3, `\label{eqpml}` (lines 2180–2203): `pmlExtProfile`,
  `pmlStretchY`, `pmlCoordY`, `pmlSturmFreq`, `pmlCosineMode`, `pmlSineMode`,
  `pmlStretchY_eq_ode_pmlStretch_bottom`, `pmlCoordY_top`, `pmlCosineMode_sturmLiouville`,
  `pmlSineMode_sturmLiouville`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_09791

open Filter MeasureTheory Set
open scoped Interval Topology

section SliceHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma contDiffAt_sliceX {n : WithTop ℕ∞} {u : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ n u p) : ContDiffAt ℝ n (fun x ↦ u (x, p.2)) p.1 :=
  hu.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

private lemma contDiffAt_sliceY {n : WithTop ℕ∞} {u : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ n u p) : ContDiffAt ℝ n (fun y ↦ u (p.1, y)) p.2 :=
  hu.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)

private lemma contDiffAt_deriv_of_two {f : ℝ → E} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 1 (deriv f) x :=
  (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffAt_const

end SliceHelpers

private lemma deriv_const_mul_complex (c : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    deriv (fun t ↦ c * f t) x = c * deriv f x := by
  simp

/-! ### 1. Stretched PML Sturm–Liouville Eigenfrequencies on `[-D, Y + D]` -/

section PMLSturmLiouville

/-- Continuous PML absorption extension on `[-D, Y + D]`: `0` on `[0, Y]`, `σ(-y)` below `0`,
and `σ(y - Y)` above `Y`. -/
noncomputable def pmlExtProfile (Y : ℝ) (σ : ℝ → ℂ) (y : ℝ) : ℂ :=
  if y < 0 then σ (-y) else if y ≤ Y then 0 else σ (y - Y)
/-- Complex vertical PML stretching function `s̃(y) = (1 - i σ_ext(y))⁻¹`. -/
noncomputable def pmlStretchY (Y : ℝ) (σ : ℝ → ℂ) (y : ℝ) : ℂ :=
  (1 - Complex.I * pmlExtProfile Y σ y)⁻¹
/-- Global complex stretched coordinate `z̃(y) = ∫_{-D}^y (1 - i σ_ext(t)) dt`. -/
noncomputable def pmlCoordY (Y D : ℝ) (σ : ℝ → ℂ) (y : ℝ) : ℂ :=
  ∫ t in (-D)..y, (1 - Complex.I * pmlExtProfile Y σ t)
/-- Complex PML Sturm–Liouville eigenfrequency `ξ_j = j * π / (Y + (2 - i γ) D)`. -/
noncomputable def pmlSturmFreq (Y D : ℝ) (γ : ℂ) (j : ℕ) : ℂ :=
  ((j : ℂ) * (Real.pi : ℂ)) / ((Y : ℂ) + (2 - Complex.I * γ) * (D : ℂ))
/-- Stretched-coordinate PML Neumann mode `cos (ξ * z̃(y))`. -/
noncomputable def pmlCosineMode (Y D : ℝ) (σ : ℝ → ℂ) (ξ : ℂ) (y : ℝ) : ℂ :=
  Complex.cos (ξ * pmlCoordY Y D σ y)
/-- Stretched-coordinate PML Dirichlet mode `sin (ξ * z̃(y))`. -/
noncomputable def pmlSineMode (Y D : ℝ) (σ : ℝ → ℂ) (ξ : ℂ) (y : ℝ) : ℂ :=
  Complex.sin (ξ * pmlCoordY Y D σ y)

theorem pmlExtProfile_def (Y : ℝ) (σ : ℝ → ℂ) (y : ℝ) :
    pmlExtProfile Y σ y = if y < 0 then σ (-y) else if y ≤ Y then 0 else σ (y - Y) := rfl
theorem pmlStretchY_def (Y : ℝ) (σ : ℝ → ℂ) (y : ℝ) :
    pmlStretchY Y σ y = (1 - Complex.I * pmlExtProfile Y σ y)⁻¹ := rfl
theorem pmlCoordY_def (Y D : ℝ) (σ : ℝ → ℂ) (y : ℝ) :
    pmlCoordY Y D σ y = ∫ t in (-D)..y, (1 - Complex.I * pmlExtProfile Y σ t) := rfl
theorem pmlSturmFreq_def (Y D : ℝ) (γ : ℂ) (j : ℕ) :
    pmlSturmFreq Y D γ j =
      ((j : ℂ) * (Real.pi : ℂ)) / ((Y : ℂ) + (2 - Complex.I * γ) * (D : ℂ)) := rfl
theorem pmlCosineMode_def (Y D : ℝ) (σ : ℝ → ℂ) (ξ : ℂ) (y : ℝ) :
    pmlCosineMode Y D σ ξ y = Complex.cos (ξ * pmlCoordY Y D σ y) := rfl
theorem pmlSineMode_def (Y D : ℝ) (σ : ℝ → ℂ) (ξ : ℂ) (y : ℝ) :
    pmlSineMode Y D σ ξ y = Complex.sin (ξ * pmlCoordY Y D σ y) := rfl

@[simp, grind =] theorem pmlCoordY_bottom (Y D : ℝ) (σ : ℝ → ℂ) :
    pmlCoordY Y D σ (-D) = 0 := by simp [pmlCoordY_def]
@[simp, grind =] theorem pmlSturmFreq_zero (Y D : ℝ) (γ : ℂ) :
    pmlSturmFreq Y D γ 0 = 0 := by simp [pmlSturmFreq_def]
@[simp, grind =] theorem pmlCosineMode_bottom (Y D : ℝ) (σ : ℝ → ℂ) (ξ : ℂ) :
    pmlCosineMode Y D σ ξ (-D) = 1 := by simp [pmlCosineMode_def]
@[simp, grind =] theorem pmlSineMode_bottom (Y D : ℝ) (σ : ℝ → ℂ) (ξ : ℂ) :
    pmlSineMode Y D σ ξ (-D) = 0 := by simp [pmlSineMode_def]

private lemma pmlExtProfile_pieces {Y : ℝ} {σ : ℝ → ℂ} (hY : 0 ≤ Y) (hσ0 : σ 0 = 0) :
    (∀ y ≤ 0, pmlExtProfile Y σ y = σ (-y)) ∧
    (∀ y ∈ Icc 0 Y, pmlExtProfile Y σ y = 0) ∧
    (∀ y, Y ≤ y → pmlExtProfile Y σ y = σ (y - Y)) := by
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩ <;> rw [pmlExtProfile_def] <;>
    split_ifs with h1 h2
  · rfl
  · simp [le_antisymm hy (not_lt.mp h1), hσ0]
  · linarith
  · linarith [hy.1]
  · rfl
  · linarith [hy.2]
  · linarith
  · simp [le_antisymm h2 hy, hσ0]
  · rfl

/-- On `[0, Y]`, `pmlStretchY` equals `1`. -/
theorem pmlStretchY_eq_one_on_Icc {Y : ℝ} (σ : ℝ → ℂ) {y : ℝ} (hy : y ∈ Icc 0 Y) :
    pmlStretchY Y σ y = 1 := by
  rw [pmlStretchY_def, pmlExtProfile_def]; split_ifs with h1 h2
  · linarith [hy.1]
  · simp
  · linarith [hy.2]

/-- On the bottom PML layer `y ≤ 0`, `pmlStretchY` coincides with `ODE.pmlStretch (-I) σ`. -/
theorem pmlStretchY_eq_ode_pmlStretch_bottom {Y : ℝ} {σ : ℝ → ℂ} (hY : 0 ≤ Y) (hσ0 : σ 0 = 0)
    {y : ℝ} (hy : y ≤ 0) : pmlStretchY Y σ y = ODE.pmlStretch (-Complex.I) σ y := by
  rw [pmlStretchY_def, ODE.pmlStretch_def, (pmlExtProfile_pieces hY hσ0).1 y hy]; congr 1; ring

private lemma continuousOn_pmlExtProfile {Y D : ℝ} {σ : ℝ → ℂ}
    (hY : 0 ≤ Y) (hD : 0 ≤ D) (hcont : ContinuousOn σ (Icc 0 D)) (hσ0 : σ 0 = 0) :
    ContinuousOn (pmlExtProfile Y σ) (Icc (-D) (Y + D)) := by
  have hp := pmlExtProfile_pieces hY hσ0
  have h1 : ContinuousOn (pmlExtProfile Y σ) (Icc (-D) 0) :=
    (hcont.comp continuous_neg.continuousOn fun y (hy : y ∈ Icc (-D) 0) ↦
      ⟨neg_nonneg.mpr hy.2, neg_le.mp hy.1⟩).congr fun _ hy ↦ hp.1 _ hy.2
  have h2 : ContinuousOn (pmlExtProfile Y σ) (Icc 0 Y) :=
    continuousOn_const.congr fun _ hy ↦ hp.2.1 _ hy
  have h3 : ContinuousOn (pmlExtProfile Y σ) (Icc Y (Y + D)) :=
    (hcont.comp (continuous_sub_right Y).continuousOn fun y (hy : y ∈ Icc Y (Y + D)) ↦
      ⟨sub_nonneg.mpr hy.1, by linarith [hy.2]⟩).congr fun _ hy ↦ hp.2.2 _ hy.1
  have hu : Icc (-D) (Y + D) = (Icc (-D) 0 ∪ Icc 0 Y) ∪ Icc Y (Y + D) := by
    rw [Icc_union_Icc_eq_Icc (neg_nonpos.mpr hD) hY,
      Icc_union_Icc_eq_Icc (by linarith) (by linarith)]
  rw [hu]
  exact (h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc).union_of_isClosed h3
    (isClosed_Icc.union isClosed_Icc) isClosed_Icc

/-- Complex stretched length on `[-D, Y + D]`: `∫_0^D σ = D * γ / 2` gives
`pmlCoordY Y D σ (Y + D) = Y + (2 - i γ) D`. -/
theorem pmlCoordY_top {Y D : ℝ} {γ : ℂ} {σ : ℝ → ℂ}
    (hY : 0 ≤ Y) (hD : 0 ≤ D) (hcont : ContinuousOn σ (Icc 0 D)) (hσ0 : σ 0 = 0)
    (hint : ∫ t in (0 : ℝ)..D, σ t = (D : ℂ) * γ / 2) :
    pmlCoordY Y D σ (Y + D) = (Y : ℂ) + (2 - Complex.I * γ) * (D : ℂ) := by
  have hp := pmlExtProfile_pieces hY hσ0
  have hci : ContinuousOn (fun t ↦ (1 : ℂ) - Complex.I * pmlExtProfile Y σ t)
      (Icc (-D) (Y + D)) :=
    continuousOn_const.sub (continuousOn_const.mul (continuousOn_pmlExtProfile hY hD hcont hσ0))
  have hint1 : IntervalIntegrable (fun t ↦ (1 : ℂ) - Complex.I * pmlExtProfile Y σ t)
      volume (-D) 0 :=
    (hci.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have hint2 : IntervalIntegrable (fun t ↦ (1 : ℂ) - Complex.I * pmlExtProfile Y σ t)
      volume 0 Y :=
    (hci.mono (Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable_of_Icc hY
  have hint3 : IntervalIntegrable (fun t ↦ (1 : ℂ) - Complex.I * pmlExtProfile Y σ t)
      volume Y (Y + D) :=
    (hci.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (by linarith)
  have hbot : (∫ t in (-D)..0, (1 : ℂ) - Complex.I * pmlExtProfile Y σ t) =
      (D : ℂ) - Complex.I * ((D : ℂ) * γ / 2) := by
    have hσ1 : IntervalIntegrable (fun t ↦ σ (-t)) volume (-D) 0 :=
      (hcont.comp continuous_neg.continuousOn fun t (ht : t ∈ Icc (-D) 0) ↦
        ⟨neg_nonneg.mpr ht.2, neg_le.mp ht.1⟩).intervalIntegrable_of_Icc (by linarith)
    rw [intervalIntegral.integral_congr (g := fun t ↦ (1 : ℂ) - Complex.I * σ (-t)) fun t ht ↦ by
        rw [uIcc_of_le (by linarith)] at ht; rw [hp.1 t ht.2],
      intervalIntegral.integral_sub intervalIntegrable_const (hσ1.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_neg (f := σ) (a := -D) (b := 0), neg_zero, neg_neg, hint]
    simp [Complex.real_smul]
  have hmid : (∫ t in (0 : ℝ)..Y, (1 : ℂ) - Complex.I * pmlExtProfile Y σ t) = (Y : ℂ) := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℂ)) fun t ht ↦ by
        rw [uIcc_of_le hY] at ht; rw [hp.2.1 t ht, mul_zero, sub_zero],
      intervalIntegral.integral_const]; simp [Complex.real_smul]
  have htop : (∫ t in Y..(Y + D), (1 : ℂ) - Complex.I * pmlExtProfile Y σ t) =
      (D : ℂ) - Complex.I * ((D : ℂ) * γ / 2) := by
    have hσ2 : IntervalIntegrable (fun t ↦ σ (t - Y)) volume Y (Y + D) :=
      (hcont.comp (continuous_sub_right Y).continuousOn fun t (ht : t ∈ Icc Y (Y + D)) ↦
        ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩).intervalIntegrable_of_Icc (by linarith)
    rw [intervalIntegral.integral_congr (g := fun t ↦ (1 : ℂ) - Complex.I * σ (t - Y)) fun t ht ↦ by
        rw [uIcc_of_le (by linarith)] at ht; rw [hp.2.2 t ht.1],
      intervalIntegral.integral_sub intervalIntegrable_const (hσ2.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (f := σ) Y, sub_self, add_sub_cancel_left, hint]
    simp [Complex.real_smul]
  rw [pmlCoordY_def,
    ← intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3,
    ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hbot, hmid, htop]; ring

private lemma pmlExtProfile_ne_zero_on_Icc {Y D : ℝ} {σ : ℝ → ℂ}
    (hY : 0 ≤ Y) (hσ0 : σ 0 = 0) (hne : ∀ t ∈ Icc 0 D, 1 - Complex.I * σ t ≠ 0)
    {y : ℝ} (hy : y ∈ Icc (-D) (Y + D)) : 1 - Complex.I * pmlExtProfile Y σ y ≠ 0 := by
  have hp := pmlExtProfile_pieces hY hσ0
  by_cases h0 : y < 0
  · rw [hp.1 y h0.le]; exact hne (-y) ⟨neg_nonneg.mpr h0.le, neg_le.mp hy.1⟩
  · by_cases h1 : y ≤ Y
    · rw [hp.2.1 y ⟨not_lt.mp h0, h1⟩]; simp
    · rw [hp.2.2 y (le_of_not_ge h1)]
      exact hne (y - Y) ⟨sub_nonneg.mpr (le_of_not_ge h1), by linarith [hy.2]⟩

private lemma pmlTrigMode_ode {Y D : ℝ} {σ : ℝ → ℂ} {ξ a b : ℂ}
    (hY : 0 ≤ Y) (hD : 0 ≤ D) (hlen_pos : 0 < Y + 2 * D)
    (hcont : ContinuousOn σ (Icc 0 D)) (hσ0 : σ 0 = 0)
    (hne : ∀ t ∈ Icc 0 D, 1 - Complex.I * σ t ≠ 0) :
    let I := Icc (-D) (Y + D)
    let ϕ : ℝ → ℂ := fun y ↦
      a * Complex.cos (ξ * pmlCoordY Y D σ y) + b * Complex.sin (ξ * pmlCoordY Y D σ y)
    (∀ y ∈ I, HasDerivWithinAt ϕ ((1 - Complex.I * pmlExtProfile Y σ y) *
      (-a * ξ * Complex.sin (ξ * pmlCoordY Y D σ y) +
        b * ξ * Complex.cos (ξ * pmlCoordY Y D σ y))) I y) ∧
    (∀ y ∈ I, -pmlStretchY Y σ y *
      derivWithin (fun t ↦ pmlStretchY Y σ t * derivWithin ϕ I t) I y = ξ ^ 2 * ϕ y) := by
  dsimp only; set I := Icc (-D) (Y + D)
  set ϕ : ℝ → ℂ := fun y ↦
    a * Complex.cos (ξ * pmlCoordY Y D σ y) + b * Complex.sin (ξ * pmlCoordY Y D σ y)
  have hud : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by linarith)
  have hci : ContinuousOn (fun t ↦ (1 : ℂ) - Complex.I * pmlExtProfile Y σ t) I :=
    continuousOn_const.sub (continuousOn_const.mul (continuousOn_pmlExtProfile hY hD hcont hσ0))
  have hlin : ∀ (c d : ℂ) {y : ℝ}, y ∈ I →
      HasDerivWithinAt (fun t ↦ c * Complex.cos (ξ * pmlCoordY Y D σ t) +
          d * Complex.sin (ξ * pmlCoordY Y D σ t))
        ((1 - Complex.I * pmlExtProfile Y σ y) *
          (-c * ξ * Complex.sin (ξ * pmlCoordY Y D σ y) +
            d * ξ * Complex.cos (ξ * pmlCoordY Y D σ y))) I y := fun c d {y} hy ↦ by
    have := Fact.mk hy
    have hz : HasDerivWithinAt (pmlCoordY Y D σ) (1 - Complex.I * pmlExtProfile Y σ y) I y :=
      intervalIntegral.integral_hasDerivWithinAt_right
        ((hci.mono (Icc_subset_Icc le_rfl hy.2)).intervalIntegrable_of_Icc hy.1)
        (hci.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc y) (hci.continuousWithinAt hy)
    have h := (((Complex.hasDerivAt_cos _).comp_hasDerivWithinAt y (hz.const_mul ξ)).const_mul c)
      |>.fun_add
        (((Complex.hasDerivAt_sin _).comp_hasDerivWithinAt y (hz.const_mul ξ)).const_mul d)
    change HasDerivWithinAt (fun t ↦ c * Complex.cos (ξ * pmlCoordY Y D σ t) +
      d * Complex.sin (ξ * pmlCoordY Y D σ t)) _ I y at h; convert h using 1; ring
  have hflux : EqOn (fun t ↦ pmlStretchY Y σ t * derivWithin ϕ I t)
      (fun t ↦ (b * ξ) * Complex.cos (ξ * pmlCoordY Y D σ t) +
        (-a * ξ) * Complex.sin (ξ * pmlCoordY Y D σ t)) I := fun t ht ↦ by
    dsimp only; rw [(hlin a b ht).derivWithin (hud t ht), pmlStretchY_def]
    have hnt := pmlExtProfile_ne_zero_on_Icc hY hσ0 hne ht; field_simp [hnt]; ring
  refine ⟨fun _ hy ↦ hlin a b hy, fun y hy ↦ ?_⟩
  have hd := (hlin (b * ξ) (-a * ξ) hy).congr hflux (hflux hy)
  rw [hd.derivWithin (hud y hy), pmlStretchY_def]
  have hny := pmlExtProfile_ne_zero_on_Icc hY hσ0 hne hy; field_simp [hny]; ring

/-- Stretched PML Neumann Sturm–Liouville theorem on `[-D, Y + D]` (`j : ℕ`). -/
theorem pmlCosineMode_sturmLiouville {Y D : ℝ} {γ : ℂ} {σ : ℝ → ℂ} (j : ℕ)
    (hY : 0 ≤ Y) (hD : 0 ≤ D) (hlen_pos : 0 < Y + 2 * D)
    (hcont : ContinuousOn σ (Icc 0 D)) (hσ0 : σ 0 = 0)
    (hne : ∀ t ∈ Icc 0 D, 1 - Complex.I * σ t ≠ 0)
    (hint : ∫ t in (0 : ℝ)..D, σ t = (D : ℂ) * γ / 2)
    (hLne : (Y : ℂ) + (2 - Complex.I * γ) * (D : ℂ) ≠ 0) :
    let ξ := pmlSturmFreq Y D γ j; let s := pmlStretchY Y σ
    let ϕ := pmlCosineMode Y D σ ξ; let I := Icc (-D) (Y + D)
    (∀ y ∈ I, -s y * derivWithin (fun t ↦ s t * derivWithin ϕ I t) I y = ξ ^ 2 * ϕ y) ∧
    derivWithin ϕ I (-D) = 0 ∧ derivWithin ϕ I (Y + D) = 0 := by
  dsimp only; set ξ := pmlSturmFreq Y D γ j; set I := Icc (-D) (Y + D)
  have hud : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by linarith)
  have hode := pmlTrigMode_ode (Y := Y) (D := D) (σ := σ) (ξ := ξ) (a := 1) (b := 0)
    hY hD hlen_pos hcont hσ0 hne
  have heq : pmlCosineMode Y D σ ξ = fun y ↦
      1 * Complex.cos (ξ * pmlCoordY Y D σ y) + 0 * Complex.sin (ξ * pmlCoordY Y D σ y) := by
    ext y; simp [pmlCosineMode_def]
  rw [heq]
  have htop_arg : ξ * pmlCoordY Y D σ (Y + D) = (j : ℂ) * (Real.pi : ℂ) := by
    rw [pmlCoordY_top hY hD hcont hσ0 hint, show ξ = pmlSturmFreq Y D γ j from rfl,
      pmlSturmFreq_def, div_mul_cancel₀ _ hLne]
  refine ⟨hode.2,
    by have hm : -D ∈ I := ⟨le_rfl, by linarith⟩
       rw [(hode.1 (-D) hm).derivWithin (hud (-D) hm), pmlCoordY_bottom]; simp,
    by have hm : Y + D ∈ I := ⟨by linarith, le_rfl⟩
       rw [(hode.1 (Y + D) hm).derivWithin (hud (Y + D) hm), htop_arg,
         Complex.sin_nat_mul_pi]; simp⟩

/-- Stretched PML Dirichlet Sturm–Liouville theorem on `[-D, Y + D]` (`1 ≤ j`, nontrivial). -/
theorem pmlSineMode_sturmLiouville {Y D : ℝ} {γ : ℂ} {σ : ℝ → ℂ} {j : ℕ}
    (hj : 1 ≤ j) (hY : 0 ≤ Y) (hD : 0 ≤ D) (hlen_pos : 0 < Y + 2 * D)
    (hcont : ContinuousOn σ (Icc 0 D)) (hσ0 : σ 0 = 0)
    (hne : ∀ t ∈ Icc 0 D, 1 - Complex.I * σ t ≠ 0)
    (hint : ∫ t in (0 : ℝ)..D, σ t = (D : ℂ) * γ / 2)
    (hLne : (Y : ℂ) + (2 - Complex.I * γ) * (D : ℂ) ≠ 0) :
    let ξ := pmlSturmFreq Y D γ j; let s := pmlStretchY Y σ
    let ϕ := pmlSineMode Y D σ ξ; let I := Icc (-D) (Y + D)
    (∀ y ∈ I, -s y * derivWithin (fun t ↦ s t * derivWithin ϕ I t) I y = ξ ^ 2 * ϕ y) ∧
    ϕ (-D) = 0 ∧ ϕ (Y + D) = 0 ∧ ∃ y ∈ I, ϕ y ≠ 0 := by
  dsimp only; set ξ := pmlSturmFreq Y D γ j; set I := Icc (-D) (Y + D)
  have hud : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by linarith)
  have hode := pmlTrigMode_ode (Y := Y) (D := D) (σ := σ) (ξ := ξ) (a := 0) (b := 1)
    hY hD hlen_pos hcont hσ0 hne
  have heq : pmlSineMode Y D σ ξ = fun y ↦
      0 * Complex.cos (ξ * pmlCoordY Y D σ y) + 1 * Complex.sin (ξ * pmlCoordY Y D σ y) := by
    ext y; simp [pmlSineMode_def]
  have htop_arg : ξ * pmlCoordY Y D σ (Y + D) = (j : ℂ) * (Real.pi : ℂ) := by
    rw [pmlCoordY_top hY hD hcont hσ0 hint, show ξ = pmlSturmFreq Y D γ j from rfl,
      pmlSturmFreq_def, div_mul_cancel₀ _ hLne]
  refine ⟨by rw [heq]; exact hode.2, pmlSineMode_bottom Y D σ ξ,
    by rw [pmlSineMode_def, htop_arg, Complex.sin_nat_mul_pi], ?_⟩
  by_contra hall; push Not at hall
  have hmem : -D ∈ I := ⟨le_rfl, by linarith⟩
  have hzero : derivWithin (pmlSineMode Y D σ ξ) I (-D) = 0 := by
    have hc : EqOn (pmlSineMode Y D σ ξ) (fun _ ↦ (0 : ℂ)) I := hall
    rw [derivWithin_congr hc (hall (-D) hmem)]; simp
  rw [heq, (hode.1 (-D) hmem).derivWithin (hud (-D) hmem), pmlCoordY_bottom] at hzero
  simp only [neg_zero, zero_mul, Complex.sin_zero, mul_zero, one_mul, Complex.cos_zero, zero_add,
    mul_one] at hzero
  have hξ : ξ ≠ 0 := div_ne_zero (mul_ne_zero
    (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hj))
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hLne
  exact mul_ne_zero (pmlExtProfile_ne_zero_on_Icc hY hσ0 hne hmem) hξ hzero

end PMLSturmLiouville

/-! ### 2. Coordinate Rescaling Invariance -/

section Rescaling

/-- Isotropic coordinate rescaling `v(x, y) = u(Y * x, Y * y)`. -/
def rescale2D (Y : ℝ) (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := u (Y * p.1, Y * p.2)

theorem rescale2D_def (Y : ℝ) (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    rescale2D Y u p = u (Y * p.1, Y * p.2) := rfl
@[simp, grind =] theorem rescale2D_one (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    rescale2D 1 u p = u p := by simp [rescale2D_def]
@[simp, grind =] theorem rescale2D_zero (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    rescale2D 0 u p = u (0, 0) := by simp [rescale2D_def]

private lemma deriv_comp_mul_left {f : ℝ → ℂ} {Y x : ℝ} (hf : DifferentiableAt ℝ f (Y * x)) :
    deriv (fun t ↦ f (Y * t)) x = (Y : ℂ) * deriv f (Y * x) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Y * t) Y x := by simpa using (hasDerivAt_id x).const_mul Y
  simpa [Function.comp_def, Complex.real_smul] using (hf.hasDerivAt.scomp x h1).deriv

private lemma deriv_deriv_comp_mul_left {f : ℝ → ℂ} {Y x : ℝ} (hf : ContDiffAt ℝ 2 f (Y * x)) :
    deriv (deriv (fun t ↦ f (Y * t))) x = (Y : ℂ) ^ 2 * deriv (deriv f) (Y * x) := by
  have hcont_mul : ContinuousAt (fun t : ℝ ↦ Y * t) x := continuousAt_const.mul continuousAt_id
  have hev : deriv (fun t ↦ f (Y * t)) =ᶠ[𝓝 x] fun t ↦ (Y : ℂ) * deriv f (Y * t) := by
    filter_upwards [hcont_mul.preimage_mem_nhds (hf.eventually (by decide))] with t ht
    change ContDiffAt ℝ 2 f (Y * t) at ht
    exact deriv_comp_mul_left (ht.differentiableAt (by norm_num))
  rw [hev.deriv_eq, deriv_const_mul_complex,
    deriv_comp_mul_left ((contDiffAt_deriv_of_two hf).differentiableAt one_ne_zero)]; ring

/-- Chain rule for `partialX` under `rescale2D Y` when `u` is `C¹` at `(Y * p.1, Y * p.2)`. -/
theorem partialX_rescale2D (Y : ℝ) {u : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 1 u (Y * p.1, Y * p.2)) :
    partialX (rescale2D Y u) p = (Y : ℂ) * partialX u (Y * p.1, Y * p.2) :=
  deriv_comp_mul_left ((contDiffAt_sliceX hu).differentiableAt one_ne_zero)

/-- Scaling of `laplacian2D` under `rescale2D Y` when `u` is `C²` at `(Y * p.1, Y * p.2)`. -/
theorem laplacian2D_rescale2D (Y : ℝ) {u : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u (Y * p.1, Y * p.2)) :
    laplacian2D (rescale2D Y u) p = (Y : ℂ) ^ 2 * laplacian2D u (Y * p.1, Y * p.2) := by
  rw [laplacian2D_def, partialXX_def, partialYY_def]; simp_rw [rescale2D_def]
  rw [deriv_deriv_comp_mul_left (f := fun x ↦ u (x, Y * p.2)) (contDiffAt_sliceX hu),
    deriv_deriv_comp_mul_left (f := fun y ↦ u (Y * p.1, y)) (contDiffAt_sliceY hu),
    laplacian2D_def, partialXX_def, partialYY_def]; ring

/-- Pointwise rescaling identity: `(Y^2 η - Δ) (rescale2D Y u) p = Y^2 ((η - Δ) u) (Y p)`. -/
theorem ellipticOp_rescale2D (η : ℂ) (Y : ℝ) {u : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u (Y * p.1, Y * p.2)) :
    ellipticOp ((Y : ℂ) ^ 2 * η) (rescale2D Y u) p =
      (Y : ℂ) ^ 2 * ellipticOp η u (Y * p.1, Y * p.2) := by
  rw [ellipticOp_def, rescale2D_def, laplacian2D_rescale2D Y hu, ellipticOp_def]; ring

/-- Pointwise scaling invariance for `Y ≠ 0`. -/
theorem ellipticOp_rescale2D_eq_zero_iff (η : ℂ) {Y : ℝ} (hY : Y ≠ 0) {u : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u (Y * p.1, Y * p.2)) :
    ellipticOp ((Y : ℂ) ^ 2 * η) (rescale2D Y u) p = 0 ↔
      ellipticOp η u (Y * p.1, Y * p.2) = 0 := by
  rw [ellipticOp_rescale2D η Y hu, mul_eq_zero, sq_eq_zero_iff, Complex.ofReal_eq_zero]
  exact or_iff_right hY

/-- Rescaled rectangle membership equivalence for `0 < Y`. -/
theorem rescale2D_mem_rectDomain_iff {X Y : ℝ} (hY : 0 < Y) {p : ℝ × ℝ} :
    (Y * p.1, Y * p.2) ∈ rectDomain X Y ↔ p ∈ rectDomain (X / Y) 1 := by
  simp only [mem_rectDomain, mul_pos_iff_of_pos_left hY, lt_div_iff₀' hY,
    mul_lt_iff_lt_one_right hY]

/-- Domain-level scaling invariance (justifying `Y = 1` WLOG): for `0 < Y` and `C²` `u`,
`(Y^2 η - Δ) (rescale2D Y u) = 0` on `(0, X / Y) × (0, 1)` iff `(η - Δ) u = 0` on
`(0, X) × (0, Y)`. -/
theorem ellipticOp_rescale2D_rectDomain_iff (η : ℂ) {X Y : ℝ} (hY : 0 < Y) {u : ℝ × ℝ → ℂ}
    (hu : ∀ q ∈ rectDomain X Y, ContDiffAt ℝ 2 u q) :
    (∀ p ∈ rectDomain (X / Y) 1, ellipticOp ((Y : ℂ) ^ 2 * η) (rescale2D Y u) p = 0) ↔
      (∀ q ∈ rectDomain X Y, ellipticOp η u q = 0) := by
  refine ⟨fun hv ⟨x, y⟩ hq ↦ ?_, fun hu0 p hp ↦ ?_⟩
  · have hp : (x / Y, y / Y) ∈ rectDomain (X / Y) 1 := by
      rwa [← rescale2D_mem_rectDomain_iff hY, mul_div_cancel₀ _ hY.ne', mul_div_cancel₀ _ hY.ne']
    have hres := hv (x / Y, y / Y) hp
    rw [ellipticOp_rescale2D_eq_zero_iff η hY.ne'
      (by simpa only [mul_div_cancel₀ _ hY.ne'] using hu (x, y) hq)] at hres
    simpa only [mul_div_cancel₀ _ hY.ne'] using hres
  · have hq := (rescale2D_mem_rectDomain_iff hY).mpr hp
    rw [ellipticOp_rescale2D_eq_zero_iff η hY.ne' (hu _ hq)]; exact hu0 _ hq

/-- Scaling of `robinLeftOp` under `rescale2D Y` when `u` is `C¹` at `(Y * p.1, Y * p.2)`. -/
theorem robinLeftOp_rescale2D (p_l : ℂ) (Y : ℝ) {u : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 1 u (Y * p.1, Y * p.2)) :
    robinLeftOp ((Y : ℂ) * p_l) (rescale2D Y u) p =
      (Y : ℂ) * robinLeftOp p_l u (Y * p.1, Y * p.2) := by
  rw [robinLeftOp_def, partialX_rescale2D Y hu, rescale2D_def, robinLeftOp_def]; ring

/-- Scaling of `robinRightOp` under `rescale2D Y` when `u` is `C¹` at `(Y * p.1, Y * p.2)`. -/
theorem robinRightOp_rescale2D (p_r : ℂ) (Y : ℝ) {u : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 1 u (Y * p.1, Y * p.2)) :
    robinRightOp ((Y : ℂ) * p_r) (rescale2D Y u) p =
      (Y : ℂ) * robinRightOp p_r u (Y * p.1, Y * p.2) := by
  rw [robinRightOp_def, partialX_rescale2D Y hu, rescale2D_def, robinRightOp_def]; ring

/-- Scaling of `ventcellRightOp` under `rescale2D Y` (`Y ≠ 0`) when `u` is `C²` at
`(Y * p.1, Y * p.2)`. -/
theorem ventcellRightOp_rescale2D (p_v q_v : ℂ) {Y : ℝ} (hY : Y ≠ 0) {u : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u (Y * p.1, Y * p.2)) :
    ventcellRightOp ((Y : ℂ) * p_v) (q_v / (Y : ℂ)) (rescale2D Y u) p =
      (Y : ℂ) * ventcellRightOp p_v q_v u (Y * p.1, Y * p.2) := by
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY
  rw [ventcellRightOp_def, partialX_rescale2D Y (hu.of_le (by norm_num)), partialYY_def]
  simp_rw [rescale2D_def]
  rw [deriv_deriv_comp_mul_left (f := fun y ↦ u (Y * p.1, y)) (contDiffAt_sliceY hu),
    ventcellRightOp_def, partialYY_def]; field_simp [hY']

end Rescaling

/-! ### 3. Concrete Positive and Negative Witnesses -/

section Witnesses

private lemma hasDerivAt_exp_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) (c * Complex.exp (c * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
  have h := (Complex.hasDerivAt_exp (c * (t : ℂ))).comp t h1
  change HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) _ t at h; convert h using 1; ring

private lemma contDiff_exp_fst : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Complex.exp (p.1 : ℂ)) :=
  (ContDiff.restrict_scalars (𝕜' := ℂ) ℝ Complex.contDiff_exp).comp
    (Complex.ofRealCLM.contDiff.comp contDiff_fst)

private lemma partialXX_exp_fst (x y : ℝ) :
    partialXX (fun p : ℝ × ℝ ↦ Complex.exp (p.1 : ℂ)) (x, y) = Complex.exp (x : ℂ) := by
  have h1 : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ Complex.exp (t : ℂ)) (Complex.exp (s : ℂ)) s :=
    fun s ↦ by simpa using hasDerivAt_exp_mul 1 s
  rw [partialXX_def, show deriv (fun s : ℝ ↦ Complex.exp (s : ℂ)) =
    fun s : ℝ ↦ Complex.exp (s : ℂ) from funext fun s ↦ (h1 s).deriv]; exact (h1 x).deriv

/-- Positive `Y`-rescaling witness (`Y = 2, X = 4, η = 1`). -/
theorem rescale2D_invariance_witness_positive :
    let u : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (p.1 : ℂ)
    (∀ q ∈ rectDomain 4 2, ellipticOp 1 u q = 0) ∧
    (∀ p ∈ rectDomain (4 / 2) 1, ellipticOp ((2 : ℂ) ^ 2 * 1) (rescale2D 2 u) p = 0) := by
  dsimp only
  have hu0 : ∀ q ∈ rectDomain 4 2, ellipticOp 1 (fun p : ℝ × ℝ ↦ Complex.exp (p.1 : ℂ)) q = 0 :=
    fun ⟨x, y⟩ _ ↦ by rw [ellipticOp_def, laplacian2D_def, partialXX_exp_fst, partialYY_def]; simp
  exact ⟨hu0, (ellipticOp_rescale2D_rectDomain_iff 1 (by norm_num)
    (fun _ _ ↦ contDiff_exp_fst.contDiffAt)).mpr hu0⟩

/-- Negative `Y`-rescaling witness: omitting the `Y^2` factor breaks the PDE for `rescale2D 2 u`. -/
theorem rescale2D_invariance_witness_negative :
    ellipticOp 1 (rescale2D 2 (fun p : ℝ × ℝ ↦ Complex.exp (p.1 : ℂ))) (0, 0) ≠ 0 := by
  rw [ellipticOp_def, rescale2D_def, laplacian2D_rescale2D (2 : ℝ) contDiff_exp_fst.contDiffAt,
    laplacian2D_def, partialXX_exp_fst, partialYY_def]
  simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, deriv_const,
    add_zero, Complex.ofReal_ofNat]; norm_num

/-- Positive stretched PML Sturm–Liouville witness (`Y = 1, D = 1, γ = 1, σ(t) = t, j = 1`). -/
theorem pmlSturmLiouville_witness_positive :
    let σ : ℝ → ℂ := fun t ↦ (t : ℂ); let ξ := pmlSturmFreq 1 1 1 1
    let s := pmlStretchY 1 σ; let ϕ := pmlSineMode 1 1 σ ξ
    pmlCoordY 1 1 σ (1 + 1) = 3 - Complex.I ∧
    (∀ y ∈ Icc (-1 : ℝ) (1 + 1),
      -s y * derivWithin (fun t ↦ s t * derivWithin ϕ (Icc (-1) (1 + 1)) t)
        (Icc (-1) (1 + 1)) y = ξ ^ 2 * ϕ y) ∧
    ϕ (-1) = 0 ∧ ϕ (1 + 1) = 0 ∧ ∃ y ∈ Icc (-1 : ℝ) (1 + 1), ϕ y ≠ 0 := by
  dsimp only
  have hcont : ContinuousOn (fun t : ℝ ↦ (t : ℂ)) (Icc 0 1) :=
    Complex.ofRealCLM.continuous.continuousOn
  have hint : ∫ t in (0 : ℝ)..1, (t : ℂ) = (1 : ℂ) * 1 / 2 := by
    rw [intervalIntegral.integral_ofReal, integral_id]; norm_num
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, 1 - Complex.I * (t : ℂ) ≠ 0 :=
    fun _ _ h0 ↦ by simpa using congrArg Complex.re h0
  have hLne : ((1 : ℝ) : ℂ) + (2 - Complex.I * 1) * ((1 : ℝ) : ℂ) ≠ 0 :=
    fun h0 ↦ by have hre := congrArg Complex.re h0; norm_num at hre
  have htop := pmlCoordY_top (Y := 1) (D := 1) (γ := 1) (σ := fun t : ℝ ↦ (t : ℂ))
    zero_le_one zero_le_one hcont (by simp) hint
  have hsl := pmlSineMode_sturmLiouville (Y := 1) (D := 1) (γ := 1) (σ := fun t : ℝ ↦ (t : ℂ))
    (j := 1) le_rfl zero_le_one zero_le_one (by norm_num) hcont (by simp) hne hint hLne
  exact ⟨by rw [htop]; norm_num; ring, hsl.1, hsl.2.1, hsl.2.2.1, hsl.2.2.2⟩

/-- Negative PML index witness: at `j = 0`, `pmlSineMode` is identically `0` whereas
`pmlCosineMode` is `1 ≠ 0`. -/
theorem pmlSturmLiouville_witness_negative :
    (∀ y : ℝ, pmlSineMode 1 1 (fun t : ℝ ↦ (t : ℂ)) (pmlSturmFreq 1 1 1 0) y = 0) ∧
    pmlCosineMode 1 1 (fun t : ℝ ↦ (t : ℂ)) (pmlSturmFreq 1 1 1 0) 0 ≠ 0 := by
  simp [pmlSineMode_def, pmlCosineMode_def]

end Witnesses

end Papers.arxiv_2207_09791
