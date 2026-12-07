module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Blaschke, Ondřej Nicolas Karpíšek,
   "Mechanization of scalar field theory in 1+1 dimensions", arXiv:2202.05675 (v2),
   https://arxiv.org/abs/2202.05675. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.JumpCalculus
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.BanachLocalTheory.KoenigSchuettFourier
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Piecewise-Linear Mech-Field, Heaviside Sum, and Fourier Representation

This module formalizes the kinematic construction, piecewise-linear representation, weak
derivative, and Fourier representation of a mechanized 1+1-dimensional scalar field from
Sections II.A–II.B of Filip Blaschke and Ondřej Nicolas Karpíšek,
*Mechanization of scalar field theory in 1+1 dimensions* (`arXiv:2202.05675v2`):

* **Kinematics and piecewise-linear geometry**: joint field values `jointPhi` interpolating
  between fixed asymptotic vacua `vL` and `vR`, segment widths `segWidth`, field jumps `segJump`,
  segment slopes `segSlope`, extended slopes `extSlope` (with `0` on the outer half-lines), and
  slope jumps `slopeJump`.
* **Continuous mech-field, Heaviside sum, and weak derivative**: the continuous piecewise-linear
  field `mechField` defined via slope jumps and `|z - x a|`, its segmentwise evaluation formulas,
  agreement with the Heaviside step representation `mechFieldHeaviside`, and its piecewise
  derivative `mechFieldDeriv` (`hasDerivAt_mechField` away from joints).
* **Fourier representation and moment matching**: complex Fourier coefficients `mechFourierCoeff`,
  real cosine-difference integrand `mechFourierRealIntegrand`, exact Fourier inversion to
  `mechField z` for every `z : ℝ`, discrete moment identities (`∑ a, slopeJump ... a = 0` and
  `∑ a, slopeJump ... a * x a = -(vR - vL)`), and explicit Taylor remainder bounds around `ξ = 0`.

## Main declarations

* `jointPhi`, `segWidth`, `segJump`, `segSlope`, `extSlope`, `slopeJump`: discrete mech-field
  variables and finite differences.
* `sum_slopeJump`, `sum_slopeJump_mul_sub`, `sum_slopeJump_mul`: zeroth and first moment
  identities for slope jumps.
* `mechField`, `continuous_mechField`, `mechField_eq_vL_add_sum_max_sub`,
  `mechField_eq_left_of_le`, `mechField_eq_right_of_le`, `mechField_eq_on_segment`,
  `mechFieldHeaviside`, `mechField_eq_heavisideStep_sum_off_joints`, `mechFieldDeriv`,
  `hasDerivAt_mechField`, `deriv_mechField_ae`: piecewise-linear field, Heaviside form, and
  differentiability away from joints.
* `mechFourierCoeff`, `mechFourierRealIntegrand`, `mechFourier_real_pairing`,
  `integrable_mechFourierRealIntegrand`, `integral_mechFourierRealIntegrand`,
  `integral_mechFourier_complex`, `slopeJumpMoment`, `mechFourierTaylorCoeff`,
  `mechFourierTaylorPoly`, `norm_mechFourierCoeff_sub_taylor_le`,
  `norm_mechFourierCoeff_sub_taylor_le_of_eq`: Fourier representation, inversion identity, and
  Taylor moment expansion.

## Source correspondence

* `master2.tex` (`arXiv:2202.05675v2`), Sections II.A–II.B:
  * Section II.A (–): `jointPhi`, `segWidth`, `segJump`,
    `segSlope`, `extSlope`, `slopeJump`, `mechField`, `mechFieldHeaviside`, `mechFieldDeriv`.
  * Section II.B: `mechFourierCoeff`, `mechFourierRealIntegrand`,
    `mechFourier_real_pairing`, `integral_mechFourierRealIntegrand`, `integral_mechFourier_complex`,
    `slopeJumpMoment`, `norm_mechFourierCoeff_sub_taylor_le`.

## Formalization Notes

None in the sections formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2202_05675

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

/-! ### 1. Discrete Mech-Field Kinematics & Geometry -/

section DiscreteKinematics

/-- Joint field values `φ₀, …, φ_N` interpolating between left vacuum `vL` at index `0`,
interior values `φ a` at index `a + 1`, and right vacuum `vR` at index `N` (for `N ≥ 1`). -/
def jointPhi (N : ℕ) (vL vR : ℝ) (φ : Fin (N - 1) → ℝ) (i : Fin (N + 1)) : ℝ :=
  if h0 : i.1 = 0 then vL
  else if hN : i.1 < N then φ ⟨i.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero h0) hN⟩
  else vR

theorem jointPhi_def (N : ℕ) (vL vR : ℝ) (φ : Fin (N - 1) → ℝ) (i : Fin (N + 1)) :
    jointPhi N vL vR φ i =
      if h0 : i.1 = 0 then vL
      else if hN : i.1 < N then φ ⟨i.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero h0) hN⟩
      else vR := rfl

@[simp]
theorem jointPhi_zero (N : ℕ) (vL vR : ℝ) (φ : Fin (N - 1) → ℝ) :
    jointPhi N vL vR φ 0 = vL := by
  simp [jointPhi]

@[simp]
theorem jointPhi_last {N : ℕ} (hN : 1 ≤ N) (vL vR : ℝ) (φ : Fin (N - 1) → ℝ) :
    jointPhi N vL vR φ ⟨N, Nat.lt_succ_self N⟩ = vR := by
  have h0 : N ≠ 0 := by omega
  simp [jointPhi, h0]

@[simp]
theorem jointPhi_interior {N : ℕ} (vL vR : ℝ) (φ : Fin (N - 1) → ℝ) (a : Fin (N - 1)) :
    jointPhi N vL vR φ ⟨a.1 + 1, by omega⟩ = φ a := by
  have h2 : a.1 + 1 < N := by omega
  simp [jointPhi, h2]

/-- Spatial width `Δx_a = x_{a+1} - x_a` of the `a`-th interior segment. -/
def segWidth {N : ℕ} (x : Fin (N + 1) → ℝ) (a : Fin N) : ℝ :=
  x a.succ - x a.castSucc

theorem segWidth_def {N : ℕ} (x : Fin (N + 1) → ℝ) (a : Fin N) :
    segWidth x a = x a.succ - x a.castSucc := rfl

@[simp]
theorem segWidth_apply {N : ℕ} (x : Fin (N + 1) → ℝ) (a : Fin N) :
    segWidth x a = x a.succ - x a.castSucc := rfl

theorem segWidth_nonneg_of_monotone {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : Monotone x) (a : Fin N) :
    0 ≤ segWidth x a :=
  sub_nonneg.mpr (hx a.castSucc_le_succ)

theorem segWidth_pos_of_strictMono {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x) (a : Fin N) :
    0 < segWidth x a :=
  sub_pos.mpr (hx a.castSucc_lt_succ)

private lemma sum_fin_succ_sub :
    ∀ (N : ℕ) (f : Fin (N + 1) → ℝ),
      ∑ a : Fin N, (f a.succ - f a.castSucc) = f ⟨N, Nat.lt_succ_self N⟩ - f 0
  | 0, f => by simp
  | N + 1, f => by
      rw [Fin.sum_univ_castSucc]
      have ih := sum_fin_succ_sub N (fun i : Fin (N + 1) ↦ f i.castSucc)
      simp_rw [Fin.succ_castSucc]
      have hL : (Fin.last N : Fin (N + 1)) = ⟨N, Nat.lt_succ_self N⟩ := rfl
      have hR : (Fin.last (N + 1) : Fin (N + 2)) = ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ := rfl
      rw [ih, Fin.castSucc_zero, ← hL, Fin.succ_last, hR]
      ring

/-- Total width of all `N` interior segments equals `x_N - x_0`. -/
theorem sum_segWidth {N : ℕ} (x : Fin (N + 1) → ℝ) :
    ∑ a : Fin N, segWidth x a = x ⟨N, Nat.lt_succ_self N⟩ - x 0 :=
  sum_fin_succ_sub N x

/-- Field jump `Δφ_a = φ_{a+1} - φ_a` across the `a`-th interior segment. -/
def segJump {N : ℕ} (vL vR : ℝ) (φ : Fin (N - 1) → ℝ) (a : Fin N) : ℝ :=
  jointPhi N vL vR φ a.succ - jointPhi N vL vR φ a.castSucc

theorem segJump_def {N : ℕ} (vL vR : ℝ) (φ : Fin (N - 1) → ℝ) (a : Fin N) :
    segJump vL vR φ a = jointPhi N vL vR φ a.succ - jointPhi N vL vR φ a.castSucc := rfl

@[simp]
theorem segJump_apply {N : ℕ} (vL vR : ℝ) (φ : Fin (N - 1) → ℝ) (a : Fin N) :
    segJump vL vR φ a = jointPhi N vL vR φ a.succ - jointPhi N vL vR φ a.castSucc := rfl

/-- Total field jump across all `N ≥ 1` interior segments equals `vR - vL`. -/
theorem sum_segJump {N : ℕ} (hN : 1 ≤ N) (vL vR : ℝ) (φ : Fin (N - 1) → ℝ) :
    ∑ a : Fin N, segJump vL vR φ a = vR - vL := by
  rw [show (∑ a : Fin N, segJump vL vR φ a) =
    jointPhi N vL vR φ ⟨N, Nat.lt_succ_self N⟩ - jointPhi N vL vR φ 0 from
    sum_fin_succ_sub N (jointPhi N vL vR φ)]
  rw [jointPhi_last hN, jointPhi_zero]

/-- Slope `k_{a+1} = Δφ_a / Δx_a` of the `a`-th interior segment. -/
def segSlope {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) (a : Fin N) : ℝ :=
  segJump vL vR φ a / segWidth x a

theorem segSlope_def {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (a : Fin N) :
    segSlope vL vR x φ a = segJump vL vR φ a / segWidth x a := rfl

@[simp]
theorem segSlope_apply {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (a : Fin N) :
    segSlope vL vR x φ a = segJump vL vR φ a / segWidth x a := rfl

theorem segSlope_mul_segWidth {N : ℕ} {vL vR : ℝ} {x : Fin (N + 1) → ℝ} {φ : Fin (N - 1) → ℝ}
    {a : Fin N} (hcompat : segWidth x a = 0 → segJump vL vR φ a = 0) :
    segSlope vL vR x φ a * segWidth x a = segJump vL vR φ a := by
  by_cases hw : segWidth x a = 0
  · rw [segSlope_def, hw, div_zero, zero_mul, hcompat hw]
  · exact div_mul_cancel₀ _ hw

/-- Extended segment slopes `k_0, k_1, …, k_N, k_{N+1}` with `k_0 = 0` on `(-∞, x_0)`,
`k_{a+1} = segSlope vL vR x φ a` on `(x_a, x_{a+1})`, and `k_{N+1} = 0` on `(x_N, +∞)`. -/
def extSlope {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (i : Fin (N + 2)) : ℝ :=
  if h0 : i.1 = 0 then 0
  else if hN : i.1 < N + 1 then
    segSlope vL vR x φ ⟨i.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero h0) hN⟩
  else 0

theorem extSlope_def {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (i : Fin (N + 2)) :
    extSlope vL vR x φ i =
      if h0 : i.1 = 0 then 0
      else if hN : i.1 < N + 1 then
        segSlope vL vR x φ ⟨i.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero h0) hN⟩
      else 0 := rfl

@[simp]
theorem extSlope_zero {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) :
    extSlope vL vR x φ 0 = 0 := by
  simp [extSlope]

@[simp]
theorem extSlope_last {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) :
    extSlope vL vR x φ ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ = 0 := by
  simp [extSlope]

@[simp]
theorem extSlope_interior {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (a : Fin N) :
    extSlope vL vR x φ ⟨a.1 + 1, by omega⟩ = segSlope vL vR x φ a := by
  have hN : a.1 + 1 < N + 1 := by omega
  simp [extSlope, hN]

/-- Slope jump `Δk_a = k_{a+1} - k_a` at the `a`-th joint `x_a`. -/
def slopeJump {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (a : Fin (N + 1)) : ℝ :=
  extSlope vL vR x φ a.succ - extSlope vL vR x φ a.castSucc

theorem slopeJump_def {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (a : Fin (N + 1)) :
    slopeJump vL vR x φ a = extSlope vL vR x φ a.succ - extSlope vL vR x φ a.castSucc := rfl

@[simp]
theorem slopeJump_apply {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (a : Fin (N + 1)) :
    slopeJump vL vR x φ a = extSlope vL vR x φ a.succ - extSlope vL vR x φ a.castSucc := rfl

theorem slopeJump_zero {N : ℕ} (hN : 1 ≤ N) (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) :
    slopeJump vL vR x φ 0 = segSlope vL vR x φ ⟨0, hN⟩ := by
  rw [slopeJump_def, Fin.castSucc_zero, extSlope_zero, sub_zero]
  exact extSlope_interior vL vR x φ ⟨0, hN⟩

theorem slopeJump_last {N : ℕ} (hN : 1 ≤ N) (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) :
    slopeJump vL vR x φ ⟨N, Nat.lt_succ_self N⟩ = -segSlope vL vR x φ ⟨N - 1, by omega⟩ := by
  rw [slopeJump_def]
  have h1 : extSlope vL vR x φ (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)).succ = 0 :=
    extSlope_last vL vR x φ
  have h2 : extSlope vL vR x φ (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)).castSucc =
      segSlope vL vR x φ ⟨N - 1, by omega⟩ := by
    convert extSlope_interior vL vR x φ ⟨N - 1, by omega⟩ using 2
    ext; simp; omega
  rw [h1, h2, zero_sub]

end DiscreteKinematics

/-! ### 2. Continuous Piecewise-Linear Mech-Field, Heaviside Sum & Derivative -/

section MechFieldDef

/-- Zeroth moment identity: the sum of all slope jumps vanishes identically. -/
theorem sum_slopeJump {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) :
    ∑ a : Fin (N + 1), slopeJump vL vR x φ a = 0 := by
  rw [show (∑ a : Fin (N + 1), slopeJump vL vR x φ a) =
    extSlope vL vR x φ ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ - extSlope vL vR x φ 0 from
    sum_fin_succ_sub (N + 1) (extSlope vL vR x φ)]
  rw [extSlope_last, extSlope_zero, sub_zero]

private lemma sum_fin_partial_sub {N : ℕ} (f : Fin (N + 1) → ℝ) :
    ∀ m : Fin (N + 1),
      (∑ a : Fin N, if a.1 < m.1 then f a.succ - f a.castSucc else 0) = f m - f 0 :=
  Fin.induction (by simp) fun m ih ↦ by
    have hsplit : ∀ a : Fin N,
        (if a.1 < m.succ.1 then f a.succ - f a.castSucc else 0) =
          (if a.1 < m.1 then f a.succ - f a.castSucc else 0) +
            if a = m then f a.succ - f a.castSucc else 0 := fun a ↦ by
      by_cases ha : a = m
      · subst ha; simp
      · have hne : a.1 ≠ m.1 := fun h ↦ ha (Fin.ext h)
        have hlt : a.1 < m.1 + 1 ↔ a.1 < m.1 := by omega
        simp [ha, hlt]
    rw [Fin.val_castSucc] at ih
    simp_rw [hsplit, Finset.sum_add_distrib, ih]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    ring

private lemma extSlope_castSucc_succ {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) (a : Fin N) :
    extSlope vL vR x φ a.castSucc.succ = segSlope vL vR x φ a :=
  extSlope_interior vL vR x φ a

private lemma sum_slopeJump_mul_sub_prefix {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) (z : ℝ) :
    ∀ m : Fin (N + 1),
      (∑ a : Fin (N + 1), if a.1 ≤ m.1 then slopeJump vL vR x φ a * (z - x a) else 0) =
        extSlope vL vR x φ m.succ * (z - x m) +
          ∑ c : Fin N, if c.1 < m.1 then segSlope vL vR x φ c * segWidth x c else 0 :=
  Fin.induction (by
    have hle : ∀ a : Fin (N + 1), a.1 ≤ 0 ↔ a = 0 := fun a ↦
      ⟨fun h ↦ Fin.ext (Nat.eq_zero_of_le_zero h), fun h ↦ h ▸ le_rfl⟩
    simp [hle]) fun m ih ↦ by
    have hsplit : ∀ a : Fin (N + 1),
        (if a.1 ≤ m.succ.1 then slopeJump vL vR x φ a * (z - x a) else 0) =
          (if a.1 ≤ m.castSucc.1 then slopeJump vL vR x φ a * (z - x a) else 0) +
            if a = m.succ then slopeJump vL vR x φ a * (z - x a) else 0 := fun a ↦ by
      by_cases ha : a = m.succ
      · subst ha; simp
      · have hne : a.1 ≠ m.1 + 1 := fun h ↦ ha (Fin.ext h)
        have hle : a.1 ≤ m.1 + 1 ↔ a.1 ≤ m.1 := by omega
        simp [ha, hle]
    have hsplit2 : ∀ c : Fin N,
        (if c.1 < m.succ.1 then segSlope vL vR x φ c * segWidth x c else 0) =
          (if c.1 < m.1 then segSlope vL vR x φ c * segWidth x c else 0) +
            if c = m then segSlope vL vR x φ c * segWidth x c else 0 := fun c ↦ by
      by_cases hc : c = m
      · subst hc; simp
      · have hne : c.1 ≠ m.1 := fun h ↦ hc (Fin.ext h)
        have hlt : c.1 < m.1 + 1 ↔ c.1 < m.1 := by omega
        simp [hc, hlt]
    simp_rw [hsplit, hsplit2, Finset.sum_add_distrib, ih, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true, Fin.val_castSucc]
    have hext1 : extSlope vL vR x φ m.castSucc.succ = segSlope vL vR x φ m :=
      extSlope_castSucc_succ vL vR x φ m
    have hext2 : extSlope vL vR x φ m.succ.castSucc = segSlope vL vR x φ m := by
      rw [← Fin.succ_castSucc]
      exact hext1
    rw [slopeJump_def, segWidth_def, hext1, hext2]
    ring

/-- Weighted sum of slope jumps against `z - x a` equals `vR - vL` for every `z : ℝ`. -/
theorem sum_slopeJump_mul_sub {N : ℕ} (hN : 1 ≤ N) (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ)
    (hcompat : ∀ a : Fin N, segWidth x a = 0 → segJump vL vR φ a = 0) (z : ℝ) :
    ∑ a : Fin (N + 1), slopeJump vL vR x φ a * (z - x a) = vR - vL := by
  have h := sum_slopeJump_mul_sub_prefix vL vR x φ z ⟨N, Nat.lt_succ_self N⟩
  have hle : ∀ a : Fin (N + 1), a.1 ≤ N := fun a ↦ Nat.le_of_lt_succ a.2
  have hlt : ∀ c : Fin N, c.1 < N := fun c ↦ c.2
  have hlast : extSlope vL vR x φ (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)).succ = 0 :=
    extSlope_last vL vR x φ
  simp only [hle, hlt, ite_true, hlast, zero_mul, zero_add] at h
  rw [h]
  simp_rw [segSlope_mul_segWidth (hcompat _)]
  exact sum_segJump hN vL vR φ

/-- First moment identity: `∑ a, slopeJump vL vR x φ a * x a = -(vR - vL)`. -/
theorem sum_slopeJump_mul {N : ℕ} (hN : 1 ≤ N) (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ)
    (hcompat : ∀ a : Fin N, segWidth x a = 0 → segJump vL vR φ a = 0) :
    ∑ a : Fin (N + 1), slopeJump vL vR x φ a * x a = -(vR - vL) := by
  have h := sum_slopeJump_mul_sub hN vL vR x φ hcompat 0
  simp only [zero_sub, mul_neg, Finset.sum_neg_distrib] at h
  linarith

/-- Continuous piecewise-linear mech-field `φ_M(z)` constructed from slope jumps `Δk_a`
and asymptotic vacua `vL, vR`. -/
def mechField {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) (z : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : Fin (N + 1), slopeJump vL vR x φ a * |z - x a| + (vL + vR) / 2

theorem mechField_def {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (z : ℝ) :
    mechField vL vR x φ z =
      (1 / 2 : ℝ) * ∑ a : Fin (N + 1), slopeJump vL vR x φ a * |z - x a| + (vL + vR) / 2 := rfl

@[simp]
theorem mechField_apply {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (z : ℝ) :
    mechField vL vR x φ z =
      (1 / 2 : ℝ) * ∑ a : Fin (N + 1), slopeJump vL vR x φ a * |z - x a| + (vL + vR) / 2 := rfl

/-- The mech-field `z ↦ mechField vL vR x φ z` is unconditionally continuous on `ℝ`. -/
theorem continuous_mechField {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) :
    Continuous (mechField vL vR x φ) := by
  unfold mechField
  fun_prop

private lemma half_abs_sub_eq_half_sub_add_max (u : ℝ) :
    (1 / 2 : ℝ) * |u| = (1 / 2 : ℝ) * u + max (-u) 0 := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu, max_eq_right (neg_nonpos.mpr hu), add_zero]
  · rw [abs_of_nonpos hu, max_eq_left (neg_nonneg.mpr hu)]; ring

/-- ReLU representation of the mech-field:
`mechField vL vR x φ z = vL + ∑ a, slopeJump vL vR x φ a * max (z - x a) 0`. -/
theorem mechField_eq_vL_add_sum_max_sub {N : ℕ} (hN : 1 ≤ N) (vL vR : ℝ)
    (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (hcompat : ∀ a : Fin N, segWidth x a = 0 → segJump vL vR φ a = 0) (z : ℝ) :
    mechField vL vR x φ z =
      vL + ∑ a : Fin (N + 1), slopeJump vL vR x φ a * max (z - x a) 0 := by
  have h2 : ∀ a : Fin (N + 1),
      (1 / 2 : ℝ) * (slopeJump vL vR x φ a * |z - x a|) =
        -(1 / 2 : ℝ) * (slopeJump vL vR x φ a * (z - x a)) +
          slopeJump vL vR x φ a * max (z - x a) 0 := fun a ↦ by
    have habs : |-(z - x a)| = |z - x a| := abs_neg _
    have hmax := half_abs_sub_eq_half_sub_add_max (-(z - x a))
    rw [habs, neg_neg] at hmax
    calc (1 / 2 : ℝ) * (slopeJump vL vR x φ a * |z - x a|)
        = slopeJump vL vR x φ a * ((1 / 2 : ℝ) * |z - x a|) := by ring
      _ = slopeJump vL vR x φ a * ((1 / 2 : ℝ) * -(z - x a) + max (z - x a) 0) := by rw [hmax]
      _ = -(1 / 2 : ℝ) * (slopeJump vL vR x φ a * (z - x a)) +
            slopeJump vL vR x φ a * max (z - x a) 0 := by ring
  rw [mechField_def, Finset.mul_sum]
  simp_rw [h2, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_slopeJump_mul_sub hN vL vR x φ hcompat z]
  ring

/-- Left asymptotic plateau: for `z ≤ x 0`, `mechField vL vR x φ z = vL`. -/
theorem mechField_eq_left_of_le {N : ℕ} (hN : 1 ≤ N) (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) (hx : Monotone x)
    (hcompat : ∀ a : Fin N, segWidth x a = 0 → segJump vL vR φ a = 0)
    {z : ℝ} (hz : z ≤ x 0) :
    mechField vL vR x φ z = vL := by
  rw [mechField_eq_vL_add_sum_max_sub hN vL vR x φ hcompat z]
  have hzero : ∀ a : Fin (N + 1), slopeJump vL vR x φ a * max (z - x a) 0 = 0 := fun a ↦ by
    have hxa : z ≤ x a := hz.trans (hx (Fin.zero_le a))
    rw [max_eq_right (sub_nonpos.mpr hxa), mul_zero]
  rw [Finset.sum_eq_zero (fun a _ ↦ hzero a), add_zero]

/-- Right asymptotic plateau: for `x N ≤ z`, `mechField vL vR x φ z = vR`. -/
theorem mechField_eq_right_of_le {N : ℕ} (hN : 1 ≤ N) (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) (hx : Monotone x)
    (hcompat : ∀ a : Fin N, segWidth x a = 0 → segJump vL vR φ a = 0)
    {z : ℝ} (hz : x ⟨N, Nat.lt_succ_self N⟩ ≤ z) :
    mechField vL vR x φ z = vR := by
  rw [mechField_eq_vL_add_sum_max_sub hN vL vR x φ hcompat z]
  have hsub : ∀ a : Fin (N + 1),
      slopeJump vL vR x φ a * max (z - x a) 0 = slopeJump vL vR x φ a * (z - x a) := fun a ↦ by
    have hxa : x a ≤ z := (hx (Fin.le_last a)).trans hz
    rw [max_eq_left (sub_nonneg.mpr hxa)]
  simp_rw [hsub, sum_slopeJump_mul_sub hN vL vR x φ hcompat z]
  ring

/-- Linear interpolation on the `a`-th segment: for `x a ≤ z ≤ x (a + 1)`,
`mechField vL vR x φ z = segSlope vL vR x φ a * (z - x a) + jointPhi N vL vR φ a`. -/
theorem mechField_eq_on_segment {N : ℕ} (hN : 1 ≤ N) (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) (hx : Monotone x)
    (hcompat : ∀ c : Fin N, segWidth x c = 0 → segJump vL vR φ c = 0)
    (a : Fin N) {z : ℝ} (hzL : x a.castSucc ≤ z) (hzR : z ≤ x a.succ) :
    mechField vL vR x φ z =
      segSlope vL vR x φ a * (z - x a.castSucc) + jointPhi N vL vR φ a.castSucc := by
  rw [mechField_eq_vL_add_sum_max_sub hN vL vR x φ hcompat z]
  have hterm : ∀ b : Fin (N + 1),
      slopeJump vL vR x φ b * max (z - x b) 0 =
        if b.1 ≤ a.castSucc.1 then slopeJump vL vR x φ b * (z - x b) else 0 := fun b ↦ by
    split_ifs with hb
    · have hxb : x b ≤ z := (hx hb).trans hzL
      rw [max_eq_left (sub_nonneg.mpr hxb)]
    · have hba : a.succ ≤ b := Fin.mk_le_mk.mpr (by simp only [Fin.val_castSucc] at hb; omega)
      have hxb : z ≤ x b := hzR.trans (hx hba)
      rw [max_eq_right (sub_nonpos.mpr hxb), mul_zero]
  simp_rw [hterm]
  rw [sum_slopeJump_mul_sub_prefix vL vR x φ z a.castSucc,
    extSlope_castSucc_succ vL vR x φ a, Fin.val_castSucc]
  have hjump : ∀ c : Fin N,
      (if c.1 < a.1 then segSlope vL vR x φ c * segWidth x c else 0) =
        if c.1 < a.1 then segJump vL vR φ c else 0 := fun c ↦ by
    split_ifs
    · exact segSlope_mul_segWidth (hcompat c)
    · rfl
  simp_rw [hjump, segJump_def]
  have hp := sum_fin_partial_sub (jointPhi N vL vR φ) a.castSucc
  rw [Fin.val_castSucc] at hp
  rw [hp, jointPhi_zero]
  ring

theorem mechField_eq_left_of_le_of_strictMono {N : ℕ} (hN : 1 ≤ N) (vL vR : ℝ)
    (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) (hx : StrictMono x)
    {z : ℝ} (hz : z ≤ x 0) :
    mechField vL vR x φ z = vL :=
  mechField_eq_left_of_le hN vL vR x φ hx.monotone
    (fun a hw ↦ absurd hw (segWidth_pos_of_strictMono hx a).ne') hz

theorem mechField_eq_right_of_le_of_strictMono {N : ℕ} (hN : 1 ≤ N) (vL vR : ℝ)
    (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) (hx : StrictMono x)
    {z : ℝ} (hz : x ⟨N, Nat.lt_succ_self N⟩ ≤ z) :
    mechField vL vR x φ z = vR :=
  mechField_eq_right_of_le hN vL vR x φ hx.monotone
    (fun a hw ↦ absurd hw (segWidth_pos_of_strictMono hx a).ne') hz

theorem mechField_eq_on_segment_of_strictMono {N : ℕ} (hN : 1 ≤ N) (vL vR : ℝ)
    (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) (hx : StrictMono x)
    (a : Fin N) {z : ℝ} (hzL : x a.castSucc ≤ z) (hzR : z ≤ x a.succ) :
    mechField vL vR x φ z =
      segSlope vL vR x φ a * (z - x a.castSucc) + jointPhi N vL vR φ a.castSucc :=
  mechField_eq_on_segment hN vL vR x φ hx.monotone
    (fun c hw ↦ absurd hw (segWidth_pos_of_strictMono hx c).ne') a hzL hzR

/-- Heaviside step representation of the mech-field using `heavisideStep`. -/
def mechFieldHeaviside {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (z : ℝ) : ℝ :=
  vL * (1 - heavisideStep (z - x 0)) +
    (∑ a : Fin N, (segSlope vL vR x φ a * (z - x a.castSucc) + jointPhi N vL vR φ a.castSucc) *
      (heavisideStep (z - x a.castSucc) - heavisideStep (z - x a.succ))) +
    vR * heavisideStep (z - x ⟨N, Nat.lt_succ_self N⟩)

theorem mechFieldHeaviside_def {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (z : ℝ) :
    mechFieldHeaviside vL vR x φ z =
      vL * (1 - heavisideStep (z - x 0)) +
        (∑ a : Fin N,
          (segSlope vL vR x φ a * (z - x a.castSucc) + jointPhi N vL vR φ a.castSucc) *
            (heavisideStep (z - x a.castSucc) - heavisideStep (z - x a.succ))) +
        vR * heavisideStep (z - x ⟨N, Nat.lt_succ_self N⟩) := rfl

private lemma exists_seg_aux (z : ℝ) :
    ∀ (M : ℕ) (x : Fin (M + 2) → ℝ), Monotone x → z ∉ Set.range x →
      x 0 < z → z < x ⟨M + 1, Nat.lt_succ_self (M + 1)⟩ →
      ∃ m : Fin (M + 1), x m.castSucc < z ∧ z < x m.succ
  | 0, x, _, _, h0, h1 => ⟨0, h0, h1⟩
  | M + 1, x, hx, hz, h0, h2 => by
      let mid : Fin (M + 3) := ⟨M + 1, Nat.lt_succ_of_lt (Nat.lt_succ_self (M + 1))⟩
      by_cases hmid : z < x mid
      · obtain ⟨m, ha, hb⟩ := exists_seg_aux z M (fun i ↦ x i.castSucc)
          (fun i j hij ↦ hx (Fin.castSucc_le_castSucc_iff.mpr hij))
          (fun ⟨i, hi⟩ ↦ hz ⟨i.castSucc, hi⟩) h0 hmid
        exact ⟨m.castSucc, ha, hb⟩
      · have hgt : x mid < z :=
          lt_of_le_of_ne (not_lt.mp hmid) (fun h ↦ hz ⟨mid, h⟩)
        exact ⟨⟨M + 1, Nat.lt_succ_self (M + 1)⟩, hgt, h2⟩

private lemma exists_seg_of_monotone_of_notMem_range {N : ℕ} (hN : 1 ≤ N)
    {x : Fin (N + 1) → ℝ} (hx : Monotone x) {z : ℝ} (hz : z ∉ Set.range x)
    (hzL : x 0 < z) (hzR : z < x ⟨N, Nat.lt_succ_self N⟩) :
    ∃ a : Fin N, x a.castSucc < z ∧ z < x a.succ := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  exact exists_seg_aux z M x hx hz hzL hzR

/-- Away from the joint set `{x a | a}`, `mechField` agrees identically with the Heaviside
step representation `mechFieldHeaviside`. -/
theorem mechField_eq_heavisideStep_sum_off_joints {N : ℕ} (hN : 1 ≤ N) (vL vR : ℝ)
    (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) (hx : Monotone x)
    (hcompat : ∀ a : Fin N, segWidth x a = 0 → segJump vL vR φ a = 0)
    {z : ℝ} (hz : z ∉ Set.range x) :
    mechField vL vR x φ z = mechFieldHeaviside vL vR x φ z := by
  rw [mechFieldHeaviside_def]
  rcases lt_or_ge z (x 0) with hzL | hzL
  · rw [mechField_eq_left_of_le hN vL vR x φ hx hcompat hzL.le]
    have h0 : ∀ i : Fin (N + 1), heavisideStep (z - x i) = 0 := fun i ↦
      heavisideStep_of_neg (sub_neg.mpr (hzL.trans_le (hx (Fin.zero_le i))))
    simp [h0]
  · have hzL' : x 0 < z := lt_of_le_of_ne hzL (fun h ↦ hz ⟨0, h⟩)
    rcases lt_or_ge (x ⟨N, Nat.lt_succ_self N⟩) z with hzR | hzR
    · rw [mechField_eq_right_of_le hN vL vR x φ hx hcompat hzR.le]
      have h1 : ∀ i : Fin (N + 1), heavisideStep (z - x i) = 1 := fun i ↦
        heavisideStep_of_nonneg (sub_nonneg.mpr ((hx (Fin.le_last i)).trans hzR.le))
      simp [h1]
    · have hzR' : z < x ⟨N, Nat.lt_succ_self N⟩ :=
        lt_of_le_of_ne hzR (fun h ↦ hz ⟨⟨N, Nat.lt_succ_self N⟩, h.symm⟩)
      obtain ⟨a₀, haL, haR⟩ := exists_seg_of_monotone_of_notMem_range hN hx hz hzL' hzR'
      rw [mechField_eq_on_segment hN vL vR x φ hx hcompat a₀ haL.le haR.le]
      have hL0 : heavisideStep (z - x 0) = 1 :=
        heavisideStep_of_nonneg (sub_nonneg.mpr hzL'.le)
      have hRN : heavisideStep (z - x ⟨N, Nat.lt_succ_self N⟩) = 0 :=
        heavisideStep_of_neg (sub_neg.mpr hzR')
      have hseg : ∀ a : Fin N,
          (segSlope vL vR x φ a * (z - x a.castSucc) + jointPhi N vL vR φ a.castSucc) *
            (heavisideStep (z - x a.castSucc) - heavisideStep (z - x a.succ)) =
            if a = a₀ then
              segSlope vL vR x φ a * (z - x a.castSucc) + jointPhi N vL vR φ a.castSucc
            else 0 := fun a ↦ by
        rcases lt_trichotomy a a₀ with ha | rfl | ha
        · have h1 : heavisideStep (z - x a.castSucc) = 1 :=
            heavisideStep_of_nonneg (sub_nonneg.mpr ((hx a.castSucc_le_succ).trans
              ((hx (Fin.succ_le_castSucc_iff.mpr ha)).trans haL.le)))
          have h2 : heavisideStep (z - x a.succ) = 1 :=
            heavisideStep_of_nonneg (sub_nonneg.mpr
              ((hx (Fin.succ_le_castSucc_iff.mpr ha)).trans haL.le))
          simp [ha.ne, h1, h2]
        · have h1 : heavisideStep (z - x a.castSucc) = 1 :=
            heavisideStep_of_nonneg (sub_nonneg.mpr haL.le)
          have h2 : heavisideStep (z - x a.succ) = 0 :=
            heavisideStep_of_neg (sub_neg.mpr haR)
          simp [h1, h2]
        · have h1 : heavisideStep (z - x a.castSucc) = 0 :=
            heavisideStep_of_neg (sub_neg.mpr
              (haR.trans_le (hx (Fin.succ_le_castSucc_iff.mpr ha))))
          have h2 : heavisideStep (z - x a.succ) = 0 :=
            heavisideStep_of_neg (sub_neg.mpr
              (haR.trans_le ((hx (Fin.succ_le_castSucc_iff.mpr ha)).trans
                (hx a.castSucc_le_succ))))
          simp [ha.ne', h1, h2]
      simp only [hL0, hRN, sub_self, mul_zero, zero_add, add_zero, hseg, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]

/-- Piecewise spatial derivative `φ_M'(z)` of the mech-field. -/
def mechFieldDeriv {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (z : ℝ) : ℝ :=
  ∑ a : Fin N, segSlope vL vR x φ a *
    (heavisideStep (z - x a.castSucc) - heavisideStep (z - x a.succ))

theorem mechFieldDeriv_def {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (z : ℝ) :
    mechFieldDeriv vL vR x φ z =
      ∑ a : Fin N, segSlope vL vR x φ a *
        (heavisideStep (z - x a.castSucc) - heavisideStep (z - x a.succ)) := rfl

theorem mechFieldDeriv_eq_zero_of_lt {N : ℕ} {vL vR : ℝ} {x : Fin (N + 1) → ℝ}
    {φ : Fin (N - 1) → ℝ} (hx : Monotone x) {z : ℝ} (hz : z < x 0) :
    mechFieldDeriv vL vR x φ z = 0 := by
  have h0 : ∀ i : Fin (N + 1), heavisideStep (z - x i) = 0 := fun i ↦
    heavisideStep_of_neg (sub_neg.mpr (hz.trans_le (hx (Fin.zero_le i))))
  simp [mechFieldDeriv, h0]

theorem mechFieldDeriv_eq_zero_of_gt {N : ℕ} {vL vR : ℝ} {x : Fin (N + 1) → ℝ}
    {φ : Fin (N - 1) → ℝ} (hx : Monotone x) {z : ℝ} (hz : x ⟨N, Nat.lt_succ_self N⟩ < z) :
    mechFieldDeriv vL vR x φ z = 0 := by
  have h1 : ∀ i : Fin (N + 1), heavisideStep (z - x i) = 1 := fun i ↦
    heavisideStep_of_nonneg (sub_nonneg.mpr ((hx (Fin.le_last i)).trans hz.le))
  simp [mechFieldDeriv, h1]

theorem mechFieldDeriv_eq_on_Ioo {N : ℕ} {vL vR : ℝ} {x : Fin (N + 1) → ℝ}
    {φ : Fin (N - 1) → ℝ} (hx : Monotone x) (a₀ : Fin N)
    {z : ℝ} (hzL : x a₀.castSucc < z) (hzR : z < x a₀.succ) :
    mechFieldDeriv vL vR x φ z = segSlope vL vR x φ a₀ := by
  rw [mechFieldDeriv_def]
  have hseg : ∀ a : Fin N,
      segSlope vL vR x φ a * (heavisideStep (z - x a.castSucc) - heavisideStep (z - x a.succ)) =
        if a = a₀ then segSlope vL vR x φ a else 0 := fun a ↦ by
    rcases lt_trichotomy a a₀ with ha | rfl | ha
    · have h1 : heavisideStep (z - x a.castSucc) = 1 :=
        heavisideStep_of_nonneg (sub_nonneg.mpr ((hx a.castSucc_le_succ).trans
          ((hx (Fin.succ_le_castSucc_iff.mpr ha)).trans hzL.le)))
      have h2 : heavisideStep (z - x a.succ) = 1 :=
        heavisideStep_of_nonneg (sub_nonneg.mpr
          ((hx (Fin.succ_le_castSucc_iff.mpr ha)).trans hzL.le))
      simp [ha.ne, h1, h2]
    · have h1 : heavisideStep (z - x a.castSucc) = 1 :=
        heavisideStep_of_nonneg (sub_nonneg.mpr hzL.le)
      have h2 : heavisideStep (z - x a.succ) = 0 :=
        heavisideStep_of_neg (sub_neg.mpr hzR)
      simp [h1, h2]
    · have h1 : heavisideStep (z - x a.castSucc) = 0 :=
        heavisideStep_of_neg (sub_neg.mpr
          (hzR.trans_le (hx (Fin.succ_le_castSucc_iff.mpr ha))))
      have h2 : heavisideStep (z - x a.succ) = 0 :=
        heavisideStep_of_neg (sub_neg.mpr
          (hzR.trans_le ((hx (Fin.succ_le_castSucc_iff.mpr ha)).trans
            (hx a.castSucc_le_succ))))
      simp [ha.ne', h1, h2]
  simp only [hseg, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Differentiability of `mechField` away from the joint set `{x a | a}`. -/
theorem hasDerivAt_mechField {N : ℕ} (hN : 1 ≤ N) (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) (hx : Monotone x)
    (hcompat : ∀ a : Fin N, segWidth x a = 0 → segJump vL vR φ a = 0)
    {z : ℝ} (hz : z ∉ Set.range x) :
    HasDerivAt (mechField vL vR x φ) (mechFieldDeriv vL vR x φ z) z := by
  rcases lt_or_ge z (x 0) with hzL | hzL
  · rw [mechFieldDeriv_eq_zero_of_lt hx hzL]
    refine (hasDerivAt_const z vL).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hzL] with y hy
    exact mechField_eq_left_of_le hN vL vR x φ hx hcompat (le_of_lt hy)
  · have hzL' : x 0 < z := lt_of_le_of_ne hzL (fun h ↦ hz ⟨0, h⟩)
    rcases lt_or_ge (x ⟨N, Nat.lt_succ_self N⟩) z with hzR | hzR
    · rw [mechFieldDeriv_eq_zero_of_gt hx hzR]
      refine (hasDerivAt_const z vR).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hzR] with y hy
      exact mechField_eq_right_of_le hN vL vR x φ hx hcompat (le_of_lt hy)
    · have hzR' : z < x ⟨N, Nat.lt_succ_self N⟩ :=
        lt_of_le_of_ne hzR (fun h ↦ hz ⟨⟨N, Nat.lt_succ_self N⟩, h.symm⟩)
      obtain ⟨a₀, haL, haR⟩ := exists_seg_of_monotone_of_notMem_range hN hx hz hzL' hzR'
      rw [mechFieldDeriv_eq_on_Ioo hx a₀ haL haR]
      have hd : HasDerivAt
          (fun y ↦ segSlope vL vR x φ a₀ * (y - x a₀.castSucc) + jointPhi N vL vR φ a₀.castSucc)
          (segSlope vL vR x φ a₀) z := by
        simpa using (((hasDerivAt_id' z).sub_const (x a₀.castSucc)).const_mul
          (segSlope vL vR x φ a₀)).add_const (jointPhi N vL vR φ a₀.castSucc)
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds haL haR] with y hy
      exact mechField_eq_on_segment hN vL vR x φ hx hcompat a₀ hy.1.le hy.2.le

theorem deriv_mechField_ae {N : ℕ} (hN : 1 ≤ N) (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) (hx : Monotone x)
    (hcompat : ∀ a : Fin N, segWidth x a = 0 → segJump vL vR φ a = 0) :
    deriv (mechField vL vR x φ) =ᵐ[volume] mechFieldDeriv vL vR x φ := by
  have hnull : volume (Set.range x) = 0 := (Set.finite_range x).countable.measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz
  exact (hasDerivAt_mechField hN vL vR x φ hx hcompat hz).deriv

end MechFieldDef

/-! ### 3. Fourier Representation & Taylor Moment Matching -/

section FourierRepresentation

/-- Complex Fourier coefficient `Y(ξ) = -(1 / ξ^2) ∑_a Δk_a exp(-i ξ x_a)` of the
mech-field. -/
def mechFourierCoeff {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (ξ : ℝ) : ℂ :=
  -(1 / (ξ : ℂ) ^ 2) *
    ∑ a : Fin (N + 1), (slopeJump vL vR x φ a : ℂ) * Complex.exp (-Complex.I * ξ * x a)

theorem mechFourierCoeff_def {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (ξ : ℝ) :
    mechFourierCoeff vL vR x φ ξ =
      -(1 / (ξ : ℂ) ^ 2) *
        ∑ a : Fin (N + 1), (slopeJump vL vR x φ a : ℂ) * Complex.exp (-Complex.I * ξ * x a) :=
  rfl

/-- Real cosine-difference Fourier integrand `∑_a Δk_a (1 - cos(ξ (z - x_a))) / ξ^2`. -/
def mechFourierRealIntegrand {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (z ξ : ℝ) : ℝ :=
  ∑ a : Fin (N + 1), slopeJump vL vR x φ a * ((1 - Real.cos (ξ * (z - x a))) / ξ ^ 2)

theorem mechFourierRealIntegrand_def {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) (z ξ : ℝ) :
    mechFourierRealIntegrand vL vR x φ z ξ =
      ∑ a : Fin (N + 1), slopeJump vL vR x φ a * ((1 - Real.cos (ξ * (z - x a))) / ξ ^ 2) :=
  rfl

/-- Hermite-symmetrized Fourier integrand `(1 / 2) (Y(ξ) e^{i ξ z} + Y*(ξ) e^{-i ξ z})`
equals `mechFourierRealIntegrand vL vR x φ z ξ` for all `ξ ≠ 0`. -/
theorem mechFourier_real_pairing {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) (z : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    (1 / 2 : ℝ) * (mechFourierCoeff vL vR x φ ξ * Complex.exp (Complex.I * ξ * z) +
      starRingEnd ℂ (mechFourierCoeff vL vR x φ ξ) * Complex.exp (-Complex.I * ξ * z)) =
      (mechFourierRealIntegrand vL vR x φ z ξ : ℂ) := by
  have hconj : starRingEnd ℂ (mechFourierCoeff vL vR x φ ξ) =
      -(1 / (ξ : ℂ) ^ 2) *
        ∑ a : Fin (N + 1), (slopeJump vL vR x φ a : ℂ) * Complex.exp (Complex.I * ξ * x a) := by
    rw [mechFourierCoeff_def, map_mul, map_neg, map_div₀, map_one, map_pow, Complex.conj_ofReal,
      map_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp
  have hcos : ∀ a : Fin (N + 1),
      Complex.exp (-Complex.I * ξ * x a) * Complex.exp (Complex.I * ξ * z) +
        Complex.exp (Complex.I * ξ * x a) * Complex.exp (-Complex.I * ξ * z) =
        2 * (Real.cos (ξ * (z - x a)) : ℂ) := fun a ↦ by
    rw [← Complex.exp_add, ← Complex.exp_add]
    have e1 : -Complex.I * (ξ : ℂ) * (x a : ℂ) + Complex.I * (ξ : ℂ) * (z : ℂ) =
        ((ξ * (z - x a) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have e2 : Complex.I * (ξ : ℂ) * (x a : ℂ) + -Complex.I * (ξ : ℂ) * (z : ℂ) =
        ((-(ξ * (z - x a)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [e1, e2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_neg,
      Complex.cos_neg, Complex.sin_neg]
    ring
  have hsum0 : (∑ a : Fin (N + 1), (slopeJump vL vR x φ a : ℂ)) = 0 := by
    exact_mod_cast sum_slopeJump vL vR x φ
  rw [hconj, mechFourierCoeff_def]
  have hpair :
      (-(1 / (ξ : ℂ) ^ 2) *
        ∑ a : Fin (N + 1), (slopeJump vL vR x φ a : ℂ) * Complex.exp (-Complex.I * ξ * x a)) *
          Complex.exp (Complex.I * ξ * z) +
      (-(1 / (ξ : ℂ) ^ 2) *
        ∑ a : Fin (N + 1), (slopeJump vL vR x φ a : ℂ) * Complex.exp (Complex.I * ξ * x a)) *
          Complex.exp (-Complex.I * ξ * z) =
      (2 / (ξ : ℂ) ^ 2) *
        ∑ a : Fin (N + 1), (slopeJump vL vR x φ a : ℂ) * (1 - (Real.cos (ξ * (z - x a)) : ℂ)) := by
    have hL :
        (-(1 / (ξ : ℂ) ^ 2) *
          ∑ a : Fin (N + 1), (slopeJump vL vR x φ a : ℂ) * Complex.exp (-Complex.I * ξ * x a)) *
            Complex.exp (Complex.I * ξ * z) +
        (-(1 / (ξ : ℂ) ^ 2) *
          ∑ a : Fin (N + 1), (slopeJump vL vR x φ a : ℂ) * Complex.exp (Complex.I * ξ * x a)) *
            Complex.exp (-Complex.I * ξ * z) =
        ∑ a : Fin (N + 1), -(1 / (ξ : ℂ) ^ 2) *
          ((slopeJump vL vR x φ a : ℂ) * (2 * (Real.cos (ξ * (z - x a)) : ℂ))) := by
      simp_rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← hcos a]
      simp only [mul_assoc]
      ring
    have hR :
        (2 / (ξ : ℂ) ^ 2) *
          ∑ a : Fin (N + 1), (slopeJump vL vR x φ a : ℂ) * (1 - (Real.cos (ξ * (z - x a)) : ℂ)) =
        ∑ a : Fin (N + 1), -(1 / (ξ : ℂ) ^ 2) *
          ((slopeJump vL vR x φ a : ℂ) * (2 * (Real.cos (ξ * (z - x a)) : ℂ))) := by
      simp_rw [mul_sub, mul_one]
      rw [Finset.sum_sub_distrib, hsum0, zero_sub, mul_neg, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    exact hL.trans hR.symm
  rw [hpair, mechFourierRealIntegrand_def]
  have hξc : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
  push_cast
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  field_simp [hξc]

private lemma integrable_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    (∫ z, ∑ i ∈ s, f i z) = ∑ i ∈ s, ∫ z, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum' s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_one_sub_cos_mul_div_sq (c : ℝ) :
    Integrable (fun ξ : ℝ ↦ (1 - Real.cos (ξ * c)) / ξ ^ 2) := by
  let g : ℝ → ℝ := fun ξ ↦ (1 - Real.cos (ξ * c)) / ξ ^ 2
  have hpos : IntegrableOn g (Set.Ioi 0) := by
    simpa [g, mul_comm] using TauCeti.integrableOn_Ioi_one_sub_cos_mul_div_sq c
  have hneg : IntegrableOn g (Set.Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun ξ : ℝ ↦ -ξ := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    have hcomp : (g ∘ fun ξ : ℝ ↦ -ξ) = g := by
      ext ξ; simp [g, Real.cos_neg]
    have hpre : (fun ξ : ℝ ↦ -ξ) ⁻¹' Set.Iic (0 : ℝ) = Set.Ici 0 := by ext ξ; simp
    rw [hcomp, hpre, integrableOn_Ici_iff_integrableOn_Ioi]
    exact hpos
  simpa [g, Set.Iic_union_Ioi] using hneg.union hpos

private lemma integral_one_sub_cos_mul_div_sq (c : ℝ) :
    ∫ ξ : ℝ, (1 - Real.cos (ξ * c)) / ξ ^ 2 = Real.pi * |c| := by
  have habs : (fun ξ : ℝ ↦ (1 - Real.cos (ξ * c)) / ξ ^ 2) =
      fun ξ : ℝ ↦ (1 - Real.cos (|ξ| * c)) / |ξ| ^ 2 := by
    ext ξ
    rcases le_total 0 ξ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, neg_mul, Real.cos_neg, neg_sq]
  rw [habs, integral_comp_abs (f := fun ξ : ℝ ↦ (1 - Real.cos (ξ * c)) / ξ ^ 2)]
  have hint : (∫ ξ in Set.Ioi (0 : ℝ), (1 - Real.cos (ξ * c)) / ξ ^ 2) =
      (Real.pi / 2) * |c| := by
    simpa [mul_comm] using TauCeti.integral_Ioi_one_sub_cos_div_sq c
  rw [hint]
  ring

/-- The Fourier representation integrand `ξ ↦ mechFourierRealIntegrand vL vR x φ z ξ / (2 * π)`
is Lebesgue integrable on `ℝ` for every `z : ℝ`. -/
theorem integrable_mechFourierRealIntegrand {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) (z : ℝ) :
    Integrable (fun ξ : ℝ ↦ mechFourierRealIntegrand vL vR x φ z ξ / (2 * Real.pi)) := by
  simp_rw [mechFourierRealIntegrand_def, Finset.sum_div]
  refine integrable_finset_sum' Finset.univ _ fun a _ ↦ ?_
  have h := (integrable_one_sub_cos_mul_div_sq (z - x a)).const_mul
    (slopeJump vL vR x φ a / (2 * Real.pi))
  refine h.congr (Eventually.of_forall fun ξ ↦ ?_)
  ring

/-- **Fourier representation of the mech-field**: for every `z : ℝ`, integrating
`mechFourierRealIntegrand vL vR x φ z ξ / (2 * π)` over `ℝ` and adding `(vL + vR) / 2`
recovers `mechField vL vR x φ z`. -/
theorem integral_mechFourierRealIntegrand {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) (z : ℝ) :
    (∫ ξ : ℝ, mechFourierRealIntegrand vL vR x φ z ξ / (2 * Real.pi)) + (vL + vR) / 2 =
      mechField vL vR x φ z := by
  have hint : ∀ a : Fin (N + 1),
      Integrable (fun ξ : ℝ ↦
        slopeJump vL vR x φ a * ((1 - Real.cos (ξ * (z - x a))) / ξ ^ 2) / (2 * Real.pi)) :=
    fun a ↦ ((integrable_one_sub_cos_mul_div_sq (z - x a)).const_mul
      (slopeJump vL vR x φ a / (2 * Real.pi))).congr (Eventually.of_forall fun ξ ↦ by ring)
  simp_rw [mechFourierRealIntegrand_def, Finset.sum_div]
  rw [integral_finset_sum' Finset.univ _ fun a _ ↦ hint a]
  have hterm : ∀ a : Fin (N + 1),
      (∫ ξ : ℝ, slopeJump vL vR x φ a * ((1 - Real.cos (ξ * (z - x a))) / ξ ^ 2) /
        (2 * Real.pi)) = (1 / 2 : ℝ) * (slopeJump vL vR x φ a * |z - x a|) := fun a ↦ by
    have heq : (fun ξ : ℝ ↦
        slopeJump vL vR x φ a * ((1 - Real.cos (ξ * (z - x a))) / ξ ^ 2) / (2 * Real.pi)) =
        fun ξ : ℝ ↦ (slopeJump vL vR x φ a / (2 * Real.pi)) *
          ((1 - Real.cos (ξ * (z - x a))) / ξ ^ 2) := funext fun ξ ↦ by ring
    rw [heq, integral_const_mul, integral_one_sub_cos_mul_div_sq]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
  simp_rw [hterm, ← Finset.mul_sum, mechField_def]

/-- Complex Fourier integral representation of the mech-field. -/
theorem integral_mechFourier_complex {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) (z : ℝ) :
    (∫ ξ : ℝ,
      ((1 / 2 : ℝ) * (mechFourierCoeff vL vR x φ ξ * Complex.exp (Complex.I * ξ * z) +
        starRingEnd ℂ (mechFourierCoeff vL vR x φ ξ) * Complex.exp (-Complex.I * ξ * z))) /
        (2 * Real.pi)) + ((vL + vR) / 2 : ℝ) = (mechField vL vR x φ z : ℂ) := by
  have hae : (fun ξ : ℝ ↦
      ((1 / 2 : ℝ) * (mechFourierCoeff vL vR x φ ξ * Complex.exp (Complex.I * ξ * z) +
        starRingEnd ℂ (mechFourierCoeff vL vR x φ ξ) * Complex.exp (-Complex.I * ξ * z))) /
        (2 * Real.pi)) =ᵐ[volume]
      fun ξ : ℝ ↦ ((mechFourierRealIntegrand vL vR x φ z ξ / (2 * Real.pi) : ℝ) : ℂ) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with ξ hξ
    have hξ' : ξ ≠ 0 := by simpa using hξ
    rw [mechFourier_real_pairing vL vR x φ z hξ']
    push_cast; rfl
  rw [integral_congr_ae hae, integral_complex_ofReal]
  exact_mod_cast integral_mechFourierRealIntegrand vL vR x φ z

/-- Discrete `m`-th moment `∑ a, Δk_a x_a^m` of the slope jumps. -/
def slopeJumpMoment {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (m : ℕ) : ℝ :=
  ∑ a : Fin (N + 1), slopeJump vL vR x φ a * (x a) ^ m

theorem slopeJumpMoment_def {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (m : ℕ) :
    slopeJumpMoment vL vR x φ m = ∑ a : Fin (N + 1), slopeJump vL vR x φ a * (x a) ^ m := rfl

theorem slopeJumpMoment_zero {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) :
    slopeJumpMoment vL vR x φ 0 = 0 := by
  simpa [slopeJumpMoment] using sum_slopeJump vL vR x φ

theorem slopeJumpMoment_one {N : ℕ} (hN : 1 ≤ N) (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ)
    (hcompat : ∀ a : Fin N, segWidth x a = 0 → segJump vL vR φ a = 0) :
    slopeJumpMoment vL vR x φ 1 = -(vR - vL) := by
  simpa [slopeJumpMoment] using sum_slopeJump_mul hN vL vR x φ hcompat

/-- `k`-th Taylor coefficient around `ξ = 0` of the regular part of `mechFourierCoeff`,
determined by the `(k + 2)`-nd slope-jump moment. -/
def mechFourierTaylorCoeff {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (k : ℕ) : ℂ :=
  -((-Complex.I) ^ (k + 2) / ((k + 2).factorial : ℂ)) *
    (slopeJumpMoment vL vR x φ (k + 2) : ℂ)

theorem mechFourierTaylorCoeff_def {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) (k : ℕ) :
    mechFourierTaylorCoeff vL vR x φ k =
      -((-Complex.I) ^ (k + 2) / ((k + 2).factorial : ℂ)) *
        (slopeJumpMoment vL vR x φ (k + 2) : ℂ) := rfl

/-- Degree-`< M` Taylor polynomial around `ξ = 0` of the regular part of `mechFourierCoeff`. -/
def mechFourierTaylorPoly {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (M : ℕ) (ξ : ℝ) : ℂ :=
  ∑ k ∈ Finset.range M, mechFourierTaylorCoeff vL vR x φ k * (ξ : ℂ) ^ k

theorem mechFourierTaylorPoly_def {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) (M : ℕ) (ξ : ℝ) :
    mechFourierTaylorPoly vL vR x φ M ξ =
      ∑ k ∈ Finset.range M, mechFourierTaylorCoeff vL vR x φ k * (ξ : ℂ) ^ k := rfl

private lemma sum_range_add_two (f : ℕ → ℂ) (M : ℕ) :
    ∑ m ∈ Finset.range (M + 2), f m = f 0 + f 1 + ∑ k ∈ Finset.range M, f (k + 2) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  ring

/-- **Taylor remainder bound for `mechFourierCoeff`**: for any `M : ℕ` and `ξ ≠ 0`, subtracting the
pole `-i (vR - vL) / ξ` and the `M`-term Taylor polynomial `mechFourierTaylorPoly` leaves a
remainder bounded by `|ξ|^M ∑_a |Δk_a| |x_a|^{M+2} exp(|ξ| |x_a|)`. -/
theorem norm_mechFourierCoeff_sub_taylor_le {N : ℕ} (hN : 1 ≤ N) (vL vR : ℝ)
    (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (hcompat : ∀ a : Fin N, segWidth x a = 0 → segJump vL vR φ a = 0)
    (M : ℕ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖mechFourierCoeff vL vR x φ ξ -
        (-Complex.I * ((vR - vL : ℝ) : ℂ) / (ξ : ℂ) +
          mechFourierTaylorPoly vL vR x φ M ξ)‖ ≤
      |ξ| ^ M * ∑ a : Fin (N + 1),
        |slopeJump vL vR x φ a| * |x a| ^ (M + 2) * Real.exp (|ξ| * |x a|) := by
  have hξc : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
  let rem : Fin (N + 1) → ℂ := fun a ↦
    Complex.exp (-Complex.I * ξ * x a) -
      ∑ m ∈ Finset.range (M + 2), (-Complex.I * ξ * x a) ^ m / (m.factorial : ℂ)
  have hexp : ∀ a : Fin (N + 1),
      Complex.exp (-Complex.I * ξ * x a) =
        1 + (-Complex.I * ξ * x a) +
          (∑ k ∈ Finset.range M,
            (-Complex.I * ξ * x a) ^ (k + 2) / ((k + 2).factorial : ℂ)) + rem a := fun a ↦ by
    dsimp [rem]
    have hs := sum_range_add_two
      (fun m ↦ (-Complex.I * (ξ : ℂ) * (x a : ℂ)) ^ m / (m.factorial : ℂ)) M
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
      Nat.factorial_one] at hs
    rw [hs]
    ring
  have hsum0 : (∑ a : Fin (N + 1), (slopeJump vL vR x φ a : ℂ)) = 0 := by
    exact_mod_cast sum_slopeJump vL vR x φ
  have hsum1 : (∑ a : Fin (N + 1), (slopeJump vL vR x φ a : ℂ) * (x a : ℂ)) =
      -((vR - vL : ℝ) : ℂ) := by
    exact_mod_cast sum_slopeJump_mul hN vL vR x φ hcompat
  have hdecomp :
      mechFourierCoeff vL vR x φ ξ -
        (-Complex.I * ((vR - vL : ℝ) : ℂ) / (ξ : ℂ) +
          mechFourierTaylorPoly vL vR x φ M ξ) =
        -(1 / (ξ : ℂ) ^ 2) * ∑ a : Fin (N + 1), (slopeJump vL vR x φ a : ℂ) * rem a := by
    rw [mechFourierCoeff_def, mechFourierTaylorPoly_def]
    simp_rw [hexp, mul_add, Finset.sum_add_distrib]
    have t1 : (∑ a : Fin (N + 1), (slopeJump vL vR x φ a : ℂ) * 1) = 0 := by
      simpa using hsum0
    have t2 : (∑ a : Fin (N + 1), (slopeJump vL vR x φ a : ℂ) * (-Complex.I * ξ * x a)) =
        Complex.I * ((vR - vL : ℝ) : ℂ) * (ξ : ℂ) := by
      calc ∑ a : Fin (N + 1), (slopeJump vL vR x φ a : ℂ) * (-Complex.I * ξ * x a)
          = (-Complex.I * (ξ : ℂ)) *
              ∑ a : Fin (N + 1), (slopeJump vL vR x φ a : ℂ) * (x a : ℂ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_; ring
        _ = (-Complex.I * (ξ : ℂ)) * (-((vR - vL : ℝ) : ℂ)) := by rw [hsum1]
        _ = Complex.I * ((vR - vL : ℝ) : ℂ) * (ξ : ℂ) := by ring
    have t3 :
        -(1 / (ξ : ℂ) ^ 2) *
          (∑ a : Fin (N + 1), (slopeJump vL vR x φ a : ℂ) *
            ∑ k ∈ Finset.range M,
              (-Complex.I * ξ * x a) ^ (k + 2) / ((k + 2).factorial : ℂ)) =
          ∑ k ∈ Finset.range M, mechFourierTaylorCoeff vL vR x φ k * (ξ : ℂ) ^ k := by
      calc -(1 / (ξ : ℂ) ^ 2) *
            (∑ a : Fin (N + 1), (slopeJump vL vR x φ a : ℂ) *
              ∑ k ∈ Finset.range M,
                (-Complex.I * ξ * x a) ^ (k + 2) / ((k + 2).factorial : ℂ))
          = ∑ a : Fin (N + 1), ∑ k ∈ Finset.range M,
              -(1 / (ξ : ℂ) ^ 2) * ((slopeJump vL vR x φ a : ℂ) *
                ((-Complex.I * ξ * x a) ^ (k + 2) / ((k + 2).factorial : ℂ))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← mul_assoc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
        _ = ∑ k ∈ Finset.range M, ∑ a : Fin (N + 1),
              -(1 / (ξ : ℂ) ^ 2) * ((slopeJump vL vR x φ a : ℂ) *
                ((-Complex.I * ξ * x a) ^ (k + 2) / ((k + 2).factorial : ℂ))) := Finset.sum_comm
        _ = ∑ k ∈ Finset.range M, mechFourierTaylorCoeff vL vR x φ k * (ξ : ℂ) ^ k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [mechFourierTaylorCoeff_def, slopeJumpMoment_def]
            push_cast
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [mul_pow, mul_pow, pow_add _ k 2]
            field_simp [hξc]
            ring
    rw [t1, t2, zero_add, mul_add, mul_add, t3]
    have t2' : -(1 / (ξ : ℂ) ^ 2) * (Complex.I * ((vR - vL : ℝ) : ℂ) * (ξ : ℂ)) =
        -Complex.I * ((vR - vL : ℝ) : ℂ) / (ξ : ℂ) := by
      field_simp [hξc]
    rw [t2']
    ring
  rw [hdecomp, norm_mul, norm_neg, norm_div, norm_one, norm_pow, Complex.norm_real,
    Real.norm_eq_abs]
  have hrem : ∀ a : Fin (N + 1),
      ‖rem a‖ ≤ |ξ| ^ (M + 2) * |x a| ^ (M + 2) * Real.exp (|ξ| * |x a|) := fun a ↦ by
    have hb := Complex.norm_exp_sub_sum_le_norm_mul_exp (-Complex.I * ξ * x a) (M + 2)
    have hnorm : ‖-Complex.I * (ξ : ℂ) * (x a : ℂ)‖ = |ξ| * |x a| := by simp
    rw [hnorm, mul_pow] at hb
    exact hb
  calc (1 / |ξ| ^ 2) * ‖∑ a : Fin (N + 1), (slopeJump vL vR x φ a : ℂ) * rem a‖
      ≤ (1 / |ξ| ^ 2) * ∑ a : Fin (N + 1), ‖(slopeJump vL vR x φ a : ℂ) * rem a‖ := by
        gcongr; exact norm_sum_le _ _
    _ ≤ (1 / |ξ| ^ 2) * ∑ a : Fin (N + 1),
          |slopeJump vL vR x φ a| * (|ξ| ^ (M + 2) * |x a| ^ (M + 2) * Real.exp (|ξ| * |x a|)) := by
        gcongr with a
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hrem a) (abs_nonneg _)
    _ = |ξ| ^ M * ∑ a : Fin (N + 1),
          |slopeJump vL vR x φ a| * |x a| ^ (M + 2) * Real.exp (|ξ| * |x a|) := by
        have hR : |ξ| ^ M * ∑ a : Fin (N + 1),
            |slopeJump vL vR x φ a| * |x a| ^ (M + 2) * Real.exp (|ξ| * |x a|) =
            ∑ a : Fin (N + 1),
              |ξ| ^ M * (|slopeJump vL vR x φ a| * |x a| ^ (M + 2) * Real.exp (|ξ| * |x a|)) :=
          Finset.mul_sum _ _ _
        rw [Finset.mul_sum, hR]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hξ0 : |ξ| ≠ 0 := abs_ne_zero.mpr hξ
        rw [pow_add _ M 2]
        field_simp [hξ0]

/-- In the topologically trivial sector `vL = vR`, `mechFourierCoeff` has no `1 / ξ` pole
and agrees with `mechFourierTaylorPoly` up to `O(|ξ|^M)` near `ξ = 0`. -/
theorem norm_mechFourierCoeff_sub_taylor_le_of_eq {N : ℕ} (hN : 1 ≤ N) (v : ℝ)
    (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (hcompat : ∀ a : Fin N, segWidth x a = 0 → segJump v v φ a = 0)
    (M : ℕ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖mechFourierCoeff v v x φ ξ - mechFourierTaylorPoly v v x φ M ξ‖ ≤
      |ξ| ^ M * ∑ a : Fin (N + 1),
        |slopeJump v v x φ a| * |x a| ^ (M + 2) * Real.exp (|ξ| * |x a|) := by
  have h := norm_mechFourierCoeff_sub_taylor_le hN v v x φ hcompat M hξ
  simpa using h

end FourierRepresentation

end
end Papers.arxiv_2202_05675
