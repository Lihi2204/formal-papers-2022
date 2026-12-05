module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Jennings, David Ni, Wai Yan Pong,
   Serban Raianu, "The Integral of Secant and Stereographic Projections of Conic Sections",
   arXiv:2204.11187 (v1), https://arxiv.org/abs/2204.11187. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.InverseSecant
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import TauCeti.LinearAlgebra.Projectivization.AffineChart
public import TauCeti.LinearAlgebra.Projectivization.Basic

/-!
# Shared Definitions and Trigonometric Identities for Secant Integration

This module provides the shared definitions and elementary trigonometric, conic, and projective
carriers for the formalization of *The Integral of Secant and Stereographic Projections of Conic
Sections* (`arXiv:2204.11187v1`).

## Main declarations

* `Papers.arxiv_2204_11187.sec_def` and derivatives/identities for canonical `Real.sec`:
  `Real.sec x = (Real.cos x)⁻¹`, together with derivative, continuity, integrability, and identity
  lemmas.
* `Papers.arxiv_2204_11187.tan_shifted_eq_sec_add_tan`: the fundamental equivalence
  `tan (x / 2 + π / 4) = Real.sec x + tan x` whenever `cos x ≠ 0`.
* `Papers.arxiv_2204_11187.unitCircleSet`, `Papers.arxiv_2204_11187.unitHyperbolaSet`,
  `Papers.arxiv_2204_11187.homogHyperbolaZeroLocus`: canonical conic loci in `ℝ × ℝ` and
  `ℙ ℝ (Fin 3 → ℝ)`.
* `Papers.arxiv_2204_11187.projStereographic`: projective stereographic projection from a point
  `O : ℙ K V` onto a hyperplane `LinearMap.ker φ` via `Projectivization.linearProjection`.

## Source correspondence

* `secant-arxiv.tex` Sections 1–4 (`arXiv:2204.11187v1`): `Real.sec`, `unitCircleSet`,
  `unitHyperbolaSet`, `homogHyperbolaZeroLocus`, `projStereographic`, `eucO`–`eucS`, and
  half-angle identities.

## Formalization notes

* Uses canonical `Real.sec` from `PaperLib.Analysis.SpecialFunctions.InverseSecant`.
-/

public section

namespace Papers.arxiv_2204_11187

open Real Set MeasureTheory
open scoped LinearAlgebra.Projectivization RealInnerProductSpace

/-! ### The secant function and basic trigonometric identities -/

/-- Definitional expansion of `Real.sec`. -/
theorem sec_def (x : ℝ) : Real.sec x = (Real.cos x)⁻¹ := Real.sec_def x

/-- Division form of `Real.sec`. -/
theorem sec_eq_one_div (x : ℝ) : Real.sec x = 1 / Real.cos x := by
  rw [Real.sec_def, one_div]

theorem sec_zero : Real.sec 0 = 1 := Real.sec_zero

theorem sec_neg (x : ℝ) : Real.sec (-x) = Real.sec x := Real.sec_neg x

/-- Product identity `Real.sec x * cos x = 1` when `cos x ≠ 0`. -/
theorem sec_mul_cos {x : ℝ} (hx : Real.cos x ≠ 0) : Real.sec x * Real.cos x = 1 := by
  rw [Real.sec_def, inv_mul_cancel₀ hx]

/-- Product identity `cos x * Real.sec x = 1` when `cos x ≠ 0`. -/
theorem cos_mul_sec {x : ℝ} (hx : Real.cos x ≠ 0) : Real.cos x * Real.sec x = 1 :=
  Real.cos_mul_sec hx

/-- Fundamental Pythagorean identity `Real.sec x ^ 2 - tan x ^ 2 = 1` when `cos x ≠ 0`. -/
theorem sec_sq_sub_tan_sq {x : ℝ} (hx : Real.cos x ≠ 0) : Real.sec x ^ 2 - Real.tan x ^ 2 = 1 := by
  rw [sec_eq_one_div, Real.tan_eq_sin_div_cos, div_pow, div_pow, ← sub_div]
  have h : Real.cos x ^ 2 + Real.sin x ^ 2 = 1 := Real.cos_sq_add_sin_sq x
  field_simp [hx]
  linarith

/-- Difference-of-squares factorization `(Real.sec x + tan x) * (Real.sec x - tan x) = 1`. -/
theorem sec_add_tan_mul_sec_sub_tan {x : ℝ} (hx : Real.cos x ≠ 0) :
    (Real.sec x + Real.tan x) * (Real.sec x - Real.tan x) = 1 := by
  calc (Real.sec x + Real.tan x) * (Real.sec x - Real.tan x)
      = Real.sec x ^ 2 - Real.tan x ^ 2 := by ring
    _ = 1 := sec_sq_sub_tan_sq hx

/-- `Real.sec x + tan x` never vanishes when `cos x ≠ 0`. -/
theorem sec_add_tan_ne_zero {x : ℝ} (hx : Real.cos x ≠ 0) : Real.sec x + Real.tan x ≠ 0 := by
  intro h0
  have h1 := sec_add_tan_mul_sec_sub_tan hx
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

/-- `Real.sec x + tan x` expressed as `(1 + sin x) / cos x`. -/
theorem sec_add_tan_eq_div (x : ℝ) : Real.sec x + Real.tan x = (1 + Real.sin x) / Real.cos x := by
  rw [sec_eq_one_div, Real.tan_eq_sin_div_cos, add_div]

/-- `1 + sin x ≠ 0` whenever `cos x ≠ 0`. -/
theorem one_add_sin_ne_zero_of_cos_ne_zero {x : ℝ} (hx : Real.cos x ≠ 0) : 1 + Real.sin x ≠ 0 := by
  intro h0
  have hsin : Real.sin x = -1 := by linarith
  have hsq := Real.sin_sq_add_cos_sq x
  rw [hsin] at hsq
  have hcz : Real.cos x ^ 2 = 0 := by linarith
  exact hx (sq_eq_zero_iff.mp hcz)

/-- `1 - sin x ≠ 0` whenever `cos x ≠ 0`. -/
theorem one_sub_sin_ne_zero_of_cos_ne_zero {x : ℝ} (hx : Real.cos x ≠ 0) : 1 - Real.sin x ≠ 0 := by
  intro h0
  have hsin : Real.sin x = 1 := by linarith
  have hsq := Real.sin_sq_add_cos_sq x
  rw [hsin] at hsq
  have hcz : Real.cos x ^ 2 = 0 := by linarith
  exact hx (sq_eq_zero_iff.mp hcz)

/-- `0 < 1 + sin x` whenever `cos x ≠ 0`. -/
theorem one_add_sin_pos_of_cos_ne_zero {x : ℝ} (hx : Real.cos x ≠ 0) : 0 < 1 + Real.sin x := by
  have hge : -1 ≤ Real.sin x := Real.neg_one_le_sin x
  exact lt_of_le_of_ne (by linarith) (one_add_sin_ne_zero_of_cos_ne_zero hx).symm

/-- `0 < 1 - sin x` whenever `cos x ≠ 0`. -/
theorem one_sub_sin_pos_of_cos_ne_zero {x : ℝ} (hx : Real.cos x ≠ 0) : 0 < 1 - Real.sin x := by
  have hle : Real.sin x ≤ 1 := Real.sin_le_one x
  exact lt_of_le_of_ne (by linarith) (one_sub_sin_ne_zero_of_cos_ne_zero hx).symm

/-- `0 < Real.sec x + tan x` on `(-π / 2, π / 2)`. -/
theorem sec_add_tan_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-(π / 2)) (π / 2)) :
    0 < Real.sec x + Real.tan x := by
  have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo hx
  rw [sec_add_tan_eq_div]
  exact div_pos (one_add_sin_pos_of_cos_ne_zero hcos.ne') hcos

/-- Algebraic identity `(1 - sin x) / cos x = cos x / (1 + sin x)` for `cos x ≠ 0`. -/
theorem one_sub_sin_div_cos_eq {x : ℝ} (hx : Real.cos x ≠ 0) :
    (1 - Real.sin x) / Real.cos x = Real.cos x / (1 + Real.sin x) := by
  have hp : 1 + Real.sin x ≠ 0 := one_add_sin_ne_zero_of_cos_ne_zero hx
  rw [div_eq_div_iff hx hp]
  have h := Real.sin_sq_add_cos_sq x
  linarith

/-- Derivative of `Real.sec` at points where `cos x ≠ 0`. -/
theorem hasDerivAt_sec {x : ℝ} (hx : Real.cos x ≠ 0) :
    HasDerivAt Real.sec (Real.sec x * Real.tan x) x := by
  have h : HasDerivAt (fun y => (Real.cos y)⁻¹) (-(-Real.sin x) / Real.cos x ^ 2) x :=
    (Real.hasDerivAt_cos x).inv hx
  have hfn : (fun y => (Real.cos y)⁻¹) = Real.sec := funext fun y => (Real.sec_def y).symm
  rw [hfn] at h
  convert h using 1
  rw [Real.sec_def, Real.tan_eq_sin_div_cos]
  field_simp [hx]

/-- Continuity of `Real.sec` on `{x | cos x ≠ 0}`. -/
theorem continuousOn_sec : ContinuousOn Real.sec {x | Real.cos x ≠ 0} := by
  have hfn : (fun y => (Real.cos y)⁻¹) = Real.sec := funext fun y => (Real.sec_def y).symm
  rw [← hfn]
  exact Real.continuous_cos.continuousOn.inv₀ fun _ hx => hx

/-- Interval integrability of `Real.sec` when `cos` does not vanish on `[[a, b]]`. -/
theorem intervalIntegrable_sec {a b : ℝ} (h : ∀ x ∈ Set.uIcc a b, Real.cos x ≠ 0) :
    IntervalIntegrable Real.sec volume a b :=
  (continuousOn_sec.mono h).intervalIntegrable

/-! ### Half-angle and shifted half-angle trigonometric identities -/

/-- Weierstrass sine formula `sin x = 2 * tan (x / 2) / (1 + tan (x / 2) ^ 2)`. -/
theorem sin_eq_two_mul_tan_half_div {x : ℝ} (hx : Real.cos (x / 2) ≠ 0) :
    Real.sin x = 2 * Real.tan (x / 2) / (1 + Real.tan (x / 2) ^ 2) := by
  set c := Real.cos (x / 2)
  set s := Real.sin (x / 2)
  have h1 : 1 + Real.tan (x / 2) ^ 2 = (c ^ 2)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hx),
      Real.cos_sq_add_sin_sq, one_div]
  have hsin : Real.sin x = 2 * s * c := by
    simpa [two_mul] using Real.sin_two_mul (x / 2)
  rw [h1, hsin, Real.tan_eq_sin_div_cos]
  change 2 * s * c = 2 * (s / c) / (c ^ 2)⁻¹
  field_simp [hx]

/-- Weierstrass cosine formula `cos x = (1 - tan (x / 2) ^ 2) / (1 + tan (x / 2) ^ 2)`. -/
theorem cos_eq_one_sub_tan_half_sq_div {x : ℝ} (hx : Real.cos (x / 2) ≠ 0) :
    Real.cos x = (1 - Real.tan (x / 2) ^ 2) / (1 + Real.tan (x / 2) ^ 2) := by
  set c := Real.cos (x / 2)
  set s := Real.sin (x / 2)
  have h1 : 1 + Real.tan (x / 2) ^ 2 = (c ^ 2)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hx),
      Real.cos_sq_add_sin_sq, one_div]
  have hcos : Real.cos x = c ^ 2 - s ^ 2 := by
    simpa [two_mul] using Real.cos_two_mul' (x / 2)
  rw [h1, hcos, Real.tan_eq_sin_div_cos]
  change c ^ 2 - s ^ 2 = (1 - (s / c) ^ 2) / (c ^ 2)⁻¹
  field_simp [hx]

/-- Double-angle relation `cos x = 2 * sin (x / 2 + π / 4) * cos (x / 2 + π / 4)`. -/
theorem cos_eq_two_mul_sin_cos_shifted (x : ℝ) :
    Real.cos x = 2 * Real.sin (x / 2 + π / 4) * Real.cos (x / 2 + π / 4) := by
  have harg : x + π / 2 = 2 * (x / 2 + π / 4) := by ring
  rw [← Real.sin_add_pi_div_two x, harg, Real.sin_two_mul]

/-- `cos x ≠ 0` implies `cos (x / 2 + π / 4) ≠ 0`. -/
theorem cos_shifted_ne_zero_of_cos_ne_zero {x : ℝ} (hx : Real.cos x ≠ 0) :
    Real.cos (x / 2 + π / 4) ≠ 0 := by
  intro h0
  apply hx
  rw [cos_eq_two_mul_sin_cos_shifted, h0, mul_zero]

/-- `cos x ≠ 0` implies `sin (x / 2 + π / 4) ≠ 0`. -/
theorem sin_shifted_ne_zero_of_cos_ne_zero {x : ℝ} (hx : Real.cos x ≠ 0) :
    Real.sin (x / 2 + π / 4) ≠ 0 := by
  intro h0
  apply hx
  rw [cos_eq_two_mul_sin_cos_shifted, h0, mul_zero, zero_mul]

/-- `cos x ≠ 0` implies `tan (x / 2 + π / 4) ≠ 0`. -/
theorem tan_shifted_ne_zero_of_cos_ne_zero {x : ℝ} (hx : Real.cos x ≠ 0) :
    Real.tan (x / 2 + π / 4) ≠ 0 := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_ne_zero (sin_shifted_ne_zero_of_cos_ne_zero hx)
    (cos_shifted_ne_zero_of_cos_ne_zero hx)

/-- Modified Weierstrass cosine formula `cos x = 2 * s / (s ^ 2 + 1)`. -/
theorem cos_eq_two_mul_tan_shifted_div {x : ℝ} (hx : Real.cos x ≠ 0) :
    Real.cos x =
      2 * Real.tan (x / 2 + π / 4) / (Real.tan (x / 2 + π / 4) ^ 2 + 1) := by
  have hc := cos_shifted_ne_zero_of_cos_ne_zero hx
  set c := Real.cos (x / 2 + π / 4)
  set s := Real.sin (x / 2 + π / 4)
  have h1 : Real.tan (x / 2 + π / 4) ^ 2 + 1 = (c ^ 2)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, div_pow, div_add_one (pow_ne_zero 2 hc),
      Real.sin_sq_add_cos_sq, one_div]
  rw [h1, cos_eq_two_mul_sin_cos_shifted, Real.tan_eq_sin_div_cos]
  change 2 * s * c = 2 * (s / c) / (c ^ 2)⁻¹
  field_simp [hc]

/-- Modified Weierstrass sine formula `sin x = (s ^ 2 - 1) / (s ^ 2 + 1)`. -/
theorem sin_eq_tan_shifted_sq_sub_one_div {x : ℝ} (hx : Real.cos x ≠ 0) :
    Real.sin x =
      (Real.tan (x / 2 + π / 4) ^ 2 - 1) / (Real.tan (x / 2 + π / 4) ^ 2 + 1) := by
  have hc := cos_shifted_ne_zero_of_cos_ne_zero hx
  set c := Real.cos (x / 2 + π / 4)
  set s := Real.sin (x / 2 + π / 4)
  have harg : x + π / 2 = 2 * (x / 2 + π / 4) := by ring
  have hsin : Real.sin x = -(c ^ 2 - s ^ 2) := by
    have h0 : Real.sin x = -Real.cos (2 * (x / 2 + π / 4)) := by
      rw [← harg, Real.cos_add_pi_div_two, neg_neg]
    rw [h0, Real.cos_two_mul']
  have h1 : Real.tan (x / 2 + π / 4) ^ 2 + 1 = (c ^ 2)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, div_pow, div_add_one (pow_ne_zero 2 hc),
      Real.sin_sq_add_cos_sq, one_div]
  rw [h1, hsin, Real.tan_eq_sin_div_cos]
  change -(c ^ 2 - s ^ 2) = ((s / c) ^ 2 - 1) / (c ^ 2)⁻¹
  field_simp [hc]
  ring

/-- Equality `tan (x / 2 + π / 4) = Real.sec x + tan x` whenever `cos x ≠ 0`. -/
theorem tan_shifted_eq_sec_add_tan {x : ℝ} (hx : Real.cos x ≠ 0) :
    Real.tan (x / 2 + π / 4) = Real.sec x + Real.tan x := by
  set t := Real.tan (x / 2 + π / 4)
  have hcos : Real.cos x = 2 * t / (t ^ 2 + 1) := cos_eq_two_mul_tan_shifted_div hx
  have hsin : Real.sin x = (t ^ 2 - 1) / (t ^ 2 + 1) := sin_eq_tan_shifted_sq_sub_one_div hx
  have hs0 : t ≠ 0 := tan_shifted_ne_zero_of_cos_ne_zero hx
  have hden : t ^ 2 + 1 ≠ 0 := by positivity
  rw [sec_add_tan_eq_div, hsin, hcos]
  field_simp [hs0, hden]
  ring

/-- Relation between Weierstrass and modified Weierstrass parameters:
`tan (x / 2 + π / 4) = (1 + tan (x / 2)) / (1 - tan (x / 2))`. -/
theorem tan_shifted_eq_one_add_tan_half_div {x : ℝ} (hx : Real.cos x ≠ 0)
    (hx2 : Real.cos (x / 2) ≠ 0) :
    Real.tan (x / 2 + π / 4) = (1 + Real.tan (x / 2)) / (1 - Real.tan (x / 2)) := by
  set t := Real.tan (x / 2)
  have h1m : 1 - t ≠ 0 := by
    intro h0
    have ht : t = 1 := by linarith
    have hcos := cos_eq_one_sub_tan_half_sq_div hx2
    change Real.cos x = (1 - t ^ 2) / (1 + t ^ 2) at hcos
    rw [ht] at hcos
    norm_num at hcos
    exact hx hcos
  rw [tan_shifted_eq_sec_add_tan hx, sec_add_tan_eq_div,
    sin_eq_two_mul_tan_half_div hx2, cos_eq_one_sub_tan_half_sq_div hx2]
  change (1 + 2 * t / (1 + t ^ 2)) / ((1 - t ^ 2) / (1 + t ^ 2)) = (1 + t) / (1 - t)
  have hden1 : 1 + t ^ 2 ≠ 0 := by positivity
  have hden2 : 1 - t ^ 2 ≠ 0 := by
    intro h0
    have hcos := cos_eq_one_sub_tan_half_sq_div hx2
    change Real.cos x = (1 - t ^ 2) / (1 + t ^ 2) at hcos
    rw [h0, zero_div] at hcos
    exact hx hcos
  field_simp [hden1, hden2, h1m]
  ring

/-! ### Conic loci, parametrizations, and geometric configurations -/

/-- The unit circle `x ^ 2 + y ^ 2 = 1` in `ℝ × ℝ`. -/
def unitCircleSet : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 = 1}

@[simp]
theorem mem_unitCircleSet {p : ℝ × ℝ} : p ∈ unitCircleSet ↔ p.1 ^ 2 + p.2 ^ 2 = 1 := Iff.rfl

/-- The unit hyperbola `x ^ 2 - y ^ 2 = 1` in `ℝ × ℝ`. -/
def unitHyperbolaSet : Set (ℝ × ℝ) := {p | p.1 ^ 2 - p.2 ^ 2 = 1}

@[simp]
theorem mem_unitHyperbolaSet {p : ℝ × ℝ} : p ∈ unitHyperbolaSet ↔ p.1 ^ 2 - p.2 ^ 2 = 1 := Iff.rfl

/-- The right branch `x ^ 2 - y ^ 2 = 1` with `0 < x` of the unit hyperbola. -/
def unitHyperbolaRightBranch : Set (ℝ × ℝ) := {p | p.1 ^ 2 - p.2 ^ 2 = 1 ∧ 0 < p.1}

@[simp]
theorem mem_unitHyperbolaRightBranch {p : ℝ × ℝ} :
    p ∈ unitHyperbolaRightBranch ↔ p.1 ^ 2 - p.2 ^ 2 = 1 ∧ 0 < p.1 := Iff.rfl

/-- Trigonometric point `C(θ) = (cos θ, sin θ)` on the unit circle. -/
noncomputable def circlePoint (θ : ℝ) : ℝ × ℝ := (Real.cos θ, Real.sin θ)

@[simp]
theorem circlePoint_fst (θ : ℝ) : (circlePoint θ).1 = Real.cos θ := (rfl)

@[simp]
theorem circlePoint_snd (θ : ℝ) : (circlePoint θ).2 = Real.sin θ := (rfl)

/-- Every point `(cos θ, sin θ)` lies on `unitCircleSet`. -/
theorem circlePoint_mem_unitCircleSet (θ : ℝ) : circlePoint θ ∈ unitCircleSet := by
  simp [Real.cos_sq_add_sin_sq]

/-- Trigonometric point `A(θ) = (Real.sec θ, tan θ)` on the unit hyperbola
(when `cos θ ≠ 0`). -/
noncomputable def hyperbolaPoint (θ : ℝ) : ℝ × ℝ := (Real.sec θ, Real.tan θ)

@[simp]
theorem hyperbolaPoint_fst (θ : ℝ) : (hyperbolaPoint θ).1 = Real.sec θ := (rfl)

@[simp]
theorem hyperbolaPoint_snd (θ : ℝ) : (hyperbolaPoint θ).2 = Real.tan θ := (rfl)

theorem hyperbolaPoint_mem_unitHyperbolaSet {θ : ℝ} (hθ : Real.cos θ ≠ 0) :
    hyperbolaPoint θ ∈ unitHyperbolaSet := by
  rw [mem_unitHyperbolaSet, hyperbolaPoint_fst, hyperbolaPoint_snd]
  exact sec_sq_sub_tan_sq hθ

theorem hyperbolaPoint_mem_rightBranch {θ : ℝ} (hθ : 0 < Real.cos θ) :
    hyperbolaPoint θ ∈ unitHyperbolaRightBranch :=
  ⟨hyperbolaPoint_mem_unitHyperbolaSet hθ.ne', by
    rw [hyperbolaPoint_fst, Real.sec_def]
    exact inv_pos.mpr hθ⟩

/-- Point `(cos θ, sin θ)` in `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
noncomputable def unitSpherePoint (θ : ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨!₂[Real.cos θ, Real.sin θ], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [Real.cos_sq_add_sin_sq]⟩

@[simp]
theorem unitSpherePoint_apply_zero (θ : ℝ) : (unitSpherePoint θ : EuclideanSpace ℝ (Fin 2)) 0 =
    Real.cos θ := (rfl)

@[simp]
theorem unitSpherePoint_apply_one (θ : ℝ) : (unitSpherePoint θ : EuclideanSpace ℝ (Fin 2)) 1 =
    Real.sin θ := (rfl)

/-- Weierstrass rational parametrization of the unit circle from `(-1, 0)`. -/
noncomputable def weierstrassPoint (t : ℝ) : ℝ × ℝ :=
  ((1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2))

@[simp]
theorem weierstrassPoint_fst (t : ℝ) : (weierstrassPoint t).1 = (1 - t ^ 2) / (1 + t ^ 2) := (rfl)

@[simp]
theorem weierstrassPoint_snd (t : ℝ) : (weierstrassPoint t).2 = 2 * t / (1 + t ^ 2) := (rfl)

/-- Every point `weierstrassPoint t` lies on `unitCircleSet`. -/
theorem weierstrassPoint_mem_unitCircleSet (t : ℝ) : weierstrassPoint t ∈ unitCircleSet := by
  have h : 1 + t ^ 2 ≠ 0 := by positivity
  simp only [mem_unitCircleSet, weierstrassPoint_fst, weierstrassPoint_snd]
  field_simp [h]
  ring

/-- Modified Weierstrass rational parametrization of the unit circle from `(0, 1)`. -/
noncomputable def modWeierstrassPoint (s : ℝ) : ℝ × ℝ :=
  (2 * s / (s ^ 2 + 1), (s ^ 2 - 1) / (s ^ 2 + 1))

@[simp]
theorem modWeierstrassPoint_fst (s : ℝ) :
    (modWeierstrassPoint s).1 = 2 * s / (s ^ 2 + 1) := (rfl)

@[simp]
theorem modWeierstrassPoint_snd (s : ℝ) :
    (modWeierstrassPoint s).2 = (s ^ 2 - 1) / (s ^ 2 + 1) := (rfl)

/-- Every point `modWeierstrassPoint s` lies on `unitCircleSet`. -/
theorem modWeierstrassPoint_mem_unitCircleSet (s : ℝ) :
    modWeierstrassPoint s ∈ unitCircleSet := by
  have h : s ^ 2 + 1 ≠ 0 := by positivity
  simp only [mem_unitCircleSet, modWeierstrassPoint_fst, modWeierstrassPoint_snd]
  field_simp [h]
  ring

/-- Rational parametrization of the unit hyperbola `x ^ 2 - y ^ 2 = 1` via `u = x + y`. -/
noncomputable def hyperbolaParamPoint (u : ℝ) : ℝ × ℝ :=
  ((u ^ 2 + 1) / (2 * u), (u ^ 2 - 1) / (2 * u))

@[simp]
theorem hyperbolaParamPoint_fst (u : ℝ) :
    (hyperbolaParamPoint u).1 = (u ^ 2 + 1) / (2 * u) := (rfl)

@[simp]
theorem hyperbolaParamPoint_snd (u : ℝ) :
    (hyperbolaParamPoint u).2 = (u ^ 2 - 1) / (2 * u) := (rfl)

theorem hyperbolaParamPoint_mem_unitHyperbolaSet {u : ℝ} (hu : u ≠ 0) :
    hyperbolaParamPoint u ∈ unitHyperbolaSet := by
  simp only [mem_unitHyperbolaSet, hyperbolaParamPoint_fst, hyperbolaParamPoint_snd]
  field_simp [hu]
  ring

/-! ### Projective plane points, lines, and stereographic projection -/

/-- Canonical embedding of the affine plane `ℝ × ℝ` into `ℙ ℝ (Fin 3 → ℝ)` via
`Projectivization.affineChart 2`. -/
noncomputable def affineToProj (p : ℝ × ℝ) : ℙ ℝ (Fin 3 → ℝ) :=
  (Projectivization.affineChart (K := ℝ) (n := 2) 2).symm ![p.1, p.2]

/-- Explicit `Projectivization.mk` formula for `affineToProj (x, y)`. -/
theorem affineToProj_eq_mk (x y : ℝ) :
    affineToProj (x, y) =
      Projectivization.mk ℝ ![x, y, 1] (Function.ne_iff.mpr ⟨2, by simp⟩) := by
  rw [affineToProj, Projectivization.affineChart_symm_apply]
  congr 1
  ext i
  fin_cases i <;> rfl

@[simp]
theorem affineToProj_mem_affineOpen_two (p : ℝ × ℝ) :
    affineToProj p ∈ Projectivization.affineOpen (K := ℝ) (ι := Fin 3) 2 := by
  rw [affineToProj_eq_mk, Projectivization.mk_mem_affineOpen_iff]
  simp

@[simp]
theorem affineChart_two_affineToProj (p : ℝ × ℝ) :
    Projectivization.affineChart (K := ℝ) (n := 2) 2 (affineToProj p) = ![p.1, p.2] := by
  rw [affineToProj]
  exact (Projectivization.affineChart 2).right_inv (by simp)

/-- `affineToProj` is injective on `ℝ × ℝ`. -/
theorem affineToProj_injective : Function.Injective affineToProj := by
  intro p q hpq
  have h := congrArg (Projectivization.affineChart (K := ℝ) (n := 2) 2) hpq
  simp only [affineChart_two_affineToProj] at h
  ext
  · exact congrFun h 0
  · exact congrFun h 1

/-- Homogenized unit hyperbola `x ^ 2 - y ^ 2 = z ^ 2` in `ℙ ℝ (Fin 3 → ℝ)`. -/
def homogHyperbolaZeroLocus : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  {L | L.rep 0 ^ 2 - L.rep 1 ^ 2 = L.rep 2 ^ 2}

/-- Coordinate criterion for `homogHyperbolaZeroLocus`. -/
theorem mk_mem_homogHyperbolaZeroLocus_iff {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv ∈ homogHyperbolaZeroLocus ↔
      v 0 ^ 2 - v 1 ^ 2 = v 2 ^ 2 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ v hv
  have ha0 : (a : ℝ) ≠ 0 := a.ne_zero
  simp only [homogHyperbolaZeroLocus, Set.mem_ofPred_eq, ← ha, Units.smul_def, Pi.smul_apply,
    smul_eq_mul]
  constructor
  · intro h
    have h1 : (a : ℝ) ^ 2 * (v 0 ^ 2 - v 1 ^ 2) = (a : ℝ) ^ 2 * v 2 ^ 2 := by
      linarith [show (a : ℝ) ^ 2 * (v 0 ^ 2 - v 1 ^ 2) =
        ((a : ℝ) * v 0) ^ 2 - ((a : ℝ) * v 1) ^ 2 by ring,
        show (a : ℝ) ^ 2 * v 2 ^ 2 = ((a : ℝ) * v 2) ^ 2 by ring]
    exact mul_left_cancel₀ (pow_ne_zero 2 ha0) h1
  · intro h
    calc ((a : ℝ) * v 0) ^ 2 - ((a : ℝ) * v 1) ^ 2
        = (a : ℝ) ^ 2 * (v 0 ^ 2 - v 1 ^ 2) := by ring
      _ = (a : ℝ) ^ 2 * v 2 ^ 2 := by rw [h]
      _ = ((a : ℝ) * v 2) ^ 2 := by ring

@[simp]
theorem affineToProj_mem_homogHyperbola_iff (p : ℝ × ℝ) :
    affineToProj p ∈ homogHyperbolaZeroLocus ↔ p ∈ unitHyperbolaSet := by
  rw [affineToProj_eq_mk, mk_mem_homogHyperbolaZeroLocus_iff, mem_unitHyperbolaSet]
  simp

/-- The line at infinity `z = 0` in `ℙ ℝ (Fin 3 → ℝ)`, complement of `affineOpen 2`. -/
noncomputable def lineAtInfinity : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  (Projectivization.affineOpen (K := ℝ) (ι := Fin 3) 2)ᶜ

@[simp]
theorem mk_mem_lineAtInfinity_iff {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv ∈ lineAtInfinity ↔ v 2 = 0 := by
  simp [lineAtInfinity]

/-- The point at infinity `P₋ = [1 : 1 : 0]` on the homogenized hyperbola. -/
noncomputable def projHyperbolaPMinus : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ ![1, 1, 0] (Function.ne_iff.mpr ⟨0, by simp⟩)

theorem projHyperbolaPMinus_eq :
    projHyperbolaPMinus = Projectivization.mk ℝ ![1, 1, 0] (Function.ne_iff.mpr ⟨0, by simp⟩) :=
  (rfl)

/-- The point at infinity `P₊ = [1 : -1 : 0]` on the homogenized hyperbola. -/
noncomputable def projHyperbolaPPlus : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ ![1, -1, 0] (Function.ne_iff.mpr ⟨0, by simp⟩)

theorem projHyperbolaPPlus_eq :
    projHyperbolaPPlus = Projectivization.mk ℝ ![1, -1, 0] (Function.ne_iff.mpr ⟨0, by simp⟩) :=
  (rfl)

/-- `P₋ ≠ P₊` in `ℙ ℝ (Fin 3 → ℝ)`. -/
theorem projHyperbolaPMinus_ne_PPlus : projHyperbolaPMinus ≠ projHyperbolaPPlus := by
  intro h
  rw [projHyperbolaPMinus_eq, projHyperbolaPPlus_eq, Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨a, ha⟩ := h
  have h0 : a * 1 = 1 := congrFun ha 0
  have h1 : a * (-1) = 1 := congrFun ha 1
  linarith

/-- Distinguished projective points `O(0,0)`, `B(-1,0)`, `E(1,0)`, `D(0,1)`. -/
noncomputable def projPointO : ℙ ℝ (Fin 3 → ℝ) := affineToProj (0, 0)
/-- Projective point `B = [-1 : 0 : 1]`. -/
noncomputable def projPointB : ℙ ℝ (Fin 3 → ℝ) := affineToProj (-1, 0)
/-- Projective point `E = [1 : 0 : 1]`. -/
noncomputable def projPointE : ℙ ℝ (Fin 3 → ℝ) := affineToProj (1, 0)
/-- Projective point `D = [0 : 1 : 1]`. -/
noncomputable def projPointD : ℙ ℝ (Fin 3 → ℝ) := affineToProj (0, 1)

theorem projPointO_eq : projPointO = affineToProj (0, 0) := (rfl)
theorem projPointB_eq : projPointB = affineToProj (-1, 0) := (rfl)
theorem projPointE_eq : projPointE = affineToProj (1, 0) := (rfl)
theorem projPointD_eq : projPointD = affineToProj (0, 1) := (rfl)

/-- Linear form cutting out the `x`-axis (`y = 0`) in homogeneous coordinates `(x, y, z)`. -/
noncomputable def xAxisForm : Module.Dual ℝ (Fin 3 → ℝ) where
  toFun v := v 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem xAxisForm_apply (v : Fin 3 → ℝ) : xAxisForm v = v 1 := (rfl)

/-- Linear form cutting out the `y`-axis (`x = 0`) in homogeneous coordinates `(x, y, z)`. -/
noncomputable def yAxisForm : Module.Dual ℝ (Fin 3 → ℝ) where
  toFun v := v 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem yAxisForm_apply (v : Fin 3 → ℝ) : yAxisForm v = v 0 := (rfl)

/-- Linear form cutting out the asymptote `x - y = 0` in homogeneous coordinates `(x, y, z)`. -/
noncomputable def diagAsymptoteForm : Module.Dual ℝ (Fin 3 → ℝ) where
  toFun v := v 0 - v 1
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' c v := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp]
theorem diagAsymptoteForm_apply (v : Fin 3 → ℝ) : diagAsymptoteForm v = v 0 - v 1 := (rfl)

/-- Linear projection map `v ↦ φ O.rep • v - φ v • O.rep` onto `LinearMap.ker φ` along `O`. -/
noncomputable def projStereoLinear {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (O : ℙ K V) (φ : Module.Dual K V) : V →ₗ[K] V where
  toFun v := φ O.rep • v - φ v • O.rep
  map_add' u v := by
    simp only [map_add, add_smul, smul_add]
    abel
  map_smul' c v := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul]
    rw [mul_comm (φ O.rep) c]

@[simp]
theorem projStereoLinear_apply {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (O : ℙ K V) (φ : Module.Dual K V) (v : V) :
    projStereoLinear O φ v = φ O.rep • v - φ v • O.rep := (rfl)

/-- Projective stereographic projection from `O : ℙ K V` onto the projective hyperplane
`LinearMap.ker φ`, built directly via `Projectivization.linearProjection`. -/
noncomputable def projStereographic {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (O : ℙ K V) (φ : Module.Dual K V) : ℙ K V → ℙ K V :=
  let : Nonempty (ℙ K V) := ⟨O⟩
  Projectivization.linearProjection (projStereoLinear O φ)

/-- Kernel and image characterization of `projStereographic` at any `P ≠ O` when `φ O.rep ≠ 0`. -/
theorem projStereographic_mk {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {O : ℙ K V} {φ : Module.Dual K V} (hO : φ O.rep ≠ 0)
    {v : V} (hv : v ≠ 0) (hne : Projectivization.mk K v hv ≠ O) :
    projStereographic O φ (Projectivization.mk K v hv) =
      Projectivization.mk K (φ O.rep • v - φ v • O.rep) (by
        intro h0
        apply hne
        rw [← O.mk_rep, Projectivization.mk_eq_mk_iff']
        refine ⟨φ v / φ O.rep, ?_⟩
        have heq : φ O.rep • v = φ v • O.rep := sub_eq_zero.mp h0
        calc (φ v / φ O.rep) • O.rep
            = (φ O.rep)⁻¹ • (φ v • O.rep) := by rw [div_eq_inv_mul, mul_smul]
          _ = (φ O.rep)⁻¹ • (φ O.rep • v) := by rw [heq]
          _ = v := by rw [smul_smul, inv_mul_cancel₀ hO, one_smul]) := by
  let : Nonempty (ℙ K V) := ⟨O⟩
  rw [projStereographic, Projectivization.linearProjection_mk]
  rfl

/-- `projStereographic O φ` lands in the hyperplane `(LinearMap.ker φ).projectivization`. -/
theorem projStereographic_mem_ker {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {O : ℙ K V} {φ : Module.Dual K V} (hO : φ O.rep ≠ 0)
    {P : ℙ K V} (hP : P ≠ O) :
    projStereographic O φ P ∈ (LinearMap.ker φ).projectivization := by
  induction P using Projectivization.ind with | h v hv =>
  rw [projStereographic_mk hO hv hP]
  rw [Submodule.mk_mem_projectivization_iff, LinearMap.mem_ker, map_sub, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, mul_comm, sub_self]

/-- Uniqueness of the projective intersection of the secant line `OP` with `ker φ`: any point `Q`
on `O.submodule ⊔ P.submodule` belonging to `ker φ` equals `projStereographic O φ P`. -/
theorem projStereographic_unique {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {O : ℙ K V} {φ : Module.Dual K V} (hO : φ O.rep ≠ 0)
    {P Q : ℙ K V} (hP : P ≠ O)
    (hQ_line : Q.rep ∈ O.submodule ⊔ P.submodule)
    (hQ_ker : Q ∈ (LinearMap.ker φ).projectivization) :
    Q = projStereographic O φ P := by
  induction P using Projectivization.ind with | h v hv =>
  rw [projStereographic_mk hO hv hP]
  rw [O.submodule_eq, Projectivization.submodule_mk, Submodule.mem_sup] at hQ_line
  obtain ⟨u₁, hu₁, u₂, hu₂, hsum⟩ := hQ_line
  rw [Submodule.mem_span_singleton] at hu₁ hu₂
  obtain ⟨a, rfl⟩ := hu₁
  obtain ⟨b, rfl⟩ := hu₂
  have hφQ : φ Q.rep = 0 := by
    rw [← Q.mk_rep, Submodule.mk_mem_projectivization_iff, LinearMap.mem_ker] at hQ_ker
    exact hQ_ker
  have hb0 : b ≠ 0 := by
    intro hb
    rw [hb, zero_smul, add_zero] at hsum
    have ha0 : a * φ O.rep = 0 := by
      have h := congrArg φ hsum
      rw [hφQ, map_smul, smul_eq_mul] at h
      exact h
    rcases mul_eq_zero.mp ha0 with rfl | hO0
    · exact Q.rep_ne_zero (by simpa using hsum.symm)
    · exact hO hO0
  have hrel : a • O.rep + b • v = (b / φ O.rep) • (φ O.rep • v - φ v • O.rep) := by
    have hφsum : a * φ O.rep + b * φ v = 0 := by
      have h := congrArg φ hsum
      rw [hφQ, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
      exact h
    have ha_eq : a = - (b * φ v) / φ O.rep := by
      field_simp [hO]
      linear_combination hφsum
    rw [ha_eq, smul_sub, smul_smul, smul_smul]
    have hc1 : (b / φ O.rep) * φ O.rep = b := by field_simp [hO]
    have hc2 : (b / φ O.rep) * φ v = b * φ v / φ O.rep := by ring
    rw [hc1, hc2, neg_div, neg_smul, add_comm, sub_eq_add_neg]
  rw [← Q.mk_rep, Projectivization.mk_eq_mk_iff']
  exact ⟨b / φ O.rep, by rw [← hsum, hrel]⟩

/-! ### Distinguished Euclidean plane points in Figure 4 -/

/-- Origin `O = (0, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def eucO : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
/-- Point `B = (-1, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def eucB : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0]
/-- Point `E = (1, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def eucE : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
/-- Point `D = (0, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def eucD : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]

/-- Circle point `C(θ) = (cos θ, sin θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def eucC (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos θ, Real.sin θ]

/-- Hyperbola point `A(θ) = (Real.sec θ, tan θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def eucA (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.sec θ, Real.tan θ]

/-- Horizontal projection `A'(θ) = (Real.sec θ, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def eucA' (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.sec θ, 0]

/-- Tangent-line intercept `F(θ) = (1, tan θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def eucF (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[1, Real.tan θ]

/-- Weierstrass intercept `T(θ) = (0, tan (θ / 2))` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def eucT (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[0, Real.tan (θ / 2)]

/-- Modified Weierstrass / Gregory intercept `S(θ) = (Real.sec θ + tan θ, 0)` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def eucS (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.sec θ + Real.tan θ, 0]

@[simp] theorem eucO_zero : eucO 0 = 0 := (rfl)
@[simp] theorem eucO_one : eucO 1 = 0 := (rfl)
@[simp] theorem eucB_zero : eucB 0 = -1 := (rfl)
@[simp] theorem eucB_one : eucB 1 = 0 := (rfl)
@[simp] theorem eucE_zero : eucE 0 = 1 := (rfl)
@[simp] theorem eucE_one : eucE 1 = 0 := (rfl)
@[simp] theorem eucD_zero : eucD 0 = 0 := (rfl)
@[simp] theorem eucD_one : eucD 1 = 1 := (rfl)
@[simp] theorem eucC_zero (θ : ℝ) : eucC θ 0 = Real.cos θ := (rfl)
@[simp] theorem eucC_one (θ : ℝ) : eucC θ 1 = Real.sin θ := (rfl)
@[simp] theorem eucA_zero (θ : ℝ) : eucA θ 0 = Real.sec θ := (rfl)
@[simp] theorem eucA_one (θ : ℝ) : eucA θ 1 = Real.tan θ := (rfl)
@[simp] theorem eucA'_zero (θ : ℝ) : eucA' θ 0 = Real.sec θ := (rfl)
@[simp] theorem eucA'_one (θ : ℝ) : eucA' θ 1 = 0 := (rfl)
@[simp] theorem eucF_zero (θ : ℝ) : eucF θ 0 = 1 := (rfl)
@[simp] theorem eucF_one (θ : ℝ) : eucF θ 1 = Real.tan θ := (rfl)
@[simp] theorem eucT_zero (θ : ℝ) : eucT θ 0 = 0 := (rfl)
@[simp] theorem eucT_one (θ : ℝ) : eucT θ 1 = Real.tan (θ / 2) := (rfl)
@[simp] theorem eucS_zero (θ : ℝ) : eucS θ 0 = Real.sec θ + Real.tan θ := (rfl)
@[simp] theorem eucS_one (θ : ℝ) : eucS θ 1 = 0 := (rfl)

end Papers.arxiv_2204_11187
