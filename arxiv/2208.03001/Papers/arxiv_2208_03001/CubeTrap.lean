module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Samuel, "Born-Oppenheimer and the
   Geometry of Ray Space", arXiv:2208.03001 (v1), https://arxiv.org/abs/2208.03001v1, DOI:
   https://doi.org/10.1088/1751-8121/aca63b. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Papers.arxiv_2208_03001.Defs
public import Papers.arxiv_2208_03001.GeomElectricField
public import Papers.arxiv_2208_03001.MagneticFields
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry

/-!
# 12-Wire Geometric Atom Cube Trap: Biot-Savart Formula, Harmonicity, and Wing's Theorem

Formalization of the 12-wire geometric atom cube trap (`mainclean.tex:543-560`) of Joseph Samuel,
*Born-Oppenheimer and the Geometry of Ray Space: an application to cold atoms*
(`arXiv:2208.03001v1`):

* `fourWireHolo`, `fourWireHoloDeriv`, `fourWireTransverse_complex_eq`: closed-form complex
  Biot-Savart formula `b₀ - i b₁ = -4 i I w³ / (w⁴ + 4 b⁴)` for the four parallel wires at
  `(±b, ±b)`.
* `fourWireTransverse_harmonicAt`, `fourWireTransverse_div_zero`,
  `fourWireTransverse_partialDerivs`: harmonicity, divergence-freeness, and Cauchy-Riemann
  partial derivatives away from `(±b, ±b)`.
* `cycleCoordsLIE`, `cubeTrapField_eq_decomp`, `cubeTrapField_harmonicAt`,
  `cubeTrapField_harmonicOnNhd`, `cubeTrap_wing_no_strictLocalMin`: cyclic decomposition,
  harmonicity inside the open cube `(-|b|, |b|)³`, and application of Wing's theorem showing that
  `V_dyn` alone cannot trap atoms anywhere inside the open cube.

## Source correspondence

Corresponds to Section 7 (`mainclean.tex:543-560`) of `arXiv:2208.03001v1`.

## Formalization Notes

None in the cube-trap magnetic field claims.
-/

public section

namespace Papers.arxiv_2208_03001

open Complex InnerProductSpace
open scoped Topology

section FourWireComplex

/-- Closed-form complex holomorphic Biot-Savart function
`w ↦ -4 i I w³ / (w⁴ + 4 b⁴)` for the four parallel wires at `(±b, ±b)`. -/
noncomputable def fourWireHolo (b I : ℝ) (w : ℂ) : ℂ :=
  -4 * Complex.I * (I : ℂ) * w ^ 3 / (w ^ 4 + 4 * (b : ℂ) ^ 4)

theorem fourWireHolo_def (b I : ℝ) (w : ℂ) :
    fourWireHolo b I w = -4 * Complex.I * (I : ℂ) * w ^ 3 / (w ^ 4 + 4 * (b : ℂ) ^ 4) := by rfl

/-- Complex derivative `w ↦ -4 i I w² (12 b⁴ - w⁴) / (w⁴ + 4 b⁴)²` of `fourWireHolo b I`. -/
noncomputable def fourWireHoloDeriv (b I : ℝ) (w : ℂ) : ℂ :=
  -4 * Complex.I * (I : ℂ) * w ^ 2 * (12 * (b : ℂ) ^ 4 - w ^ 4) /
    (w ^ 4 + 4 * (b : ℂ) ^ 4) ^ 2

theorem fourWireHoloDeriv_def (b I : ℝ) (w : ℂ) :
    fourWireHoloDeriv b I w =
      -4 * Complex.I * (I : ℂ) * w ^ 2 * (12 * (b : ℂ) ^ 4 - w ^ 4) /
        (w ^ 4 + 4 * (b : ℂ) ^ 4) ^ 2 := by rfl

private lemma fourWire_factor (b : ℝ) (w : ℂ) :
    w ^ 4 + 4 * (b : ℂ) ^ 4 =
      (w - ((b : ℂ) + Complex.I * (b : ℂ))) *
      (w - ((b : ℂ) - Complex.I * (b : ℂ))) *
      (w - (-(b : ℂ) + Complex.I * (b : ℂ))) *
      (w - (-(b : ℂ) - Complex.I * (b : ℂ))) := by
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have h1 : (w - ((b : ℂ) + Complex.I * (b : ℂ))) * (w - ((b : ℂ) - Complex.I * (b : ℂ))) =
      (w - (b : ℂ)) ^ 2 + (b : ℂ) ^ 2 := by
    calc _ = (w - (b : ℂ)) ^ 2 - Complex.I ^ 2 * (b : ℂ) ^ 2 := by ring
      _ = _ := by rw [hi2]; ring
  have h2 : (w - (-(b : ℂ) + Complex.I * (b : ℂ))) * (w - (-(b : ℂ) - Complex.I * (b : ℂ))) =
      (w + (b : ℂ)) ^ 2 + (b : ℂ) ^ 2 := by
    calc _ = (w + (b : ℂ)) ^ 2 - Complex.I ^ 2 * (b : ℂ) ^ 2 := by ring
      _ = _ := by rw [hi2]; ring
  calc w ^ 4 + 4 * (b : ℂ) ^ 4
      = ((w - (b : ℂ)) ^ 2 + (b : ℂ) ^ 2) * ((w + (b : ℂ)) ^ 2 + (b : ℂ) ^ 2) := by ring
    _ = ((w - ((b : ℂ) + Complex.I * (b : ℂ))) * (w - ((b : ℂ) - Complex.I * (b : ℂ)))) *
        ((w - (-(b : ℂ) + Complex.I * (b : ℂ))) * (w - (-(b : ℂ) - Complex.I * (b : ℂ)))) := by
      rw [h1, h2]
    _ = _ := by ring

private lemma fourWire_pts_ne (b : ℝ) {u v : ℝ}
    (hw : ((u : ℂ) + Complex.I * (v : ℂ)) ^ 4 + 4 * (b : ℂ) ^ 4 ≠ 0) :
    (!₂[u, v] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[b, b] ∧
    (!₂[u, v] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[b, -b] ∧
    (!₂[u, v] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[-b, b] ∧
    (!₂[u, v] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[-b, -b] := by
  set w : ℂ := (u : ℂ) + Complex.I * (v : ℂ)
  have hf := fourWire_factor b w
  have hc (x₀ y₀ : ℝ) : (!₂[u, v] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[x₀, y₀] ↔
      w - ((x₀ : ℂ) + Complex.I * (y₀ : ℂ)) ≠ 0 := by
    constructor
    · intro hp h0; apply hp
      have hre := congrArg Complex.re h0
      have him := congrArg Complex.im h0
      simp only [w, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.sub_im, Complex.add_im,
        Complex.mul_im, Complex.zero_re, Complex.zero_im, zero_mul, sub_zero, one_mul, add_zero,
        zero_add] at hre him
      ext k; fin_cases k <;> simp <;> linarith
    · intro h0 hp; apply h0
      have h0' : u = x₀ := by simpa using congrFun (congrArg WithLp.ofLp hp) 0
      have h1' : v = y₀ := by simpa using congrFun (congrArg WithLp.ofLp hp) 1
      simp [w, h0', h1']
  refine ⟨(hc b b).2 fun h0 ↦ hw ?_, (hc b (-b)).2 fun h0 ↦ hw ?_,
    (hc (-b) b).2 fun h0 ↦ hw ?_, (hc (-b) (-b)).2 fun h0 ↦ hw ?_⟩
  · rw [hf, h0]; ring
  · rw [hf]; rw [Complex.ofReal_neg] at h0
    have h0' : w - ((b : ℂ) - Complex.I * (b : ℂ)) = 0 := by linear_combination h0
    rw [h0']; ring
  · rw [hf]; rw [Complex.ofReal_neg] at h0
    have h0' : w - (-(b : ℂ) + Complex.I * (b : ℂ)) = 0 := by linear_combination h0
    rw [h0']; ring
  · rw [hf]; rw [Complex.ofReal_neg] at h0
    have h0' : w - (-(b : ℂ) - Complex.I * (b : ℂ)) = 0 := by linear_combination h0
    rw [h0']; ring

/-- Closed-form complex Biot-Savart identity for the four parallel wires at `(±b, ±b)`:
`(b₀ - i b₁) = -4 i I w³ / (w⁴ + 4 b⁴)` where `w = u + i v`. -/
theorem fourWireTransverse_complex_eq (b I : ℝ) {u v : ℝ}
    (hw : ((u : ℂ) + Complex.I * (v : ℂ)) ^ 4 + 4 * (b : ℂ) ^ 4 ≠ 0) :
    (fourWireTransverse b I u v 0 : ℂ) - Complex.I * (fourWireTransverse b I u v 1 : ℂ) =
      fourWireHolo b I ((u : ℂ) + Complex.I * (v : ℂ)) := by
  obtain ⟨hp1, hp2, hp3, hp4⟩ := fourWire_pts_ne b hw
  have hc1 := singleWireField_complex_eq b b I hp1
  have hc2 := singleWireField_complex_eq b (-b) I hp2
  have hc3 := singleWireField_complex_eq (-b) b I hp3
  have hc4 := singleWireField_complex_eq (-b) (-b) I hp4
  set w : ℂ := (u : ℂ) + Complex.I * (v : ℂ)
  have he2 : e2ToComplex !₂[u, v] = w := by simp [w]
  rw [he2] at hc1 hc2 hc3 hc4
  have hsum : (fourWireTransverse b I u v 0 : ℂ) -
      Complex.I * (fourWireTransverse b I u v 1 : ℂ) =
      ((singleWireField b b I !₂[u, v] 0 : ℂ) -
        Complex.I * (singleWireField b b I !₂[u, v] 1 : ℂ)) +
      ((singleWireField b (-b) I !₂[u, v] 0 : ℂ) -
        Complex.I * (singleWireField b (-b) I !₂[u, v] 1 : ℂ)) +
      ((singleWireField (-b) b I !₂[u, v] 0 : ℂ) -
        Complex.I * (singleWireField (-b) b I !₂[u, v] 1 : ℂ)) +
      ((singleWireField (-b) (-b) I !₂[u, v] 0 : ℂ) -
        Complex.I * (singleWireField (-b) (-b) I !₂[u, v] 1 : ℂ)) := by
    simp only [fourWireTransverse_def, PiLp.add_apply, Complex.ofReal_add]
    ring
  rw [hsum, hc1, hc2, hc3, hc4, fourWireHolo_def]
  set z0 : ℂ := (b : ℂ) + Complex.I * (b : ℂ)
  set z1 : ℂ := (b : ℂ) - Complex.I * (b : ℂ)
  set c : ℂ := Complex.I * (I : ℂ)
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hz0_sq : z0 ^ 2 = 2 * Complex.I * (b : ℂ) ^ 2 := by
    calc z0 ^ 2 = (b : ℂ) ^ 2 + 2 * Complex.I * (b : ℂ) ^ 2 + Complex.I ^ 2 * (b : ℂ) ^ 2 := by
          dsimp only [z0]; ring
      _ = 2 * Complex.I * (b : ℂ) ^ 2 := by rw [hi2]; ring
  have hz1_sq : z1 ^ 2 = -(2 * Complex.I * (b : ℂ) ^ 2) := by
    calc z1 ^ 2 = (b : ℂ) ^ 2 - 2 * Complex.I * (b : ℂ) ^ 2 + Complex.I ^ 2 * (b : ℂ) ^ 2 := by
          dsimp only [z1]; ring
      _ = -(2 * Complex.I * (b : ℂ) ^ 2) := by rw [hi2]; ring
  have hm_sq : (w ^ 2 - 2 * Complex.I * (b : ℂ) ^ 2) * (w ^ 2 + 2 * Complex.I * (b : ℂ) ^ 2) =
      w ^ 4 + 4 * (b : ℂ) ^ 4 := by
    calc (w ^ 2 - 2 * Complex.I * (b : ℂ) ^ 2) * (w ^ 2 + 2 * Complex.I * (b : ℂ) ^ 2) =
          w ^ 4 - 4 * Complex.I ^ 2 * (b : ℂ) ^ 4 := by ring
      _ = w ^ 4 + 4 * (b : ℂ) ^ 4 := by rw [hi2]; ring
  have h13 : w ^ 2 - 2 * Complex.I * (b : ℂ) ^ 2 = (w - z0) * (w + z0) := by
    rw [← hz0_sq]; ring
  have h24 : w ^ 2 + 2 * Complex.I * (b : ℂ) ^ 2 = (w - z1) * (w + z1) := by
    calc w ^ 2 + 2 * Complex.I * (b : ℂ) ^ 2 = w ^ 2 - (-(2 * Complex.I * (b : ℂ) ^ 2)) := by ring
      _ = w ^ 2 - z1 ^ 2 := by rw [hz1_sq]
      _ = (w - z1) * (w + z1) := by ring
  have hm1 : w ^ 2 - 2 * Complex.I * (b : ℂ) ^ 2 ≠ 0 := fun h0 ↦
    hw (by rw [← hm_sq, h0, zero_mul])
  have hm2 : w ^ 2 + 2 * Complex.I * (b : ℂ) ^ 2 ≠ 0 := fun h0 ↦
    hw (by rw [← hm_sq, h0, mul_zero])
  have hd0 : z0 - w ≠ 0 := fun h0 ↦
    hm1 (by rw [h13, show w - z0 = -(z0 - w) by ring, h0, neg_zero, zero_mul])
  have hd3 : -(b : ℂ) + Complex.I * -(b : ℂ) - w ≠ 0 := fun h0 ↦
    hm1 (by
      have h0' : w + z0 = 0 := by dsimp only [z0]; linear_combination -h0
      rw [h13, h0', mul_zero])
  have hd1 : (b : ℂ) + Complex.I * -(b : ℂ) - w ≠ 0 := fun h0 ↦
    hm2 (by
      have h0' : w - z1 = 0 := by dsimp only [z1]; linear_combination -h0
      rw [h24, h0', zero_mul])
  have hd2 : -(b : ℂ) + Complex.I * (b : ℂ) - w ≠ 0 := fun h0 ↦
    hm2 (by
      have h0' : w + z1 = 0 := by dsimp only [z1]; linear_combination -h0
      rw [h24, h0', mul_zero])
  simp only [Complex.ofReal_neg] at *
  have hp_diag1 :
      c / (z0 - w) + c / (-(b : ℂ) + Complex.I * -(b : ℂ) - w) =
        (-2 * c * w) / (w ^ 2 - 2 * Complex.I * (b : ℂ) ^ 2) := by
    have hden3 : -(b : ℂ) + Complex.I * -(b : ℂ) - w = -z0 - w := by dsimp only [z0]; ring
    rw [hden3]
    have hd3' : -z0 - w ≠ 0 := hden3 ▸ hd3
    field_simp [hd0, hd3', hm1]
    calc c * (-z0 - w + (z0 - w)) * (w ^ 2 - 2 * Complex.I * (b : ℂ) ^ 2)
        = -2 * c * w * (w ^ 2 - 2 * Complex.I * (b : ℂ) ^ 2) := by ring
      _ = -2 * c * w * (w ^ 2 - z0 ^ 2) := by rw [hz0_sq]
      _ = -(c * w * (z0 - w) * (-z0 - w) * 2) := by ring
  have hp_diag2 :
      c / ((b : ℂ) + Complex.I * -(b : ℂ) - w) + c / (-(b : ℂ) + Complex.I * (b : ℂ) - w) =
        (-2 * c * w) / (w ^ 2 + 2 * Complex.I * (b : ℂ) ^ 2) := by
    have hden1 : (b : ℂ) + Complex.I * -(b : ℂ) - w = z1 - w := by dsimp only [z1]; ring
    have hden2 : -(b : ℂ) + Complex.I * (b : ℂ) - w = -z1 - w := by dsimp only [z1]; ring
    rw [hden1, hden2]
    have hd1' : z1 - w ≠ 0 := hden1 ▸ hd1
    have hd2' : -z1 - w ≠ 0 := hden2 ▸ hd2
    field_simp [hd1', hd2', hm2]
    calc c * (-z1 - w + (z1 - w)) * (w ^ 2 + 2 * Complex.I * (b : ℂ) ^ 2)
        = -2 * c * w * (w ^ 2 + 2 * Complex.I * (b : ℂ) ^ 2) := by ring
      _ = -2 * c * w * (w ^ 2 - z1 ^ 2) := by rw [hz1_sq]; ring
      _ = -(c * w * (z1 - w) * (-z1 - w) * 2) := by ring
  have hreord :
      c / (z0 - w) + c / ((b : ℂ) + Complex.I * -(b : ℂ) - w) +
        c / (-(b : ℂ) + Complex.I * (b : ℂ) - w) +
        c / (-(b : ℂ) + Complex.I * -(b : ℂ) - w) =
      (c / (z0 - w) + c / (-(b : ℂ) + Complex.I * -(b : ℂ) - w)) +
        (c / ((b : ℂ) + Complex.I * -(b : ℂ) - w) +
          c / (-(b : ℂ) + Complex.I * (b : ℂ) - w)) := by ring
  rw [show (-4 * Complex.I * (I : ℂ) * w ^ 3 : ℂ) = -4 * c * w ^ 3 by dsimp only [c]; ring]
  rw [hreord, hp_diag1, hp_diag2, ← hm_sq]
  field_simp [hm1, hm2]; ring

theorem hasDerivAt_fourWireHolo (b I : ℝ) {w : ℂ} (hw : w ^ 4 + 4 * (b : ℂ) ^ 4 ≠ 0) :
    HasDerivAt (fourWireHolo b I) (fourWireHoloDeriv b I w) w := by
  have hnum : HasDerivAt (fun z : ℂ ↦ -4 * Complex.I * (I : ℂ) * z ^ 3)
      (-4 * Complex.I * (I : ℂ) * (3 * w ^ 2)) w := by
    simpa [Nat.cast_ofNat] using ((hasDerivAt_pow 3 w).const_mul (-4 * Complex.I * (I : ℂ)))
  have hden : HasDerivAt (fun z : ℂ ↦ z ^ 4 + 4 * (b : ℂ) ^ 4) (4 * w ^ 3) w := by
    simpa [Nat.cast_ofNat] using (hasDerivAt_pow 4 w).add_const (4 * (b : ℂ) ^ 4)
  have hdiv := hnum.div hden hw
  have hfn : ((fun z : ℂ ↦ -4 * Complex.I * (I : ℂ) * z ^ 3) /
      fun z : ℂ ↦ z ^ 4 + 4 * (b : ℂ) ^ 4) = fourWireHolo b I :=
    funext fun z ↦ (fourWireHolo_def b I z).symm
  rw [hfn] at hdiv
  refine hdiv.congr_deriv ?_
  rw [fourWireHoloDeriv_def]
  field_simp [hw]; ring

theorem analyticAt_fourWireHolo (b I : ℝ) {w : ℂ} (hw : w ^ 4 + 4 * (b : ℂ) ^ 4 ≠ 0) :
    AnalyticAt ℂ (fourWireHolo b I) w :=
  (analyticAt_const.mul (analyticAt_id.pow 3)).div
    ((analyticAt_id.pow 4).add analyticAt_const) hw

private lemma fourWireTransverse_eventuallyEq_holo (b I : ℝ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : (e2ToComplex p) ^ 4 + 4 * (b : ℂ) ^ 4 ≠ 0) :
    (fun q : EuclideanSpace ℝ (Fin 2) ↦ fourWireTransverse b I (q 0) (q 1)) =ᶠ[𝓝 p]
      fun q ↦ !₂[(fourWireHolo b I (e2ToComplex q)).re,
        -(fourWireHolo b I (e2ToComplex q)).im] := by
  have hcont : Continuous fun q : EuclideanSpace ℝ (Fin 2) ↦
      (e2ToComplex q) ^ 4 + 4 * (b : ℂ) ^ 4 :=
    ((e2ToComplex.continuous.pow 4).add continuous_const)
  filter_upwards [hcont.continuousAt.eventually_ne hp] with q hq
  rw [e2ToComplex_apply] at hq
  have hcomp := fourWireTransverse_complex_eq b I hq
  rw [← e2ToComplex_apply q] at hcomp
  ext k; fin_cases k
  · change fourWireTransverse b I (q 0) (q 1) 0 = (fourWireHolo b I (e2ToComplex q)).re
    have hre := congrArg Complex.re hcomp
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_self, sub_zero] at hre
    exact hre
  · change fourWireTransverse b I (q 0) (q 1) 1 = -(fourWireHolo b I (e2ToComplex q)).im
    have him := congrArg Complex.im hcomp
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, one_mul, zero_mul, zero_add, zero_sub] at him
    linarith [him]

/-- Harmonicity, divergence-freeness, and Cauchy-Riemann partial derivatives of
`fourWireTransverse b I` away from the four wires (`(e2ToComplex p) ^ 4 + 4 b ^ 4 ≠ 0`). -/
theorem fourWireTransverse_harmonic_and_derivs (b I : ℝ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : (e2ToComplex p) ^ 4 + 4 * (b : ℂ) ^ 4 ≠ 0) :
    HarmonicAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ fourWireTransverse b I (q 0) (q 1)) p ∧
    partialDeriv 0 (fun q : EuclideanSpace ℝ (Fin 2) ↦ fourWireTransverse b I (q 0) (q 1)) p =
      !₂[(fourWireHoloDeriv b I (e2ToComplex p)).re,
        -(fourWireHoloDeriv b I (e2ToComplex p)).im] ∧
    partialDeriv 1 (fun q : EuclideanSpace ℝ (Fin 2) ↦ fourWireTransverse b I (q 0) (q 1)) p =
      !₂[-(fourWireHoloDeriv b I (e2ToComplex p)).im,
        -(fourWireHoloDeriv b I (e2ToComplex p)).re] ∧
    (partialDeriv 0 (fun q : EuclideanSpace ℝ (Fin 2) ↦ fourWireTransverse b I (q 0) (q 1)) p 0 +
      partialDeriv 1 (fun q : EuclideanSpace ℝ (Fin 2) ↦ fourWireTransverse b I (q 0) (q 1)) p 1 =
        0) := by
  have heq := fourWireTransverse_eventuallyEq_holo b I hp
  have hharm := (harmonicAt_congr_nhds heq).2
    (harmonicAt_conj_of_analyticAt (analyticAt_fourWireHolo b I hp))
  obtain ⟨hp0, hp1, hdiv⟩ := cauchyRiemann_partialDerivs (hasDerivAt_fourWireHolo b I hp) heq
  exact ⟨hharm, hp0, hp1, hdiv⟩

/-- Inside the square `|u| < |b|, |v| < |b|`, the complex denominator `w⁴ + 4 b⁴` never vanishes. -/
theorem fourWire_square_den_ne_zero {b u v : ℝ} (hu : |u| < |b|) (hv : |v| < |b|) :
    ((u : ℂ) + Complex.I * (v : ℂ)) ^ 4 + 4 * (b : ℂ) ^ 4 ≠ 0 := by
  set w : ℂ := (u : ℂ) + Complex.I * (v : ℂ)
  have hu2 : u ^ 2 < b ^ 2 := by nlinarith [sq_abs u, sq_abs b, abs_nonneg u, abs_nonneg b]
  have hv2 : v ^ 2 < b ^ 2 := by nlinarith [sq_abs v, sq_abs b, abs_nonneg v, abs_nonneg b]
  have hw2 : ‖w‖ ^ 2 < 2 * b ^ 2 := by
    have hn : ‖w‖ ^ 2 = u ^ 2 + v ^ 2 := by
      dsimp only [w]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    linarith
  have hw4 : ‖w ^ 4‖ < 4 * b ^ 4 := by
    rw [norm_pow, show ‖w‖ ^ 4 = (‖w‖ ^ 2) ^ 2 by ring]
    nlinarith [sq_nonneg ‖w‖]
  intro h0
  have h1 : w ^ 4 = -(4 * (b : ℂ) ^ 4) := eq_neg_of_add_eq_zero_left h0
  have hn := congrArg norm h1
  simp only [norm_neg, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs] at hn
  have habs4 : |b| ^ 4 = b ^ 4 := by
    rw [show |b| ^ 4 = (|b| ^ 2) ^ 2 by ring, sq_abs]; ring
  rw [habs4] at hn
  rw [norm_pow] at hw4
  linarith

end FourWireComplex

section CubeTrapHarmonicityAndWing

/-- Cyclic coordinate permutation `(x₀, x₁, x₂) ↦ (x₁, x₂, x₀)` as a linear isometry on `ℝ³`. -/
noncomputable def cycleCoordsLIE :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := !₂[x 1, x 2, x 0]
  invFun x := !₂[x 2, x 0, x 1]
  map_add' x y := by ext k; fin_cases k <;> simp
  map_smul' c x := by ext k; fin_cases k <;> simp
  left_inv x := by ext k; fin_cases k <;> rfl
  right_inv x := by ext k; fin_cases k <;> rfl
  norm_map' x := by
    have h1 : ‖!₂[x 1, x 2, x 0]‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        Fin.sum_univ_three]
      simp only [Fin.isValue, Real.norm_eq_abs, sq_abs]
      change x 1 ^ 2 + x 2 ^ 2 + x 0 ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
      ring
    calc ‖!₂[x 1, x 2, x 0]‖ = Real.sqrt (‖!₂[x 1, x 2, x 0]‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt (‖x‖ ^ 2) := by rw [h1]
      _ = ‖x‖ := Real.sqrt_sq (norm_nonneg x)

@[simp]
theorem cycleCoordsLIE_apply (x : EuclideanSpace ℝ (Fin 3)) :
    cycleCoordsLIE x = !₂[x 1, x 2, x 0] := by rfl

@[simp]
theorem cycleCoordsLIE_symm_apply (x : EuclideanSpace ℝ (Fin 3)) :
    cycleCoordsLIE.symm x = !₂[x 2, x 0, x 1] := by rfl

/-- Three-dimensional lift `(b₀(x₀, x₁), b₁(x₀, x₁), 0)` of the four-wire transverse field. -/
noncomputable def fourWireLift3 (b I : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  lift2To3CLM (fourWireTransverse b I (proj01CLM x 0) (proj01CLM x 1))

theorem fourWireLift3_def (b I : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    fourWireLift3 b I x =
      lift2To3CLM (fourWireTransverse b I (proj01CLM x 0) (proj01CLM x 1)) := by rfl

@[simp]
theorem fourWireLift3_apply (b I : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    fourWireLift3 b I x =
      !₂[fourWireTransverse b I (x 0) (x 1) 0, fourWireTransverse b I (x 0) (x 1) 1, 0] := by
  simp [fourWireLift3_def]

theorem cubeTrapField_eq_decomp (b I : ℝ) (B₀ x : EuclideanSpace ℝ (Fin 3)) :
    cubeTrapField b I B₀ x =
      B₀ + (fourWireLift3 b I x +
        cycleCoordsLIE.symm (fourWireLift3 b I (cycleCoordsLIE x)) +
        cycleCoordsLIE (fourWireLift3 b I (cycleCoordsLIE.symm x))) := by
  rw [cubeTrapField_def]
  simp only [fourWireLift3_apply, cycleCoordsLIE_apply, cycleCoordsLIE_symm_apply]
  ext k; fin_cases k
  · change B₀ 0 + (fourWireTransverse b I (x 2) (x 0) 1 + fourWireTransverse b I (x 0) (x 1) 0) =
      B₀ 0 + ((fourWireTransverse b I (x 0) (x 1) 0 + 0) + fourWireTransverse b I (x 2) (x 0) 1)
    ring
  · change B₀ 1 + (fourWireTransverse b I (x 0) (x 1) 1 + fourWireTransverse b I (x 1) (x 2) 0) =
      B₀ 1 + ((fourWireTransverse b I (x 0) (x 1) 1 + fourWireTransverse b I (x 1) (x 2) 0) + 0)
    ring
  · change B₀ 2 + (fourWireTransverse b I (x 1) (x 2) 1 + fourWireTransverse b I (x 2) (x 0) 0) =
      B₀ 2 + ((0 + fourWireTransverse b I (x 1) (x 2) 1) + fourWireTransverse b I (x 2) (x 0) 0)
    ring

private lemma harmonicAt_fourWireLift3 {b I : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : (e2ToComplex !₂[x 0, x 1]) ^ 4 + 4 * (b : ℂ) ^ 4 ≠ 0) :
    HarmonicAt (fourWireLift3 b I) x := by
  have hh2 : HarmonicAt
      (fun q : EuclideanSpace ℝ (Fin 2) ↦ fourWireTransverse b I (q 0) (q 1))
      (proj01CLM x) := by
    refine (fourWireTransverse_harmonic_and_derivs b I ?_).1
    rw [proj01CLM_apply]; exact hx
  have hh3 := harmonicAt_comp_proj01 hh2
  have heq : fourWireLift3 b I =
      lift2To3CLM ∘ fun y ↦ fourWireTransverse b I (proj01CLM y 0) (proj01CLM y 1) := rfl
  rw [heq]
  exact hh3.comp_CLM lift2To3CLM

/-- **Section 7 12-Wire Cube Trap Harmonicity (`mainclean.tex:543-560`)**:
At every point `x : ℝ³` avoiding the twelve wires (equivalently where none of `(x 1, x 2)`,
`(x 2, x 0)`, `(x 0, x 1)` satisfies `w⁴ + 4 b⁴ = 0`), `cubeTrapField b I B₀` is harmonic. -/
theorem cubeTrapField_harmonicAt (b I : ℝ) (B₀ : EuclideanSpace ℝ (Fin 3))
    {x : EuclideanSpace ℝ (Fin 3)}
    (h12 : (e2ToComplex !₂[x 1, x 2]) ^ 4 + 4 * (b : ℂ) ^ 4 ≠ 0)
    (h20 : (e2ToComplex !₂[x 2, x 0]) ^ 4 + 4 * (b : ℂ) ^ 4 ≠ 0)
    (h01 : (e2ToComplex !₂[x 0, x 1]) ^ 4 + 4 * (b : ℂ) ^ 4 ≠ 0) :
    HarmonicAt (cubeTrapField b I B₀) x := by
  have heq : cubeTrapField b I B₀ =
      fun y ↦ B₀ + (fourWireLift3 b I y +
        cycleCoordsLIE.symm (fourWireLift3 b I (cycleCoordsLIE y)) +
        cycleCoordsLIE (fourWireLift3 b I (cycleCoordsLIE.symm y))) :=
    funext (cubeTrapField_eq_decomp b I B₀)
  rw [heq]
  have hf1 : HarmonicAt (fourWireLift3 b I) x := harmonicAt_fourWireLift3 h01
  have hf2 : HarmonicAt (fun y ↦ cycleCoordsLIE.symm (fourWireLift3 b I (cycleCoordsLIE y))) x := by
    have hcomp : HarmonicAt (fourWireLift3 b I ∘ cycleCoordsLIE) x := by
      refine (TauCeti.harmonicAt_comp_linearIsometryEquiv_right_iff cycleCoordsLIE).2 ?_
      exact harmonicAt_fourWireLift3 (by rw [cycleCoordsLIE_apply]; exact h12)
    exact hcomp.comp_CLM cycleCoordsLIE.symm.toContinuousLinearMap
  have hf3 : HarmonicAt (fun y ↦ cycleCoordsLIE (fourWireLift3 b I (cycleCoordsLIE.symm y))) x := by
    have hcomp : HarmonicAt (fourWireLift3 b I ∘ cycleCoordsLIE.symm) x := by
      refine (TauCeti.harmonicAt_comp_linearIsometryEquiv_right_iff cycleCoordsLIE.symm).2 ?_
      exact harmonicAt_fourWireLift3 (by rw [cycleCoordsLIE_symm_apply]; exact h20)
    exact hcomp.comp_CLM cycleCoordsLIE.toContinuousLinearMap
  exact (harmonicAt_const B₀).add ((hf1.add hf2).add hf3)

/-- Inside the open cube `{x : ℝ³ | ∀ k : Fin 3, |x k| < |b|}`, `cubeTrapField b I B₀` is
harmonic. -/
theorem cubeTrapField_harmonicOnNhd (b I : ℝ) (B₀ : EuclideanSpace ℝ (Fin 3)) :
    HarmonicOnNhd (cubeTrapField b I B₀)
      {x : EuclideanSpace ℝ (Fin 3) | ∀ k : Fin 3, |x k| < |b|} :=
  fun x hx ↦
    cubeTrapField_harmonicAt b I B₀
      (by rw [e2ToComplex_apply]; exact fourWire_square_den_ne_zero (hx 1) (hx 2))
      (by rw [e2ToComplex_apply]; exact fourWire_square_den_ne_zero (hx 2) (hx 0))
      (by rw [e2ToComplex_apply]; exact fourWire_square_den_ne_zero (hx 0) (hx 1))

/-- **Section 7 Cube Trap Wing No-Go Theorem (`mainclean.tex:526-542`)**:
For any `μ > 0`, the dynamical potential `V_dyn(x) = -μ ‖cubeTrapField b I B₀ x‖` alone cannot
have a strict local minimum anywhere inside the open cube `(-|b|, |b|)³`. -/
theorem cubeTrap_wing_no_strictLocalMin {μ : ℝ} (hμ : 0 < μ) (b I : ℝ)
    (B₀ : EuclideanSpace ℝ (Fin 3)) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ∀ k : Fin 3, |x k| < |b|) :
    ¬ (∀ᶠ y in 𝓝[≠] x,
      dynPotential μ (cubeTrapField b I B₀) x < dynPotential μ (cubeTrapField b I B₀) y) :=
  wing_no_strictLocalMin hμ (cubeTrapField_harmonicOnNhd b I B₀) hx

end CubeTrapHarmonicityAndWing

end Papers.arxiv_2208_03001
