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

public import Papers.arxiv_2208_03001.CubeTrap
public import Papers.arxiv_2208_03001.Defs
public import Papers.arxiv_2208_03001.GeomElectricField
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Basic.Real.Basic

/-!
# 12-Wire Cube Trap: Partial Derivatives and Complex 2-Jets (Section 7)

This module provides the exact spatial partial derivatives of the 12-wire geometric atom cube
trap magnetic field inside `(-|b|, |b|)³`, together with the second-order complex Taylor jets
of the normalized four-wire holomorphic Biot-Savart function `gHolo` and its derivative `gpHolo`
around `w₀ = -1 / 4` and `0`.

## Main declarations

* `Papers.arxiv_2208_03001.cubeTrapField_partialDerivs`: exact partial derivatives of
  `cubeTrapField b I B₀` at every point in `(-|b|, |b|)³`.
* `Papers.arxiv_2208_03001.cubeTrap_gHolo`, `cubeTrap_gpHolo`: normalized holomorphic
  four-wire function `-4 w³ / (w⁴ + 4)` and its complex derivative.
* `Papers.arxiv_2208_03001.cubeTrap_g_coord_jets`,
  `Papers.arxiv_2208_03001.cubeTrap_gp_coord_jets`: 3D second-order real and imaginary
  coordinate jets around `p₀ = (-1 / 4, 0, 0)` used by `CubeTrapMin.lean`.

## Source correspondence

Supports Section 7 (`mainclean.tex:543-560`) of `arXiv:2208.03001v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_03001

open Complex InnerProductSpace Asymptotics Filter
open scoped Topology

section ComplexHoloJets

/-- Normalized holomorphic Biot-Savart function `w ↦ -4 w³ / (w⁴ + 4)` for `b = 1, I = 1`. -/
noncomputable def cubeTrap_gHolo (w : ℂ) : ℂ := -4 * w ^ 3 / (w ^ 4 + 4)

theorem cubeTrap_gHolo_def (w : ℂ) :
    cubeTrap_gHolo w = -4 * w ^ 3 / (w ^ 4 + 4) := by rfl

/-- Complex derivative `w ↦ -4 w² (12 - w⁴) / (w⁴ + 4)²` of `cubeTrap_gHolo`. -/
noncomputable def cubeTrap_gpHolo (w : ℂ) : ℂ := -4 * w ^ 2 * (12 - w ^ 4) / (w ^ 4 + 4) ^ 2

theorem cubeTrap_gpHolo_def (w : ℂ) :
    cubeTrap_gpHolo w = -4 * w ^ 2 * (12 - w ^ 4) / (w ^ 4 + 4) ^ 2 := by rfl

theorem fourWireHolo_eq_I_mul_gHolo (w : ℂ) :
    fourWireHolo 1 1 w = Complex.I * cubeTrap_gHolo w := by
  rw [fourWireHolo_def, cubeTrap_gHolo_def]; push_cast; ring

theorem fourWireHoloDeriv_eq_I_mul_gpHolo (w : ℂ) :
    fourWireHoloDeriv 1 1 w = Complex.I * cubeTrap_gpHolo w := by
  rw [fourWireHoloDeriv_def, cubeTrap_gpHolo_def]; push_cast; ring

theorem fourWireHolo_I_mul_eq (w : ℂ) :
    fourWireHolo 1 1 (Complex.I * w) = cubeTrap_gHolo w := by
  rw [fourWireHolo_eq_I_mul_gHolo, cubeTrap_gHolo_def]
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hi3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [hi2]; ring
  have hi4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hi2]; ring
  rw [mul_pow, mul_pow, hi3, hi4, one_mul]
  calc Complex.I * (-4 * (-Complex.I * w ^ 3) / (w ^ 4 + 4))
      = (4 * Complex.I ^ 2 * w ^ 3) / (w ^ 4 + 4) := by ring
    _ = -4 * w ^ 3 / (w ^ 4 + 4) := by rw [hi2]; ring

theorem fourWireHoloDeriv_I_mul_eq (w : ℂ) :
    fourWireHoloDeriv 1 1 (Complex.I * w) = -Complex.I * cubeTrap_gpHolo w := by
  rw [fourWireHoloDeriv_eq_I_mul_gpHolo, cubeTrap_gpHolo_def, cubeTrap_gpHolo_def]
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hi4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hi2]; ring
  rw [mul_pow, mul_pow, hi2, hi4, one_mul]
  ring

private lemma complex_pow_three_isLittleO :
    (fun z : ℂ ↦ z ^ 3) =o[𝓝 (0 : ℂ)] fun z ↦ ‖z‖ ^ 2 := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hc] with z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [norm_pow, Real.norm_of_nonneg (by positivity)]
  calc ‖z‖ ^ 3 = ‖z‖ * ‖z‖ ^ 2 := by ring
    _ ≤ c * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right hz.le (sq_nonneg _)

private lemma complex_monomial_isBigO_one (c : ℂ) (k : ℕ) :
    (fun z : ℂ ↦ c * z ^ k) =O[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound ‖c‖ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [Real.norm_of_nonneg zero_le_one, mul_one, norm_mul, norm_pow]
  have hk : ‖z‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg z) hz.le
  nlinarith [norm_nonneg c]

private noncomputable def ta0 : ℝ := 16 / 1025
private noncomputable def ta1 : ℝ := -(196544 / 1050625)
private noncomputable def ta2 : ℝ := 802160896 / 1076890625
private noncomputable def ta3 : ℝ := -(1066258136064 / 1103812890625)

private lemma gHolo_jet_w0 :
    (fun z : ℂ ↦ cubeTrap_gHolo (-(1 / 4 : ℂ) + z) -
      ((ta0 : ℂ) + (ta1 : ℂ) * z + (ta2 : ℂ) * z ^ 2)) =o[𝓝 (0 : ℂ)] fun z ↦ ‖z‖ ^ 2 := by
  let Q : ℂ → ℂ := fun z ↦ (-(1 / 4 : ℂ) + z) ^ 4 + 4
  have hQ0 : Q 0 = 1025 / 256 := by dsimp only [Q]; norm_num
  have hQ_cont : Continuous Q := by dsimp only [Q]; fun_prop
  have hQ_near : ∀ᶠ z in 𝓝 (0 : ℂ), (2 : ℝ) ≤ ‖Q z‖ := by
    have hball := hQ_cont.continuousAt.eventually
      (Metric.ball_mem_nhds (Q 0) (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hball] with z hz
    rw [hQ0, Complex.dist_eq] at hz
    have h1 : ‖(1025 / 256 : ℂ)‖ - ‖Q z‖ ≤ ‖Q z - 1025 / 256‖ := by
      simpa [norm_sub_rev] using norm_sub_norm_le (1025 / 256 : ℂ) (Q z)
    have hnorm : ‖(1025 / 256 : ℂ)‖ = 1025 / 256 := by norm_num
    linarith [h1, hnorm, hz]
  let R : ℂ → ℂ := fun z ↦
    (4165070844 / 1076890625 : ℂ) + (519077936 / 1076890625 : ℂ) * z +
    (-(1003618496 / 1076890625 : ℂ)) * z ^ 2 + (802160896 / 1076890625 : ℂ) * z ^ 3
  have hpoly (z : ℂ) :
      Q z * ((ta0 : ℂ) + (ta1 : ℂ) * z + (ta2 : ℂ) * z ^ 2) - (-4 * (-(1 / 4 : ℂ) + z) ^ 3) =
        z ^ 3 * R z := by
    dsimp only [Q, R, ta0, ta1, ta2]; push_cast; ring
  have hR_bigO : R =O[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℝ) := by
    have h0 : (fun _ : ℂ ↦ (4165070844 / 1076890625 : ℂ)) =O[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℝ) :=
      (complex_monomial_isBigO_one (4165070844 / 1076890625 : ℂ) 0).congr'
        (Eventually.of_forall fun z ↦ by simp) EventuallyEq.rfl
    have h1 : (fun z : ℂ ↦ (519077936 / 1076890625 : ℂ) * z) =O[𝓝 (0 : ℂ)]
        fun _ ↦ (1 : ℝ) :=
      (complex_monomial_isBigO_one (519077936 / 1076890625 : ℂ) 1).congr'
        (Eventually.of_forall fun z ↦ by simp) EventuallyEq.rfl
    exact ((h0.add h1).add (complex_monomial_isBigO_one _ 2)).add
      (complex_monomial_isBigO_one _ 3)
  have hQinv_bigO : (fun z : ℂ ↦ (Q z)⁻¹) =O[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (1 / 2) ?_
    filter_upwards [hQ_near] with z hz
    rw [Real.norm_of_nonneg zero_le_one, mul_one, norm_inv, ← one_div, div_le_iff₀ (by linarith)]
    linarith
  have heq : ∀ᶠ z in 𝓝 (0 : ℂ),
      cubeTrap_gHolo (-(1 / 4 : ℂ) + z) - ((ta0 : ℂ) + (ta1 : ℂ) * z + (ta2 : ℂ) * z ^ 2) =
        -(Q z)⁻¹ * (z ^ 3 * R z) := by
    filter_upwards [hQ_near] with z hz
    have hne : Q z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; norm_num at hz
    have hdz := hpoly z
    rw [cubeTrap_gHolo_def]
    change -4 * (-(1 / 4 : ℂ) + z) ^ 3 / Q z -
        ((ta0 : ℂ) + (ta1 : ℂ) * z + (ta2 : ℂ) * z ^ 2) = -(Q z)⁻¹ * (z ^ 3 * R z)
    rw [← hdz]
    field_simp [hne]; ring
  have hprod := (hQinv_bigO.neg_left).mul_isLittleO
    (complex_pow_three_isLittleO.mul_isBigO hR_bigO)
  simp only [one_mul, mul_one] at hprod
  exact hprod.congr' (heq.mono fun z hz ↦ hz.symm) EventuallyEq.rfl

private lemma gpHolo_jet_w0 :
    (fun z : ℂ ↦ cubeTrap_gpHolo (-(1 / 4 : ℂ) + z) -
      ((ta1 : ℂ) + 2 * (ta2 : ℂ) * z + 3 * (ta3 : ℂ) * z ^ 2)) =o[𝓝 (0 : ℂ)]
      fun z ↦ ‖z‖ ^ 2 := by
  let Q : ℂ → ℂ := fun z ↦ (-(1 / 4 : ℂ) + z) ^ 4 + 4
  have hQ0 : Q 0 = 1025 / 256 := by dsimp only [Q]; norm_num
  have hQ_cont : Continuous Q := by dsimp only [Q]; fun_prop
  have hQ_near : ∀ᶠ z in 𝓝 (0 : ℂ), (2 : ℝ) ≤ ‖Q z‖ := by
    have hball := hQ_cont.continuousAt.eventually
      (Metric.ball_mem_nhds (Q 0) (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hball] with z hz
    rw [hQ0, Complex.dist_eq] at hz
    have h1 : ‖(1025 / 256 : ℂ)‖ - ‖Q z‖ ≤ ‖Q z - 1025 / 256‖ := by
      simpa [norm_sub_rev] using norm_sub_norm_le (1025 / 256 : ℂ) (Q z)
    have hnorm : ‖(1025 / 256 : ℂ)‖ = 1025 / 256 := by norm_num
    linarith [h1, hnorm, hz]
  let R : ℂ → ℂ := fun z ↦
    (37418501119 / 4307562500 : ℂ) + (-(114845088686053 / 4415251562500 : ℂ)) * z +
    (46173775347634 / 1103812890625 : ℂ) * z ^ 2 +
    (-(32680352382476 / 1103812890625 : ℂ)) * z ^ 3 +
    (6089667901568 / 1103812890625 : ℂ) * z ^ 4 +
    (-(9093208927936 / 1103812890625 : ℂ)) * z ^ 5 +
    (8041978653184 / 1103812890625 : ℂ) * z ^ 6 +
    (-(3198774408192 / 1103812890625 : ℂ)) * z ^ 7
  have hpoly (z : ℂ) :
      Q z ^ 2 * ((ta1 : ℂ) + 2 * (ta2 : ℂ) * z + 3 * (ta3 : ℂ) * z ^ 2) -
        (-4 * (-(1 / 4 : ℂ) + z) ^ 2 * (12 - (-(1 / 4 : ℂ) + z) ^ 4)) = z ^ 3 * R z := by
    dsimp only [Q, R, ta1, ta2, ta3]; push_cast; ring
  have hR_bigO : R =O[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℝ) := by
    have h0 : (fun _ : ℂ ↦ (37418501119 / 4307562500 : ℂ)) =O[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℝ) :=
      (complex_monomial_isBigO_one (37418501119 / 4307562500 : ℂ) 0).congr'
        (Eventually.of_forall fun z ↦ by simp) EventuallyEq.rfl
    have h1 : (fun z : ℂ ↦ (-(114845088686053 / 4415251562500 : ℂ)) * z) =O[𝓝 (0 : ℂ)]
        fun _ ↦ (1 : ℝ) :=
      (complex_monomial_isBigO_one (-(114845088686053 / 4415251562500 : ℂ)) 1).congr'
        (Eventually.of_forall fun z ↦ by simp) EventuallyEq.rfl
    exact (((((((h0.add h1).add (complex_monomial_isBigO_one _ 2)).add
      (complex_monomial_isBigO_one _ 3)).add (complex_monomial_isBigO_one _ 4)).add
      (complex_monomial_isBigO_one _ 5)).add (complex_monomial_isBigO_one _ 6)).add
      (complex_monomial_isBigO_one _ 7))
  have hQinv2_bigO : (fun z : ℂ ↦ (Q z ^ 2)⁻¹) =O[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (1 / 4) ?_
    filter_upwards [hQ_near] with z hz
    rw [Real.norm_of_nonneg zero_le_one, mul_one, norm_inv, norm_pow, ← one_div,
      div_le_iff₀ (by positivity)]
    nlinarith
  have heq : ∀ᶠ z in 𝓝 (0 : ℂ),
      cubeTrap_gpHolo (-(1 / 4 : ℂ) + z) -
        ((ta1 : ℂ) + 2 * (ta2 : ℂ) * z + 3 * (ta3 : ℂ) * z ^ 2) =
        -(Q z ^ 2)⁻¹ * (z ^ 3 * R z) := by
    filter_upwards [hQ_near] with z hz
    have hne : Q z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; norm_num at hz
    have hdz := hpoly z
    rw [cubeTrap_gpHolo_def]
    change -4 * (-(1 / 4 : ℂ) + z) ^ 2 * (12 - (-(1 / 4 : ℂ) + z) ^ 4) / Q z ^ 2 -
        ((ta1 : ℂ) + 2 * (ta2 : ℂ) * z + 3 * (ta3 : ℂ) * z ^ 2) =
      -(Q z ^ 2)⁻¹ * (z ^ 3 * R z)
    rw [← hdz]
    field_simp [hne]; ring
  have hprod := (hQinv2_bigO.neg_left).mul_isLittleO
    (complex_pow_three_isLittleO.mul_isBigO hR_bigO)
  simp only [one_mul, mul_one] at hprod
  exact hprod.congr' (heq.mono fun z hz ↦ hz.symm) EventuallyEq.rfl

private lemma gHolo_jet_zero : cubeTrap_gHolo =o[𝓝 (0 : ℂ)] fun z ↦ ‖z‖ ^ 2 := by
  have hQ_near : ∀ᶠ z in 𝓝 (0 : ℂ), (2 : ℝ) ≤ ‖z ^ 4 + 4‖ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hz4 : ‖z ^ 4‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz.le
    have h1 : ‖(4 : ℂ)‖ - ‖-(z ^ 4)‖ ≤ ‖(4 : ℂ) - -(z ^ 4)‖ := norm_sub_norm_le _ _
    rw [norm_neg, sub_neg_eq_add, add_comm] at h1
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    linarith
  have hdiv : (fun z : ℂ ↦ (-4 : ℂ) / (z ^ 4 + 4)) =O[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 2 ?_
    filter_upwards [hQ_near] with z hz
    rw [Real.norm_of_nonneg zero_le_one, mul_one, norm_div, norm_neg, Complex.norm_ofNat,
      div_le_iff₀ (by linarith)]
    linarith
  have heq : cubeTrap_gHolo = fun z ↦ ((-4 : ℂ) / (z ^ 4 + 4)) * z ^ 3 := by
    ext z; rw [cubeTrap_gHolo_def]; ring
  rw [heq]
  simpa using hdiv.mul_isLittleO complex_pow_three_isLittleO

private lemma gpHolo_jet_zero :
    (fun z : ℂ ↦ cubeTrap_gpHolo z - (-3 * z ^ 2)) =o[𝓝 (0 : ℂ)] fun z ↦ ‖z‖ ^ 2 := by
  have hQ_near : ∀ᶠ z in 𝓝 (0 : ℂ), (2 : ℝ) ≤ ‖z ^ 4 + 4‖ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hz4 : ‖z ^ 4‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz.le
    have h1 : ‖(4 : ℂ)‖ - ‖-(z ^ 4)‖ ≤ ‖(4 : ℂ) - -(z ^ 4)‖ := norm_sub_norm_le _ _
    rw [norm_neg, sub_neg_eq_add, add_comm] at h1
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    linarith
  have heq : ∀ᶠ z in 𝓝 (0 : ℂ),
      cubeTrap_gpHolo z - (-3 * z ^ 2) =
        z ^ 3 * (z ^ 3 * ((3 * z ^ 4 + 28) / (z ^ 4 + 4) ^ 2)) := by
    filter_upwards [hQ_near] with z hz
    have hne : z ^ 4 + 4 ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; norm_num at hz
    rw [cubeTrap_gpHolo_def]; field_simp [hne]; ring
  have hrem : (fun z : ℂ ↦ z ^ 3 * ((3 * z ^ 4 + 28) / (z ^ 4 + 4) ^ 2)) =O[𝓝 (0 : ℂ)]
      fun _ ↦ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 8 ?_
    filter_upwards [hQ_near, Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz hball
    rw [Metric.mem_ball, dist_zero_right] at hball
    rw [Real.norm_of_nonneg zero_le_one, mul_one, norm_mul, norm_pow, norm_div, norm_pow]
    have hz1 : ‖z‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg z) hball.le
    have hz4 : ‖z ^ 4‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hball.le
    have hnum : ‖3 * z ^ 4 + 28‖ ≤ 31 := by
      have h1 := norm_add_le (3 * z ^ 4) 28
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_ofNat] at h1
      linarith
    have hden : (4 : ℝ) ≤ ‖z ^ 4 + 4‖ ^ 2 := by nlinarith
    calc ‖z‖ ^ 3 * (‖3 * z ^ 4 + 28‖ / ‖z ^ 4 + 4‖ ^ 2)
        ≤ 1 * (31 / 4) := by gcongr
      _ ≤ 8 := by norm_num
  have hprod := complex_pow_three_isLittleO.mul_isBigO hrem
  simp only [mul_one] at hprod
  exact hprod.congr' (heq.mono fun z hz ↦ hz.symm) EventuallyEq.rfl

end ComplexHoloJets

section CoordinateJetsAndDerivs

private lemma norm_coord_le (d : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) : |d k| ≤ ‖d‖ := by
  have hsq : d k ^ 2 ≤ ‖d‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    fin_cases k <;> simp <;> nlinarith [sq_nonneg (d 0), sq_nonneg (d 1), sq_nonneg (d 2)]
  nlinarith [sq_abs (d k), abs_nonneg (d k), norm_nonneg d]

private lemma comp_isLittleO_proj {L : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hL : ∀ d, ‖L d‖ ≤ ‖d‖) (hL0 : L 0 = 0)
    (hcont : Continuous L) {g : ℂ → ℂ} {p : ℂ → ℂ}
    (hg : (fun z ↦ g z - p z) =o[𝓝 (0 : ℂ)] fun z ↦ ‖z‖ ^ 2) :
    (fun d ↦ g (L d) - p (L d)) =o[𝓝 (0 : EuclideanSpace ℝ (Fin 3))] fun d ↦ ‖d‖ ^ 2 := by
  have htend : Tendsto L (𝓝 0) (𝓝 0) := by rw [← hL0]; exact hcont.continuousAt
  have hcomp := hg.comp_tendsto htend
  have hnorm : (fun d ↦ ‖L d‖ ^ 2) =O[𝓝 (0 : EuclideanSpace ℝ (Fin 3))] fun d ↦ ‖d‖ ^ 2 :=
    Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun d ↦ by
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (hL d) 2)
  exact hcomp.trans_isBigO hnorm

private lemma complex_re_isLittleO {f : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf : f =o[𝓝 (0 : EuclideanSpace ℝ (Fin 3))] fun d ↦ ‖d‖ ^ 2) :
    (fun d ↦ (f d).re) =o[𝓝 0] fun d ↦ ‖d‖ ^ 2 :=
  (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun d ↦ by
    rw [Real.norm_eq_abs, one_mul]; exact Complex.abs_re_le_norm (f d))).trans_isLittleO hf

private lemma complex_im_isLittleO {f : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf : f =o[𝓝 (0 : EuclideanSpace ℝ (Fin 3))] fun d ↦ ‖d‖ ^ 2) :
    (fun d ↦ (f d).im) =o[𝓝 0] fun d ↦ ‖d‖ ^ 2 :=
  (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun d ↦ by
    rw [Real.norm_eq_abs, one_mul]; exact Complex.abs_im_le_norm (f d))).trans_isLittleO hf

private lemma norm_d0_d1_le (d : EuclideanSpace ℝ (Fin 3)) :
    ‖(d 0 : ℂ) + Complex.I * (d 1 : ℂ)‖ ≤ ‖d‖ := by
  have hsq : ‖(d 0 : ℂ) + Complex.I * (d 1 : ℂ)‖ ^ 2 = d 0 ^ 2 + d 1 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have hle : d 0 ^ 2 + d 1 ^ 2 ≤ ‖d‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (d 2)]
  nlinarith [norm_nonneg ((d 0 : ℂ) + Complex.I * (d 1 : ℂ)), norm_nonneg d]

private lemma norm_d0_neg_d2_le (d : EuclideanSpace ℝ (Fin 3)) :
    ‖(d 0 : ℂ) - Complex.I * (d 2 : ℂ)‖ ≤ ‖d‖ := by
  have hsq : ‖(d 0 : ℂ) - Complex.I * (d 2 : ℂ)‖ ^ 2 = d 0 ^ 2 + d 2 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have hle : d 0 ^ 2 + d 2 ^ 2 ≤ ‖d‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (d 1)]
  nlinarith [norm_nonneg ((d 0 : ℂ) - Complex.I * (d 2 : ℂ)), norm_nonneg d]

private lemma norm_d1_d2_le (d : EuclideanSpace ℝ (Fin 3)) :
    ‖(d 1 : ℂ) + Complex.I * (d 2 : ℂ)‖ ≤ ‖d‖ := by
  have hsq : ‖(d 1 : ℂ) + Complex.I * (d 2 : ℂ)‖ ^ 2 = d 1 ^ 2 + d 2 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have hle : d 1 ^ 2 + d 2 ^ 2 ≤ ‖d‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (d 0)]
  nlinarith [norm_nonneg ((d 1 : ℂ) + Complex.I * (d 2 : ℂ)), norm_nonneg d]

private lemma cont_d0_d1 :
    Continuous fun d : EuclideanSpace ℝ (Fin 3) ↦ (d 0 : ℂ) + Complex.I * (d 1 : ℂ) :=
  (Complex.ofRealCLM.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).add
    (continuous_const.mul
      (Complex.ofRealCLM.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous))

private lemma cont_d0_neg_d2 :
    Continuous fun d : EuclideanSpace ℝ (Fin 3) ↦ (d 0 : ℂ) - Complex.I * (d 2 : ℂ) :=
  (Complex.ofRealCLM.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).sub
    (continuous_const.mul
      (Complex.ofRealCLM.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))

private lemma cont_d1_d2 :
    Continuous fun d : EuclideanSpace ℝ (Fin 3) ↦ (d 1 : ℂ) + Complex.I * (d 2 : ℂ) :=
  (Complex.ofRealCLM.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).add
    (continuous_const.mul
      (Complex.ofRealCLM.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))

private lemma sq_d0_d1 (d : EuclideanSpace ℝ (Fin 3)) :
    ((d 0 : ℂ) + Complex.I * (d 1 : ℂ)) ^ 2 =
      ((d 0 ^ 2 - d 1 ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * d 0 * d 1 : ℝ) : ℂ) := by
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  calc ((d 0 : ℂ) + Complex.I * (d 1 : ℂ)) ^ 2
      = (d 0 : ℂ) ^ 2 + 2 * Complex.I * (d 0 : ℂ) * (d 1 : ℂ) + Complex.I ^ 2 * (d 1 : ℂ) ^ 2 := by
        ring
    _ = ((d 0 ^ 2 - d 1 ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * d 0 * d 1 : ℝ) : ℂ) := by
        rw [hi2]; push_cast; ring

private lemma sq_d0_neg_d2 (d : EuclideanSpace ℝ (Fin 3)) :
    ((d 0 : ℂ) - Complex.I * (d 2 : ℂ)) ^ 2 =
      ((d 0 ^ 2 - d 2 ^ 2 : ℝ) : ℂ) - Complex.I * ((2 * d 0 * d 2 : ℝ) : ℂ) := by
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  calc ((d 0 : ℂ) - Complex.I * (d 2 : ℂ)) ^ 2
      = (d 0 : ℂ) ^ 2 - 2 * Complex.I * (d 0 : ℂ) * (d 2 : ℂ) + Complex.I ^ 2 * (d 2 : ℂ) ^ 2 := by
        ring
    _ = ((d 0 ^ 2 - d 2 ^ 2 : ℝ) : ℂ) - Complex.I * ((2 * d 0 * d 2 : ℝ) : ℂ) := by
        rw [hi2]; push_cast; ring

private lemma sq_d1_d2 (d : EuclideanSpace ℝ (Fin 3)) :
    ((d 1 : ℂ) + Complex.I * (d 2 : ℂ)) ^ 2 =
      ((d 1 ^ 2 - d 2 ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * d 1 * d 2 : ℝ) : ℂ) := by
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  calc ((d 1 : ℂ) + Complex.I * (d 2 : ℂ)) ^ 2
      = (d 1 : ℂ) ^ 2 + 2 * Complex.I * (d 1 : ℂ) * (d 2 : ℂ) + Complex.I ^ 2 * (d 2 : ℂ) ^ 2 := by
        ring
    _ = ((d 1 ^ 2 - d 2 ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * d 1 * d 2 : ℝ) : ℂ) := by
        rw [hi2]; push_cast; ring

/-- Second-order 3D coordinate jets of `cubeTrap_gHolo` around `(-1 / 4, 0, 0)`. -/
theorem cubeTrap_g_coord_jets :
    (fun d : EuclideanSpace ℝ (Fin 3) ↦
      (cubeTrap_gHolo (-(1 / 4 : ℂ) + ((d 0 : ℂ) + Complex.I * (d 1 : ℂ)))).re -
        (16 / 1025 - (196544 / 1050625) * d 0 + (802160896 / 1076890625) * d 0 ^ 2 -
          (802160896 / 1076890625) * d 1 ^ 2)) =o[𝓝 0] (fun d ↦ ‖d‖ ^ 2) ∧
    (fun d : EuclideanSpace ℝ (Fin 3) ↦
      (cubeTrap_gHolo (-(1 / 4 : ℂ) + ((d 0 : ℂ) + Complex.I * (d 1 : ℂ)))).im -
        (-(196544 / 1050625) * d 1 + 2 * (802160896 / 1076890625) * (d 0 * d 1))) =o[𝓝 0]
      (fun d ↦ ‖d‖ ^ 2) ∧
    (fun d : EuclideanSpace ℝ (Fin 3) ↦
      (cubeTrap_gHolo (-(1 / 4 : ℂ) + ((d 0 : ℂ) - Complex.I * (d 2 : ℂ)))).re -
        (16 / 1025 - (196544 / 1050625) * d 0 + (802160896 / 1076890625) * d 0 ^ 2 -
          (802160896 / 1076890625) * d 2 ^ 2)) =o[𝓝 0] (fun d ↦ ‖d‖ ^ 2) ∧
    (fun d : EuclideanSpace ℝ (Fin 3) ↦
      (cubeTrap_gHolo (-(1 / 4 : ℂ) + ((d 0 : ℂ) - Complex.I * (d 2 : ℂ)))).im -
        ((196544 / 1050625) * d 2 - 2 * (802160896 / 1076890625) * (d 0 * d 2))) =o[𝓝 0]
      (fun d ↦ ‖d‖ ^ 2) ∧
    (fun d : EuclideanSpace ℝ (Fin 3) ↦
      (cubeTrap_gHolo ((d 1 : ℂ) + Complex.I * (d 2 : ℂ))).re) =o[𝓝 0] (fun d ↦ ‖d‖ ^ 2) ∧
    (fun d : EuclideanSpace ℝ (Fin 3) ↦
      (cubeTrap_gHolo ((d 1 : ℂ) + Complex.I * (d 2 : ℂ))).im) =o[𝓝 0] (fun d ↦ ‖d‖ ^ 2) := by
  have hz_jet := comp_isLittleO_proj norm_d0_d1_le (by simp) cont_d0_d1 gHolo_jet_w0
  have hy_jet := comp_isLittleO_proj norm_d0_neg_d2_le (by simp) cont_d0_neg_d2 gHolo_jet_w0
  have hx_jet := comp_isLittleO_proj norm_d1_d2_le (by simp) cont_d1_d2
    (p := fun _ ↦ (0 : ℂ)) (by simpa using gHolo_jet_zero)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (complex_re_isLittleO hz_jet).congr' (Eventually.of_forall fun d ↦ ?_) EventuallyEq.rfl
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, sq_d0_d1, ta0, ta1, ta2]
    simp; ring
  · refine (complex_im_isLittleO hz_jet).congr' (Eventually.of_forall fun d ↦ ?_) EventuallyEq.rfl
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, sq_d0_d1, ta0, ta1, ta2]
    simp; ring
  · refine (complex_re_isLittleO hy_jet).congr' (Eventually.of_forall fun d ↦ ?_) EventuallyEq.rfl
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, sq_d0_neg_d2, ta0, ta1, ta2]
    simp; ring
  · refine (complex_im_isLittleO hy_jet).congr' (Eventually.of_forall fun d ↦ ?_) EventuallyEq.rfl
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, sq_d0_neg_d2, ta0, ta1, ta2]
    simp; ring
  · simpa using complex_re_isLittleO hx_jet
  · simpa using complex_im_isLittleO hx_jet

/-- Second-order 3D coordinate jets of `cubeTrap_gpHolo` around `(-1 / 4, 0, 0)`. -/
theorem cubeTrap_gp_coord_jets :
    (fun d : EuclideanSpace ℝ (Fin 3) ↦
      (cubeTrap_gpHolo (-(1 / 4 : ℂ) + ((d 0 : ℂ) + Complex.I * (d 1 : ℂ)))).re -
        (-(196544 / 1050625) + 2 * (802160896 / 1076890625) * d 0 +
          3 * (-(1066258136064 / 1103812890625)) * d 0 ^ 2 -
          3 * (-(1066258136064 / 1103812890625)) * d 1 ^ 2)) =o[𝓝 0]
      (fun d ↦ ‖d‖ ^ 2) ∧
    (fun d : EuclideanSpace ℝ (Fin 3) ↦
      (cubeTrap_gpHolo (-(1 / 4 : ℂ) + ((d 0 : ℂ) + Complex.I * (d 1 : ℂ)))).im -
        (2 * (802160896 / 1076890625) * d 1 +
          6 * (-(1066258136064 / 1103812890625)) * (d 0 * d 1))) =o[𝓝 0]
      (fun d ↦ ‖d‖ ^ 2) ∧
    (fun d : EuclideanSpace ℝ (Fin 3) ↦
      (cubeTrap_gpHolo (-(1 / 4 : ℂ) + ((d 0 : ℂ) - Complex.I * (d 2 : ℂ)))).re -
        (-(196544 / 1050625) + 2 * (802160896 / 1076890625) * d 0 +
          3 * (-(1066258136064 / 1103812890625)) * d 0 ^ 2 -
          3 * (-(1066258136064 / 1103812890625)) * d 2 ^ 2)) =o[𝓝 0]
      (fun d ↦ ‖d‖ ^ 2) ∧
    (fun d : EuclideanSpace ℝ (Fin 3) ↦
      (cubeTrap_gpHolo (-(1 / 4 : ℂ) + ((d 0 : ℂ) - Complex.I * (d 2 : ℂ)))).im -
        (-2 * (802160896 / 1076890625) * d 2 -
          6 * (-(1066258136064 / 1103812890625)) * (d 0 * d 2))) =o[𝓝 0]
      (fun d ↦ ‖d‖ ^ 2) ∧
    (fun d : EuclideanSpace ℝ (Fin 3) ↦
      (cubeTrap_gpHolo ((d 1 : ℂ) + Complex.I * (d 2 : ℂ))).re -
        (-3 * d 1 ^ 2 + 3 * d 2 ^ 2)) =o[𝓝 0] (fun d ↦ ‖d‖ ^ 2) ∧
    (fun d : EuclideanSpace ℝ (Fin 3) ↦
      (cubeTrap_gpHolo ((d 1 : ℂ) + Complex.I * (d 2 : ℂ))).im -
        (-6 * (d 1 * d 2))) =o[𝓝 0] (fun d ↦ ‖d‖ ^ 2) := by
  have hz_jet := comp_isLittleO_proj norm_d0_d1_le (by simp) cont_d0_d1 gpHolo_jet_w0
  have hy_jet := comp_isLittleO_proj norm_d0_neg_d2_le (by simp) cont_d0_neg_d2 gpHolo_jet_w0
  have hx_jet := comp_isLittleO_proj norm_d1_d2_le (by simp) cont_d1_d2 gpHolo_jet_zero
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (complex_re_isLittleO hz_jet).congr' (Eventually.of_forall fun d ↦ ?_) EventuallyEq.rfl
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, sq_d0_d1, ta1, ta2, ta3]
    simp; ring
  · refine (complex_im_isLittleO hz_jet).congr' (Eventually.of_forall fun d ↦ ?_) EventuallyEq.rfl
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, sq_d0_d1, ta1, ta2, ta3]
    simp; ring
  · refine (complex_re_isLittleO hy_jet).congr' (Eventually.of_forall fun d ↦ ?_) EventuallyEq.rfl
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, sq_d0_neg_d2, ta1, ta2, ta3]
    simp; ring
  · refine (complex_im_isLittleO hy_jet).congr' (Eventually.of_forall fun d ↦ ?_) EventuallyEq.rfl
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, sq_d0_neg_d2, ta1, ta2, ta3]
    simp; ring
  · refine (complex_re_isLittleO hx_jet).congr' (Eventually.of_forall fun d ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [Complex.sub_re, Complex.mul_re, Complex.neg_re, sq_d1_d2]
    simp [-Complex.ofReal_pow]; ring
  · refine (complex_im_isLittleO hx_jet).congr' (Eventually.of_forall fun d ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [Complex.sub_im, Complex.mul_im, Complex.neg_im, sq_d1_d2]
    simp [-Complex.ofReal_pow]; ring

private lemma partialDeriv_fourWireLift3 {b I : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ∀ k : Fin 3, |x k| < |b|) (k : Fin 3) :
    let H' := fourWireHoloDeriv b I (e2ToComplex !₂[x 0, x 1])
    partialDeriv k (fourWireLift3 b I) x =
      if k = 0 then !₂[H'.re, -H'.im, 0]
      else if k = 1 then !₂[-H'.im, -H'.re, 0]
      else 0 := by
  intro H'
  have hden : (e2ToComplex !₂[x 0, x 1]) ^ 4 + 4 * (b : ℂ) ^ 4 ≠ 0 := by
    rw [e2ToComplex_apply]; exact fourWire_square_den_ne_zero (hx 0) (hx 1)
  have hh := fourWireTransverse_harmonic_and_derivs b I hden
  have hfw_diff : DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin 2) ↦ fourWireTransverse b I (q 0) (q 1)) (proj01CLM x) := by
    rw [proj01CLM_apply]; exact hh.1.1.differentiableAt two_ne_zero
  have hfn : fourWireLift3 b I =
      lift2To3CLM ∘ (fun q : EuclideanSpace ℝ (Fin 2) ↦ fourWireTransverse b I (q 0) (q 1)) ∘
        proj01CLM := funext (fourWireLift3_def b I)
  have hfderiv : fderiv ℝ (fourWireLift3 b I) x =
      lift2To3CLM.comp ((fderiv ℝ
        (fun q : EuclideanSpace ℝ (Fin 2) ↦ fourWireTransverse b I (q 0) (q 1))
          (proj01CLM x)).comp proj01CLM) := by
    rw [hfn]
    exact (lift2To3CLM.hasFDerivAt.comp x
      (hfw_diff.hasFDerivAt.comp x proj01CLM.hasFDerivAt)).fderiv
  rw [partialDeriv_def, hfderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  fin_cases k
  · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, proj01CLM_basis]
    simp only [Fin.reduceEq, ↓reduceIte, ← partialDeriv_def, proj01CLM_apply, hh.2.1]
    ext a; fin_cases a <;> simp [H']
  · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, proj01CLM_basis]
    simp only [Fin.reduceEq, ↓reduceIte, ← partialDeriv_def, proj01CLM_apply, hh.2.2.1]
    ext a; fin_cases a <;> simp [H']
  · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, proj01CLM_basis]
    simp only [Fin.reduceEq, ↓reduceIte, map_zero]

private lemma partialDeriv_conjLIE
    (R₁ R₂ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    (hg : DifferentiableAt ℝ g (R₁ x)) (k : Fin 3) :
    partialDeriv k (fun y ↦ R₂ (g (R₁ y))) x =
      R₂ (fderiv ℝ g (R₁ x) (R₁ (EuclideanSpace.basisFun (Fin 3) ℝ k))) := by
  have hfd : HasFDerivAt (fun y ↦ R₂ (g (R₁ y)))
      (R₂.toContinuousLinearMap.comp ((fderiv ℝ g (R₁ x)).comp R₁.toContinuousLinearMap)) x :=
    R₂.toContinuousLinearMap.hasFDerivAt.comp x
      (hg.hasFDerivAt.comp x R₁.toContinuousLinearMap.hasFDerivAt)
  rw [partialDeriv_def, hfd.fderiv]
  rfl

/-- **Section 7 12-Wire Cube Trap Partial Derivatives**:
At every point `x` inside the open cube `(-|b|, |b|)³`, `cubeTrapField b I B₀` is
differentiable and its spatial partial derivatives are given explicitly by the three
Cauchy-Riemann rotated four-wire holomorphic derivatives. -/
theorem cubeTrapField_partialDerivs (b I : ℝ) (B₀ : EuclideanSpace ℝ (Fin 3))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ∀ k : Fin 3, |x k| < |b|) :
    let hx' := fourWireHoloDeriv b I (e2ToComplex !₂[x 1, x 2])
    let hy' := fourWireHoloDeriv b I (e2ToComplex !₂[x 2, x 0])
    let hz' := fourWireHoloDeriv b I (e2ToComplex !₂[x 0, x 1])
    DifferentiableAt ℝ (cubeTrapField b I B₀) x ∧
    partialDeriv 0 (cubeTrapField b I B₀) x = !₂[hz'.re - hy'.re, -hz'.im, -hy'.im] ∧
    partialDeriv 1 (cubeTrapField b I B₀) x = !₂[-hz'.im, -hz'.re + hx'.re, -hx'.im] ∧
    partialDeriv 2 (cubeTrapField b I B₀) x = !₂[-hy'.im, -hx'.im, -hx'.re + hy'.re] := by
  intro hx' hy' hz'
  have hx_ne (u v : ℝ) (hu : |u| < |b|) (hv : |v| < |b|) :
      (e2ToComplex !₂[u, v]) ^ 4 + 4 * (b : ℂ) ^ 4 ≠ 0 := by
    rw [e2ToComplex_apply]; exact fourWire_square_den_ne_zero hu hv
  have hlift_diff {y : EuclideanSpace ℝ (Fin 3)}
      (hy_ne : (e2ToComplex !₂[y 0, y 1]) ^ 4 + 4 * (b : ℂ) ^ 4 ≠ 0) :
      DifferentiableAt ℝ (fourWireLift3 b I) y := by
    have hh2 : HarmonicAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ fourWireTransverse b I (q 0) (q 1))
        (proj01CLM y) := by
      refine (fourWireTransverse_harmonic_and_derivs b I ?_).1
      rw [proj01CLM_apply]; exact hy_ne
    have hfn : fourWireLift3 b I =
        lift2To3CLM ∘ (fun q : EuclideanSpace ℝ (Fin 2) ↦ fourWireTransverse b I (q 0) (q 1)) ∘
          proj01CLM := funext (fourWireLift3_def b I)
    rw [hfn]
    exact ((harmonicAt_comp_proj01 hh2).comp_CLM lift2To3CLM).1.differentiableAt two_ne_zero
  have hf1 : DifferentiableAt ℝ (fourWireLift3 b I) x :=
    hlift_diff (hx_ne (x 0) (x 1) (hx 0) (hx 1))
  have hf1_cyc : DifferentiableAt ℝ (fourWireLift3 b I) (cycleCoordsLIE x) :=
    hlift_diff (by rw [cycleCoordsLIE_apply]; exact hx_ne (x 1) (x 2) (hx 1) (hx 2))
  have hf1_symm : DifferentiableAt ℝ (fourWireLift3 b I) (cycleCoordsLIE.symm x) :=
    hlift_diff (by rw [cycleCoordsLIE_symm_apply]; exact hx_ne (x 2) (x 0) (hx 2) (hx 0))
  have hdecomp : cubeTrapField b I B₀ = fun y ↦ B₀ + (fourWireLift3 b I y +
      cycleCoordsLIE.symm (fourWireLift3 b I (cycleCoordsLIE y)) +
      cycleCoordsLIE (fourWireLift3 b I (cycleCoordsLIE.symm y))) :=
    funext (cubeTrapField_eq_decomp b I B₀)
  have hf2 : DifferentiableAt ℝ
      (fun y ↦ cycleCoordsLIE.symm (fourWireLift3 b I (cycleCoordsLIE y))) x :=
    cycleCoordsLIE.symm.toContinuousLinearMap.differentiableAt.comp x
      (hf1_cyc.comp x cycleCoordsLIE.toContinuousLinearMap.differentiableAt)
  have hf3 : DifferentiableAt ℝ
      (fun y ↦ cycleCoordsLIE (fourWireLift3 b I (cycleCoordsLIE.symm y))) x :=
    cycleCoordsLIE.toContinuousLinearMap.differentiableAt.comp x
      (hf1_symm.comp x cycleCoordsLIE.symm.toContinuousLinearMap.differentiableAt)
  have hB_diff : DifferentiableAt ℝ (cubeTrapField b I B₀) x := by
    rw [hdecomp]
    exact (differentiableAt_const B₀).add ((hf1.add hf2).add hf3)
  have hfd : ∀ k : Fin 3, partialDeriv k (cubeTrapField b I B₀) x =
      partialDeriv k (fourWireLift3 b I) x +
      partialDeriv k (fun y ↦ cycleCoordsLIE.symm (fourWireLift3 b I (cycleCoordsLIE y))) x +
      partialDeriv k (fun y ↦ cycleCoordsLIE (fourWireLift3 b I (cycleCoordsLIE.symm y))) x := by
    intro k
    rw [hdecomp, partialDeriv_def,
      ((hasFDerivAt_const B₀ x).fun_add
        ((hf1.hasFDerivAt.fun_add hf2.hasFDerivAt).fun_add hf3.hasFDerivAt)).fderiv]
    simp [partialDeriv_def, add_assoc]
  have hcyc_hx : ∀ k : Fin 3, |(cycleCoordsLIE x) k| < |b| := fun k ↦ by
    fin_cases k <;> simp [cycleCoordsLIE_apply, hx 0, hx 1, hx 2]
  have hsym_hx : ∀ k : Fin 3, |(cycleCoordsLIE.symm x) k| < |b| := fun k ↦ by
    fin_cases k <;> simp [cycleCoordsLIE_symm_apply, hx 0, hx 1, hx 2]
  have he_cyc (k : Fin 3) : cycleCoordsLIE (EuclideanSpace.basisFun (Fin 3) ℝ k) =
      EuclideanSpace.basisFun (Fin 3) ℝ (if k = 0 then 2 else if k = 1 then 0 else 1) := by
    ext i; fin_cases k <;> fin_cases i <;>
      simp [cycleCoordsLIE_apply, EuclideanSpace.basisFun_apply]
  have he_sym (k : Fin 3) : cycleCoordsLIE.symm (EuclideanSpace.basisFun (Fin 3) ℝ k) =
      EuclideanSpace.basisFun (Fin 3) ℝ (if k = 0 then 1 else if k = 1 then 2 else 0) := by
    ext i; fin_cases k <;> fin_cases i <;>
      simp [cycleCoordsLIE_symm_apply, EuclideanSpace.basisFun_apply]
  have hpd0 : partialDeriv 0 (cubeTrapField b I B₀) x =
      !₂[hz'.re - hy'.re, -hz'.im, -hy'.im] := by
    rw [hfd 0, partialDeriv_fourWireLift3 hx 0,
      partialDeriv_conjLIE cycleCoordsLIE cycleCoordsLIE.symm hf1_cyc 0, he_cyc 0,
      partialDeriv_conjLIE cycleCoordsLIE.symm cycleCoordsLIE hf1_symm 0, he_sym 0]
    simp only [↓reduceIte, ← partialDeriv_def]
    rw [partialDeriv_fourWireLift3 hcyc_hx 2, partialDeriv_fourWireLift3 hsym_hx 1]
    simp only [Fin.reduceEq, ↓reduceIte, cycleCoordsLIE_apply, cycleCoordsLIE_symm_apply]
    have hpx : (!₂[!₂[x 2, x 0, x 1] 0, !₂[x 2, x 0, x 1] 1] : EuclideanSpace ℝ (Fin 2)) =
        !₂[x 2, x 0] := rfl
    rw [hpx]
    ext a; fin_cases a <;> simp [hz', hy']; ring
  have hpd1 : partialDeriv 1 (cubeTrapField b I B₀) x =
      !₂[-hz'.im, -hz'.re + hx'.re, -hx'.im] := by
    rw [hfd 1, partialDeriv_fourWireLift3 hx 1,
      partialDeriv_conjLIE cycleCoordsLIE cycleCoordsLIE.symm hf1_cyc 1, he_cyc 1,
      partialDeriv_conjLIE cycleCoordsLIE.symm cycleCoordsLIE hf1_symm 1, he_sym 1]
    simp only [Fin.reduceEq, ↓reduceIte, ← partialDeriv_def]
    rw [partialDeriv_fourWireLift3 hcyc_hx 0, partialDeriv_fourWireLift3 hsym_hx 2]
    simp only [↓reduceIte, Fin.reduceEq, cycleCoordsLIE_apply, cycleCoordsLIE_symm_apply]
    have hpx : (!₂[!₂[x 1, x 2, x 0] 0, !₂[x 1, x 2, x 0] 1] : EuclideanSpace ℝ (Fin 2)) =
        !₂[x 1, x 2] := rfl
    rw [hpx]
    ext a; fin_cases a <;> simp [hz', hx']
  have hpd2 : partialDeriv 2 (cubeTrapField b I B₀) x =
      !₂[-hy'.im, -hx'.im, -hx'.re + hy'.re] := by
    rw [hfd 2, partialDeriv_fourWireLift3 hx 2,
      partialDeriv_conjLIE cycleCoordsLIE cycleCoordsLIE.symm hf1_cyc 2, he_cyc 2,
      partialDeriv_conjLIE cycleCoordsLIE.symm cycleCoordsLIE hf1_symm 2, he_sym 2]
    simp only [Fin.reduceEq, ↓reduceIte, ← partialDeriv_def]
    rw [partialDeriv_fourWireLift3 hcyc_hx 1, partialDeriv_fourWireLift3 hsym_hx 0]
    simp only [Fin.reduceEq, ↓reduceIte, cycleCoordsLIE_apply, cycleCoordsLIE_symm_apply]
    have hpx1 : (!₂[!₂[x 1, x 2, x 0] 0, !₂[x 1, x 2, x 0] 1] : EuclideanSpace ℝ (Fin 2)) =
        !₂[x 1, x 2] := rfl
    have hpx2 : (!₂[!₂[x 2, x 0, x 1] 0, !₂[x 2, x 0, x 1] 1] : EuclideanSpace ℝ (Fin 2)) =
        !₂[x 2, x 0] := rfl
    rw [hpx1, hpx2]
    ext a; fin_cases a <;> simp [hx', hy']
  exact ⟨hB_diff, hpd0, hpd1, hpd2⟩

end CoordinateJetsAndDerivs

end Papers.arxiv_2208_03001
