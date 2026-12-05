module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Dipierro, Aram Karakhanyan, Enrico
   Valdinoci, "Classification of global solutions of a free boundary problem in the plane",
   arXiv:2203.11663, https://arxiv.org/abs/2203.11663, DOI: https://doi.org/10.4171/ifb/494.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_2203_11663.PolarLaplacian
public import Papers.arxiv_2203_11663.SpecialFunctions
public import Papers.arxiv_2203_11663.WeakSolutions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2203_11663.BoundaryRegularity
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Non-Weakness of Implicit Homogeneous Cone Solutions

This module formalizes Section 9 of Serena Dipierro, Aram Karakhanyan, and
Enrico Valdinoci, *Classification of global solutions of a free boundary problem in the plane*
(`arXiv:2203.11663`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

We define the implicit homogeneous cone solution `implicitConeSol a m T` extended by zero outside
`polarSector 0 T`, verify its positivity, homogeneity, `C^2` regularity, PDE satisfaction, and
global continuity when `T = 2 * tStar a m ≤ 2 * π`, and prove that whenever `T ∈ (0, 2π)` with
`T ≤ 2 * tStar a m` and `vec2 1 0 ∈ Ω`, it is neither a weak solution (`IsWeakAltPhillipsSolOn`)
nor a distributional solution (`IsDistributionalAltPhillipsSolOn`) of
`Δ u = γ u^{γ - 1} χ_{u > 0}` on `Ω`, both for `a ∈ (0, 1)` and for `a > 1` with `m > 0`.

## Main declarations (in `namespace Papers.arxiv_2203_11663`)

* `implicitConeSol`, `implicitConeSol_apply`, `implicitConeSol_nonneg`,
  `implicitConeSol_polarPoint`, `implicitConeSol_eq_zero_of_not_mem`, `implicitConeSol_smul`,
  `pos_set_implicitConeSol`, `contDiffOn_implicitConeSol`, `laplacian_implicitConeSol`,
  `continuous_implicitConeSol`.
* `not_isWeakAltPhillipsSolOn_implicitConeSol`,
  `not_isDistributionalAltPhillipsSolOn_implicitConeSol`.
-/

public section

namespace Papers.arxiv_2203_11663

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Gradient NNReal Topology

/-! ### Sector Angle and Implicit Cone Solution Definition -/

private noncomputable def sectorAngle (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let φ := Complex.arg ⟨x 0, x 1⟩
  if 0 ≤ φ then φ else φ + 2 * Real.pi

private lemma sectorAngle_mem_Ico (x : EuclideanSpace ℝ (Fin 2)) :
    sectorAngle x ∈ Ico 0 (2 * Real.pi) := by
  let z : ℂ := ⟨x 0, x 1⟩
  have harg := Complex.arg_mem_Ioc z
  change (if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi) ∈ Ico 0 (2 * Real.pi)
  split_ifs with h
  · exact ⟨h, harg.2.trans_lt (by linarith [Real.pi_pos])⟩
  · exact ⟨by linarith [harg.1], by linarith⟩

private lemma polarPoint_sectorAngle {x : EuclideanSpace ℝ (Fin 2)}
    (hx : 0 < x 0 ^ 2 + x 1 ^ 2) :
    polarPoint ‖x‖ (sectorAngle x) = x := by
  let z : ℂ := ⟨x 0, x 1⟩
  have hnorm_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [← vec2_eta x, norm_vec2_sq, vec2_apply_zero, vec2_apply_one]
  have hnorm : ‖z‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg z) (norm_nonneg x)).mp <| by
    rw [Complex.sq_norm, Complex.normSq_apply, hnorm_sq]; ring
  have hx_pos : 0 < ‖x‖ := by nlinarith [norm_nonneg x]
  have hz0 : z ≠ 0 := fun h0 ↦ hx_pos.ne' (by rw [← hnorm, h0, norm_zero])
  have hcos : Real.cos (sectorAngle x) = x 0 / ‖x‖ := by
    change Real.cos (if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi) = x 0 / ‖x‖
    split_ifs
    · rw [Complex.cos_arg hz0, hnorm]
    · rw [Real.cos_add_two_pi, Complex.cos_arg hz0, hnorm]
  have hsin : Real.sin (sectorAngle x) = x 1 / ‖x‖ := by
    change Real.sin (if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi) = x 1 / ‖x‖
    split_ifs
    · rw [Complex.sin_arg z, hnorm]
    · rw [Real.sin_add_two_pi, Complex.sin_arg z, hnorm]
  refine vec2_ext ?_ ?_
  · rw [polarPoint_apply_zero, hcos]; field_simp [hx_pos.ne']
  · rw [polarPoint_apply_one, hsin]; field_simp [hx_pos.ne']

private lemma sectorAngle_polarPoint {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Ico 0 (2 * Real.pi)) :
    sectorAngle (polarPoint r θ) = θ := by
  have hz : (⟨(polarPoint r θ) 0, (polarPoint r θ) 1⟩ : ℂ) =
      (Real.cos θ + Real.sin θ * Complex.I) * (r : ℂ) := by
    refine Complex.ext ?_ ?_ <;>
      simp only [polarPoint_apply_zero, polarPoint_apply_one, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im] <;> ring
  have harg_eq : Complex.arg ⟨(polarPoint r θ) 0, (polarPoint r θ) 1⟩ =
      Complex.arg (Real.cos θ + Real.sin θ * Complex.I) := by
    rw [hz, Complex.arg_mul_real hr]
  dsimp only [sectorAngle]
  rw [harg_eq]
  rcases le_or_gt θ Real.pi with hpi | hpi
  · have hmem : θ ∈ Ioc (-Real.pi) Real.pi := ⟨by linarith [hθ.1, Real.pi_pos], hpi⟩
    have harg : Complex.arg ((Real.cos θ : ℂ) + Real.sin θ * Complex.I) = θ := by
      simpa [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.arg_cos_add_sin_mul_I hmem
    rw [harg, ite_eq_left_iff.mpr fun h ↦ absurd hθ.1 h]
  · let φ := θ - 2 * Real.pi
    have hmem : φ ∈ Ioc (-Real.pi) Real.pi :=
      ⟨by dsimp [φ]; linarith [hpi], by dsimp [φ]; linarith [hθ.2, Real.pi_pos]⟩
    have htrig : (Real.cos θ : ℂ) + Real.sin θ * Complex.I =
        (Real.cos φ : ℂ) + Real.sin φ * Complex.I := by
      simp [φ, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
    have harg : Complex.arg ((Real.cos φ : ℂ) + Real.sin φ * Complex.I) = φ := by
      simpa [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.arg_cos_add_sin_mul_I hmem
    rw [htrig, harg,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (by dsimp [φ]; linarith [hθ.2]))]
    dsimp [φ]; ring

private lemma sectorAngle_smul {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin 2)) :
    sectorAngle (r • x) = sectorAngle x := by
  have hz : (⟨(r • x) 0, (r • x) 1⟩ : ℂ) = (⟨x 0, x 1⟩ : ℂ) * (r : ℂ) := by
    apply Complex.ext <;> simp [mul_comm]
  dsimp only [sectorAngle]
  rw [hz, Complex.arg_mul_real hr]

private lemma polarPoint_arctan_eq_vec2 {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) :
    polarPoint (Real.sqrt (x₁ ^ 2 + x₂ ^ 2)) (Real.arctan (x₂ / x₁)) = vec2 x₁ x₂ := by
  let r := Real.sqrt (x₁ ^ 2 + x₂ ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hsqrt : Real.sqrt (1 + (x₂ / x₁) ^ 2) = r / x₁ := by
    rw [show 1 + (x₂ / x₁) ^ 2 = (x₁ ^ 2 + x₂ ^ 2) / x₁ ^ 2 by field_simp [hx₁.ne'],
      Real.sqrt_div (by positivity), Real.sqrt_sq hx₁.le]
  refine vec2_ext ?_ ?_
  · rw [polarPoint_apply_zero, vec2_apply_zero, Real.cos_arctan, hsqrt]
    field_simp [hx₁.ne', hr.ne']; rfl
  · rw [polarPoint_apply_one, vec2_apply_one, Real.sin_arctan, hsqrt]
    field_simp [hx₁.ne', hr.ne']; rfl

private lemma sectorAngle_vec2_of_pos_fst_nonneg_snd {x₁ x₂ : ℝ} (hx₁ : 0 < x₁)
    (hx₂ : 0 ≤ x₂) :
    sectorAngle (vec2 x₁ x₂) = Real.arctan (x₂ / x₁) := by
  have hr : 0 < Real.sqrt (x₁ ^ 2 + x₂ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hθ0 : 0 ≤ Real.arctan (x₂ / x₁) := Real.arctan_nonneg.mpr (div_nonneg hx₂ hx₁.le)
  have hθ2 : Real.arctan (x₂ / x₁) < 2 * Real.pi :=
    (Real.arctan_lt_pi_div_two _).trans (by linarith [Real.pi_pos])
  rw [← polarPoint_arctan_eq_vec2 hx₁, sectorAngle_polarPoint hr ⟨hθ0, hθ2⟩]

private lemma sectorAngle_vec2_of_pos_fst_neg_snd {x₁ x₂ : ℝ} (hx₁ : 0 < x₁)
    (hx₂ : x₂ < 0) :
    sectorAngle (vec2 x₁ x₂) = Real.arctan (x₂ / x₁) + 2 * Real.pi := by
  have hr : 0 < Real.sqrt (x₁ ^ 2 + x₂ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hθ_lo : 0 ≤ Real.arctan (x₂ / x₁) + 2 * Real.pi := by
    linarith [Real.neg_pi_div_two_lt_arctan (x₂ / x₁), Real.pi_pos]
  have hθ_hi : Real.arctan (x₂ / x₁) + 2 * Real.pi < 2 * Real.pi := by
    linarith [Real.arctan_lt_zero.mpr (div_neg_of_neg_of_pos hx₂ hx₁)]
  rw [← polarPoint_arctan_eq_vec2 hx₁, ← polarPoint_add_two_pi,
    sectorAngle_polarPoint hr ⟨hθ_lo, hθ_hi⟩]

/-- Implicit homogeneous cone profile of degree `a` on `polarSector 0 T`, extended by `0`
outside the sector (`Theorem 1.2` / Section 9 ). -/
noncomputable def implicitConeSol (a m T : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let θ := sectorAngle x
  if 0 < x 0 ^ 2 + x 1 ^ 2 ∧ 0 < θ ∧ θ < T then
    (2 ^ (a / 2) / a ^ a) * ‖x‖ ^ a * upsilon a m θ ^ a
  else 0

/-- Pointwise evaluation of `implicitConeSol`. -/
theorem implicitConeSol_apply (a m T : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    implicitConeSol a m T x =
      let φ := Complex.arg ⟨x 0, x 1⟩
      let θ := if 0 ≤ φ then φ else φ + 2 * Real.pi
      if 0 < x 0 ^ 2 + x 1 ^ 2 ∧ 0 < θ ∧ θ < T then
        (2 ^ (a / 2) / a ^ a) * ‖x‖ ^ a * upsilon a m θ ^ a
      else 0 := by
  rfl

private lemma implicitConeSol_eq_ite_sectorAngle (a m T : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    implicitConeSol a m T x =
      let θ := sectorAngle x
      if 0 < x 0 ^ 2 + x 1 ^ 2 ∧ 0 < θ ∧ θ < T then
        (2 ^ (a / 2) / a ^ a) * ‖x‖ ^ a * upsilon a m θ ^ a
      else 0 := by
  rfl

/-- Nonnegativity of `implicitConeSol a m T` on `ℝ²` when `T ≤ 2 * tStar a m`. -/
theorem implicitConeSol_nonneg {a m T : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m)
    (hT_le : T ≤ 2 * tStar a m) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ implicitConeSol a m T x := by
  rw [implicitConeSol_eq_ite_sectorAngle]
  dsimp only
  split_ifs with h
  · have hu : 0 ≤ upsilon a m (sectorAngle x) :=
      upsilon_nonneg ha ha1 hm ⟨h.2.1.le, h.2.2.le.trans hT_le⟩
    exact mul_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg zero_le_two _)
      (Real.rpow_nonneg ha.le _)) (Real.rpow_nonneg (norm_nonneg x) _))
      (Real.rpow_nonneg hu _)
  · exact le_rfl

/-- Polar evaluation of `implicitConeSol a m T` on `polarSector 0 T` when `T ≤ 2 * π`. -/
theorem implicitConeSol_polarPoint {a m T r θ : ℝ} (hT : T ≤ 2 * Real.pi) (hr : 0 < r)
    (hθ : θ ∈ Ioo 0 T) :
    implicitConeSol a m T (polarPoint r θ) =
      (2 ^ (a / 2) / a ^ a) * r ^ a * upsilon a m θ ^ a := by
  have hθ2 : θ ∈ Ico 0 (2 * Real.pi) := ⟨hθ.1.le, hθ.2.trans_le hT⟩
  have hsq : 0 < (polarPoint r θ) 0 ^ 2 + (polarPoint r θ) 1 ^ 2 := by
    have hnorm : (polarPoint r θ) 0 ^ 2 + (polarPoint r θ) 1 ^ 2 = ‖polarPoint r θ‖ ^ 2 := by
      rw [← vec2_eta (polarPoint r θ), norm_vec2_sq, vec2_apply_zero, vec2_apply_one]
    rw [hnorm, norm_polarPoint_sq]; positivity
  rw [implicitConeSol_eq_ite_sectorAngle]
  dsimp only
  rw [sectorAngle_polarPoint hr hθ2, norm_polarPoint hr.le,
    ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hsq, hθ.1, hθ.2⟩ hnot]

/-- Vanishing of `implicitConeSol a m T` outside `polarSector 0 T`. -/
theorem implicitConeSol_eq_zero_of_not_mem {a m T : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ polarSector 0 T) :
    implicitConeSol a m T x = 0 := by
  rw [implicitConeSol_eq_ite_sectorAngle]
  dsimp only
  rw [ite_eq_right_iff]
  intro ⟨hsq, hθ0, hθT⟩
  have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [← vec2_eta x, norm_vec2_sq, vec2_apply_zero, vec2_apply_one]
  have hr : 0 < ‖x‖ := by nlinarith [norm_nonneg x]
  exact absurd (mem_polarSector.mpr
    ⟨‖x‖, hr, sectorAngle x, ⟨hθ0, hθT⟩, (polarPoint_sectorAngle hsq).symm⟩) hx

/-- Positive `a`-homogeneity of `implicitConeSol a m T` for `a > 0`. -/
theorem implicitConeSol_smul {a m T r : ℝ} (ha : 0 < a) (hr : 0 ≤ r)
    (x : EuclideanSpace ℝ (Fin 2)) :
    implicitConeSol a m T (r • x) = r ^ a * implicitConeSol a m T x := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [zero_smul, Real.zero_rpow ha.ne', zero_mul, implicitConeSol_eq_ite_sectorAngle]
    simp
  · rw [implicitConeSol_eq_ite_sectorAngle, implicitConeSol_eq_ite_sectorAngle]
    dsimp only
    rw [sectorAngle_smul hr_pos x, norm_smul, Real.norm_of_nonneg hr_pos.le,
      Real.mul_rpow hr_pos.le (norm_nonneg x)]
    have hsq_iff : 0 < (r • x) 0 ^ 2 + (r • x) 1 ^ 2 ↔ 0 < x 0 ^ 2 + x 1 ^ 2 := by
      have hcoord : (r • x) 0 ^ 2 + (r • x) 1 ^ 2 = r ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by
        simp only [PiLp.smul_apply, smul_eq_mul]; ring
      rw [hcoord]
      exact ⟨fun h ↦ pos_of_mul_pos_right h (sq_nonneg r), fun h ↦ mul_pos (sq_pos_of_pos hr_pos) h⟩
    by_cases h : 0 < x 0 ^ 2 + x 1 ^ 2 ∧ 0 < sectorAngle x ∧ sectorAngle x < T
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hsq_iff.mpr h.1, h.2⟩ hnot,
        ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]
      ring
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd ⟨hsq_iff.mp hc.1, hc.2⟩ h,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc h, mul_zero]

/-- Positivity set `{x | 0 < implicitConeSol a m T x} = polarSector 0 T` for `T ≤ min (2π) (2 t_*)`.
-/
theorem pos_set_implicitConeSol {a m T : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m)
    (hT : T ≤ 2 * Real.pi) (hT_le : T ≤ 2 * tStar a m) :
    {x : EuclideanSpace ℝ (Fin 2) | 0 < implicitConeSol a m T x} = polarSector 0 T := by
  ext x
  rw [mem_ofPred_eq]
  constructor
  · intro h
    by_contra hnot
    rw [implicitConeSol_eq_zero_of_not_mem hnot] at h
    exact lt_irrefl 0 h
  · intro hx
    rcases mem_polarSector.mp hx with ⟨r, hr, θ, hθ, rfl⟩
    rw [implicitConeSol_polarPoint hT hr hθ]
    have hθ_ts : θ ∈ Ioo 0 (2 * tStar a m) := ⟨hθ.1, hθ.2.trans_le hT_le⟩
    have hu_pos : 0 < upsilon a m θ := upsilon_pos ha ha1 hm hθ_ts
    exact mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos zero_lt_two _)
      (Real.rpow_pos_of_pos ha _)) (Real.rpow_pos_of_pos hr _))
      (Real.rpow_pos_of_pos hu_pos _)

/-- Interior `C^2` regularity of `implicitConeSol a m T` on `polarSector 0 T`. -/
theorem contDiffOn_implicitConeSol {a m T : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m)
    (hT : T ≤ 2 * Real.pi) (hT_le : T ≤ 2 * tStar a m) :
    ContDiffOn ℝ 2 (implicitConeSol a m T) (polarSector 0 T) := by
  let g : ℝ → ℝ := fun θ ↦ (2 ^ (a / 2) / a ^ a) * upsilon a m θ ^ a
  have hu_pol : ∀ r > 0, ∀ θ ∈ Ioo 0 T,
      implicitConeSol a m T (polarPoint r θ) = r ^ a * g θ := fun r hr θ hθ ↦ by
    rw [implicitConeSol_polarPoint hT hr hθ]; dsimp [g]; ring
  have hg_cd : ContDiffOn ℝ 2 g (Ioo 0 T) := by
    have hsub : Ioo 0 T ⊆ Ioo 0 (2 * tStar a m) := fun θ hθ ↦ ⟨hθ.1, hθ.2.trans_le hT_le⟩
    have hy_cd : ContDiffOn ℝ 2 (upsilon a m) (Ioo 0 T) :=
      (contDiffOn_upsilon ha ha1 hm).mono hsub
    exact contDiffOn_const.mul (hy_cd.rpow_const_of_ne fun θ hθ ↦
      (upsilon_pos ha ha1 hm (hsub hθ)).ne')
  rw [polarSector_def]
  exact (contDiffOn_polarCone_iff_of_homogeneous isOpen_Ioo hu_pol).mpr hg_cd

/-- Classical PDE satisfaction `Δ (implicitConeSol a m T) x = γ * implicitConeSol a m T x ^ (γ - 1)`
on `polarSector 0 T` with `γ = 2 * (a - 1) / a`. -/
theorem laplacian_implicitConeSol {a m T : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m)
    (hT : T ≤ 2 * Real.pi) (hT_le : T ≤ 2 * tStar a m) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ polarSector 0 T) :
    let γ := 2 * (a - 1) / a
    Δ (implicitConeSol a m T) x = γ * implicitConeSol a m T x ^ (γ - 1) := by
  intro γ
  have hsub : Ioo 0 T ⊆ Ioo 0 (2 * tStar a m) := fun θ hθ ↦ ⟨hθ.1, hθ.2.trans_le hT_le⟩
  let y : ℝ → ℝ := upsilon a m
  let g : ℝ → ℝ := fun θ ↦ (2 ^ (a / 2) / a ^ a) * y θ ^ a
  have hu_pol : ∀ r > 0, ∀ θ ∈ Ioo 0 T,
      implicitConeSol a m T (polarPoint r θ) = r ^ a * g θ := fun r hr θ hθ ↦ by
    rw [implicitConeSol_polarPoint hT hr hθ]; dsimp [g, y]; ring
  have hg_pos : ∀ θ ∈ Ioo 0 T, 0 < g θ := fun θ hθ ↦
    mul_pos (div_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.rpow_pos_of_pos ha _))
      (Real.rpow_pos_of_pos (upsilon_pos ha ha1 hm (hsub hθ)) _)
  have hy_eq : ∀ θ ∈ Ioo 0 T, y θ = (a / Real.sqrt 2) * g θ ^ (1 / a) := by
    intro θ hθ
    have hy_pos : 0 < y θ := upsilon_pos ha ha1 hm (hsub hθ)
    have h2 : Real.sqrt 2 ^ a = (2 : ℝ) ^ (a / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two, one_div, mul_comm, div_eq_mul_inv]
    dsimp [g]
    rw [Real.mul_rpow (div_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg ha.le _))
        (Real.rpow_nonneg hy_pos.le _),
      Real.div_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg ha.le _),
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul ha.le, ← Real.rpow_mul hy_pos.le,
      mul_one_div_cancel ha.ne', Real.rpow_one, Real.rpow_one,
      show a / 2 * (1 / a) = 1 / 2 by field_simp, ← Real.sqrt_eq_rpow]
    field_simp [ha.ne']
  have hg_cd : ContDiffOn ℝ 2 g (Ioo 0 T) :=
    contDiffOn_const.mul (((contDiffOn_upsilon ha ha1 hm).mono hsub).rpow_const_of_ne
      fun θ hθ ↦ (upsilon_pos ha ha1 hm (hsub hθ)).ne')
  have hγ2 : γ < 2 := (div_lt_iff₀ ha).mpr (by linarith)
  have ha_eq : a = 2 / (2 - γ) := by dsimp [γ]; field_simp [ha.ne']; ring
  have hode : ∀ θ ∈ Ioo 0 T, y θ ^ 2 + y θ * deriv (deriv y) θ +
      (a - 1) * (y θ ^ 2 + deriv y θ ^ 2 - 1) = 0 := fun θ hθ ↦
    upsilon_ode ha ha1 hm θ (hsub hθ)
  exact lemma_3_1_backward ha isOpen_Ioo hu_pol hg_pos hy_eq hg_cd hγ2 ha_eq hode x
    (polarSector_def 0 T ▸ hx)

/-! ### Global Continuity when `T = 2 * tStar a m ≤ 2 * π` -/

private noncomputable def extendUpsilon (a m t : ℝ) : ℝ :=
  if t ∈ Icc 0 (2 * tStar a m) then upsilon a m t else 0

private lemma extendUpsilon_nonneg {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m)
    (t : ℝ) : 0 ≤ extendUpsilon a m t := by
  dsimp only [extendUpsilon]
  split_ifs with h
  · exact upsilon_nonneg ha ha1 hm h
  · exact le_rfl

private lemma continuous_extendUpsilon {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    (hm : 1 < a → 0 ≤ m) : Continuous (extendUpsilon a m) := by
  let T := 2 * tStar a m
  have hT : 0 < T := mul_pos two_pos (tStar_pos ha ha1 hm)
  have hleft : ContinuousOn (extendUpsilon a m) (Iic T) := by
    have hunion : Iic T = Iic 0 ∪ Icc 0 T := by
      ext t; simp only [mem_union, mem_Iic, mem_Icc]; constructor <;> intro h
      · rcases le_total t 0 with h0 | h0
        · exact Or.inl h0
        · exact Or.inr ⟨h0, h⟩
      · rcases h with h0 | h0
        · exact h0.trans hT.le
        · exact h0.2
    rw [hunion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Icc
    · refine (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) _).congr fun t ht ↦ ?_
      change extendUpsilon a m t = 0
      dsimp only [extendUpsilon]
      split_ifs with hmem
      · have ht0 : t = 0 := le_antisymm ht hmem.1
        rw [ht0, upsilon_zero ha ha1 hm]
      · rfl
    · exact (continuousOn_upsilon ha ha1 hm).congr fun t ht ↦
        ite_eq_left_iff.mpr fun h ↦ absurd ht h
  have huniv : (Set.univ : Set ℝ) = Iic T ∪ Ici T := by
    ext t; simp only [mem_univ, mem_union, mem_Iic, mem_Ici, true_iff]; exact le_total t T
  rw [← continuousOn_univ, huniv]
  refine ContinuousOn.union_of_isClosed hleft ?_ isClosed_Iic isClosed_Ici
  refine (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) _).congr fun t ht ↦ ?_
  change extendUpsilon a m t = 0
  dsimp only [extendUpsilon]
  split_ifs with hmem
  · have htT : t = T := le_antisymm hmem.2 ht
    rw [htT, upsilon_two_tStar ha ha1 hm]
  · rfl

/-- Global continuity of `implicitConeSol a m (2 * tStar a m)` on `ℝ²` when `2 * tStar a m ≤ 2π`.
-/
theorem continuous_implicitConeSol {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m)
    (hT : 2 * tStar a m ≤ 2 * Real.pi) :
    Continuous (implicitConeSol a m (2 * tStar a m)) := by
  let T := 2 * tStar a m
  let u := implicitConeSol a m T
  let C : ℝ := 2 ^ (a / 2) / a ^ a
  have hC : 0 ≤ C := div_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg ha.le _)
  have hT_pos : 0 < T := mul_pos two_pos (tStar_pos ha ha1 hm)
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx0 : x = 0
  · subst hx0
    have hu0 : u 0 = 0 := implicitConeSol_eq_zero_of_not_mem fun hmem ↦ by
      rcases mem_polarSector.mp hmem with ⟨r, hr, θ, _, hpol⟩
      have hn := congrArg norm hpol
      rw [norm_zero, norm_polarPoint hr.le] at hn; linarith
    have hbd : ∀ y : EuclideanSpace ℝ (Fin 2),
        u y ≤ C * yStar a m ^ a * ‖y‖ ^ a := fun y ↦ by
      dsimp only [u]
      rw [implicitConeSol_eq_ite_sectorAngle]
      dsimp only
      split_ifs with h
      · have hy_le : upsilon a m (sectorAngle y) ≤ yStar a m :=
          upsilon_le_yStar ha ha1 hm ⟨h.2.1.le, h.2.2.le⟩
        have hy_nn : 0 ≤ upsilon a m (sectorAngle y) :=
          upsilon_nonneg ha ha1 hm ⟨h.2.1.le, h.2.2.le⟩
        have hrpow := Real.rpow_le_rpow hy_nn hy_le ha.le
        calc C * ‖y‖ ^ a * upsilon a m (sectorAngle y) ^ a
            ≤ C * ‖y‖ ^ a * yStar a m ^ a :=
              mul_le_mul_of_nonneg_left hrpow (mul_nonneg hC (Real.rpow_nonneg (norm_nonneg y) _))
          _ = C * yStar a m ^ a * ‖y‖ ^ a := by ring
      · exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (yStar_pos ha ha1 hm).le _))
          (Real.rpow_nonneg (norm_nonneg y) _)
    have hlim_hi : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦
        C * yStar a m ^ a * ‖y‖ ^ a) (𝓝 0) (𝓝 0) := by
      have hn : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ a) (𝓝 0) (𝓝 0) := by
        have ht : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ a) (𝓝 0)
            (𝓝 ((0 : ℝ) ^ a)) :=
          (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto.comp
            (by simpa [norm_zero] using
              (continuous_norm.continuousAt (x := (0 : EuclideanSpace ℝ (Fin 2)))).tendsto)
        simpa [Real.zero_rpow ha.ne'] using ht
      simpa using hn.const_mul (C * yStar a m ^ a)
    change Tendsto u (𝓝 0) (𝓝 (u 0))
    rw [hu0]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi
      (Filter.Eventually.of_forall fun y ↦ implicitConeSol_nonneg ha ha1 hm le_rfl y)
      (Filter.Eventually.of_forall hbd)
  · have hsq_pos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      have hnorm : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := by
        rw [← vec2_eta x, norm_vec2_sq, vec2_apply_zero, vec2_apply_one]
      rw [hnorm]; exact sq_pos_of_pos (norm_pos_iff.mpr hx0)
    have hθ_mem := sectorAngle_mem_Ico x
    by_cases hθ_in : sectorAngle x ∈ Ioo 0 T
    · have hx_sec : x ∈ polarSector 0 T := mem_polarSector.mpr
        ⟨‖x‖, norm_pos_iff.mpr hx0, sectorAngle x, hθ_in, (polarPoint_sectorAngle hsq_pos).symm⟩
      exact (contDiffOn_implicitConeSol ha ha1 hm hT le_rfl).continuousOn.continuousAt
        ((isOpen_polarSector 0 T).mem_nhds hx_sec)
    · by_cases hθ_gt : T < sectorAngle x
      · have hx_ext : x ∈ polarSector T (2 * Real.pi) := mem_polarSector.mpr
          ⟨‖x‖, norm_pos_iff.mpr hx0, sectorAngle x, ⟨hθ_gt, hθ_mem.2⟩,
            (polarPoint_sectorAngle hsq_pos).symm⟩
        have hev : u =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isOpen_polarSector T (2 * Real.pi)).mem_nhds hx_ext] with y hy
          refine implicitConeSol_eq_zero_of_not_mem fun hy0 ↦ ?_
          rcases mem_polarSector.mp hy with ⟨r₁, hr₁, φ₁, hφ₁, hpol₁⟩
          rcases mem_polarSector.mp hy0 with ⟨r₂, hr₂, φ₂, hφ₂, hpol₂⟩
          have hφ_eq : φ₁ = φ₂ := by
            have ha1' := sectorAngle_polarPoint hr₁ ⟨hT_pos.le.trans hφ₁.1.le, hφ₁.2⟩
            have ha2' := sectorAngle_polarPoint hr₂ ⟨hφ₂.1.le, hφ₂.2.trans_le hT⟩
            rw [← ha1', ← ha2', ← hpol₁, ← hpol₂]
          linarith [hφ₁.1, hφ₂.2]
        exact (continuousAt_const : ContinuousAt (fun _ ↦ (0 : ℝ)) x).congr hev.symm
      · have hθ_ge := not_lt.mp hθ_gt
        rcases eq_or_lt_of_le hθ_mem.1 with hθ0 | hθ_pos
        · have hx_pol : x = vec2 ‖x‖ 0 := by
            have hp := polarPoint_sectorAngle hsq_pos
            rw [← hθ0] at hp
            simpa [polarPoint_def] using hp.symm
          have hx0_pos : 0 < x 0 := by rw [hx_pol, vec2_apply_zero]; exact norm_pos_iff.mpr hx0
          have hx1_zero : x 1 = 0 := by rw [hx_pol, vec2_apply_one]
          have hux : u x = 0 := implicitConeSol_eq_zero_of_not_mem fun hmem ↦ by
            rcases mem_polarSector.mp hmem with ⟨r, hr, θ, hθ, hpol⟩
            have ha' := sectorAngle_polarPoint hr ⟨hθ.1.le, hθ.2.trans_le hT⟩
            rw [← hpol, ← hθ0] at ha'; linarith [hθ.1]
          let g₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
            C * ‖y‖ ^ a * (extendUpsilon a m (Real.arctan (y 1 / y 0)) +
              extendUpsilon a m (Real.arctan (y 1 / y 0) + 2 * Real.pi)) ^ a
          have hbd : ∀ᶠ y in 𝓝 x, u y ≤ g₁ y := by
            filter_upwards [(isOpen_lt continuous_const
              (EuclideanSpace.proj (0 : Fin 2)).continuous).mem_nhds hx0_pos] with y hy0
            change 0 < y 0 at hy0
            dsimp only [u]
            rw [implicitConeSol_eq_ite_sectorAngle]
            dsimp only
            split_ifs with hcond
            · have hy_nn : 0 ≤ upsilon a m (sectorAngle y) :=
                upsilon_nonneg ha ha1 hm ⟨hcond.2.1.le, hcond.2.2.le⟩
              have hle_sum : upsilon a m (sectorAngle y) ≤
                  extendUpsilon a m (Real.arctan (y 1 / y 0)) +
                    extendUpsilon a m (Real.arctan (y 1 / y 0) + 2 * Real.pi) := by
                rcases lt_trichotomy (y 1) 0 with hy1 | hy1 | hy1
                · have hsec : sectorAngle y = Real.arctan (y 1 / y 0) + 2 * Real.pi := by
                    conv_lhs => rw [← vec2_eta y]
                    exact sectorAngle_vec2_of_pos_fst_neg_snd hy0 hy1
                  have hext : extendUpsilon a m (sectorAngle y) = upsilon a m (sectorAngle y) :=
                    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hcond.2.1.le, hcond.2.2.le⟩ h
                  rw [← hext, hsec]
                  linarith [extendUpsilon_nonneg ha ha1 hm (Real.arctan (y 1 / y 0))]
                · have hsec : sectorAngle y = 0 := by
                    conv_lhs => rw [← vec2_eta y, hy1]
                    simpa using sectorAngle_vec2_of_pos_fst_nonneg_snd hy0 le_rfl
                  linarith [hsec ▸ hcond.2.1]
                · have hsec : sectorAngle y = Real.arctan (y 1 / y 0) := by
                    conv_lhs => rw [← vec2_eta y]
                    exact sectorAngle_vec2_of_pos_fst_nonneg_snd hy0 hy1.le
                  have hext : extendUpsilon a m (sectorAngle y) = upsilon a m (sectorAngle y) :=
                    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hcond.2.1.le, hcond.2.2.le⟩ h
                  rw [← hext, hsec]
                  linarith [extendUpsilon_nonneg ha ha1 hm (Real.arctan (y 1 / y 0) + 2 * Real.pi)]
              have hrpow := Real.rpow_le_rpow hy_nn hle_sum ha.le
              exact mul_le_mul_of_nonneg_left hrpow
                (mul_nonneg hC (Real.rpow_nonneg (norm_nonneg y) _))
            · exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (norm_nonneg y) _))
                (Real.rpow_nonneg (add_nonneg (extendUpsilon_nonneg ha ha1 hm _)
                  (extendUpsilon_nonneg ha ha1 hm _)) _)
          have hlim_hi : Tendsto g₁ (𝓝 x) (𝓝 0) := by
            have hdiv : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 / y 0) (𝓝 x) (𝓝 0) := by
              have h0 : x 1 / x 0 = 0 := by rw [hx1_zero, zero_div]
              rw [← h0]
              exact ((EuclideanSpace.proj (1 : Fin 2)).continuous.continuousAt (x := x)).div
                ((EuclideanSpace.proj (0 : Fin 2)).continuous.continuousAt (x := x)) hx0_pos.ne'
            have harctan : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦
                Real.arctan (y 1 / y 0)) (𝓝 x) (𝓝 0) := by
              simpa [Function.comp_def, Real.arctan_zero] using
                Real.continuous_arctan.continuousAt.tendsto.comp hdiv
            have he1 : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦
                extendUpsilon a m (Real.arctan (y 1 / y 0))) (𝓝 x) (𝓝 0) := by
              have he0 : extendUpsilon a m 0 = 0 := by
                simp [extendUpsilon, upsilon_zero ha ha1 hm]
              rw [← he0]
              exact (continuous_extendUpsilon ha ha1 hm).continuousAt.tendsto.comp harctan
            have he2 : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦
                extendUpsilon a m (Real.arctan (y 1 / y 0) + 2 * Real.pi)) (𝓝 x) (𝓝 0) := by
              have he2pi : extendUpsilon a m (2 * Real.pi) = 0 := by
                dsimp only [extendUpsilon]; split_ifs with hmem
                · rw [le_antisymm hmem.2 hT, upsilon_two_tStar ha ha1 hm]
                · rfl
              rw [← he2pi]
              exact (continuous_extendUpsilon ha ha1 hm).continuousAt.tendsto.comp
                (by simpa using harctan.add_const (2 * Real.pi))
            have hnorm_tend : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦ C * ‖y‖ ^ a) (𝓝 x)
                (𝓝 (C * ‖x‖ ^ a)) :=
              (((Real.continuousAt_rpow_const ‖x‖ a
                (Or.inl (norm_pos_iff.mpr hx0).ne')).comp
                (continuous_norm.continuousAt (x := x))).const_mul C).tendsto
            have hsum_pow : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦
                (extendUpsilon a m (Real.arctan (y 1 / y 0)) +
                  extendUpsilon a m (Real.arctan (y 1 / y 0) + 2 * Real.pi)) ^ a) (𝓝 x) (𝓝 0) := by
              simpa [Function.comp_def, Real.zero_rpow ha.ne'] using
                ((Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto).comp
                  (by simpa using he1.add he2)
            simpa using hnorm_tend.mul hsum_pow
          change Tendsto u (𝓝 x) (𝓝 (u x))
          rw [hux]
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi
            (Filter.Eventually.of_forall fun y ↦ implicitConeSol_nonneg ha ha1 hm le_rfl y) hbd
        · have hθ_eq : sectorAngle x = T := by
            by_contra hne
            exact hθ_in ⟨hθ_pos, lt_of_le_of_ne hθ_ge hne⟩
          have hT_lt_2pi : T < 2 * Real.pi := hθ_eq ▸ hθ_mem.2
          have hux : u x = 0 := implicitConeSol_eq_zero_of_not_mem fun hmem ↦ by
            rcases mem_polarSector.mp hmem with ⟨r, hr, θ, hθ, hpol⟩
            have ha' := sectorAngle_polarPoint hr ⟨hθ.1.le, hθ.2.trans_le hT⟩
            rw [← hpol, hθ_eq] at ha'; linarith [hθ.2]
          let w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ rot2D (-T) y
          have hwx_pol : w x = vec2 ‖x‖ 0 := by
            have hp := polarPoint_sectorAngle hsq_pos
            rw [hθ_eq] at hp
            calc w x = rot2D (-T) (polarPoint ‖x‖ T) := by rw [hp]
              _ = polarPoint ‖x‖ (T + -T) := rot2D_polarPoint (-T) ‖x‖ T
              _ = vec2 ‖x‖ 0 := by simp [polarPoint_def]
          have hwx0 : 0 < w x 0 := by rw [hwx_pol, vec2_apply_zero]; exact norm_pos_iff.mpr hx0
          have hwx1 : w x 1 = 0 := by rw [hwx_pol, vec2_apply_one]
          let η : ℝ := min T (2 * Real.pi - T)
          have hη : 0 < η := lt_min hT_pos (sub_pos.mpr hT_lt_2pi)
          have hw_cont : Continuous w := (rot2D (-T)).continuous
          have hw0_cont : Continuous (fun y ↦ w y 0) :=
            (EuclideanSpace.proj (0 : Fin 2)).continuous.comp hw_cont
          have hw1_cont : Continuous (fun y ↦ w y 1) :=
            (EuclideanSpace.proj (1 : Fin 2)).continuous.comp hw_cont
          have hdiv_tend : Tendsto (fun y ↦ w y 1 / w y 0) (𝓝 x) (𝓝 0) := by
            have h0 : w x 1 / w x 0 = 0 := by rw [hwx1, zero_div]
            rw [← h0]
            exact hw1_cont.continuousAt.div hw0_cont.continuousAt hwx0.ne'
          have harctan_tend : Tendsto (fun y ↦ Real.arctan (w y 1 / w y 0)) (𝓝 x) (𝓝 0) := by
            simpa [Function.comp_def, Real.arctan_zero] using
              Real.continuous_arctan.continuousAt.tendsto.comp hdiv_tend
          have hev_nhd : ∀ᶠ y in 𝓝 x,
              0 < w y 0 ∧ |Real.arctan (w y 1 / w y 0)| < η :=
            Filter.Eventually.and ((isOpen_lt continuous_const hw0_cont).mem_nhds hwx0)
              (harctan_tend.eventually (Metric.ball_mem_nhds 0 hη) |>.mono fun _ h ↦ by
                simpa [Real.dist_eq] using h)
          let g₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
            C * ‖y‖ ^ a * extendUpsilon a m (T + Real.arctan (w y 1 / w y 0)) ^ a
          have hbd : ∀ᶠ y in 𝓝 x, u y ≤ g₂ y := by
            filter_upwards [hev_nhd] with y ⟨hy0, hy_abs⟩
            have hy_r : 0 < Real.sqrt (w y 0 ^ 2 + w y 1 ^ 2) := Real.sqrt_pos.mpr (by positivity)
            have hpol_w : polarPoint (Real.sqrt (w y 0 ^ 2 + w y 1 ^ 2))
                (Real.arctan (w y 1 / w y 0)) = w y := by
              simpa [vec2_eta] using polarPoint_arctan_eq_vec2 (x₁ := w y 0) (x₂ := w y 1) hy0
            have hpol_y : y = polarPoint (Real.sqrt (w y 0 ^ 2 + w y 1 ^ 2))
                (T + Real.arctan (w y 1 / w y 0)) := by
              have hrot : rot2D T (w y) = y := by simp [w]
              conv_lhs => rw [← hrot, ← hpol_w]
              rw [rot2D_polarPoint, add_comm (Real.arctan _)]
            have hrange : T + Real.arctan (w y 1 / w y 0) ∈ Ioo 0 (2 * Real.pi) := by
              have ha' := abs_lt.mp hy_abs
              exact ⟨by linarith [min_le_left T (2 * Real.pi - T)],
                by linarith [min_le_right T (2 * Real.pi - T)]⟩
            have hsec_y : sectorAngle y = T + Real.arctan (w y 1 / w y 0) := by
              conv_lhs => rw [hpol_y]
              exact sectorAngle_polarPoint hy_r ⟨hrange.1.le, hrange.2⟩
            dsimp only [u]
            rw [implicitConeSol_eq_ite_sectorAngle]
            dsimp only
            split_ifs with hcond
            · have hext : extendUpsilon a m (T + Real.arctan (w y 1 / w y 0)) =
                  upsilon a m (sectorAngle y) := by
                rw [← hsec_y]
                exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hcond.2.1.le, hcond.2.2.le⟩ h
              change C * ‖y‖ ^ a * upsilon a m (sectorAngle y) ^ a ≤
                C * ‖y‖ ^ a * extendUpsilon a m (T + Real.arctan (w y 1 / w y 0)) ^ a
              rw [hext]
            · exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (norm_nonneg y) _))
                (Real.rpow_nonneg (extendUpsilon_nonneg ha ha1 hm _) _)
          have hlim_hi : Tendsto g₂ (𝓝 x) (𝓝 0) := by
            have hnorm_tend : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦ C * ‖y‖ ^ a) (𝓝 x)
                (𝓝 (C * ‖x‖ ^ a)) :=
              (((Real.continuousAt_rpow_const ‖x‖ a
                (Or.inl (norm_pos_iff.mpr hx0).ne')).comp
                (continuous_norm.continuousAt (x := x))).const_mul C).tendsto
            have hext_tend : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦
                extendUpsilon a m (T + Real.arctan (w y 1 / w y 0))) (𝓝 x) (𝓝 0) := by
              have heT : extendUpsilon a m T = 0 := by
                change (if T ∈ Icc 0 (2 * tStar a m) then upsilon a m T else 0) = 0
                rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hT_pos.le, le_rfl⟩ h]
                exact upsilon_two_tStar ha ha1 hm
              rw [← heT]
              exact (continuous_extendUpsilon ha ha1 hm).continuousAt.tendsto.comp
                (by simpa using harctan_tend.const_add T)
            have hpow_tend : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦
                extendUpsilon a m (T + Real.arctan (w y 1 / w y 0)) ^ a) (𝓝 x) (𝓝 0) := by
              simpa [Function.comp_def, Real.zero_rpow ha.ne'] using
                ((Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto).comp hext_tend
            simpa using hnorm_tend.mul hpow_tend
          change Tendsto u (𝓝 x) (𝓝 (u x))
          rw [hux]
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi
            (Filter.Eventually.of_forall fun y ↦ implicitConeSol_nonneg ha ha1 hm le_rfl y) hbd

/-! ### Section 9: Vertical Derivative and Boundary Blow-Up/Non-Vanishing -/

private lemma vec2_mem_polarSector_of_pos {T x₁ x₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hθ : Real.arctan (x₂ / x₁) < T) :
    vec2 x₁ x₂ ∈ polarSector 0 T := by
  have hr : 0 < Real.sqrt (x₁ ^ 2 + x₂ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hθ0 : 0 < Real.arctan (x₂ / x₁) := Real.arctan_pos.mpr (div_pos hx₂ hx₁)
  exact mem_polarSector.mpr ⟨Real.sqrt (x₁ ^ 2 + x₂ ^ 2), hr, Real.arctan (x₂ / x₁),
    ⟨hθ0, hθ⟩, (polarPoint_arctan_eq_vec2 hx₁).symm⟩

private lemma implicitConeSol_vec2_of_pos {a m T x₁ x₂ : ℝ} (hT : T ≤ 2 * Real.pi)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hθ : Real.arctan (x₂ / x₁) < T) :
    implicitConeSol a m T (vec2 x₁ x₂) =
      (2 ^ (a / 2) / a ^ a) * (x₁ ^ 2 + x₂ ^ 2) ^ (a / 2) *
        upsilon a m (Real.arctan (x₂ / x₁)) ^ a := by
  have hr : 0 < Real.sqrt (x₁ ^ 2 + x₂ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hθ0 : 0 < Real.arctan (x₂ / x₁) := Real.arctan_pos.mpr (div_pos hx₂ hx₁)
  rw [← polarPoint_arctan_eq_vec2 hx₁, implicitConeSol_polarPoint hT hr ⟨hθ0, hθ⟩]
  have hrpow : Real.sqrt (x₁ ^ 2 + x₂ ^ 2) ^ a = (x₁ ^ 2 + x₂ ^ 2) ^ (a / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), one_div, mul_comm, div_eq_mul_inv]
  rw [hrpow]

private lemma hasDerivAt_vec2_snd_local (x₁ x₂ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ vec2 x₁ t) (vec2 0 1) x₂ := by
  have heq : (fun t : ℝ ↦ vec2 x₁ t) = fun t ↦ vec2 x₁ 0 + t • vec2 0 1 := by
    ext t i; fin_cases i <;> simp
  rw [heq]; simpa using ((hasDerivAt_id x₂).smul_const (vec2 0 1)).const_add (vec2 x₁ 0)

private lemma fderiv_implicitConeSol_snd_eq {a m T x₁ ε : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    (hm : 1 < a → 0 ≤ m) (hT : T ≤ 2 * Real.pi) (hT_le : T ≤ 2 * tStar a m)
    (hx₁ : 0 < x₁) (hε : 0 < ε) (hθ_lt : Real.arctan (ε / x₁) < min (tStar a m) T) :
    let r := Real.sqrt (x₁ ^ 2 + ε ^ 2)
    let θ := Real.arctan (ε / x₁)
    let C := (2 : ℝ) ^ (a / 2) / a ^ a
    fderiv ℝ (implicitConeSol a m T) (vec2 x₁ ε) (vec2 0 1) =
      C * a * r ^ (a - 2) * ε * upsilon a m θ ^ a +
        C * r ^ (a - 2) * x₁ * (a * upsilon a m θ ^ (a - 1) * Real.sqrt (psi a m (upsilon a m θ)))
    := by
  intro r θ C
  have hθ_T : θ < T := lt_of_lt_of_le hθ_lt (min_le_right _ _)
  have hθ_ts : θ < tStar a m := lt_of_lt_of_le hθ_lt (min_le_left _ _)
  have hθ0 : 0 < θ := Real.arctan_pos.mpr (div_pos hε hx₁)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hx_mem : vec2 x₁ ε ∈ polarSector 0 T := vec2_mem_polarSector_of_pos hx₁ hε hθ_T
  have hu_diff : DifferentiableAt ℝ (implicitConeSol a m T) (vec2 x₁ ε) :=
    ((contDiffOn_implicitConeSol ha ha1 hm hT hT_le).differentiableOn (by norm_num) _
      hx_mem).differentiableAt ((isOpen_polarSector 0 T).mem_nhds hx_mem)
  have hd_u : HasDerivAt (fun t : ℝ ↦ implicitConeSol a m T (vec2 x₁ t))
      (fderiv ℝ (implicitConeSol a m T) (vec2 x₁ ε) (vec2 0 1)) ε :=
    hu_diff.hasFDerivAt.comp_hasDerivAt ε (hasDerivAt_vec2_snd_local x₁ ε)
  let g : ℝ → ℝ := fun t ↦
    C * (x₁ ^ 2 + t ^ 2) ^ (a / 2) * upsilon a m (Real.arctan (t / x₁)) ^ a
  have hev : (fun t : ℝ ↦ implicitConeSol a m T (vec2 x₁ t)) =ᶠ[𝓝 ε] g := by
    have hopen : IsOpen {t : ℝ | 0 < t ∧ Real.arctan (t / x₁) < T} :=
      (isOpen_lt continuous_const continuous_id).inter
        (isOpen_lt (Real.continuous_arctan.comp (continuous_id.div_const x₁)) continuous_const)
    filter_upwards [hopen.mem_nhds ⟨hε, hθ_T⟩] with t ⟨ht0, htT⟩
    exact implicitConeSol_vec2_of_pos hT hx₁ ht0 htT
  have hd_quad : HasDerivAt (fun t : ℝ ↦ x₁ ^ 2 + t ^ 2) (2 * ε) ε := by
    simpa using (hasDerivAt_pow 2 ε).const_add (x₁ ^ 2)
  have hsum_pos : 0 < x₁ ^ 2 + ε ^ 2 := by positivity
  have hd_f1 : HasDerivAt (fun t : ℝ ↦ (x₁ ^ 2 + t ^ 2) ^ (a / 2))
      ((a / 2) * (x₁ ^ 2 + ε ^ 2) ^ (a / 2 - 1) * (2 * ε)) ε := by
    simpa [Function.comp_def, mul_assoc] using
      (Real.hasDerivAt_rpow_const (p := a / 2) (Or.inl hsum_pos.ne')).comp ε hd_quad
  have hd_arc : HasDerivAt (fun t : ℝ ↦ Real.arctan (t / x₁))
      ((1 + (ε / x₁) ^ 2)⁻¹ * x₁⁻¹) ε := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_arctan (ε / x₁)).comp ε ((hasDerivAt_id ε).div_const x₁)
  have hu_θ_diff : DifferentiableAt ℝ (upsilon a m) θ :=
    ((contDiffOn_upsilon ha ha1 hm).differentiableOn (by norm_num) θ
      ⟨hθ0, hθ_ts.trans (by linarith [tStar_pos ha ha1 hm])⟩).differentiableAt
      (Ioo_mem_nhds hθ0 (hθ_ts.trans (by linarith [tStar_pos ha ha1 hm])))
  have hu_θ_pos : 0 < upsilon a m θ :=
    upsilon_pos ha ha1 hm ⟨hθ0, hθ_ts.trans (by linarith [tStar_pos ha ha1 hm])⟩
  have hd_ups_θ : HasDerivAt (upsilon a m) (Real.sqrt (psi a m (upsilon a m θ))) θ := by
    rw [← deriv_upsilon_of_lt_tStar ha ha1 hm ⟨hθ0, hθ_ts⟩]
    exact hu_θ_diff.hasDerivAt
  have hd_ups_pow : HasDerivAt (fun φ : ℝ ↦ upsilon a m φ ^ a)
      (a * upsilon a m θ ^ (a - 1) * Real.sqrt (psi a m (upsilon a m θ))) θ := by
    simpa [Function.comp_def, mul_assoc] using
      (Real.hasDerivAt_rpow_const (p := a) (Or.inl hu_θ_pos.ne')).comp θ hd_ups_θ
  have hd_f2 : HasDerivAt (fun t : ℝ ↦ upsilon a m (Real.arctan (t / x₁)) ^ a)
      ((a * upsilon a m θ ^ (a - 1) * Real.sqrt (psi a m (upsilon a m θ))) *
        ((1 + (ε / x₁) ^ 2)⁻¹ * x₁⁻¹)) ε := by
    simpa [Function.comp_def] using hd_ups_pow.comp ε hd_arc
  have hd_g : HasDerivAt g
      (C * (((a / 2) * (x₁ ^ 2 + ε ^ 2) ^ (a / 2 - 1) * (2 * ε)) * upsilon a m θ ^ a +
        (x₁ ^ 2 + ε ^ 2) ^ (a / 2) *
          ((a * upsilon a m θ ^ (a - 1) * Real.sqrt (psi a m (upsilon a m θ))) *
            ((1 + (ε / x₁) ^ 2)⁻¹ * x₁⁻¹)))) ε := by
    have hprod := hd_f1.mul hd_f2
    simpa [g, mul_assoc] using hprod.const_mul C
  have heq_deriv := (hd_u.congr_of_eventuallyEq hev.symm).unique hd_g
  have hr2 : x₁ ^ 2 + ε ^ 2 = r ^ 2 := (Real.sq_sqrt hsum_pos.le).symm
  have hpow1 : (x₁ ^ 2 + ε ^ 2) ^ (a / 2 - 1) = r ^ (a - 2) := by
    rw [hr2, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
    congr 1; push_cast; ring
  have hpow2 : (x₁ ^ 2 + ε ^ 2) ^ (a / 2) = r ^ a := by
    rw [hr2, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
    congr 1; push_cast; ring
  have hinv_eq : (1 + (ε / x₁) ^ 2)⁻¹ * x₁⁻¹ = x₁ / r ^ 2 := by
    rw [← hr2]; field_simp [hx₁.ne', hsum_pos.ne']
  have hr_split : r ^ a / r ^ 2 = r ^ (a - 2) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_sub hr, Nat.cast_ofNat]
  rw [heq_deriv, hpow1, hpow2, hinv_eq]
  calc C * ((a / 2 * r ^ (a - 2) * (2 * ε)) * upsilon a m θ ^ a +
        r ^ a * ((a * upsilon a m θ ^ (a - 1) * Real.sqrt (psi a m (upsilon a m θ))) *
          (x₁ / r ^ 2)))
      = C * a * r ^ (a - 2) * ε * upsilon a m θ ^ a +
          C * (r ^ a / r ^ 2) * x₁ *
            (a * upsilon a m θ ^ (a - 1) * Real.sqrt (psi a m (upsilon a m θ))) := by ring
    _ = C * a * r ^ (a - 2) * ε * upsilon a m θ ^ a +
          C * r ^ (a - 2) * x₁ *
            (a * upsilon a m θ ^ (a - 1) * Real.sqrt (psi a m (upsilon a m θ))) := by
        rw [hr_split]

private lemma fderiv_implicitConeSol_snd_ge {a m T x₁ ε : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    (hm : 1 < a → 0 ≤ m) (hT : T ≤ 2 * Real.pi) (hT_le : T ≤ 2 * tStar a m)
    (hx₁ : 0 < x₁) (hε : 0 < ε) (hθ_lt : Real.arctan (ε / x₁) < min (tStar a m) T) :
    let r := Real.sqrt (x₁ ^ 2 + ε ^ 2)
    let θ := Real.arctan (ε / x₁)
    let C := (2 : ℝ) ^ (a / 2) / a ^ a
    C * r ^ (a - 2) * x₁ * (a * upsilon a m θ ^ (a - 1) * Real.sqrt (psi a m (upsilon a m θ))) ≤
      fderiv ℝ (implicitConeSol a m T) (vec2 x₁ ε) (vec2 0 1) := by
  intro r θ C
  rw [fderiv_implicitConeSol_snd_eq ha ha1 hm hT hT_le hx₁ hε hθ_lt]
  have hθ0 : 0 < θ := Real.arctan_pos.mpr (div_pos hε hx₁)
  have hθ_ts : θ < tStar a m := lt_of_lt_of_le hθ_lt (min_le_left _ _)
  have hu_nn : 0 ≤ upsilon a m θ :=
    upsilon_nonneg ha ha1 hm ⟨hθ0.le, hθ_ts.le.trans (by linarith [tStar_pos ha ha1 hm])⟩
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hC_pos : 0 < C := div_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.rpow_pos_of_pos ha _)
  have hterm : 0 ≤ C * a * r ^ (a - 2) * ε * upsilon a m θ ^ a :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC_pos.le ha.le)
      (Real.rpow_nonneg hr_pos.le _)) hε.le) (Real.rpow_nonneg hu_nn _)
  linarith

private lemma r_rpow_ge_base {a x₁ ε : ℝ} (hx₁ : x₁ ∈ Icc (1 / 2 : ℝ) (3 / 2))
    (hε : ε ∈ Ioo (0 : ℝ) 1) :
    min ((1 / 2 : ℝ) ^ (a - 2)) ((2 : ℝ) ^ (a - 2)) ≤
      Real.sqrt (x₁ ^ 2 + ε ^ 2) ^ (a - 2) := by
  have hr_lo : 1 / 2 ≤ Real.sqrt (x₁ ^ 2 + ε ^ 2) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith [hx₁.1, hε.1])
  have hr_hi : Real.sqrt (x₁ ^ 2 + ε ^ 2) ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by nlinarith [hx₁.1, hx₁.2, hε.1, hε.2])
  rcases le_total 0 (a - 2) with hnn | hnp
  · exact (min_le_left _ _).trans (Real.rpow_le_rpow (by norm_num) hr_lo hnn)
  · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (by positivity) hr_hi hnp)

private lemma exists_unif_lower_lt_one {a m T δ : ℝ} (ha : a ∈ Ioo 0 1) (hδ : δ ∈ Ioo 0 (1 / 2))
    (hT : T ∈ Ioo 0 (2 * Real.pi)) (hT_le : T ≤ 2 * tStar a m) :
    ∃ ε₀ > 0, ∃ c₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ x₁ ∈ Icc (1 - δ) (1 + δ),
      vec2 x₁ ε ∈ polarSector 0 T ∧
        c₀ * ε ^ (a - 1) ≤ fderiv ℝ (implicitConeSol a m T) (vec2 x₁ ε) (vec2 0 1) := by
  have ha0 : 0 < a := ha.1
  have ha1 : a ≠ 1 := ha.2.ne
  have hm : 1 < a → 0 ≤ m := fun h ↦ absurd h ha.2.not_gt
  have hts : 0 < tStar a m := tStar_pos ha0 ha1 hm
  have hlim1 : Tendsto (fun t ↦ upsilon a m t / t) (𝓝[>] 0) (𝓝 1) :=
    tendsto_upsilon_div_t_of_lt_one ha
  have hlim2 : Tendsto (fun t ↦ Real.sqrt (psi a m (upsilon a m t))) (𝓝[>] 0) (𝓝 1) := by
    have hu0 : Tendsto (upsilon a m) (𝓝[>] 0) (𝓝 0) := by
      have hc := (continuousOn_upsilon ha0 ha1 hm 0 ⟨le_rfl, by positivity⟩).tendsto
      rw [upsilon_zero ha0 ha1 hm] at hc
      exact hc.mono_left (nhdsWithin_le_iff.mpr <| by
        filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < 2 * tStar a m)] with t ht using
          ⟨ht.1.le, ht.2.le⟩)
    have hpsi_cont : Continuous (psi a m) := by
      rw [show psi a m = fun y ↦ 1 + m * y ^ (2 * (1 - a)) - y ^ 2 from funext (psi_def a m)]
      exact (((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith [ha.2])).const_mul m).const_add
        1).sub (continuous_pow 2)
    have hpsi0 : psi a m 0 = 1 := by
      simp [psi_def, Real.zero_rpow (by linarith [ha.2] : 2 * (1 - a) ≠ 0)]
    simpa [Function.comp_def, hpsi0] using
      (Real.continuous_sqrt.continuousAt.comp hpsi_cont.continuousAt).tendsto.comp hu0
  have hev : ∀ᶠ θ in 𝓝[>] 0,
      upsilon a m θ / θ < 2 ∧ (1 / 2 : ℝ) < Real.sqrt (psi a m (upsilon a m θ)) :=
    (hlim1.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))).and
      (hlim2.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  obtain ⟨θ₁, hθ₁_pos, hθ₁⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hev
  let θ₀ := min θ₁ (min (tStar a m) T)
  have hθ₀_pos : 0 < θ₀ := lt_min hθ₁_pos (lt_min hts hT.1)
  let ε₀ := min (θ₀ / 2) 1
  have hε₀_pos : 0 < ε₀ := lt_min (half_pos hθ₀_pos) zero_lt_one
  let C : ℝ := (2 : ℝ) ^ (a / 2) / a ^ a
  let r_min : ℝ := min ((1 / 2 : ℝ) ^ (a - 2)) ((2 : ℝ) ^ (a - 2))
  let c₀ : ℝ := C * r_min * (1 / 2) * (a * (4 : ℝ) ^ (a - 1) * (1 / 2))
  have hc₀_pos : 0 < c₀ := by
    have hC : 0 < C := div_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.rpow_pos_of_pos ha0 _)
    have hr : 0 < r_min := lt_min (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos two_pos _)
    positivity
  refine ⟨ε₀, hε₀_pos, c₀, hc₀_pos, fun ε hε x₁ hx₁ ↦ ?_⟩
  have hx₁_half : x₁ ∈ Icc (1 / 2 : ℝ) (3 / 2) :=
    ⟨by linarith [hx₁.1, hδ.2], by linarith [hx₁.2, hδ.2]⟩
  have hx₁_pos : 0 < x₁ := by linarith [hx₁_half.1]
  have hε1 : ε ∈ Ioo (0 : ℝ) 1 := ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩
  have hθ_pos : 0 < Real.arctan (ε / x₁) := Real.arctan_pos.mpr (div_pos hε.1 hx₁_pos)
  have hθ_le_div : Real.arctan (ε / x₁) ≤ ε / x₁ :=
    Real.arctan_le_self (div_nonneg hε.1.le hx₁_pos.le)
  have hdiv_le : ε / x₁ ≤ 2 * ε := by
    rw [div_le_iff₀ hx₁_pos]; nlinarith [hx₁_half.1, hε.1]
  have hθ_lt_θ₀ : Real.arctan (ε / x₁) < θ₀ :=
    lt_of_le_of_lt (hθ_le_div.trans hdiv_le)
      (by linarith [hε.2.trans_le (min_le_left _ _)])
  have hθ_lt_min : Real.arctan (ε / x₁) < min (tStar a m) T :=
    lt_of_lt_of_le hθ_lt_θ₀ (min_le_right _ _)
  have hθ_T : Real.arctan (ε / x₁) < T := lt_of_lt_of_le hθ_lt_min (min_le_right _ _)
  refine ⟨vec2_mem_polarSector_of_pos hx₁_pos hε.1 hθ_T, ?_⟩
  have hθ_mem : Real.arctan (ε / x₁) ∈ Ioc 0 θ₁ :=
    ⟨hθ_pos, hθ_lt_θ₀.le.trans (min_le_left _ _)⟩
  obtain ⟨hdiv_lt, hsqrt_gt⟩ := hθ₁ hθ_mem
  have hups_pos : 0 < upsilon a m (Real.arctan (ε / x₁)) :=
    upsilon_pos ha0 ha1 hm ⟨hθ_pos, hθ_T.trans_le hT_le⟩
  have hups_le : upsilon a m (Real.arctan (ε / x₁)) ≤ 4 * ε := by
    have h1 : upsilon a m (Real.arctan (ε / x₁)) < 2 * Real.arctan (ε / x₁) :=
      (div_lt_iff₀ hθ_pos).mp hdiv_lt
    linarith [hθ_le_div.trans hdiv_le]
  have hrpow_ge : (4 * ε) ^ (a - 1) ≤ upsilon a m (Real.arctan (ε / x₁)) ^ (a - 1) :=
    Real.rpow_le_rpow_of_nonpos hups_pos hups_le (by linarith [ha.2])
  have hrpow_split : (4 * ε) ^ (a - 1) = (4 : ℝ) ^ (a - 1) * ε ^ (a - 1) :=
    Real.mul_rpow (by norm_num) hε.1.le
  have hge_base := fderiv_implicitConeSol_snd_ge ha0 ha1 hm hT.2.le hT_le hx₁_pos hε.1 hθ_lt_min
  have hr_ge : r_min ≤ Real.sqrt (x₁ ^ 2 + ε ^ 2) ^ (a - 2) := r_rpow_ge_base hx₁_half hε1
  have hr_pos : 0 < Real.sqrt (x₁ ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hC_pos : 0 < C := div_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.rpow_pos_of_pos ha0 _)
  calc c₀ * ε ^ (a - 1)
      = C * r_min * (1 / 2) * (a * ((4 : ℝ) ^ (a - 1) * ε ^ (a - 1)) * (1 / 2)) := by
          dsimp [c₀]; ring
    _ = C * r_min * (1 / 2) * (a * (4 * ε) ^ (a - 1) * (1 / 2)) := by rw [hrpow_split]
    _ ≤ C * Real.sqrt (x₁ ^ 2 + ε ^ 2) ^ (a - 2) * x₁ *
          (a * upsilon a m (Real.arctan (ε / x₁)) ^ (a - 1) *
            Real.sqrt (psi a m (upsilon a m (Real.arctan (ε / x₁))))) := by
          have h1 : C * r_min * (1 / 2) ≤ C * Real.sqrt (x₁ ^ 2 + ε ^ 2) ^ (a - 2) * x₁ := by
            gcongr; exact hx₁_half.1
          have h2 : a * (4 * ε) ^ (a - 1) * (1 / 2) ≤
              a * upsilon a m (Real.arctan (ε / x₁)) ^ (a - 1) *
                Real.sqrt (psi a m (upsilon a m (Real.arctan (ε / x₁)))) := by
            gcongr
          refine mul_le_mul h1 h2
            (mul_nonneg (mul_nonneg ha0.le (Real.rpow_nonneg (by linarith [hε.1]) _))
              (by norm_num)) ?_
          exact mul_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg hr_pos.le _)) hx₁_pos.le
    _ ≤ fderiv ℝ (implicitConeSol a m T) (vec2 x₁ ε) (vec2 0 1) := hge_base

private lemma exists_unif_lower_one_lt {a m T δ : ℝ} (ha : 1 < a) (hm : 0 < m)
    (hδ : δ ∈ Ioo 0 (1 / 2)) (hT : T ∈ Ioo 0 (2 * Real.pi)) (hT_le : T ≤ 2 * tStar a m) :
    ∃ ε₀ > 0, ∃ c₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ x₁ ∈ Icc (1 - δ) (1 + δ),
      vec2 x₁ ε ∈ polarSector 0 T ∧
        c₀ ≤ fderiv ℝ (implicitConeSol a m T) (vec2 x₁ ε) (vec2 0 1) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have ha1 : a ≠ 1 := ha.ne'
  have hm_adm : 1 < a → 0 ≤ m := fun _ ↦ hm.le
  have hts : 0 < tStar a m := tStar_pos ha0 ha1 hm_adm
  have hu0 : Tendsto (upsilon a m) (𝓝[>] 0) (𝓝 0) := by
    have hc := (continuousOn_upsilon ha0 ha1 hm_adm 0 ⟨le_rfl, by positivity⟩).tendsto
    rw [upsilon_zero ha0 ha1 hm_adm] at hc
    exact hc.mono_left (nhdsWithin_le_iff.mpr <| by
      filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < 2 * tStar a m)] with t ht using
        ⟨ht.1.le, ht.2.le⟩)
  have hu_pow : Tendsto (fun θ ↦ upsilon a m θ ^ (2 * a)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow (by positivity : 2 * a ≠ 0)] using
      ((Real.continuousAt_rpow_const 0 (2 * a) (Or.inr (by positivity))).tendsto).comp hu0
  have hev : ∀ᶠ θ in 𝓝[>] 0, upsilon a m θ ^ (2 * a) < m / 2 :=
    hu_pow.eventually (Iio_mem_nhds (half_pos hm))
  obtain ⟨θ₁, hθ₁_pos, hθ₁⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hev
  let θ₀ := min θ₁ (min (tStar a m) T)
  have hθ₀_pos : 0 < θ₀ := lt_min hθ₁_pos (lt_min hts hT.1)
  let ε₀ := min (θ₀ / 2) 1
  have hε₀_pos : 0 < ε₀ := lt_min (half_pos hθ₀_pos) zero_lt_one
  let C : ℝ := (2 : ℝ) ^ (a / 2) / a ^ a
  let r_min : ℝ := min ((1 / 2 : ℝ) ^ (a - 2)) ((2 : ℝ) ^ (a - 2))
  let c₀ : ℝ := C * r_min * (1 / 2) * (a * Real.sqrt (m / 2))
  have hc₀_pos : 0 < c₀ := by
    have hC : 0 < C := div_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.rpow_pos_of_pos ha0 _)
    have hr : 0 < r_min := lt_min (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos two_pos _)
    positivity
  refine ⟨ε₀, hε₀_pos, c₀, hc₀_pos, fun ε hε x₁ hx₁ ↦ ?_⟩
  have hx₁_half : x₁ ∈ Icc (1 / 2 : ℝ) (3 / 2) :=
    ⟨by linarith [hx₁.1, hδ.2], by linarith [hx₁.2, hδ.2]⟩
  have hx₁_pos : 0 < x₁ := by linarith [hx₁_half.1]
  have hε1 : ε ∈ Ioo (0 : ℝ) 1 := ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩
  have hθ_pos : 0 < Real.arctan (ε / x₁) := Real.arctan_pos.mpr (div_pos hε.1 hx₁_pos)
  have hθ_le_div : Real.arctan (ε / x₁) ≤ ε / x₁ :=
    Real.arctan_le_self (div_nonneg hε.1.le hx₁_pos.le)
  have hdiv_le : ε / x₁ ≤ 2 * ε := by
    rw [div_le_iff₀ hx₁_pos]; nlinarith [hx₁_half.1, hε.1]
  have hθ_lt_θ₀ : Real.arctan (ε / x₁) < θ₀ :=
    lt_of_le_of_lt (hθ_le_div.trans hdiv_le)
      (by linarith [hε.2.trans_le (min_le_left _ _)])
  have hθ_lt_min : Real.arctan (ε / x₁) < min (tStar a m) T :=
    lt_of_lt_of_le hθ_lt_θ₀ (min_le_right _ _)
  have hθ_T : Real.arctan (ε / x₁) < T := lt_of_lt_of_le hθ_lt_min (min_le_right _ _)
  refine ⟨vec2_mem_polarSector_of_pos hx₁_pos hε.1 hθ_T, ?_⟩
  let θ := Real.arctan (ε / x₁)
  let y := upsilon a m θ
  have hy_pos : 0 < y := upsilon_pos ha0 ha1 hm_adm ⟨hθ_pos, hθ_T.trans_le hT_le⟩
  have hθ_mem : θ ∈ Ioc 0 θ₁ := ⟨hθ_pos, hθ_lt_θ₀.le.trans (min_le_left _ _)⟩
  have hy_pow_lt : y ^ (2 * a) < m / 2 := hθ₁ hθ_mem
  have hmul_psi : y ^ (2 * (a - 1)) * psi a m y = m + y ^ (2 * (a - 1)) - y ^ (2 * a) := by
    rw [psi_def]
    have h1 : y ^ (2 * (a - 1)) * (1 + m * y ^ (2 * (1 - a)) - y ^ 2) =
        y ^ (2 * (a - 1)) + m * (y ^ (2 * (a - 1)) * y ^ (2 * (1 - a))) -
          y ^ (2 * (a - 1)) * y ^ 2 := by ring
    rw [h1, ← Real.rpow_add hy_pos, show 2 * (a - 1) + 2 * (1 - a) = 0 by ring, Real.rpow_zero,
      mul_one, ← Real.rpow_natCast y 2, ← Real.rpow_add hy_pos,
      show 2 * (a - 1) + ((2 : ℕ) : ℝ) = 2 * a by push_cast; ring]
    ring
  have hsq_eq : y ^ (a - 1) * Real.sqrt (psi a m y) =
      Real.sqrt (y ^ (2 * (a - 1)) * psi a m y) := by
    rw [← Real.sqrt_sq (Real.rpow_nonneg hy_pos.le _), ← Real.sqrt_mul (sq_nonneg _),
      ← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le,
      show (a - 1) * ((2 : ℕ) : ℝ) = 2 * (a - 1) by push_cast; ring]
  have hrad_ge : m / 2 ≤ y ^ (2 * (a - 1)) * psi a m y := by
    rw [hmul_psi]
    linarith [Real.rpow_nonneg hy_pos.le (2 * (a - 1))]
  have hterm_ge : a * Real.sqrt (m / 2) ≤ a * y ^ (a - 1) * Real.sqrt (psi a m y) := by
    rw [mul_assoc, hsq_eq]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad_ge) ha0.le
  have hge_base := fderiv_implicitConeSol_snd_ge ha0 ha1 hm_adm hT.2.le hT_le hx₁_pos hε.1 hθ_lt_min
  have hr_ge : r_min ≤ Real.sqrt (x₁ ^ 2 + ε ^ 2) ^ (a - 2) := r_rpow_ge_base hx₁_half hε1
  have hr_pos : 0 < Real.sqrt (x₁ ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hC_pos : 0 < C := div_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.rpow_pos_of_pos ha0 _)
  calc c₀ = C * r_min * (1 / 2) * (a * Real.sqrt (m / 2)) := rfl
    _ ≤ C * Real.sqrt (x₁ ^ 2 + ε ^ 2) ^ (a - 2) * x₁ *
          (a * y ^ (a - 1) * Real.sqrt (psi a m y)) := by
          have h1 : C * r_min * (1 / 2) ≤ C * Real.sqrt (x₁ ^ 2 + ε ^ 2) ^ (a - 2) * x₁ := by
            gcongr; exact hx₁_half.1
          exact mul_le_mul h1 hterm_ge (by positivity)
            (mul_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg hr_pos.le _)) hx₁_pos.le)
    _ ≤ fderiv ℝ (implicitConeSol a m T) (vec2 x₁ ε) (vec2 0 1) := hge_base

private lemma sector_box_mem {a m T δ ε : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m)
    (hT : T ∈ Ioo 0 (2 * Real.pi)) (hT_le : T ≤ 2 * tStar a m)
    (hδ : δ ∈ Ioo 0 (min (1 / 2) (min (T / 4) ((2 * Real.pi - T) / 4))))
    (hε : 0 < ε) :
    ∀ x₁ ∈ Icc (1 - δ) (1 + δ), ∀ x₂ ∈ Icc ε δ,
      vec2 x₁ x₂ ∈ polarSector 0 T ∧
        ContDiffAt ℝ 2 (implicitConeSol a m T) (vec2 x₁ x₂) ∧
        0 < implicitConeSol a m T (vec2 x₁ x₂) ∧
        Δ (implicitConeSol a m T) (vec2 x₁ x₂) =
          (2 * (a - 1) / a) * implicitConeSol a m T (vec2 x₁ x₂) ^ (2 * (a - 1) / a - 1) := by
  intro x₁ hx₁ x₂ hx₂
  have hδ_half : δ < 1 / 2 := lt_of_lt_of_le hδ.2 (min_le_left _ _)
  have hδ_T : δ < T / 4 := lt_of_lt_of_le hδ.2 ((min_le_right _ _).trans (min_le_left _ _))
  have hx₁_pos : 0 < x₁ := by linarith [hx₁.1]
  have hx₂_pos : 0 < x₂ := hε.trans_le hx₂.1
  have hθ_T : Real.arctan (x₂ / x₁) < T := by
    have h1 : Real.arctan (x₂ / x₁) ≤ x₂ / x₁ :=
      Real.arctan_le_self (div_nonneg hx₂_pos.le hx₁_pos.le)
    have h2 : x₂ / x₁ ≤ 2 * δ := by
      rw [div_le_iff₀ hx₁_pos]; nlinarith [hx₁.1, hx₂.2, hδ_half, hδ.1]
    linarith [hT.1]
  have hmem : vec2 x₁ x₂ ∈ polarSector 0 T :=
    vec2_mem_polarSector_of_pos hx₁_pos hx₂_pos hθ_T
  refine ⟨hmem, ?_, ?_, ?_⟩
  · exact (contDiffOn_implicitConeSol ha ha1 hm hT.2.le hT_le).contDiffAt
      ((isOpen_polarSector 0 T).mem_nhds hmem)
  · have hpos := pos_set_implicitConeSol ha ha1 hm hT.2.le hT_le
    rw [← Set.ext_iff.mp hpos (vec2 x₁ x₂)] at hmem
    exact hmem
  · exact laplacian_implicitConeSol ha ha1 hm hT.2.le hT_le hmem

private lemma implicitConeSol_eqOn_neg_of_mem_tsupport {a m T δ : ℝ}
    (hT : T ∈ Ioo 0 (2 * Real.pi))
    (hδ : δ ∈ Ioo 0 (min (1 / 2) (min (T / 4) ((2 * Real.pi - T) / 4))))
    {x : EuclideanSpace ℝ (Fin 2)} (hx0 : x 0 ∈ Ioo (1 - δ) (1 + δ))
    (hx1 : x 1 ∈ Ioo (-δ) 0) :
    implicitConeSol a m T =ᶠ[𝓝 x] 0 := by
  have hδ_half : δ < 1 / 2 := lt_of_lt_of_le hδ.2 (min_le_left _ _)
  have hδ_2pi : δ < (2 * Real.pi - T) / 4 :=
    lt_of_lt_of_le hδ.2 ((min_le_right _ _).trans (min_le_right _ _))
  have hx_fst : 0 < x 0 := by linarith [hx0.1]
  let W0 : Set (EuclideanSpace ℝ (Fin 2)) := {y | 0 < y 0}
  let W1 : Set (EuclideanSpace ℝ (Fin 2)) := {y | y 1 < 0}
  let W2 : Set (EuclideanSpace ℝ (Fin 2)) :=
    {y | T < Real.arctan (y 1 / y 0) + 2 * Real.pi}
  have h1 : IsOpen W0 :=
    isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h2 : IsOpen W1 :=
    isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const
  have hcont : ContinuousOn (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Real.arctan (y 1 / y 0) + 2 * Real.pi) W0 :=
    (Real.continuous_arctan.continuousOn.comp
      ((EuclideanSpace.proj (1 : Fin 2)).continuous.continuousOn.div
        (EuclideanSpace.proj (0 : Fin 2)).continuous.continuousOn fun _ hy ↦
        (mem_ofPred_eq.mp hy).ne')
      (mapsTo_univ _ _)).add continuousOn_const
  have hW_open : IsOpen ((W0 ∩ W2) ∩ W1) := by
    have hpre : W0 ∩ (fun y : EuclideanSpace ℝ (Fin 2) ↦
        Real.arctan (y 1 / y 0) + 2 * Real.pi) ⁻¹' Ioi T = W0 ∩ W2 := rfl
    exact (hpre ▸ hcont.isOpen_inter_preimage h1 isOpen_Ioi).inter h2
  have hneg_lt : -(x 1) / x 0 < 2 * δ := by
    rw [div_lt_iff₀ hx_fst]
    nlinarith [hx0.1, hx1.1, hδ_half, hδ.1]
  have harctan_gt : T < Real.arctan (x 1 / x 0) + 2 * Real.pi := by
    have hle1 : Real.arctan (-(x 1) / x 0) ≤ -(x 1) / x 0 :=
      Real.arctan_le_self (div_nonneg (neg_nonneg.mpr hx1.2.le) hx_fst.le)
    have hneg_eq : x 1 / x 0 = -(-(x 1) / x 0) := by ring
    rw [hneg_eq, Real.arctan_neg]
    linarith [hδ_2pi, hle1, hneg_lt, hT.2]
  have hxW : x ∈ (W0 ∩ W2) ∩ W1 := ⟨⟨hx_fst, harctan_gt⟩, hx1.2⟩
  filter_upwards [hW_open.mem_nhds hxW] with y ⟨⟨hy0, hy_gt⟩, hy1⟩
  refine implicitConeSol_eq_zero_of_not_mem fun hmem ↦ ?_
  rcases mem_polarSector.mp hmem with ⟨r, hr, θ, hθ, hpol⟩
  have hsec1 : sectorAngle y = Real.arctan (y 1 / y 0) + 2 * Real.pi := by
    simpa [vec2_eta] using sectorAngle_vec2_of_pos_fst_neg_snd hy0 hy1
  have hsec2 : sectorAngle y = θ := by
    rw [hpol]
    exact sectorAngle_polarPoint hr ⟨hθ.1.le, hθ.2.trans_le hT.2.le⟩
  linarith [hsec1, hsec2, hθ.2, show T < Real.arctan (y 1 / y 0) + 2 * Real.pi from hy_gt]

private lemma exists_boundary_integral_lower {a m T : ℝ}
    (ha : a ∈ Ioo 0 1 ∨ (1 < a ∧ 0 < m))
    (hT : T ∈ Ioo 0 (2 * Real.pi)) (hT_le : T ≤ 2 * tStar a m)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hΩ : vec2 1 0 ∈ Ω) :
    ∃ δ : ℝ, ∃ hδ : δ ∈ Ioo 0 (min (1 / 2) (min (T / 4) ((2 * Real.pi - T) / 4))),
      ∃ hsub : (∀ x : EuclideanSpace ℝ (Fin 2),
        x 0 ∈ Icc (1 - δ) (1 + δ) → x 1 ∈ Icc (-δ) δ → x ∈ Ω),
      ∃ ε_lim > 0, ∃ L > 0, ∀ ε ∈ Ioo 0 ε_lim,
        L ≤ ∫ x₁ in (1 - δ)..(1 + δ),
          fderiv ℝ (implicitConeSol a m T) (vec2 x₁ ε) (vec2 0 1) *
            (prodBump Ω δ hδ.1 hsub : EuclideanSpace ℝ (Fin 2) → ℝ) (vec2 x₁ ε) := by
  have ha0 : 0 < a := by rcases ha with h | h <;> linarith [h.1]
  have ha1 : a ≠ 1 := by rcases ha with h | h <;> [exact h.2.ne; exact h.1.ne']
  have hm : 1 < a → 0 ≤ m := fun h1 ↦ by
    rcases ha with h | h
    · exact absurd h1 h.2.not_gt
    · exact h.2.le
  have hδ₀ : 0 < min (1 / 2) (min (T / 4) ((2 * Real.pi - T) / 4)) :=
    lt_min (by norm_num) (lt_min (by linarith [hT.1]) (by linarith [hT.2]))
  obtain ⟨δ, hδ, hsub⟩ := exists_rect_subset_opens hΩ hδ₀
  have hδ_12 : δ ∈ Ioo 0 (1 / 2) := ⟨hδ.1, lt_of_lt_of_le hδ.2 (min_le_left _ _)⟩
  have hI₀ : 0 < ∫ x₁ in (1 - δ)..(1 + δ), (bumpFst δ hδ.1) x₁ := integral_bumpFst_pos hδ.1
  have hlow_unif : ∃ ε₀ > 0, ∃ c₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ x₁ ∈ Icc (1 - δ) (1 + δ),
      c₀ ≤ fderiv ℝ (implicitConeSol a m T) (vec2 x₁ ε) (vec2 0 1) := by
    rcases ha with ha01 | ⟨ha1', hm_pos⟩
    · obtain ⟨ε₀, hε₀, c₀, hc₀, hlow⟩ := exists_unif_lower_lt_one ha01 hδ_12 hT hT_le
      refine ⟨min ε₀ 1, lt_min hε₀ zero_lt_one, c₀, hc₀, fun ε hε x₁ hx₁ ↦ ?_⟩
      have hpow : 1 ≤ ε ^ (a - 1) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε.1
          (hε.2.trans_le (min_le_right _ _)).le (by linarith [ha01.2])
      have hge := (hlow ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩ x₁ hx₁).2
      linarith [show c₀ ≤ c₀ * ε ^ (a - 1) by nlinarith]
    · obtain ⟨ε₀, hε₀, c₀, hc₀, hlow⟩ := exists_unif_lower_one_lt ha1' hm_pos hδ_12 hT hT_le
      exact ⟨ε₀, hε₀, c₀, hc₀, fun ε hε x₁ hx₁ ↦ (hlow ε hε x₁ hx₁).2⟩
  obtain ⟨ε₀, hε₀, c₀, hc₀, hlow⟩ := hlow_unif
  let φ := prodBump Ω δ hδ.1 hsub
  let ε_lim : ℝ := min ε₀ (δ / 4)
  have hε_lim : 0 < ε_lim := lt_min hε₀ (by linarith [hδ.1])
  refine ⟨δ, hδ, hsub, ε_lim, hε_lim, c₀ * ∫ x₁ in (1 - δ)..(1 + δ), (bumpFst δ hδ.1) x₁,
    mul_pos hc₀ hI₀, fun ε hε ↦ ?_⟩
  have hε_δ : ε ∈ Icc 0 (δ / 4) := ⟨hε.1.le, (hε.2.trans_le (min_le_right _ _)).le⟩
  have hε_box : ε ∈ Icc ε δ := ⟨le_rfl, by linarith [hε_δ.2, hδ.1]⟩
  have hint_lo : IntervalIntegrable (fun x₁ ↦ c₀ * (bumpFst δ hδ.1) x₁) volume
      (1 - δ) (1 + δ) :=
    (continuous_const.mul (bumpFst δ hδ.1).continuous).intervalIntegrable _ _
  have hfd_cont : ContinuousOn
      (fun x₁ ↦ fderiv ℝ (implicitConeSol a m T) (vec2 x₁ ε) (vec2 0 1)) (Icc (1 - δ) (1 + δ)) := by
    intro x₁ hx₁
    have hcd := (sector_box_mem ha0 ha1 hm hT hT_le hδ hε.1 x₁ hx₁ ε hε_box).2.1
    have hca : ContinuousAt
        (fun y ↦ fderiv ℝ (implicitConeSol a m T) y (vec2 0 1)) (vec2 x₁ ε) :=
      ((hcd.fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply continuousAt_const)
    have hvec : Continuous (fun s : ℝ ↦ vec2 s ε) :=
      continuous_vec2.comp (continuous_id.prodMk continuous_const)
    have htot : ContinuousAt
        (fun s ↦ fderiv ℝ (implicitConeSol a m T) (vec2 s ε) (vec2 0 1)) x₁ :=
      ContinuousAt.comp (f := fun s : ℝ ↦ vec2 s ε) hca (hvec.continuousAt (x := x₁))
    exact htot.continuousWithinAt
  have hφ_cont : Continuous (fun x₁ ↦ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (vec2 x₁ ε)) :=
    φ.continuous.comp (continuous_vec2.comp (continuous_id.prodMk continuous_const))
  have hint_hi : IntervalIntegrable
      (fun x₁ ↦ fderiv ℝ (implicitConeSol a m T) (vec2 x₁ ε) (vec2 0 1) *
        (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (vec2 x₁ ε))
      volume (1 - δ) (1 + δ) :=
    (hfd_cont.mul hφ_cont.continuousOn).intervalIntegrable_of_Icc (by linarith [hδ.1])
  calc c₀ * ∫ x₁ in (1 - δ)..(1 + δ), (bumpFst δ hδ.1) x₁
      = ∫ x₁ in (1 - δ)..(1 + δ), c₀ * (bumpFst δ hδ.1) x₁ := by
          rw [intervalIntegral.integral_const_mul]
    _ ≤ ∫ x₁ in (1 - δ)..(1 + δ),
          fderiv ℝ (implicitConeSol a m T) (vec2 x₁ ε) (vec2 0 1) *
            (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (vec2 x₁ ε) := by
          refine intervalIntegral.integral_mono_on (by linarith [hδ.1]) hint_lo hint_hi
            fun x₁ hx₁ ↦ ?_
          rw [prodBump_slice_eq Ω δ hδ.1 hsub hε_δ]
          exact mul_le_mul_of_nonneg_right
            (hlow ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩ x₁ hx₁) (bumpFst δ hδ.1).nonneg

/-- **Main Theorem of Section 9 — Distributional Solutions**:
for `a ∈ (0, 1)` or `a > 1` with `m > 0`, and `T ∈ (0, 2π)` with `T ≤ 2 t_*(a, m)`, the implicit
cone profile `implicitConeSol a m T` extended by zero outside `polarSector 0 T` is **not** a
distributional solution (`IsDistributionalAltPhillipsSolOn`) on any open set `Ω` containing
`(1, 0)`. -/
theorem not_isDistributionalAltPhillipsSolOn_implicitConeSol {a m T : ℝ}
    (ha : a ∈ Ioo 0 1 ∨ (1 < a ∧ 0 < m))
    (hT : T ∈ Ioo 0 (2 * Real.pi)) (hT_le : T ≤ 2 * tStar a m)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hΩ : vec2 1 0 ∈ Ω) :
    ¬ IsDistributionalAltPhillipsSolOn (2 * (a - 1) / a) (implicitConeSol a m T) Ω := by
  intro hd
  have ha0 : 0 < a := by rcases ha with h | h <;> linarith [h.1]
  have ha1 : a ≠ 1 := by rcases ha with h | h <;> [exact h.2.ne; exact h.1.ne']
  have hm : 1 < a → 0 ≤ m := fun h1 ↦ by
    rcases ha with h | h
    · exact absurd h1 h.2.not_gt
    · exact h.2.le
  obtain ⟨δ, hδ, hsub, ε_lim, hε_lim, L, hL_pos, hL_le⟩ :=
    exists_boundary_integral_lower ha hT hT_le hΩ
  let γ := 2 * (a - 1) / a
  let u := implicitConeSol a m T
  let φ := prodBump Ω δ hδ.1 hsub
  rw [isDistributionalAltPhillipsSolOn_iff] at hd
  obtain ⟨hu_loc, hrhs, hdist⟩ := hd
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    if 0 < u x then γ * u x ^ (γ - 1) else 0
  let G : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x * u x - f x * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x
  have hΔφu_int : Integrable (fun x ↦ Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x * u x) volume := by
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    have hφ1 : ContDiff ℝ 1 (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) :=
      φ.contDiff.fderiv_right (by simp)
    have hΔφ : ∀ x, Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x =
        ∑ i : Fin 2,
          fderiv ℝ (fun y ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y (b i)) x (b i) :=
      fun x ↦ TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hφ1.differentiable one_ne_zero x)
    have hint : ∀ i : Fin 2, Integrable (fun x ↦
        fderiv ℝ (fun y ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y (b i)) x (b i) * u x)
        volume := fun i ↦ by
      have h := TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hu_loc
        (TestFunction.lineDerivCLM ℝ (b i) φ) (b i)
      rw [TestFunction.coe_lineDerivCLM] at h
      simpa only [TestFunction.lineDeriv_lineDeriv_eq_fderiv_fderiv, smul_eq_mul] using h
    simp_rw [hΔφ, Fin.sum_univ_two, add_mul]
    exact (hint 0).add (hint 1)
  have hfφ_int : Integrable (fun x ↦ f x * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) volume := by
    refine (TestFunction.integrable_smul φ hrhs).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [f, u, γ]; rw [smul_eq_mul, mul_comm]
  have hG_int : Integrable G volume := hΔφu_int.sub hfφ_int
  have hG_zero : ∫ x, G x = 0 := by
    rw [integral_sub hΔφu_int hfφ_int, hdist φ, sub_self]
  have hG_neg : ∀ x : EuclideanSpace ℝ (Fin 2), x 1 < 0 → G x = 0 := by
    intro x hx1
    by_cases hmem : x ∈ tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    · have hts := tsupport_prodBump_subset Ω δ hδ.1 hsub hmem
      have hev := implicitConeSol_eqOn_neg_of_mem_tsupport (a := a) (m := m) hT hδ hts.1
        ⟨hts.2.1, hx1⟩
      have hu0 : u x = 0 := hev.eq_of_nhds
      simp [G, f, hu0]
    · have hev0 : (φ : EuclideanSpace ℝ (Fin 2) → ℝ) =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp hmem
      have hΔ0 : Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 := by
        rw [(laplacian_congr_nhds hev0).eq_of_nhds,
          show (0 : EuclideanSpace ℝ (Fin 2) → ℝ) = fun _ ↦ 0 from rfl, laplacian_const]; rfl
      have hφ0 : (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport hmem
      simp [G, hΔ0, hφ0]
  have hlim_zero : Tendsto (fun ε : ℝ ↦ ∫ x in {x : EuclideanSpace ℝ (Fin 2) | ε < x 1}, G x)
      (𝓝[>] 0) (𝓝 0) := by
    conv_rhs => rw [← hG_zero, integral_eq_setIntegral_pos_coord hG_neg]
    exact tendsto_truncated_setIntegral hG_int
  have hsupp : tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆
      {x | x 0 ∈ Ioo (1 - δ) (1 + δ) ∧ x 1 ∈ Ioo (-δ) δ} :=
    tsupport_prodBump_subset Ω δ hδ.1 hsub
  have hge_pos : ∀ᶠ ε in 𝓝[>] 0,
      L ≤ ∫ x in {x : EuclideanSpace ℝ (Fin 2) | ε < x 1}, G x := by
    filter_upwards [Ioo_mem_nhdsGT hε_lim,
        Ioo_mem_nhdsGT (div_pos hδ.1 (by norm_num : (0 : ℝ) < 4))]
      with ε hε hε_δ4
    have hε_lt_δ : ε < δ := by linarith [hε_δ4.2, hδ.1]
    have hbox := fun x₁ hx₁ x₂ hx₂ ↦
      sector_box_mem (a := a) (m := m) ha0 ha1 hm hT hT_le hδ hε.1 x₁ hx₁ x₂ hx₂
    let B : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Icc (1 - δ) (1 + δ) ∧ x 1 ∈ Icc ε δ}
    let B' : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Icc (1 - δ) (1 + δ) ∧ x 1 ∈ Ioc ε δ}
    have hvan : ∀ x ∈ {x : EuclideanSpace ℝ (Fin 2) | ε < x 1} \ B', G x = 0 := by
      intro x ⟨hxε, hxB⟩
      have hnot : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) := fun hm' ↦ by
        have hs := hsupp hm'
        exact hxB ⟨⟨hs.1.1.le, hs.1.2.le⟩, hxε, hs.2.2.le⟩
      have hev0 : (φ : EuclideanSpace ℝ (Fin 2) → ℝ) =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp hnot
      have hΔ0 : Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 := by
        rw [(laplacian_congr_nhds hev0).eq_of_nhds,
          show (0 : EuclideanSpace ℝ (Fin 2) → ℝ) = fun _ ↦ 0 from rfl, laplacian_const]; rfl
      simp [G, hΔ0, image_eq_zero_of_notMem_tsupport hnot]
    have hB'_sub : B' ⊆ {x | ε < x 1} := fun _ h ↦ h.2.1
    have hm_half : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | ε < x 1} :=
      measurableSet_lt measurable_const (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
    have hB'_ae : (B' : Set (EuclideanSpace ℝ (Fin 2))) =ᵐ[volume] B := by
      symm; refine ae_eq_set.mpr ⟨?_, ?_⟩
      · refine measure_mono_null (fun x ⟨hx, hnx⟩ ↦ ?_) (volume_coord_eq_zero ε)
        change x 1 = ε; by_contra hne
        exact hnx ⟨hx.1, lt_of_le_of_ne hx.2.1 (Ne.symm hne), hx.2.2⟩
      · exact measure_mono_null (fun x ⟨hx, hnx⟩ ↦ (hnx ⟨hx.1, hx.2.1.le, hx.2.2⟩).elim)
          measure_empty
    have hbox_eq : ∫ x in {x : EuclideanSpace ℝ (Fin 2) | ε < x 1}, G x =
        ∫ p in Icc (1 - δ) (1 + δ) ×ˢ Icc ε δ, G (vec2 p.1 p.2) := by
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hm_half hB'_sub hvan,
        setIntegral_congr_set hB'_ae]
      exact setIntegral_box_eq_prod _ _
    have hφ_cd : ContDiff ℝ ∞ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) := φ.contDiff
    have hu_cd_box : ∀ x₁ ∈ Icc (1 - δ) (1 + δ), ∀ x₂ ∈ Icc ε δ,
        ContDiffAt ℝ 2 u (vec2 x₁ x₂) := fun x₁ hx₁ x₂ hx₂ ↦ (hbox x₁ hx₁ x₂ hx₂).2.1
    have hφ_cd_box : ∀ x₁ ∈ Icc (1 - δ) (1 + δ), ∀ x₂ ∈ Icc ε δ,
        ContDiffAt ℝ 2 (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (vec2 x₁ x₂) := fun _ _ _ _ ↦
      (hφ_cd.of_le (by simp)).contDiffAt
    have hIbp_u := rect_ibp_laplacian (by linarith [hδ.1]) hε_lt_δ.le hu_cd_box hφ_cd_box
      (fun x₂ _ ↦ by
        have hn : vec2 (1 - δ) x₂ ∉ tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) := fun hm' ↦ by
          have h0 := (hsupp hm').1; simp at h0
        rw [image_eq_zero_of_notMem_tsupport hn, mul_zero])
      (fun x₂ _ ↦ by
        have hn : vec2 (1 + δ) x₂ ∉ tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) := fun hm' ↦ by
          have h0 := (hsupp hm').1; simp at h0
        rw [image_eq_zero_of_notMem_tsupport hn, mul_zero])
      (fun x₁ _ ↦ by
        have hn : vec2 x₁ δ ∉ tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) := fun hm' ↦ by
          have h1 := (hsupp hm').2; simp at h1
        rw [image_eq_zero_of_notMem_tsupport hn, mul_zero])
    have hIbp_φ := rect_ibp_laplacian (by linarith [hδ.1]) hε_lt_δ.le hφ_cd_box hu_cd_box
      (fun x₂ _ ↦ by
        have hn : vec2 (1 - δ) x₂ ∉ tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) := fun hm' ↦ by
          have h0 := (hsupp hm').1; simp at h0
        rw [fderiv_of_notMem_tsupport ℝ hn]; simp)
      (fun x₂ _ ↦ by
        have hn : vec2 (1 + δ) x₂ ∉ tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) := fun hm' ↦ by
          have h0 := (hsupp hm').1; simp at h0
        rw [fderiv_of_notMem_tsupport ℝ hn]; simp)
      (fun x₁ _ ↦ by
        have hn : vec2 x₁ δ ∉ tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) := fun hm' ↦ by
          have h1 := (hsupp hm').2; simp at h1
        rw [fderiv_of_notMem_tsupport ℝ hn]; simp)
    have hbot_φ : (∫ x₁ in (1 - δ)..(1 + δ),
        fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (vec2 x₁ ε) (vec2 0 1) *
          u (vec2 x₁ ε)) = 0 := by
      have h0 : ∀ x₁,
          fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (vec2 x₁ ε) (vec2 0 1) *
            u (vec2 x₁ ε) = 0 := fun x₁ ↦ by
        have hev_t : (fun t : ℝ ↦ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (vec2 x₁ t)) =ᶠ[𝓝 ε]
            fun _ ↦ (bumpFst δ hδ.1) x₁ := by
          filter_upwards [Ioo_mem_nhds hε_δ4.1 hε_δ4.2] with t ht
          exact prodBump_slice_eq Ω δ hδ.1 hsub ⟨ht.1.le, ht.2.le⟩
        have hd_φ : HasDerivAt (fun t : ℝ ↦ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (vec2 x₁ t))
            (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (vec2 x₁ ε) (vec2 0 1)) ε :=
          (hφ_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt ε
            (hasDerivAt_vec2_snd_local x₁ ε)
        have hd_0 : HasDerivAt (fun t : ℝ ↦ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (vec2 x₁ t)) 0 ε :=
          (hasDerivAt_const ε ((bumpFst δ hδ.1) x₁)).congr_of_eventuallyEq hev_t
        rw [hd_φ.unique hd_0, zero_mul]
      rw [intervalIntegral.integral_congr fun x₁ _ ↦ h0 x₁, intervalIntegral.integral_zero]
    rw [hbot_φ, neg_zero] at hIbp_φ
    have hbox_int_φ : IntegrableOn (fun p : ℝ × ℝ ↦
        ⟪∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (vec2 p.1 p.2), ∇ u (vec2 p.1 p.2)⟫_ℝ +
          Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (vec2 p.1 p.2) * u (vec2 p.1 p.2))
        (Icc (1 - δ) (1 + δ) ×ˢ Icc ε δ) volume := by
      refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) fun p hp ↦ ?_
      have hvp := hφ_cd_box p.1 hp.1 p.2 hp.2
      have hup := hu_cd_box p.1 hp.1 p.2 hp.2
      have hgr1 : ContinuousAt (fun z ↦ ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z) (vec2 p.1 p.2) :=
        ((InnerProductSpace.toDual ℝ _).symm.continuous.continuousAt.comp
          (hvp.fderiv_right (m := 1) (by norm_num)).continuousAt)
      have hgr2 : ContinuousAt (fun z ↦ ∇ u z) (vec2 p.1 p.2) :=
        ((InnerProductSpace.toDual ℝ _).symm.continuous.continuousAt.comp
          (hup.fderiv_right (m := 1) (by norm_num)).continuousAt)
      let b := EuclideanSpace.basisFun (Fin 2) ℝ
      have hlap_cont : ContinuousAt (fun z ↦ Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z)
          (vec2 p.1 p.2) := by
        have hcd2 : ContDiff ℝ 2 (φ : EuclideanSpace ℝ (Fin 2) → ℝ) := hφ_cd.of_le (by simp)
        have hev_Δ : (fun z ↦ Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z) =
            fun z ↦ ∑ i : Fin 2,
              fderiv ℝ (fun y ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y (b i)) z (b i) :=
          funext fun z ↦ TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
            ((hcd2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z)
        rw [hev_Δ]
        simp_rw [Fin.sum_univ_two]
        have hcomp_cont : ∀ i : Fin 2, ContinuousAt (fun z ↦
            fderiv ℝ (fun y ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y (b i)) z (b i))
            (vec2 p.1 p.2) := fun i ↦ by
          have hfd2 : ContDiff ℝ 0 (fun z ↦
              fderiv ℝ (fun y ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y (b i)) z (b i)) :=
            ((hcd2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).fderiv_right
              (m := 0) (by norm_num) |>.clm_apply contDiff_const
          exact hfd2.continuous.continuousAt
        exact (hcomp_cont 0).add (hcomp_cont 1)
      have htot : ContinuousAt (fun q : ℝ × ℝ ↦
          ⟪∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (vec2 q.1 q.2),
            ∇ u (vec2 q.1 q.2)⟫_ℝ +
            Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (vec2 q.1 q.2) * u (vec2 q.1 q.2)) p :=
        ContinuousAt.comp (f := fun q : ℝ × ℝ ↦ vec2 q.1 q.2)
          ((hgr1.inner hgr2).add (hlap_cont.mul hup.continuousAt)) continuous_vec2.continuousAt
      exact htot.continuousWithinAt
    have hbox_int_u : IntegrableOn (fun p : ℝ × ℝ ↦
        ⟪∇ u (vec2 p.1 p.2), ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (vec2 p.1 p.2)⟫_ℝ +
          Δ u (vec2 p.1 p.2) * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (vec2 p.1 p.2))
        (Icc (1 - δ) (1 + δ) ×ˢ Icc ε δ) volume := by
      refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) fun p hp ↦ ?_
      have hup := hu_cd_box p.1 hp.1 p.2 hp.2
      have hvp := hφ_cd_box p.1 hp.1 p.2 hp.2
      have hgr1 : ContinuousAt (fun z ↦ ∇ u z) (vec2 p.1 p.2) :=
        ((InnerProductSpace.toDual ℝ _).symm.continuous.continuousAt.comp
          (hup.fderiv_right (m := 1) (by norm_num)).continuousAt)
      have hgr2 : ContinuousAt (fun z ↦ ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z) (vec2 p.1 p.2) :=
        ((InnerProductSpace.toDual ℝ _).symm.continuous.continuousAt.comp
          (hvp.fderiv_right (m := 1) (by norm_num)).continuousAt)
      have hΔu_ev : (fun z ↦ Δ u z) =ᶠ[𝓝 (vec2 p.1 p.2)] fun z ↦ γ * u z ^ (γ - 1) := by
        have hmem := (hbox p.1 hp.1 p.2 hp.2).1
        filter_upwards [(isOpen_polarSector 0 T).mem_nhds hmem] with z hz
        exact laplacian_implicitConeSol ha0 ha1 hm hT.2.le hT_le hz
      have hΔu_cont : ContinuousAt (fun z ↦ Δ u z) (vec2 p.1 p.2) :=
        (((Real.continuousAt_rpow_const (u (vec2 p.1 p.2)) (γ - 1)
          (Or.inl (hbox p.1 hp.1 p.2 hp.2).2.2.1.ne')).comp
          hup.continuousAt).const_mul γ).congr hΔu_ev.symm
      have htot : ContinuousAt (fun q : ℝ × ℝ ↦
          ⟪∇ u (vec2 q.1 q.2), ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (vec2 q.1 q.2)⟫_ℝ +
            Δ u (vec2 q.1 q.2) * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (vec2 q.1 q.2)) p :=
        ContinuousAt.comp (f := fun q : ℝ × ℝ ↦ vec2 q.1 q.2)
          ((hgr1.inner hgr2).add (hΔu_cont.mul hvp.continuousAt)) continuous_vec2.continuousAt
      exact htot.continuousWithinAt
    have hG_eq : EqOn (fun p : ℝ × ℝ ↦ G (vec2 p.1 p.2))
        (fun p : ℝ × ℝ ↦
          (⟪∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (vec2 p.1 p.2), ∇ u (vec2 p.1 p.2)⟫_ℝ +
            Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (vec2 p.1 p.2) * u (vec2 p.1 p.2)) -
          (⟪∇ u (vec2 p.1 p.2), ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (vec2 p.1 p.2)⟫_ℝ +
            Δ u (vec2 p.1 p.2) * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (vec2 p.1 p.2)))
        (Icc (1 - δ) (1 + δ) ×ˢ Icc ε δ) := by
      intro p hp
      have hpt := hbox p.1 hp.1 p.2 hp.2
      dsimp only [G, f]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hpt.2.2.1 h, ← hpt.2.2.2,
        real_inner_comm (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (vec2 p.1 p.2)) (∇ u (vec2 p.1 p.2))]
      ring
    rw [hbox_eq, setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) hG_eq,
      MeasureTheory.integral_sub hbox_int_φ.integrable hbox_int_u.integrable,
      hIbp_φ, hIbp_u, zero_sub, neg_neg]
    exact hL_le ε hε
  linarith [ge_of_tendsto hlim_zero hge_pos, hL_pos]

/-- **Main Theorem of Section 9 — Weak Solutions**:
for `a ∈ (0, 1)` or `a > 1` with `m > 0`, and `T ∈ (0, 2π)` with `T ≤ 2 t_*(a, m)`, the implicit
cone profile `implicitConeSol a m T` extended by zero outside `polarSector 0 T` is **not** a weak
solution (`IsWeakAltPhillipsSolOn`) on any open set `Ω` containing `(1, 0)`. -/
theorem not_isWeakAltPhillipsSolOn_implicitConeSol {a m T : ℝ}
    (ha : a ∈ Ioo 0 1 ∨ (1 < a ∧ 0 < m))
    (hT : T ∈ Ioo 0 (2 * Real.pi)) (hT_le : T ≤ 2 * tStar a m)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hΩ : vec2 1 0 ∈ Ω) :
    ¬ IsWeakAltPhillipsSolOn (2 * (a - 1) / a) (implicitConeSol a m T) Ω :=
  fun hw ↦ not_isDistributionalAltPhillipsSolOn_implicitConeSol ha hT hT_le hΩ
    hw.isDistributionalAltPhillipsSolOn

end Papers.arxiv_2203_11663
