/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning-An Lai, Nico Michele Schiavone,
   "Lifespan estimates for the compressible Euler equations with damping via Orlicz spaces
   techniques", arXiv:2211.11377v1, https://arxiv.org/abs/2211.11377, DOI:
   https://doi.org/10.1007/s00028-023-00918-7. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
public import PaperLib.Analysis.Wave.HelmholtzEigenfunction

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Yordanov–Zhang Exponential Test Functions for Damped Compressible Euler

Formalization of the radial Helmholtz test function $\phi$ and the damped test function
$\psi(t, x) = e^{-t} \phi(x)$ from Subsection 5.1 of Ning-An Lai and Nico Michele Schiavone,
*Lifespan estimates for the compressible Euler equations with damping via Orlicz spaces techniques*
(`arXiv:2211.11377v1`, `20221121_LaiSchiavone.tex`, lines 1789–1960).

## Main declarations

* `Papers.arxiv_2211_11377.yzTestPhi` and API (`_def`, `_apply`, `_dim_zero`, `_zero`, `_pos`,
  `one_le_yzTestPhi`, `contDiff_yzTestPhi`, `laplacian_yzTestPhi`, `yzTestPhi_dim_one`,
  `yzTestPhi_comp_linearIsometryEquiv`, `yzTestPhi_mono_norm`, `yzTestPhi_eq_besselI`,
  `yzTestPhi_approx`).
* `Papers.arxiv_2211_11377.yzTestPsi` and API (`_def`, `_apply`, `_pos`, `contDiff_yzTestPsi`,
  `hasDerivAt_yzTestPsi_time`, `laplacian_yzTestPsi`, `fderiv_fderiv_yzTestPsi_eq`,
  `trace_outer_hessian_yzTestPsi_eq`, `trace_outer_hessian_yzTestPsi_nonneg`).
* `Papers.arxiv_2211_11377.yzTestPsi_le_japaneseBracket`, `yzTestPsi_le_japaneseBracket_one`,
  `Papers.arxiv_2211_11377.integral_ball_yzTestPsi_rpow_approx`,
  `integral_ball_yzTestPsi_rpow_approx_one`, `not_integral_ball_yzTestPsi_rpow_zero_le`.

## Source correspondence

* `\label{def:phi}` (`1794–1820, 1829–1833`): `yzTestPhi`, `yzTestPhi_def`, `yzTestPhi_apply`,
  `yzTestPhi_pos`, `yzTestPhi_zero`, `contDiff_yzTestPhi`, `laplacian_yzTestPhi`,
  `yzTestPhi_dim_one`, `yzTestPhi_comp_linearIsometryEquiv`, `yzTestPhi_mono_norm`,
  `yzTestPhi_eq_besselI`.
* `\label{testpro}` (`1824–1827`): `yzTestPhi_approx`.
* Time-weighted & Hessian (`1837–1841, 1926–1951`): `yzTestPsi`, `yzTestPsi_def`,
  `yzTestPsi_apply`, `yzTestPsi_pos`, `contDiff_yzTestPsi`, `hasDerivAt_yzTestPsi_time`,
  `laplacian_yzTestPsi`, `fderiv_fderiv_yzTestPsi_eq`, `trace_outer_hessian_yzTestPsi_eq`,
  `trace_outer_hessian_yzTestPsi_nonneg`.
* `\label{est:psi}` (`1843–1846`): `yzTestPsi_le_japaneseBracket`,
  `yzTestPsi_le_japaneseBracket_one`.
* `\label{est:intpsi}` (`1847–1882`): `integral_ball_yzTestPsi_rpow_approx`,
  `integral_ball_yzTestPsi_rpow_approx_one`, `not_integral_ball_yzTestPsi_rpow_zero_le`.

## Formalization Notes

* `\eqref{est:intpsi}` (`lines 1847–1850`) claims the two-sided ball $L^b$ estimate for
  $b \in [0, 2]$, including $b = 0$. At $b = 0$, $\psi(t, x)^0 = 1$ integrates over
  $\{|x| \le 1 + t\}$ to $\omega_n (1 + t)^n$, which grows strictly faster than
  $\langle t \rangle^{n - 1}$ as $t \to +\infty$ for every $n \ge 1$
  (`not_integral_ball_yzTestPsi_rpow_zero_le`). Excluding $b = 0$, the estimate holds sharply for
  every $b > 0$ (in particular $0 < b \le 2$, covering $b = 2 - \alpha$ with $\alpha \in (0, 2)$).
-/

@[expose] public section

noncomputable section

open InnerProductSpace Laplacian MeasureTheory Metric Real Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2211_11377

/-! ### 1. Spatial Yordanov–Zhang test function `φ` -/

section SpatialPhi

/-- The Yordanov–Zhang test function `φ(x)` on `ℝ^n`: the normalized unit-sphere average
`TauCeti.sphericalHelmholtz n x` (equal to `cosh (x 0)` for `n = 1` and `0` for `n = 0`). -/
def yzTestPhi (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ := TauCeti.sphericalHelmholtz n x

/-- Function-level unfolding of `yzTestPhi` to `TauCeti.sphericalHelmholtz`. -/
theorem yzTestPhi_def (n : ℕ) : yzTestPhi n = TauCeti.sphericalHelmholtz n := rfl

/-- Pointwise unfolding of `yzTestPhi` to `TauCeti.sphericalHelmholtz`. -/
theorem yzTestPhi_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    yzTestPhi n x = TauCeti.sphericalHelmholtz n x := rfl

/-- In dimension `0`, `yzTestPhi` vanishes identically. -/
@[simp, grind =]
theorem yzTestPhi_dim_zero (x : EuclideanSpace ℝ (Fin 0)) : yzTestPhi 0 x = 0 :=
  TauCeti.sphericalHelmholtz_dim_zero x

/-- At the origin in positive dimension `n ≥ 1`, `yzTestPhi n 0 = 1`. -/
@[simp, grind =]
theorem yzTestPhi_zero {n : ℕ} (hn : 0 < n) : yzTestPhi n 0 = 1 :=
  TauCeti.sphericalHelmholtz_zero hn

/-- Positivity of `yzTestPhi n x` for `n ≥ 1`. -/
theorem yzTestPhi_pos {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) : 0 < yzTestPhi n x :=
  TauCeti.sphericalHelmholtz_pos hn x

/-- Sharp global lower bound `1 ≤ yzTestPhi n x` for `n ≥ 1`. -/
theorem one_le_yzTestPhi {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) : 1 ≤ yzTestPhi n x :=
  TauCeti.one_le_sphericalHelmholtz hn x

/-- Smoothness (`C^∞`) of `yzTestPhi n` on `ℝ^n`. -/
theorem contDiff_yzTestPhi (n : ℕ) : ContDiff ℝ ⊤ (yzTestPhi n) :=
  TauCeti.contDiff_sphericalHelmholtz n

/-- Modified Helmholtz eigenfunction identity `Δ (yzTestPhi n) = yzTestPhi n`. -/
theorem laplacian_yzTestPhi (n : ℕ) : Δ (yzTestPhi n) = yzTestPhi n :=
  funext (TauCeti.laplacian_sphericalHelmholtz n)

/-- One-dimensional explicit formula `yzTestPhi 1 x = Real.cosh (x 0)`. -/
theorem yzTestPhi_dim_one (x : EuclideanSpace ℝ (Fin 1)) : yzTestPhi 1 x = Real.cosh (x 0) :=
  TauCeti.sphericalHelmholtz_dim_one x

/-- Orthogonal invariance of `yzTestPhi n`: `φ(T x) = φ(x)` for every linear isometry `T`. -/
theorem yzTestPhi_comp_linearIsometryEquiv {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : yzTestPhi n (T x) = yzTestPhi n x :=
  TauCeti.sphericalHelmholtz_comp_linearIsometryEquiv T x

private lemma intervalIntegrable_polarSlice_weight {n : ℕ} (hn : 2 ≤ n) (r : ℝ) :
    IntervalIntegrable
      (fun t : ℝ ↦ Real.exp (r * t) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) volume 0 1 := by
  set m : ℝ := ((n : ℝ) - 3) / 2; have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h0 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
    (by dsimp [m]; linarith : -1 < m)).comp_sub_left 1
  norm_num at h0
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (r * t) * (1 + t) ^ m) (uIcc 0 1) :=
    (Continuous.continuousOn (by fun_prop)).mul <| ContinuousOn.rpow_const
      (Continuous.continuousOn (by fun_prop)) fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht; left; linarith [ht.1]
  refine (h0.symm.continuousOn_mul hcont).congr_ae <|
    (ae_restrict_iff' measurableSet_uIoc).mpr <| ae_of_all _ fun t ht ↦ ?_
  rw [uIoc_of_le zero_le_one] at ht; dsimp only
  rw [show (1 - t ^ 2 : ℝ) = (1 + t) * (1 - t) by ring,
    Real.mul_rpow (by linarith [ht.1]) (by linarith [ht.2])]; ring

private lemma polarSlice_integral_eq_cosh {n : ℕ} (hn : 2 ≤ n) (r : ℝ) :
    ∫ t in (-1 : ℝ)..1, Real.exp (r * t) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) =
      2 * ∫ t in (0 : ℝ)..1, Real.cosh (r * t) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) := by
  let g (s t : ℝ) : ℝ := Real.exp (s * t) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)
  have hpos := intervalIntegrable_polarSlice_weight hn r
  have hneg := intervalIntegrable_polarSlice_weight hn (-r)
  have hL : IntervalIntegrable (g r) volume (-1) 0 := by
    have h := (IntervalIntegrable.iff_comp_neg).mp hneg; rw [neg_zero] at h
    exact h.symm.congr_ae <| ae_of_all _ fun t ↦ by simp [g, mul_neg]
  have hsym : ∫ t in (-1 : ℝ)..0, g r t = ∫ t in (0 : ℝ)..1, g (-r) t := by
    have h := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) (g r)).symm
    rw [neg_zero] at h
    exact h.trans (intervalIntegral.integral_congr fun t _ ↦ by simp [g, mul_neg])
  rw [← intervalIntegral.integral_add_adjacent_intervals hL hpos, hsym,
    ← intervalIntegral.integral_add hneg hpos, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t _ ↦ by simp only [Real.cosh_eq, neg_mul]; ring

/-- Radial monotonicity of `yzTestPhi`: `‖x‖ ≤ ‖y‖` implies `yzTestPhi n x ≤ yzTestPhi n y`. -/
theorem yzTestPhi_mono_norm {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} (hxy : ‖x‖ ≤ ‖y‖) :
    yzTestPhi n x ≤ yzTestPhi n y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn2
  · have hnorm (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ = |z 0| := by
      rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
    rw [yzTestPhi_dim_one, yzTestPhi_dim_one, Real.cosh_le_cosh]; simpa [hnorm] using hxy
  · rw [yzTestPhi_apply, yzTestPhi_apply, TauCeti.sphericalHelmholtz_eq_polarSlice_integral hn2 x,
      TauCeti.sphericalHelmholtz_eq_polarSlice_integral hn2 y,
      polarSlice_integral_eq_cosh hn2 ‖x‖, polarSlice_integral_eq_cosh hn2 ‖y‖]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ zero_le_two) (by positivity)
    have hadd (r : ℝ) : IntervalIntegrable
        (fun t : ℝ ↦ Real.cosh (r * t) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) volume 0 1 :=
      (((intervalIntegrable_polarSlice_weight hn2 r).add
        (intervalIntegrable_polarSlice_weight hn2 (-r))).const_mul (2 : ℝ)⁻¹).congr_ae <|
        ae_of_all _ fun t ↦ by dsimp only; rw [Real.cosh_eq, neg_mul]; ring
    refine intervalIntegral.integral_mono_on zero_le_one (hadd ‖x‖) (hadd ‖y‖) fun t ht ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)
    rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg (norm_nonneg x) ht.1),
      abs_of_nonneg (mul_nonneg (norm_nonneg y) ht.1)]
    exact mul_le_mul_of_nonneg_right hxy ht.1

/-- Closed Bessel-function representation of `yzTestPhi` for `n ≥ 2` and `x ≠ 0`:
`φ(x) = (2π)^{n/2} / (n ω_n) * |x|^{1 - n/2} * I_{n/2 - 1}(|x|)`. -/
theorem yzTestPhi_eq_besselI {n : ℕ} (hn : 2 ≤ n) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    yzTestPhi n x =
      (2 * Real.pi) ^ ((n : ℝ) / 2) /
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ) *
        ‖x‖ ^ (1 - (n : ℝ) / 2) * Real.besselI ((n : ℝ) / 2 - 1) ‖x‖ := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hSn1 : (volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))).toSphere.real Set.univ =
      2 * Real.pi ^ (((n : ℝ) - 1) / 2) / Real.Gamma (((n : ℝ) - 1) / 2) := by
    rw [measureReal_def, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, ENNReal.toReal_ofReal (div_nonneg
        (mul_nonneg zero_le_two (Real.rpow_nonneg Real.pi_pos.le _))
        (Real.Gamma_pos_of_pos (by linarith)).le)]
  have hneg : ∫ s in (-1 : ℝ)..1,
        Real.exp (-‖x‖ * s) * (1 - s ^ 2) ^ (((n : ℝ) / 2 - 1) - 1 / 2) =
      ∫ t in (-1 : ℝ)..1, Real.exp (‖x‖ * t) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) := by
    have h := (intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
      (fun t : ℝ ↦ Real.exp (‖x‖ * t) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2))).symm
    rw [neg_neg] at h
    exact (h.trans (intervalIntegral.integral_congr fun t _ ↦ by
      rw [neg_sq, show ((n : ℝ) / 2 - 1) - 1 / 2 = ((n : ℝ) - 3) / 2 by ring,
        mul_neg, neg_mul])).symm
  rw [yzTestPhi_apply, TauCeti.sphericalHelmholtz_eq_polarSlice_integral hn x,
    Real.besselI_eq_poisson_integral (by linarith) hxpos, hneg]
  have hpow_x : ‖x‖ ^ (1 - (n : ℝ) / 2) * (‖x‖ / 2) ^ ((n : ℝ) / 2 - 1) =
      (2 : ℝ) ^ (1 - (n : ℝ) / 2) := by
    rw [Real.div_rpow hxpos.le zero_le_two, ← mul_div_assoc, ← Real.rpow_add hxpos,
      show 1 - (n : ℝ) / 2 + ((n : ℝ) / 2 - 1) = 0 by ring, Real.rpow_zero, one_div,
      ← Real.rpow_neg zero_le_two, neg_sub]
  have hpre : (2 * Real.pi) ^ ((n : ℝ) / 2) /
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ) *
        ‖x‖ ^ (1 - (n : ℝ) / 2) * ((‖x‖ / 2) ^ ((n : ℝ) / 2 - 1) /
          (Real.Gamma (((n : ℝ) / 2 - 1) + 1 / 2) * Real.sqrt Real.pi)) =
      (volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))).toSphere.real Set.univ /
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ := by
    rw [Real.mul_rpow zero_le_two Real.pi_pos.le,
      show ((n : ℝ) / 2 - 1) + 1 / 2 = ((n : ℝ) - 1) / 2 by ring, hSn1]
    calc _ = (2 ^ ((n : ℝ) / 2) * (‖x‖ ^ (1 - (n : ℝ) / 2) * (‖x‖ / 2) ^ ((n : ℝ) / 2 - 1))) *
          (Real.pi ^ ((n : ℝ) / 2) / Real.sqrt Real.pi) / Real.Gamma (((n : ℝ) - 1) / 2) /
          (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ := by ring
      _ = _ := by
          rw [hpow_x, ← Real.rpow_add two_pos, show (n : ℝ) / 2 + (1 - (n : ℝ) / 2) = 1 by ring,
            Real.rpow_one, Real.sqrt_eq_rpow, ← Real.rpow_sub Real.pi_pos,
            show (n : ℝ) / 2 - 1 / 2 = ((n : ℝ) - 1) / 2 by ring]
  rw [← mul_assoc _ _ (∫ t in (-1 : ℝ)..1,
    Real.exp (‖x‖ * t) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)), hpre]

private lemma rpow_half_one_add_sq_le {t : ℝ} (ht : 0 ≤ t) : (1 + t ^ 2) ^ (1 / 2 : ℝ) ≤ 1 + t := by
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (by linarith : 0 ≤ 1 + t)]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- Global two-sided Japanese-bracket bounds `\eqref{testpro}` for `yzTestPhi`:
`φ(x) ≈ ⟨x⟩^{-(n-1)/2} exp |x| = (1 + ‖x‖²)^{-(n-1)/4} exp ‖x‖` for `n ≥ 1`. -/
theorem yzTestPhi_approx {n : ℕ} (hn : 0 < n) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x : EuclideanSpace ℝ (Fin n),
      c₁ * (1 + ‖x‖ ^ 2) ^ (-(n - 1 : ℝ) / 4) * Real.exp ‖x‖ ≤ yzTestPhi n x ∧
      yzTestPhi n x ≤ c₂ * (1 + ‖x‖ ^ 2) ^ (-(n - 1 : ℝ) / 4) * Real.exp ‖x‖ := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hbd⟩ := TauCeti.exists_sphericalHelmholtz_bounds hn
  set α : ℝ := ((n : ℝ) - 1) / 4
  have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hn)) (by norm_num)
  refine ⟨C₁ * (2 : ℝ) ^ (-α), C₂, mul_pos hC₁ (Real.rpow_pos_of_pos two_pos _), hC₂, fun x ↦ ?_⟩
  have h1x2 : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hsq_eq : (1 + ‖x‖) ^ (-((n : ℝ) - 1) / 2) = ((1 + ‖x‖) ^ 2) ^ (-α) := by
    rw [← Real.rpow_natCast (1 + ‖x‖) 2, ← Real.rpow_mul (by linarith [norm_nonneg x])]
    congr 1; dsimp [α]; ring
  have hlo_pow : (2 : ℝ) ^ (-α) * (1 + ‖x‖ ^ 2) ^ (-α) ≤ (1 + ‖x‖) ^ (-((n : ℝ) - 1) / 2) := by
    rw [hsq_eq, ← Real.mul_rpow zero_le_two h1x2.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [sq_nonneg (1 - ‖x‖)])
      (neg_nonpos.mpr hα)
  have hhi_pow : (1 + ‖x‖) ^ (-((n : ℝ) - 1) / 2) ≤ (1 + ‖x‖ ^ 2) ^ (-α) := by
    rw [hsq_eq]
    exact Real.rpow_le_rpow_of_nonpos h1x2 (by nlinarith [norm_nonneg x]) (neg_nonpos.mpr hα)
  obtain ⟨hlo, hhi⟩ := hbd x
  rw [yzTestPhi_apply, show -(n - 1 : ℝ) / 4 = -α by dsimp [α]; ring]
  have hlo' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlo_pow hC₁.le)
    (Real.exp_pos ‖x‖).le; rw [← mul_assoc C₁] at hlo'
  exact ⟨hlo'.trans hlo, hhi.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hhi_pow hC₂.le) (Real.exp_pos ‖x‖).le)⟩

end SpatialPhi

/-! ### 2. Time-weighted test function `ψ`, PDE identities, and Hessian nonnegativity -/

section TimeWeightedPsi

/-- The exponentially time-damped Yordanov–Zhang test function `ψ(t, x) := exp (-t) * φ(x)`. -/
def yzTestPsi (n : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ := Real.exp (-t) * yzTestPhi n x

/-- Spatial-slice unfolding of `yzTestPsi`. -/
theorem yzTestPsi_def (n : ℕ) (t : ℝ) : yzTestPsi n t = fun x ↦ Real.exp (-t) * yzTestPhi n x := rfl

/-- Pointwise evaluation of `yzTestPsi`. -/
@[simp, grind =]
theorem yzTestPsi_apply (n : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    yzTestPsi n t x = Real.exp (-t) * yzTestPhi n x := rfl

/-- Positivity of `yzTestPsi n t x` in positive dimension `n ≥ 1`. -/
theorem yzTestPsi_pos {n : ℕ} (hn : 0 < n) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 < yzTestPsi n t x := mul_pos (Real.exp_pos _) (yzTestPhi_pos hn x)

/-- Joint space-time smoothness (`C^∞`) of `yzTestPsi`. -/
theorem contDiff_yzTestPsi (n : ℕ) :
    ContDiff ℝ ⊤ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ yzTestPsi n p.1 p.2) :=
  (Real.contDiff_exp.comp contDiff_fst.neg).mul ((contDiff_yzTestPhi n).comp contDiff_snd)

/-- Time derivative identity `∂_t ψ(t, x) = -ψ(t, x)`. -/
theorem hasDerivAt_yzTestPsi_time (n : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s : ℝ ↦ yzTestPsi n s x) (-yzTestPsi n t x) t :=
  ((hasDerivAt_neg t).exp.mul_const (yzTestPhi n x)).congr_deriv (by rw [yzTestPsi_apply]; ring)

/-- Spatial modified Helmholtz equation `Δ_x ψ(t, ·) = ψ(t, ·)`. -/
theorem laplacian_yzTestPsi (n : ℕ) (t : ℝ) : Δ (yzTestPsi n t) = yzTestPsi n t := by
  have hsmul : yzTestPsi n t = Real.exp (-t) • yzTestPhi n := by ext y; simp [smul_eq_mul]
  ext x; rw [hsmul, InnerProductSpace.laplacian_smul (Real.exp (-t))
    ((contDiff_yzTestPhi n).of_le le_top).contDiffAt, laplacian_yzTestPhi]; rfl

private theorem hasFDerivAt_exp_inner {n : ℕ} (c : ℝ) (ω y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ c * Real.exp ⟪x, ω⟫_ℝ)
      ((c * Real.exp ⟪y, ω⟫_ℝ) • innerSL ℝ ω) y := by
  have hinn : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, ω⟫_ℝ) (innerSL ℝ ω) y := by
    simpa [show ⇑(innerSL ℝ ω) = fun x ↦ ⟪x, ω⟫_ℝ from
      funext fun x ↦ by rw [innerSL_apply_apply, real_inner_comm]] using
      (innerSL ℝ ω).hasFDerivAt (x := y)
  exact ((hinn.exp).const_mul c).congr_fderiv (by ext z; simp [mul_assoc])

private theorem hasFDerivAt_yzTestPsi_space (n : ℕ) (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (yzTestPsi n t)
      (∫ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (Real.exp (-t) * Real.exp ⟪y, (ω : EuclideanSpace ℝ (Fin n))⟫_ℝ) •
          innerSL ℝ (ω : EuclideanSpace ℝ (Fin n))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) y := by
  let F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p ↦ Real.exp (-t) * Real.exp ⟪p.1, p.2⟫_ℝ
  have hF : ContDiffOn ℝ 1 F Set.univ := (contDiff_const.mul (Real.contDiff_exp.comp
    (contDiff_inner.comp (contDiff_fst.prodMk contDiff_snd)))).contDiffOn
  have hpsi : yzTestPsi n t = fun x ↦ ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (1 : ℝ) • F (x, (ω : EuclideanSpace ℝ (Fin n)))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
    ext x; simp_rw [F, one_smul, integral_const_mul, yzTestPsi_apply, yzTestPhi_apply,
      TauCeti.sphericalHelmholtz_eq_integral_uniformSphereMeasure]
  refine hpsi ▸ (TauCeti.hasFDerivAt_integral_smul_of_contDiffOn
    (μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
    (integrable_const (1 : ℝ)) continuous_subtype_val isOpen_univ hF (fun _ ↦ trivial)
    (x₀ := y)).congr_fderiv (integral_congr_ae (ae_of_all _ fun ω ↦ by
      simpa using (hasFDerivAt_exp_inner (Real.exp (-t))
        (ω : EuclideanSpace ℝ (Fin n)) y).fderiv))

/-- Exact spherical-integral formula for the second Fréchet derivative of `yzTestPsi n t`:
`D²ψ(t, x)(v, w) = ⨍_{S^{n-1}} exp(⟪x, ω⟫ - t) ⟪v, ω⟫ ⟪w, ω⟫ dσ(ω)`. -/
theorem fderiv_fderiv_yzTestPsi_eq (n : ℕ) (t : ℝ) (x v w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ fderiv ℝ (yzTestPsi n t) y v) x w =
      ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Real.exp (⟪x, (ω : EuclideanSpace ℝ (Fin n))⟫_ℝ - t) *
          ⟪v, (ω : EuclideanSpace ℝ (Fin n))⟫_ℝ * ⟪w, (ω : EuclideanSpace ℝ (Fin n))⟫_ℝ
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  let F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p ↦ Real.exp (-t) * Real.exp ⟪p.1, p.2⟫_ℝ * ⟪v, p.2⟫_ℝ
  have hF : ContDiffOn ℝ 1 F Set.univ := ((contDiff_const.mul (Real.contDiff_exp.comp
    (contDiff_inner.comp (contDiff_fst.prodMk contDiff_snd)))).mul
    (contDiff_const.inner ℝ contDiff_snd)).contDiffOn
  have hfirst : (fun y ↦ fderiv ℝ (yzTestPsi n t) y v) = fun y ↦
      ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (1 : ℝ) • F (y, (ω : EuclideanSpace ℝ (Fin n))) ∂μ := by
    ext y
    have hcont : Continuous fun ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (Real.exp (-t) * Real.exp ⟪y, (ω : EuclideanSpace ℝ (Fin n))⟫_ℝ) •
          innerSL ℝ (ω : EuclideanSpace ℝ (Fin n)) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.inner continuous_subtype_val))).smul
        ((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).continuous.comp continuous_subtype_val)
    rw [(hasFDerivAt_yzTestPsi_space n t y).fderiv, ContinuousLinearMap.integral_apply
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by
      simp [F, innerSL_apply_apply, real_inner_comm, mul_assoc])
  have hderiv := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn (μ := μ)
    (integrable_const (1 : ℝ)) continuous_subtype_val isOpen_univ hF (fun _ ↦ trivial) (x₀ := x)
  have hint2 := TauCeti.integrable_smul_of_continuousOn (μ := μ) (integrable_const (1 : ℝ))
    continuous_subtype_val
    (ContDiffOn.fderiv_partial_of_isOpen (m := 0) hF isOpen_univ).continuousOn (x := x)
    fun _ ↦ trivial
  rw [hfirst, hderiv.fderiv, ContinuousLinearMap.integral_apply hint2]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  have hf : HasFDerivAt (fun y ↦ F (y, (ω : EuclideanSpace ℝ (Fin n))))
      ((Real.exp (-t) * Real.exp ⟪x, (ω : EuclideanSpace ℝ (Fin n))⟫_ℝ *
        ⟪v, (ω : EuclideanSpace ℝ (Fin n))⟫_ℝ) • innerSL ℝ (ω : EuclideanSpace ℝ (Fin n))) x :=
    ((hasFDerivAt_exp_inner (Real.exp (-t)) (ω : EuclideanSpace ℝ (Fin n)) x).mul_const
      ⟪v, (ω : EuclideanSpace ℝ (Fin n))⟫_ℝ).congr_fderiv (by
        ext z; simp [smul_smul, mul_assoc, mul_comm ⟪v, (ω : EuclideanSpace ℝ (Fin n))⟫_ℝ])
  dsimp only; rw [one_smul, hf.fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply,
    real_inner_comm (ω : EuclideanSpace ℝ (Fin n)) w, sub_eq_add_neg, Real.exp_add]; ring

/-- Spherical-integral representation of the outer-product Hessian contraction
`tr[(ρ u ⊗ u) ∇²ψ] = ⨍_{S^{n-1}} ρ ⟪u, ω⟫² exp(⟪x, ω⟫ - t) dσ(ω)`. -/
theorem trace_outer_hessian_yzTestPsi_eq (n : ℕ) (ρ t : ℝ)
    (x u : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n, ∑ j : Fin n,
      ρ * u i * u j *
        fderiv ℝ (fun y ↦ fderiv ℝ (yzTestPsi n t) y (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single i 1)) =
      ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ρ * ⟪u, (ω : EuclideanSpace ℝ (Fin n))⟫_ℝ ^ 2 *
          Real.exp (⟪x, (ω : EuclideanSpace ℝ (Fin n))⟫_ℝ - t)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  simp_rw [fderiv_fderiv_yzTestPsi_eq, ← integral_const_mul]
  have hint (i j : Fin n) : Integrable (fun ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ρ * u i * u j * (Real.exp (⟪x, (ω : EuclideanSpace ℝ (Fin n))⟫_ℝ - t) *
        ⟪EuclideanSpace.single j (1 : ℝ), (ω : EuclideanSpace ℝ (Fin n))⟫_ℝ *
        ⟪EuclideanSpace.single i (1 : ℝ), (ω : EuclideanSpace ℝ (Fin n))⟫_ℝ))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
    (by fun_prop : Continuous _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [← fun i ↦ integral_finsetSum Finset.univ fun j _ ↦ hint i j]
  rw [← integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  have hdot : ⟪u, (ω : EuclideanSpace ℝ (Fin n))⟫_ℝ =
      ∑ i : Fin n, u i * (ω : EuclideanSpace ℝ (Fin n)) i := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  simp_rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  rw [show ρ * ⟪u, (ω : EuclideanSpace ℝ (Fin n))⟫_ℝ ^ 2 *
      Real.exp (⟪x, (ω : EuclideanSpace ℝ (Fin n))⟫_ℝ - t) =
      (ρ * Real.exp (⟪x, (ω : EuclideanSpace ℝ (Fin n))⟫_ℝ - t)) *
        (⟪u, (ω : EuclideanSpace ℝ (Fin n))⟫_ℝ * ⟪u, (ω : EuclideanSpace ℝ (Fin n))⟫_ℝ) by ring,
    hdot, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Nonnegativity of `tr[(ρ u ⊗ u) ∇²ψ]` for `0 ≤ ρ` (lines 1926–1951). -/
theorem trace_outer_hessian_yzTestPsi_nonneg {n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (t : ℝ) (x u : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      ρ * u i * u j *
        fderiv ℝ (fun y ↦ fderiv ℝ (yzTestPsi n t) y (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single i 1) := by
  rw [trace_outer_hessian_yzTestPsi_eq]; exact integral_nonneg fun ω ↦ by positivity

end TimeWeightedPsi

/-! ### 3. Pointwise and ball `L^b` estimates for `ψ` (`\eqref{est:psi}`, `\eqref{est:intpsi}`) -/

section Estimates

/-- Pointwise polynomial decay bound `\eqref{est:psi}` inside the cone `‖x‖ ≤ R + t`:
for `n ≥ 1` and `R > 0`, `ψ(t, x) ≤ C (1 + t²)^{-(n-1)/4}` for all `t ≥ 0` and `‖x‖ ≤ R + t`. -/
theorem yzTestPsi_le_japaneseBracket {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ R + t →
      yzTestPsi n t x ≤ C * (1 + t ^ 2) ^ (-(n - 1 : ℝ) / 4) := by
  obtain ⟨_, c₂, _, hc₂, hbd⟩ := yzTestPhi_approx hn
  refine ⟨c₂ * Real.exp R, mul_pos hc₂ (Real.exp_pos R), fun t ht x hx ↦ ?_⟩
  let y : EuclideanSpace ℝ (Fin n) := (R + t) • EuclideanSpace.single ⟨0, hn⟩ 1
  have hy : ‖y‖ = R + t := by simp [y, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ R + t)]
  have hphi_y := (hbd y).2; rw [hy] at hphi_y
  have hjap : (1 + (R + t) ^ 2) ^ (-(n - 1 : ℝ) / 4) ≤ (1 + t ^ 2) ^ (-(n - 1 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith)
      (by have : (1 : ℝ) ≤ n := by { exact_mod_cast hn }; linarith)
  refine (mul_le_mul_of_nonneg_left (yzTestPhi_mono_norm (hy ▸ hx))
    (Real.exp_pos _).le).trans <| (mul_le_mul_of_nonneg_left hphi_y (Real.exp_pos _).le).trans ?_
  rw [show Real.exp (-t) * (c₂ * (1 + (R + t) ^ 2) ^ (-(n - 1 : ℝ) / 4) * Real.exp (R + t)) =
    c₂ * (Real.exp (-t) * Real.exp (R + t)) * (1 + (R + t) ^ 2) ^ (-(n - 1 : ℝ) / 4) by ring,
    ← Real.exp_add, show -t + (R + t) = R by ring]; gcongr

/-- Specialization of `yzTestPsi_le_japaneseBracket` to radius `R = 1` (`\eqref{est:psi}`). -/
theorem yzTestPsi_le_japaneseBracket_one {n : ℕ} (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ 1 + t →
      yzTestPsi n t x ≤ C * (1 + t ^ 2) ^ (-(n - 1 : ℝ) / 4) :=
  yzTestPsi_le_japaneseBracket hn one_pos

private lemma upper_ball_rpow_bound {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    {b : ℝ} (hb : 0 < b) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ t : ℝ, 0 ≤ t →
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + t), (yzTestPsi n t x) ^ b ≤
        c₂ * (1 + t ^ 2) ^ ((n - 1 : ℝ) / 4 * (2 - b)) := by
  obtain ⟨C₀, hC₀, hball⟩ :=
    TauCeti.exists_integral_closedBall_sphericalHelmholtzScaled_rpow_le_scaleInvariant hn hb
  set e : ℝ := ((n : ℝ) - 1) / 2 * (2 - b); set C_R : ℝ := max 1 (((1 + R) * Real.sqrt 2) ^ e)
  refine ⟨C₀ * Real.exp (b * R) * C_R, by positivity, fun t ht ↦ ?_⟩
  have hint_eq : (∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + t),
      (yzTestPsi n t x) ^ b) = Real.exp (-(b * t)) * ∫ x in Metric.closedBall 0 (R + t),
        (TauCeti.sphericalHelmholtzScaled n 1 x) ^ b := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_closedBall fun x _ ↦ ?_
    rw [yzTestPsi_apply, yzTestPhi_apply, ← TauCeti.sphericalHelmholtzScaled_one n x,
      Real.mul_rpow (Real.exp_pos _).le (TauCeti.sphericalHelmholtzScaled_pos hn 1 x).le,
      ← Real.exp_mul, show -t * b = -(b * t) by ring]
  have hRt : 0 ≤ R + t := by linarith
  have h1Rt : 0 < 1 + (R + t) := by linarith
  have h1t2 : 0 < 1 + t ^ 2 := by positivity
  have hscaled := hball zero_lt_one hRt (lam := 1) (R := R + t)
  simp only [inv_one, one_mul, mul_one] at hscaled
  have hpow_nat : (R + t) ^ (n - 1) ≤ (1 + (R + t)) ^ ((n : ℝ) - 1) :=
    (pow_le_pow_left₀ (b := 1 + (R + t)) hRt (by linarith) (n - 1)).trans_eq
      (by rw [← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one])
  have hexp_comb : (1 + (R + t)) ^ ((n : ℝ) - 1) * (1 + (R + t)) ^ (-((n : ℝ) - 1) / 2 * b) =
      (1 + (R + t)) ^ e := by rw [← Real.rpow_add h1Rt]; congr 1; dsimp [e]; ring
  have hcompare : (1 + (R + t)) ^ e ≤ C_R * (1 + t ^ 2) ^ ((n - 1 : ℝ) / 4 * (2 - b)) := by
    rw [show (n - 1 : ℝ) / 4 * (2 - b) = (1 / 2 : ℝ) * e by dsimp [e]; ring,
      Real.rpow_mul h1t2.le]
    rcases le_or_gt 0 e with he | he
    · have h1 : 1 + (R + t) ≤ (1 + R) * Real.sqrt 2 * (1 + t ^ 2) ^ (1 / 2 : ℝ) := by
        have hsq : 1 + t ≤ Real.sqrt 2 * (1 + t ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul zero_le_two]
          exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (1 - t)])
        exact ((by nlinarith : 1 + (R + t) ≤ (1 + R) * (1 + t)).trans
          (mul_le_mul_of_nonneg_left hsq (by linarith))).trans_eq (by ring)
      exact (Real.rpow_le_rpow h1Rt.le h1 he).trans_eq
        (Real.mul_rpow (by positivity) (Real.rpow_nonneg h1t2.le _)) |>.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _))
    · exact (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos h1t2 _)
        (by linarith [rpow_half_one_add_sq_le ht]) he.le).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg (by positivity) _) (le_max_left _ _))
  have h1Rt_neg : 0 ≤ (1 + (R + t)) ^ (-((n : ℝ) - 1) / 2 * b) := by positivity
  refine (hint_eq ▸ mul_le_mul_of_nonneg_left hscaled (Real.exp_pos _).le).trans ?_
  calc Real.exp (-(b * t)) * (C₀ * (R + t) ^ (n - 1) *
        (1 + (R + t)) ^ (-((n : ℝ) - 1) / 2 * b) * Real.exp (b * (R + t)))
      ≤ C₀ * Real.exp (b * R) * (1 + (R + t)) ^ e := by
        rw [show Real.exp (-(b * t)) * (C₀ * (R + t) ^ (n - 1) *
            (1 + (R + t)) ^ (-((n : ℝ) - 1) / 2 * b) * Real.exp (b * (R + t))) =
          C₀ * (Real.exp (-(b * t)) * Real.exp (b * (R + t))) *
            ((R + t) ^ (n - 1) * (1 + (R + t)) ^ (-((n : ℝ) - 1) / 2 * b)) by ring,
          ← Real.exp_add, show -(b * t) + b * (R + t) = b * R by ring, ← hexp_comb]; gcongr
    _ ≤ (C₀ * Real.exp (b * R) * C_R) * (1 + t ^ 2) ^ ((n - 1 : ℝ) / 4 * (2 - b)) := by
        rw [mul_assoc (C₀ * Real.exp (b * R))]; gcongr

private lemma intervalIntegral_exp_sub_ge {R b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    (Real.exp (b * R) - Real.exp (b * R / 2)) / b ≤
      ∫ s in ((R + t) / 2)..(R + t), Real.exp (b * s - b * t) := by
  have heq : ∫ s in ((R + t) / 2)..(R + t), Real.exp (b * s - b * t) = Real.exp (-(b * t)) *
      ∫ s in ((R + t) / 2)..(R + t), Real.exp (b * s) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [sub_eq_add_neg, Real.exp_add]; ring
  rw [heq, intervalIntegral.integral_comp_mul_left Real.exp hb.ne', integral_exp, smul_eq_mul,
    show Real.exp (-(b * t)) * (b⁻¹ * (Real.exp (b * (R + t)) - Real.exp (b * ((R + t) / 2)))) =
      (Real.exp (-(b * t)) * Real.exp (b * (R + t)) -
        Real.exp (-(b * t)) * Real.exp (b * ((R + t) / 2))) / b by rw [div_eq_mul_inv]; ring,
    ← Real.exp_add, ← Real.exp_add, show -(b * t) + b * (R + t) = b * R by ring,
    show -(b * t) + b * ((R + t) / 2) = b * ((R - t) / 2) by ring]
  exact div_le_div_of_nonneg_right
    (by linarith [Real.exp_le_exp.mpr (by nlinarith : b * ((R - t) / 2) ≤ b * R / 2)]) hb.le

private lemma lower_ball_rpow_bound {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    {b : ℝ} (hb : 0 < b) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ t : ℝ, 0 ≤ t →
      c₁ * (1 + t ^ 2) ^ ((n - 1 : ℝ) / 4 * (2 - b)) ≤
        ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + t), (yzTestPsi n t x) ^ b := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨a₁, _, ha₁, _, hphi_bd⟩ := yzTestPhi_approx hn
  set S_area : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ
  have hS_pos : 0 < S_area := by
    dsimp [S_area]; rw [measureReal_def, TauCeti.toSphere_volume_apply_univ,
      finrank_euclideanSpace_fin, ENNReal.toReal_ofReal (by positivity)]
    exact div_pos (mul_pos two_pos (Real.rpow_pos_of_pos Real.pi_pos _))
      (Real.Gamma_pos_of_pos (by positivity))
  set α : ℝ := ((n : ℝ) - 1) / 4; set K_R : ℝ := 1 + 2 * (max 1 R) ^ 2
  set m_R : ℝ := min 1 R / 2; set E_bR : ℝ := (Real.exp (b * R) - Real.exp (b * R / 2)) / b
  have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hn)) (by norm_num)
  have hm_pos : 0 < m_R := div_pos (lt_min one_pos hR) zero_lt_two
  have hE_pos : 0 < E_bR :=
    div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith [mul_pos hb hR]))) hb
  set C_pow : ℝ := m_R ^ (n - 1) * K_R ^ (-(α * b))
  refine ⟨S_area * a₁ ^ b * C_pow * E_bR, by positivity, fun t ht ↦ ?_⟩
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    a₁ ^ b * (1 + ‖x‖ ^ 2) ^ (-(α * b)) * Real.exp (b * ‖x‖ - b * t)
  have hpt_le (x : EuclideanSpace ℝ (Fin n)) : g x ≤ (yzTestPsi n t x) ^ b := by
    have hphi := (hphi_bd x).1; rw [show -(n - 1 : ℝ) / 4 = -α by dsimp [α]; ring] at hphi
    have h1 : a₁ * (1 + ‖x‖ ^ 2) ^ (-α) * Real.exp (‖x‖ - t) ≤ yzTestPsi n t x := by
      rw [yzTestPsi_apply, sub_eq_add_neg, Real.exp_add]
      exact (mul_le_mul_of_nonneg_left hphi (Real.exp_pos (-t)).le).trans_eq' (by ring)
    refine (le_of_eq ?_).trans (Real.rpow_le_rpow (by positivity) h1 hb.le)
    dsimp [g]; rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      Real.mul_rpow ha₁.le (Real.rpow_nonneg (by positivity) _), ← Real.rpow_mul (by positivity),
      ← Real.exp_mul, show -(α * b) = -α * b by ring, show b * ‖x‖ - b * t = (‖x‖ - t) * b by ring]
  have hint_ball (h : EuclideanSpace ℝ (Fin n) → ℝ) (hh : Continuous h) :
      IntegrableOn h (Metric.ball 0 (R + t)) :=
    (hh.continuousOn.integrableOn_compact (isCompact_closedBall 0 _)).mono_set
      ball_subset_closedBall
  have hg_int := hint_ball g <| (continuous_const.mul ((continuous_const.add
    (continuous_norm.pow 2)).rpow_const fun x ↦ Or.inl (by dsimp; positivity))).mul
    (Real.continuous_exp.comp ((continuous_const.mul continuous_norm).sub continuous_const))
  have hpsi_int := hint_ball (fun x ↦ (yzTestPsi n t x) ^ b) <|
    ((contDiff_yzTestPsi n).continuous.comp (continuous_const.prodMk continuous_id)).rpow_const
      fun x ↦ Or.inl (yzTestPsi_pos hn t x).ne'
  have hball_le : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R + t), g x) ≤
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + t), (yzTestPsi n t x) ^ b := by
    rw [setIntegral_congr_set (Measure.addHaar_closedBall_ae_eq_ball
      (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) 0 (R + t))]
    exact setIntegral_mono_on hg_int hpsi_int measurableSet_ball fun x _ ↦ hpt_le x
  have hpolar : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R + t), g x) =
      (S_area * a₁ ^ b) * ∫ s in (0 : ℝ)..(R + t),
        s ^ (n - 1) * (1 + s ^ 2) ^ (-(α * b)) * Real.exp (b * s - b * t) := by
    rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hg_int, finrank_euclideanSpace_fin,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_; rw [uIcc_of_le (by linarith)] at hs
    simp_rw [show ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        g (s • (θ : EuclideanSpace ℝ (Fin n))) =
          a₁ ^ b * (1 + s ^ 2) ^ (-(α * b)) * Real.exp (b * s - b * t) from fun θ ↦ by
      simp only [g, norm_smul, Real.norm_of_nonneg hs.1, norm_eq_of_mem_sphere θ, mul_one],
      integral_const, smul_eq_mul]; dsimp [S_area]; ring
  let f : ℝ → ℝ := fun s ↦ s ^ (n - 1) * (1 + s ^ 2) ^ (-(α * b)) * Real.exp (b * s - b * t)
  have hf_cont : Continuous f := ((continuous_id.pow (n - 1)).mul
    ((continuous_const.add (continuous_id.pow 2)).rpow_const fun s ↦
      Or.inl (by dsimp; positivity))).mul
    (Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub continuous_const))
  set A : ℝ := (R + t) / 2; set B : ℝ := R + t; have h1t2 : 0 < 1 + t ^ 2 := by positivity
  have hAB_lb : C_pow * (1 + t ^ 2) ^ ((n - 1 : ℝ) / 4 * (2 - b)) *
      (∫ s in A..B, Real.exp (b * s - b * t)) ≤ ∫ s in A..B, f s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by dsimp [A, B]; linarith)
      ((Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub
        continuous_const)).intervalIntegrable A B |>.const_mul _)
      (hf_cont.intervalIntegrable A B) fun s hs ↦ ?_
    have hs0 : 0 ≤ s := le_trans (by dsimp [A]; linarith) hs.1
    have hm_le : m_R * (1 + t ^ 2) ^ (1 / 2 : ℝ) ≤ s := by
      have : min 1 R * (1 + t) ≤ R + t := by nlinarith [min_le_left 1 R, min_le_right 1 R]
      exact (mul_le_mul_of_nonneg_left (rpow_half_one_add_sq_le ht) hm_pos.le).trans
        (le_trans (by dsimp [m_R, A]; linarith) hs.1)
    have hs_pow : m_R ^ (n - 1) * (1 + t ^ 2) ^ (((n : ℝ) - 1) / 2) ≤ s ^ (n - 1) := by
      rw [show (((n : ℝ) - 1) / 2) = (1 / 2 : ℝ) * ((n - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub hn, Nat.cast_one]; ring, Real.rpow_mul h1t2.le, Real.rpow_natCast,
        ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hm_le _
    have hs_sq : 1 + s ^ 2 ≤ K_R * (1 + t ^ 2) := by
      have hRt : R + t ≤ max 1 R * (1 + t) := by nlinarith [le_max_left 1 R, le_max_right 1 R]
      have h1 : 1 + s ^ 2 ≤ 1 + (max 1 R * (1 + t)) ^ 2 := by
        nlinarith [pow_le_pow_left₀ hs0 hs.2 2, pow_le_pow_left₀ (by linarith) hRt 2]
      dsimp [K_R] at *; rw [mul_pow] at h1; nlinarith [sq_nonneg (max 1 R), sq_nonneg (1 - t)]
    have hpow_neg : K_R ^ (-(α * b)) * (1 + t ^ 2) ^ (-(α * b)) ≤ (1 + s ^ 2) ^ (-(α * b)) := by
      rw [← Real.mul_rpow (by positivity) h1t2.le]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hs_sq (neg_nonpos.mpr (mul_nonneg hα hb.le))
    dsimp only [f]
    rw [show C_pow * (1 + t ^ 2) ^ ((n - 1 : ℝ) / 4 * (2 - b)) * Real.exp (b * s - b * t) =
      (m_R ^ (n - 1) * (1 + t ^ 2) ^ (((n : ℝ) - 1) / 2)) *
        (K_R ^ (-(α * b)) * (1 + t ^ 2) ^ (-(α * b))) * Real.exp (b * s - b * t) by
      dsimp [C_pow]; rw [mul_mul_mul_comm _ ((1 + t ^ 2) ^ _), ← Real.rpow_add h1t2,
        show (((n : ℝ) - 1) / 2 + -(α * b)) = (n - 1 : ℝ) / 4 * (2 - b) by dsimp [α]; ring]]
    gcongr
  have hL_nn : 0 ≤ ∫ s in (0 : ℝ)..A, f s :=
    intervalIntegral.integral_nonneg (by dsimp [A]; linarith) fun s hs ↦ mul_nonneg
      (mul_nonneg (pow_nonneg hs.1 _) (Real.rpow_nonneg (by positivity) _)) (Real.exp_pos _).le
  calc S_area * a₁ ^ b * C_pow * E_bR * (1 + t ^ 2) ^ ((n - 1 : ℝ) / 4 * (2 - b))
      = (S_area * a₁ ^ b) * (C_pow * (1 + t ^ 2) ^ ((n - 1 : ℝ) / 4 * (2 - b)) * E_bR) := by ring
    _ ≤ (S_area * a₁ ^ b) * ((∫ s in (0 : ℝ)..A, f s) + (∫ s in A..B, f s)) :=
        mul_le_mul_of_nonneg_left ((le_trans (mul_le_mul_of_nonneg_left
          (intervalIntegral_exp_sub_ge (R := R) hb ht) (by positivity))
          hAB_lb).trans (le_add_of_nonneg_left hL_nn)) (by positivity)
    _ ≤ ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + t), (yzTestPsi n t x) ^ b := by
        rw [intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable 0 A)
          (hf_cont.intervalIntegrable A B), ← hpolar]; exact hball_le

/-- Two-sided ball `L^b` integral comparability `\eqref{est:intpsi}`, valid sharply for every
`b > 0` (in particular for `0 < b ≤ 2`), any `n ≥ 1`, and any radius offset `R > 0`. -/
theorem integral_ball_yzTestPsi_rpow_approx {n : ℕ} (hn : 0 < n) {R b : ℝ} (hR : 0 < R)
    (hb : 0 < b) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ t : ℝ, 0 ≤ t →
      c₁ * (1 + t ^ 2) ^ ((n - 1 : ℝ) / 4 * (2 - b)) ≤
        ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + t), (yzTestPsi n t x) ^ b ∧
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + t), (yzTestPsi n t x) ^ b ≤
        c₂ * (1 + t ^ 2) ^ ((n - 1 : ℝ) / 4 * (2 - b)) :=
  let ⟨c₁, hc₁, hlo⟩ := lower_ball_rpow_bound hn hR hb
  let ⟨c₂, hc₂, hhi⟩ := upper_ball_rpow_bound hn hR hb
  ⟨c₁, c₂, hc₁, hc₂, fun t ht ↦ ⟨hlo t ht, hhi t ht⟩⟩

/-- Specialization of `integral_ball_yzTestPsi_rpow_approx` to `R = 1` (`\eqref{est:intpsi}`). -/
theorem integral_ball_yzTestPsi_rpow_approx_one {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ t : ℝ, 0 ≤ t →
      c₁ * (1 + t ^ 2) ^ ((n - 1 : ℝ) / 4 * (2 - b)) ≤
        ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 + t), (yzTestPsi n t x) ^ b ∧
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 + t), (yzTestPsi n t x) ^ b ≤
        c₂ * (1 + t ^ 2) ^ ((n - 1 : ℝ) / 4 * (2 - b)) :=
  integral_ball_yzTestPsi_rpow_approx hn one_pos hb

/-- Counterexample at `b = 0` showing why `b = 0` must be excluded from `\eqref{est:intpsi}`:
for every `n ≥ 1` and `R > 0`, `∫_{closedBall 0 (R + t)} ψ(t, x)^0 dx = ω_n (R + t)^n` grows
strictly faster than `(1 + t^2)^{(n-1)/2}` as `t → +∞`, so no upper constant `c₂` exists. -/
theorem not_integral_ball_yzTestPsi_rpow_zero_le {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R) :
    ¬ ∃ c₂ : ℝ, ∀ t : ℝ, 0 ≤ t →
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + t),
        (yzTestPsi n t x) ^ (0 : ℝ) ≤
        c₂ * (1 + t ^ 2) ^ ((n - 1 : ℝ) / 4 * (2 - (0 : ℝ))) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rintro ⟨c₂, hbd⟩
  set ω : ℝ := Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)
  have hω : 0 < ω := by
    have := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ) / 2 + 1); positivity
  let Cpos : ℝ := max c₂ 1; let K : ℝ := (2 : ℝ) ^ (((n : ℝ) - 1) / 2)
  let t : ℝ := max 1 (Cpos * K / ω + 1)
  have ht1 : 1 ≤ t := le_max_left _ _; have ht0 : 0 ≤ t := zero_le_one.trans ht1
  have hvol : ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + t),
      (yzTestPsi n t x) ^ (0 : ℝ) = (R + t) ^ n * ω := by
    simp_rw [Real.rpow_zero]; rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
      InnerProductSpace.volume_closedBall, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hω.le]
  have h1t : (1 + t ^ 2) ^ (((n : ℝ) - 1) / 2) ≤ K * t ^ (n - 1) := by
    refine (Real.rpow_le_rpow (by positivity) (y := 2 * t ^ 2) (by nlinarith)
      (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hn)) zero_le_two)).trans_eq ?_
    rw [Real.mul_rpow zero_le_two (sq_nonneg t), ← Real.rpow_natCast t 2, ← Real.rpow_mul ht0]
    push_cast; rw [show (2 : ℝ) * (((n : ℝ) - 1) / 2) = ((n - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub hn, Nat.cast_one]; ring, Real.rpow_natCast]
  have hrhs : c₂ * (1 + t ^ 2) ^ ((n - 1 : ℝ) / 4 * (2 - (0 : ℝ))) ≤ Cpos * K * t ^ (n - 1) := by
    rw [show (n - 1 : ℝ) / 4 * (2 - (0 : ℝ)) = ((n : ℝ) - 1) / 2 by ring]
    exact (mul_le_mul_of_nonneg_right (le_max_left c₂ 1) (by positivity)).trans
      ((mul_le_mul_of_nonneg_left h1t (by positivity)).trans_eq (by ring))
  have hlhs_gt : Cpos * K * t ^ (n - 1) < (R + t) ^ n * ω :=
    (mul_lt_mul_of_pos_right ((div_lt_iff₀' hω).mp ((lt_add_one (Cpos * K / ω)).trans_le
      (le_max_right 1 _))) (pow_pos (by linarith) _)).trans_le <| by
        rw [show (ω * t) * t ^ (n - 1) = t ^ n * ω by
          (conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ']); ring]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht0 (by linarith) n) hω.le
  linarith [hbd t ht0]

end Estimates

end Papers.arxiv_2211_11377

end
