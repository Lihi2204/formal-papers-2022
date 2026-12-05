/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Filonov, Michael Levitin, Iosif
   Polterovich, David A. Sher, "Pólya’s conjecture for Euclidean balls", arXiv:2203.07696 (v4),
   https://arxiv.org/abs/2203.07696, DOI: https://doi.org/10.1007/s00222-023-01198-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07696.FreqCounting

import PaperLib.Analysis.SpecialFunctions.BesselPhaseBounds.NeumannBounds
import PaperLib.Analysis.SpecialFunctions.FourierBessel.HilbertBasis
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2203_07696.PhaseBounds
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.MvPolynomial.Laplacian
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Order.Northcott.Enumeration

/-!
# Dirichlet Spectrum of Euclidean Balls and Lattice Counting Bound (`arXiv:2203.07696v4`, §2–3)

Exact Bessel-zero spectral counting formulas and the non-asymptotic shifted-lattice upper bound for
the variational Dirichlet Laplacian on the $d$-dimensional open unit ball $\mathbb{B}^d$ ($d \ge 2$)
from Sections 2–3 of N. Filonov, M. Levitin, I. Polterovich, and D. A. Sher, *Pólya's conjecture
for Euclidean balls* (`arXiv:2203.07696v4`).

## Main declarations

* `Papers.arxiv_2203_07696.dirichletFreqCounting_unitBallOpen_eq_finsum`,
  `Papers.arxiv_2203_07696.dirichletFreqCounting_unitBallOpen_eq_finsum_abs`,
  `Papers.arxiv_2203_07696.dirichletFreqCounting_unitBallOpen_eq_sum`,
  `Papers.arxiv_2203_07696.dirichletFreqCounting_unitBallOpen_eq_int_sum`,
  `Papers.arxiv_2203_07696.dirichletFreqCounting_unitBallOpen_eq_zero_of_lt`,
  `Papers.arxiv_2203_07696.dirichletFreqCounting_unitDiskOpen_eq`.
* `Papers.arxiv_2203_07696.dirichletFreqCounting_unitBallOpen_le_dirichletLatticeCount`.
* `Papers.arxiv_2203_07696.dirichletFreqCounting_unitDiskOpen_neg_four_pos`,
  `Papers.arxiv_2203_07696.double_m_dirichlet_sum_gt_dirichletFreqCounting`.

## Source correspondence

Corresponds to `polya_balls_journal_arXiv_v4.tex`:
* `\label{eq:NDball}` (line 447): `dirichletFreqCounting_unitBallOpen_eq_finsum`,
  `dirichletFreqCounting_unitBallOpen_eq_finsum_abs`.
* `\label{rem:NDballfinite}`, `\label{eq:NDballfinite}` (lines 450–455):
  `dirichletFreqCounting_unitBallOpen_eq_sum`, `dirichletFreqCounting_unitBallOpen_eq_int_sum`,
  `dirichletFreqCounting_unitBallOpen_eq_zero_of_lt`.
* Line 459 (planar specialization): `dirichletFreqCounting_unitDiskOpen_eq`.
* `\label{thm:sher}` (Dirichlet inequality, line 551):
  `dirichletFreqCounting_unitBallOpen_le_dirichletLatticeCount`.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_07696

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TauCeti.PDE
  TopologicalSpace
open scoped BigOperators ContDiff Gradient InnerProductSpace Topology

/-! ### 1. Smooth Cartesian Radial-Harmonic Dirichlet Modes -/

section SmoothModes

private lemma hasDerivAt_regZeroSingleton_local (b w : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (Complex.regularizedHGFun 0 {(b : ℂ)} (-(y : ℂ) / 4)).re)
      (-(Complex.regularizedHGFun 0 {((b + 1 : ℝ) : ℂ)} (-(w : ℂ) / 4)).re / 4) w := by
  have hq : HasDerivAt (fun y : ℝ ↦ -y / 4) (-1 / 4) w := by
    simpa [neg_div] using (hasDerivAt_id' w).neg.div_const 4
  refine (((Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re b (-w / 4)).comp w hq
    ).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      dsimp only [Function.comp_apply]; congr 2; push_cast; ring)).congr_deriv ?_
  rw [show (b : ℂ) + 1 = ((b + 1 : ℝ) : ℂ) by push_cast; ring,
    show ((-w / 4 : ℝ) : ℂ) = -(w : ℂ) / 4 by push_cast; ring]; ring

private lemma besselJOrderReduced_ode (ν w : ℝ) :
    4 * w * deriv (deriv (Real.besselJOrderReduced ν)) w +
      4 * (ν + 1) * deriv (Real.besselJOrderReduced ν) w +
      Real.besselJOrderReduced ν w = 0 := by
  set b : ℝ := ν + 1
  have hfun : (fun z : ℝ ↦ (Complex.regularizedHGFun 0 {(b : ℂ)} (-(z : ℂ) / 4)).re) =
      Real.besselJOrderReduced ν := funext fun z ↦ by
    rw [Real.besselJOrderReduced_def]; congr 2; simp [b]
  have hd1 (y : ℝ) : deriv (Real.besselJOrderReduced ν) y =
      -(Complex.regularizedHGFun 0 {((b + 1 : ℝ) : ℂ)} (-(y : ℂ) / 4)).re / 4 :=
    (hfun ▸ hasDerivAt_regZeroSingleton_local b y).deriv
  have hd2 : HasDerivAt (deriv (Real.besselJOrderReduced ν))
      ((Complex.regularizedHGFun 0 {((b + 2 : ℝ) : ℂ)} (-(w : ℂ) / 4)).re / 16) w :=
    (show deriv (Real.besselJOrderReduced ν) = fun y : ℝ ↦
        (-(1 / 4 : ℝ)) * (Complex.regularizedHGFun 0 {((b + 1 : ℝ) : ℂ)} (-(y : ℂ) / 4)).re from
      funext fun y ↦ by rw [hd1]; ring) ▸
    ((hasDerivAt_regZeroSingleton_local (b + 1) w).const_mul (-(1 / 4 : ℝ))).congr_deriv
      (by rw [show b + 1 + 1 = b + 2 by ring]; ring)
  have hc := congrArg Complex.re
    (Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul (b : ℂ) (-(w : ℂ) / 4))
  rw [Complex.add_re, Complex.re_ofReal_mul,
    show (-(w : ℂ) / 4) = ((-w / 4 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul,
    show (b : ℂ) + 1 = ((b + 1 : ℝ) : ℂ) by push_cast; ring,
    show (b : ℂ) + 2 = ((b + 2 : ℝ) : ℂ) by push_cast; ring,
    show ((-w / 4 : ℝ) : ℂ) = -(w : ℂ) / 4 by push_cast; ring] at hc
  rw [hd2.deriv, hd1 w, ← congrFun hfun w, hc]; dsimp only [b]; ring

private def ballNu (d m : ℕ) : ℝ := (m : ℝ) + (d : ℝ) / 2 - 1
private lemma ballNu_nonneg' {d : ℕ} (hd : 2 ≤ d) (m : ℕ) : 0 ≤ (m : ℝ) + (d : ℝ) / 2 - 1 := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith [Nat.cast_nonneg (α := ℝ) m]
private lemma ballNu_nonneg {d : ℕ} (hd : 2 ≤ d) (m : ℕ) : 0 ≤ ballNu d m := ballNu_nonneg' hd m
private def ballFreq (d m k : ℕ) : ℝ := Real.besselJOrderZero (ballNu d m) (k + 1)
private lemma ballFreq_pos {d : ℕ} (hd : 2 ≤ d) (m k : ℕ) : 0 < ballFreq d m k :=
  Real.besselJOrderZero_pos (by linarith [ballNu_nonneg hd m]) (Nat.succ_pos k)

private def ballCartesianMode {d : ℕ} (m k : ℕ) (P : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((ballFreq d m k / 2) ^ ballNu d m / √(Real.fourierBesselNormSq (ballNu d m) k)) *
    (MvPolynomial.eval x P *
      Real.besselJOrderReduced (ballNu d m) ((ballFreq d m k) ^ 2 * ‖x‖ ^ 2))

private lemma contDiff_eval_eucl {d : ℕ} (P : MvPolynomial (Fin d) ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval x P) :=
  (AnalyticOnNhd.eval_continuousLinearMap
    (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap P).contDiff

private lemma contDiff_ballCartesianMode {d : ℕ} (m k : ℕ) (P : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ ∞ (ballCartesianMode m k P) :=
  contDiff_const.mul ((contDiff_eval_eucl P).mul ((Real.contDiff_besselJOrderReduced _).comp
    (contDiff_const.mul (contDiff_norm_sq ℝ))))

private lemma fderiv_eval_self_of_isHomogeneous {d m : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hP : P.IsHomogeneous m) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y P) x x =
      (m : ℝ) * MvPolynomial.eval x P := by
  rw [MvPolynomial.fderiv_eval_euclidean_apply]
  have heuler := congrArg (MvPolynomial.eval x) hP.sum_X_mul_pderiv
  simp only [map_sum, map_mul, MvPolynomial.eval_X, nsmul_eq_mul, map_natCast] at heuler
  simp_rw [mul_comm (MvPolynomial.eval _ _)]; exact heuler

private lemma laplacian_ballCartesianMode {d m k : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ m) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (ballCartesianMode m k P) x = -(ballFreq d m k) ^ 2 * ballCartesianMode m k P x := by
  set ν := ballNu d m; set s := ballFreq d m k
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ MvPolynomial.eval y P
  let ρ : ℝ → ℝ := fun t ↦ Real.besselJOrderReduced ν (s ^ 2 * t)
  let rad : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ρ (‖y‖ ^ 2)
  have hh_cd : ContDiff ℝ ∞ h := contDiff_eval_eucl P
  have hρ_cd : ContDiff ℝ ∞ ρ :=
    (Real.contDiff_besselJOrderReduced ν).comp (contDiff_const.mul contDiff_id)
  have hrad_cd : ContDiff ℝ ∞ rad := hρ_cd.comp (contDiff_norm_sq ℝ)
  have h2le : (2 : ℕ∞ω) ≤ ∞ := by simp
  have hΔh : Δ h x = 0 := by
    have hl := congrFun (MvPolynomial.laplacian_eval_euclidean P) x
    rwa [(MvPolynomial.mem_harmonicSubmodule_iff.mp hP).2, map_zero] at hl
  have hΔrad : Δ rad x =
      4 * ‖x‖ ^ 2 * deriv (deriv ρ) (‖x‖ ^ 2) + 2 * (d : ℝ) * deriv ρ (‖x‖ ^ 2) := by
    simpa [finrank_euclideanSpace_fin] using (hρ_cd.of_le h2le).laplacian_comp_norm_sq x
  have hfderiv_h : fderiv ℝ h x x = (m : ℝ) * h x :=
    fderiv_eval_self_of_isHomogeneous (MvPolynomial.mem_harmonicSubmodule_iff.mp hP).1 x
  have hgrad_rad : ∇ rad x = (2 * deriv ρ (‖x‖ ^ 2)) • x := by
    refine (hasGradientAt_iff_hasFDerivAt.mpr
      ((((hρ_cd.differentiable (by simp) (‖x‖ ^ 2)).hasDerivAt).comp_hasFDerivAt x
        (hasStrictFDerivAt_norm_sq x).hasFDerivAt).congr_fderiv ?_)).gradient
    ext v; simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_apply,
      innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring
  have hρ1 (t : ℝ) : deriv ρ t = s ^ 2 * deriv (Real.besselJOrderReduced ν) (s ^ 2 * t) :=
    (((Real.contDiff_besselJOrderReduced ν).differentiable (by simp) (s ^ 2 * t)).hasDerivAt.comp t
      (by simpa using (hasDerivAt_id' t).const_mul (s ^ 2))).congr_deriv (mul_comm _ _) |>.deriv
  have hρ2 : deriv (deriv ρ) (‖x‖ ^ 2) =
      s ^ 4 * deriv (deriv (Real.besselJOrderReduced ν)) (s ^ 2 * ‖x‖ ^ 2) := by
    rw [funext hρ1]
    exact ((((Real.analyticAt_besselJOrderReduced ν
      (s ^ 2 * ‖x‖ ^ 2)).deriv.differentiableAt.hasDerivAt.comp (‖x‖ ^ 2)
      (by simpa using (hasDerivAt_id' (‖x‖ ^ 2)).const_mul (s ^ 2))).const_mul
      (s ^ 2)).congr_deriv (by ring)).deriv
  have hode := besselJOrderReduced_ode ν (s ^ 2 * ‖x‖ ^ 2)
  have hν_eq : 2 * (d : ℝ) + 4 * (m : ℝ) = 4 * (ν + 1) := by dsimp [ν, ballNu]; ring
  have hprod : Δ (fun y : EuclideanSpace ℝ (Fin d) ↦ h y * rad y) x = -s ^ 2 * (h x * rad x) := by
    rw [(hh_cd.contDiffAt.of_le h2le).laplacian_fun_mul (hrad_cd.contDiffAt.of_le h2le),
      hΔh, hΔrad, hgrad_rad, real_inner_smul_right, inner_gradient_left, hfderiv_h, hρ2, hρ1]
    dsimp only [rad, ρ]
    linear_combination h x * (s ^ 2 * hode) +
      h x * s ^ 2 * deriv (Real.besselJOrderReduced ν) (s ^ 2 * ‖x‖ ^ 2) * hν_eq
  set c : ℝ := (s / 2) ^ ν / √(Real.fourierBesselNormSq ν k)
  have hsmul : ballCartesianMode m k P = c • fun y : EuclideanSpace ℝ (Fin d) ↦ h y * rad y :=
    funext fun _ ↦ rfl
  rw [hsmul, InnerProductSpace.laplacian_smul _
    ((hh_cd.contDiffAt.of_le h2le).mul (hrad_cd.contDiffAt.of_le h2le)), hprod]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma ballCartesianMode_eq_polar {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (k : ℕ)
    {P : MvPolynomial (Fin d) ℝ} (hP : P.IsHomogeneous m) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ≠ 0) :
    ballCartesianMode m k P x =
      (‖x‖ ^ (1 - (d : ℝ) / 2) * Real.fourierBesselMode (ballNu d m) k ‖x‖) *
        MvPolynomial.sphereEval P
          ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩ := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hs_pos : 0 < ballFreq d m k := ballFreq_pos hd m k
  set ν := ballNu d m; set s := ballFreq d m k
  rw [Real.fourierBesselMode_def, show Real.besselJOrderZero ν (k + 1) = s from rfl,
    Real.besselJ_eq_rpow_mul_besselJOrderReduced,
    show s * ‖x‖ / 2 = (s / 2) * ‖x‖ by ring, Real.mul_rpow (by positivity) hx_pos.le,
    show (s * ‖x‖) ^ 2 = s ^ 2 * ‖x‖ ^ 2 by ring]
  have hpow : ‖x‖ ^ (1 - (d : ℝ) / 2) * ‖x‖ ^ ν = ‖x‖ ^ m := by
    rw [← Real.rpow_add hx_pos, show 1 - (d : ℝ) / 2 + ν = (m : ℝ) by dsimp [ν, ballNu]; ring,
      Real.rpow_natCast]
  dsimp only [ballCartesianMode]
  rw [hP.eval_eq_norm_pow_mul_sphereEval hx, ← hpow]; ring

private lemma ballCartesianMode_smul_sphere {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (k : ℕ)
    {P : MvPolynomial (Fin d) ℝ} (hP : P.IsHomogeneous m) {r : ℝ} (hr : 0 < r)
    (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ballCartesianMode m k P (r • (u : EuclideanSpace ℝ (Fin d))) =
      (r ^ (1 - (d : ℝ) / 2) * Real.fourierBesselMode (ballNu d m) k r) *
        MvPolynomial.sphereEval P u := by
  have hnorm : ‖r • (u : EuclideanSpace ℝ (Fin d))‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.le]
  have hne : r • (u : EuclideanSpace ℝ (Fin d)) ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hnorm; exact hr.ne hnorm
  rw [ballCartesianMode_eq_polar hd k hP hne]
  have hrad : ‖r • (u : EuclideanSpace ℝ (Fin d))‖ ^ (1 - (d : ℝ) / 2) *
      Real.fourierBesselMode (ballNu d m) k ‖r • (u : EuclideanSpace ℝ (Fin d))‖ =
      r ^ (1 - (d : ℝ) / 2) * Real.fourierBesselMode (ballNu d m) k r := by rw [hnorm]
  have hdir : (⟨‖r • (u : EuclideanSpace ℝ (Fin d))‖⁻¹ • (r • (u : EuclideanSpace ℝ (Fin d))),
      mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hne)⟩ :
      sphere (0 : EuclideanSpace ℝ (Fin d)) 1) = u := by
    refine Subtype.ext ?_; dsimp only; rw [hnorm, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  rw [hrad, hdir]

private lemma ballCartesianMode_eq_zero_of_mem_frontier {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (k : ℕ)
    {P : MvPolynomial (Fin d) ℝ} (hP : P.IsHomogeneous m) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ frontier (unitBallOpen d : Set (EuclideanSpace ℝ (Fin d)))) :
    ballCartesianMode m k P x = 0 := by
  rw [coe_unitBallOpen] at hx
  have hnot : x ∉ interior (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := hx.2
  rw [isOpen_ball.interior_eq, mem_ball_zero_iff, not_lt] at hnot
  have hnorm : ‖x‖ = 1 :=
    le_antisymm (mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hx.1)) hnot
  rw [ballCartesianMode_eq_polar hd k hP (fun h0 ↦ by simp [h0] at hnorm)]
  have hrad : Real.fourierBesselMode (ballNu d m) k ‖x‖ = 0 := by
    rw [hnorm]; exact Real.fourierBesselMode_one (by linarith [ballNu_nonneg hd m]) k
  rw [hrad, mul_zero, zero_mul]

private lemma exists_w1p0_ballCartesianMode {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (k : ℕ)
    {P : MvPolynomial (Fin d) ℝ} (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ m) :
    ∃ u : W1p0 volume (unitBallOpen d) 2,
      W1p.value (u : W1p volume (unitBallOpen d) 2)
        =ᵐ[volume.restrict (unitBallOpen d : Set (EuclideanSpace ℝ (Fin d)))]
          ballCartesianMode m k P ∧
      ∀ v : W1p0 volume (unitBallOpen d) 2,
        dirichletBilin u v = (ballFreq d m k) ^ 2 * dirichletL2Inner u v := by
  have hcd := contDiff_ballCartesianMode m k P
  obtain ⟨u, hu_val, hu_eig⟩ := exists_value_ae_eq_and_energyFormH1_eq_of_laplacian_eq
    (mu := volume) (Omega := unitBallOpen d) (w := ballCartesianMode m k P)
    (kappa := (ballFreq d m k) ^ 2)
    (by rw [coe_unitBallOpen]; exact isBounded_ball) (hcd.of_le (by simp)).contDiffOn
    hcd.continuous.continuousOn
    (fun x hx ↦ ballCartesianMode_eq_zero_of_mem_frontier hd k
      (MvPolynomial.mem_harmonicSubmodule_iff.mp hP).1 hx)
    (fun x _ ↦ laplacian_ballCartesianMode hP x)
  refine ⟨u, hu_val, fun v ↦ ?_⟩
  rw [dirichletBilin_eq_energyFormH1, hu_eig v, dirichletL2Inner_def]

end SmoothModes

/-! ### 2. Polar Hilbert Eigenbasis of `L²(B(0, 1))` and Spectral Identification -/

section PolarHilbertBasis

private abbrev UnitSphere (d : ℕ) := sphere (0 : EuclideanSpace ℝ (Fin d)) 1
private abbrev sphereVol (d : ℕ) : Measure (UnitSphere d) :=
  (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
private abbrev SphereHarmIdx (d : ℕ) := Σ m : ℕ, Fin (sphericalMultiplicity d m)

private lemma finrank_sphericalHarmonicToSphereLp_eq {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin d) m) =
      sphericalMultiplicity d m := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hinj := ContinuousMap.toLp_injective (E := ℝ) (p := 2) (𝕜 := ℝ) (sphereVol d)
  have heq := (Submodule.equivMapOfInjective
    (ContinuousMap.toLp 2 (sphereVol d) ℝ).toLinearMap
    hinj (MvPolynomial.sphericalHarmonicSubmodule (Fin d) m)).finrank_eq
  rw [MvPolynomial.sphericalHarmonicToSphereLpSubmodule_def, ← heq,
    ← sphericalMultiplicity_eq_finrank_sphericalHarmonicSubmodule hd m]

private def sphereHarmEquiv {d : ℕ} (hd : 2 ≤ d) :
    SphereHarmIdx d ≃
      Σ m : ℕ, Fin (Module.finrank ℝ
        (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin d) m)) :=
  Equiv.sigmaCongrRight fun m ↦ finCongr (finrank_sphericalHarmonicToSphereLp_eq hd m).symm

private def sphereHarmBasis {d : ℕ} (hd : 2 ≤ d) :
    HilbertBasis (SphereHarmIdx d) ℝ (Lp ℝ 2 (sphereVol d)) :=
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  HilbertBasis.mk
    ((MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin d)).orthonormal.comp
      (sphereHarmEquiv hd) (sphereHarmEquiv hd).injective)
    (by
      rw [(sphereHarmEquiv hd).surjective.range_comp]
      exact (MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin d)).dense_span.ge)

private lemma sphereHarmBasis_mem {d : ℕ} (hd : 2 ≤ d) (α : SphereHarmIdx d) :
    sphereHarmBasis hd α ∈ MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin d) α.1 := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rw [sphereHarmBasis, HilbertBasis.coe_mk, Function.comp_apply]
  exact MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (sphereHarmEquiv hd α)

private lemma exists_harmonicPoly_of_sphereHarmIdx {d : ℕ} (hd : 2 ≤ d) (α : SphereHarmIdx d) :
    ∃ P ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ α.1,
      ContinuousMap.toLp 2 (sphereVol d) ℝ (MvPolynomial.sphereEval P) = sphereHarmBasis hd α := by
  obtain ⟨Y, hY, htoLp⟩ := MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mp
    (sphereHarmBasis_mem hd α)
  obtain ⟨P, hP, rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY
  exact ⟨P, hP, htoLp⟩

private def sphereHarmonicPoly {d : ℕ} (hd : 2 ≤ d) (α : SphereHarmIdx d) :
    MvPolynomial (Fin d) ℝ := (exists_harmonicPoly_of_sphereHarmIdx hd α).choose
private lemma sphereHarmonicPoly_mem {d : ℕ} (hd : 2 ≤ d) (α : SphereHarmIdx d) :
    sphereHarmonicPoly hd α ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ α.1 :=
  (exists_harmonicPoly_of_sphereHarmIdx hd α).choose_spec.1
private lemma toLp_sphereEval_sphereHarmonicPoly {d : ℕ} (hd : 2 ≤ d) (α : SphereHarmIdx d) :
    ContinuousMap.toLp 2 (sphereVol d) ℝ
      (MvPolynomial.sphereEval (sphereHarmonicPoly hd α)) = sphereHarmBasis hd α :=
  (exists_harmonicPoly_of_sphereHarmIdx hd α).choose_spec.2
private def ballModeFn {d : ℕ} (hd : 2 ≤ d) (p : SphereHarmIdx d × ℕ) :
    EuclideanSpace ℝ (Fin d) → ℝ := ballCartesianMode p.1.1 p.2 (sphereHarmonicPoly hd p.1)
private def ballModeW1p0 {d : ℕ} (hd : 2 ≤ d) (p : SphereHarmIdx d × ℕ) :
    W1p0 volume (unitBallOpen d) 2 :=
  (exists_w1p0_ballCartesianMode hd p.2 (sphereHarmonicPoly_mem hd p.1)).choose
private def ballModeLp {d : ℕ} (hd : 2 ≤ d) (p : SphereHarmIdx d × ℕ) :
    Lp ℝ 2 (volume.restrict (unitBallOpen d : Set (EuclideanSpace ℝ (Fin d)))) :=
  W1p.value (ballModeW1p0 hd p : W1p volume (unitBallOpen d) 2)
private lemma coeFn_ballModeLp {d : ℕ} (hd : 2 ≤ d) (p : SphereHarmIdx d × ℕ) :
    ⇑(ballModeLp hd p)
      =ᵐ[volume.restrict (unitBallOpen d : Set (EuclideanSpace ℝ (Fin d)))] ballModeFn hd p :=
  (exists_w1p0_ballCartesianMode hd p.2 (sphereHarmonicPoly_mem hd p.1)).choose_spec.1
private lemma dirichletBilin_ballModeW1p0 {d : ℕ} (hd : 2 ≤ d) (p : SphereHarmIdx d × ℕ)
    (v : W1p0 volume (unitBallOpen d) 2) :
    dirichletBilin (ballModeW1p0 hd p) v =
      (ballFreq d p.1.1 p.2) ^ 2 * dirichletL2Inner (ballModeW1p0 hd p) v :=
  (exists_w1p0_ballCartesianMode hd p.2 (sphereHarmonicPoly_mem hd p.1)).choose_spec.2 v

private lemma inner_sphereEval_sphereHarmonicPoly {d : ℕ} (hd : 2 ≤ d) (α β : SphereHarmIdx d) :
    (∫ u : UnitSphere d, MvPolynomial.sphereEval (sphereHarmonicPoly hd α) u *
        MvPolynomial.sphereEval (sphereHarmonicPoly hd β) u ∂sphereVol d) =
      if α = β then 1 else 0 := by
  have hinner := ContinuousMap.inner_toLp (𝕜 := ℝ) (μ := sphereVol d)
    (MvPolynomial.sphereEval (sphereHarmonicPoly hd α))
    (MvPolynomial.sphereEval (sphereHarmonicPoly hd β))
  simp only [conj_trivial] at hinner
  have hcomm : (∫ u, MvPolynomial.sphereEval (sphereHarmonicPoly hd α) u *
        MvPolynomial.sphereEval (sphereHarmonicPoly hd β) u ∂sphereVol d) =
      ∫ u, MvPolynomial.sphereEval (sphereHarmonicPoly hd β) u *
        MvPolynomial.sphereEval (sphereHarmonicPoly hd α) u ∂sphereVol d :=
    integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
  rw [hcomm, ← hinner, toLp_sphereEval_sphereHarmonicPoly hd α,
    toLp_sphereEval_sphereHarmonicPoly hd β]
  exact orthonormal_iff_ite.mp (sphereHarmBasis hd).orthonormal α β

private lemma orthonormal_ballModeLp {d : ℕ} (hd : 2 ≤ d) : Orthonormal ℝ (ballModeLp hd) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  refine orthonormal_iff_ite.mpr fun p q ↦ ?_
  rw [L2.inner_def]
  have hae : (fun x ↦ ⟪ballModeLp hd p x, ballModeLp hd q x⟫_ℝ)
      =ᵐ[volume.restrict (unitBallOpen d : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ ballModeFn hd p x * ballModeFn hd q x := by
    filter_upwards [coeFn_ballModeLp hd p, coeFn_ballModeLp hd q] with x hp hq
    rw [hp, hq, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      mul_comm]
  rw [integral_congr_ae hae, coe_unitBallOpen]
  have hcont : Continuous (fun x ↦ ballModeFn hd p x * ballModeFn hd q x) :=
    (contDiff_ballCartesianMode _ _ _).continuous.mul (contDiff_ballCartesianMode _ _ _).continuous
  have hint : IntegrableOn (fun x ↦ ballModeFn hd p x * ballModeFn hd q x)
      (ball (0 : EuclideanSpace ℝ (Fin d)) 1) volume :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint, finrank_euclideanSpace_fin]
  set radP : ℝ → ℝ := fun r ↦ r ^ (1 - (d : ℝ) / 2) * Real.fourierBesselMode (ballNu d p.1.1) p.2 r
  set radQ : ℝ → ℝ := fun r ↦ r ^ (1 - (d : ℝ) / 2) * Real.fourierBesselMode (ballNu d q.1.1) q.2 r
  have hpolar : ∀ r ∈ Ioo (0 : ℝ) 1,
      r ^ (d - 1) • (∫ u : UnitSphere d, ballModeFn hd p (r • u.1) * ballModeFn hd q (r • u.1)
        ∂sphereVol d) = r ^ (d - 1) * (radP r * radQ r) * (if p.1 = q.1 then 1 else 0) :=
    fun r hr ↦ by
      have hcongr : (fun u : UnitSphere d ↦ ballModeFn hd p (r • u.1) * ballModeFn hd q (r • u.1)) =
          fun u ↦ (radP r * radQ r) * (MvPolynomial.sphereEval (sphereHarmonicPoly hd p.1) u *
            MvPolynomial.sphereEval (sphereHarmonicPoly hd q.1) u) := by
        ext u; dsimp only [ballModeFn, radP, radQ]
        rw [ballCartesianMode_smul_sphere hd p.2
            (MvPolynomial.mem_harmonicSubmodule_iff.mp (sphereHarmonicPoly_mem hd p.1)).1 hr.1 u,
          ballCartesianMode_smul_sphere hd q.2
            (MvPolynomial.mem_harmonicSubmodule_iff.mp (sphereHarmonicPoly_mem hd q.1)).1 hr.1 u]
        ring
      rw [hcongr, integral_const_mul, inner_sphereEval_sphereHarmonicPoly hd p.1 q.1, smul_eq_mul]
      ring
  rw [setIntegral_congr_fun measurableSet_Ioo hpolar]
  by_cases hpq1 : p.1 = q.1
  · have hrad_eq : ∀ r ∈ Ioo (0 : ℝ) 1, r ^ (d - 1) * (radP r * radQ r) *
        (if p.1 = q.1 then 1 else 0) = Real.fourierBesselMode (ballNu d p.1.1) p.2 r *
        Real.fourierBesselMode (ballNu d p.1.1) q.2 r * r := fun r hr ↦ by
      simp only [hpq1, ↓reduceIte, mul_one]; dsimp only [radP, radQ]; rw [hpq1]
      have hrpow : r ^ (d - 1) * r ^ (1 - (d : ℝ) / 2) * r ^ (1 - (d : ℝ) / 2) = r := by
        rw [← Real.rpow_natCast r (d - 1), ← Real.rpow_add hr.1, ← Real.rpow_add hr.1,
          Nat.cast_sub (by omega), show (d : ℝ) - (1 : ℕ) + (1 - (d : ℝ) / 2) +
            (1 - (d : ℝ) / 2) = 1 by push_cast; ring, Real.rpow_one]
      linear_combination Real.fourierBesselMode (ballNu d q.1.1) p.2 r *
        Real.fourierBesselMode (ballNu d q.1.1) q.2 r * hrpow
    rw [setIntegral_congr_fun measurableSet_Ioo hrad_eq,
      Real.integral_fourierBesselMode_mul_self_weight (ballNu_nonneg hd p.1.1) p.2 q.2]
    rcases p with ⟨α, k⟩; rcases q with ⟨β, l⟩
    dsimp only at hpq1 ⊢; subst hpq1; simp [Prod.ext_iff]
  · have hzero : ∀ r ∈ Ioo (0 : ℝ) 1, r ^ (d - 1) * (radP r * radQ r) *
        (if p.1 = q.1 then 1 else 0) = 0 := fun _ _ ↦ by simp only [hpq1, ↓reduceIte, mul_zero]
    have hpq : p ≠ q := fun h ↦ hpq1 (congrArg Prod.fst h)
    rw [setIntegral_congr_fun measurableSet_Ioo hzero, integral_zero]; simp only [hpq, ↓reduceIte]

private lemma integrableOn_Ioi_of_integrable_volumeIoiPow (k : ℕ) {g : ℝ → ℝ}
    (hg : Integrable (fun r : Ioi (0 : ℝ) ↦ g r.1) (Measure.volumeIoiPow k)) :
    IntegrableOn (fun r : ℝ ↦ r ^ k * g r) (Ioi (0 : ℝ)) volume := by
  have hm : Measurable (fun r : Ioi (0 : ℝ) ↦ ENNReal.ofReal (r.1 ^ k)) :=
    (measurable_subtype_coe.pow_const k).ennreal_ofReal
  have hwd := (integrable_withDensity_iff_integrable_smul' hm
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp hg
  let g' : ℝ → ℝ := fun r ↦ (ENNReal.ofReal (r ^ k)).toReal • g r
  refine ((integrableOn_iff_comap_subtypeVal (f := g') measurableSet_Ioi).mpr hwd).congr_fun
    (fun r (hr : 0 < r) ↦ ?_) measurableSet_Ioi
  dsimp only [g']; rw [ENNReal.toReal_ofReal (pow_nonneg hr.le k), smul_eq_mul]

private lemma inner_toLp_slice_eq {d : ℕ} {g : UnitSphere d → ℝ}
    (hg : MemLp g 2 (sphereVol d)) (Y : C(UnitSphere d, ℝ)) :
    ⟪ContinuousMap.toLp 2 (sphereVol d) ℝ Y, hg.toLp g⟫_ℝ = ∫ u, g u * Y u ∂sphereVol d := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [Y.coeFn_toLp (p := 2) (𝕜 := ℝ) (sphereVol d), hg.coeFn_toLp] with u hu1 hu2
  rw [hu1, hu2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]

private lemma norm_sq_toLp_slice_eq {d : ℕ} {g : UnitSphere d → ℝ}
    (hg : MemLp g 2 (sphereVol d)) : ‖hg.toLp g‖ ^ 2 = ∫ u, (g u) ^ 2 ∂sphereVol d := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with u hu
  rw [hu, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, sq]

private lemma ae_sphere_harmonic_integral_eq_zero {d : ℕ} (hd : 2 ≤ d)
    {f : Lp ℝ 2 (volume.restrict (unitBallOpen d : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_orth : ∀ u ∈ Submodule.span ℝ (Set.range (ballModeLp hd)), ⟪u, f⟫_ℝ = 0)
    (hf_memLp : MemLp f 2 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) 1)))
    {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₀ : f₀ = (ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator f)
    (hF_int : Integrable (fun q : UnitSphere d × Ioi (0 : ℝ) ↦ f₀ ((q.2 : ℝ) • q.1.1))
      ((sphereVol d).prod (Measure.volumeIoiPow (d - 1))))
    (hslice_memLp : ∀ᵐ r : ℝ ∂volume.restrict (Ioo (0 : ℝ) 1),
      MemLp (fun u : UnitSphere d ↦ f₀ (r • u.1)) 2 (sphereVol d))
    (hrad_sq_int : Integrable
      (fun r : ℝ ↦ r ^ (d - 1) * ∫ u : UnitSphere d, (f₀ (r • u.1)) ^ 2 ∂sphereVol d)
      (volume.restrict (Ioo (0 : ℝ) 1)))
    (α : SphereHarmIdx d) :
    ∀ᵐ r : ℝ ∂volume.restrict (Ioo (0 : ℝ) 1),
      ∫ u : UnitSphere d, f₀ (r • u.1) * MvPolynomial.sphereEval (sphereHarmonicPoly hd α) u
        ∂sphereVol d = 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  have : Fact (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) < ⊤) := ⟨measure_ball_lt_top⟩
  let Yα := MvPolynomial.sphereEval (sphereHarmonicPoly hd α)
  have hHα_int : Integrable (fun q : UnitSphere d × Ioi (0 : ℝ) ↦ f₀ ((q.2 : ℝ) • q.1.1) * Yα q.1)
      ((sphereVol d).prod (Measure.volumeIoiPow (d - 1))) := by
    refine (hF_int.norm.mul_const ‖Yα‖).mono'
      (hF_int.aestronglyMeasurable.mul (Yα.continuous.comp continuous_fst).aestronglyMeasurable)
      (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (Yα.norm_coe_le_norm q.1) (abs_nonneg _)
  have hproj_int : Integrable
      (fun r : ℝ ↦ r ^ (d - 1) * ∫ u : UnitSphere d, f₀ (r • u.1) * Yα u ∂sphereVol d)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (integrableOn_Ioi_of_integrable_volumeIoiPow (d - 1) hHα_int.integral_prod_right).mono_set
      Ioo_subset_Ioi_self
  let gα : ℝ → ℝ := fun r ↦
    r ^ (((d : ℝ) - 1) / 2) * ∫ u : UnitSphere d, f₀ (r • u.1) * Yα u ∂sphereVol d
  have hgα_meas : AEStronglyMeasurable gα (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hfactor : ContinuousOn (fun r : ℝ ↦ r ^ (((d : ℝ) - 1) / 2 - ((d - 1 : ℕ) : ℝ)))
        (Ioo (0 : ℝ) 1) :=
      fun r hr ↦ (ContinuousAt.rpow_const continuousAt_id (Or.inl hr.1.ne')).continuousWithinAt
    refine ((hfactor.aestronglyMeasurable measurableSet_Ioo).mul
      hproj_int.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Pi.mul_apply, ← mul_assoc, ← Real.rpow_natCast r (d - 1), ← Real.rpow_add hr.1,
      sub_add_cancel]
  have hgα_sq_int : Integrable (fun r ↦ (gα r) ^ 2) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine hrad_sq_int.mono' (hgα_meas.pow 2) ?_
    filter_upwards [hslice_memLp, ae_restrict_mem measurableSet_Ioo] with r hmem hr
    rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [gα]; rw [mul_pow]
    have hrpow : (r ^ (((d : ℝ) - 1) / 2)) ^ 2 = r ^ (d - 1) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr.1.le, Nat.cast_ofNat,
        div_mul_cancel₀ _ two_ne_zero, ← Nat.cast_one, ← Nat.cast_sub (by omega), Real.rpow_natCast]
    rw [hrpow]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr.1.le _)
    have hnormY : ‖ContinuousMap.toLp 2 (sphereVol d) ℝ Yα‖ = 1 := by
      rw [toLp_sphereEval_sphereHarmonicPoly hd α]; exact (sphereHarmBasis hd).orthonormal.1 α
    have hcs : |∫ u, f₀ (r • u.1) * Yα u ∂sphereVol d| ≤ ‖hmem.toLp _‖ := by
      rw [← inner_toLp_slice_eq hmem Yα, ← Real.norm_eq_abs]
      calc ‖⟪ContinuousMap.toLp 2 _ ℝ Yα, hmem.toLp _⟫_ℝ‖
          ≤ ‖ContinuousMap.toLp 2 _ ℝ Yα‖ * ‖hmem.toLp _‖ := norm_inner_le_norm _ _
        _ = ‖hmem.toLp _‖ := by rw [hnormY, one_mul]
    have hsq_le : (∫ u, f₀ (r • u.1) * Yα u ∂sphereVol d) ^ 2 ≤ ‖hmem.toLp _‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    linarith [norm_sq_toLp_slice_eq hmem]
  have hgα_memLp : MemLp gα 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (memLp_two_iff_integrable_sq hgα_meas).mpr hgα_sq_int
  have hgα_zero : hgα_memLp.toLp gα = 0 := by
    refine (Real.fourierBesselHilbertBasis ℝ (ballNu_nonneg hd α.1)).repr.injective ?_
    rw [map_zero]; ext k
    rw [lp.coeFn_zero, Pi.zero_apply, Real.fourierBesselHilbertBasis_repr_apply]
    have hae_g : (fun r ↦ (algebraMap ℝ ℝ) (Real.fourierBesselEnvelope (ballNu d α.1) k r) *
        hgα_memLp.toLp gα r) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun r ↦ r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1) •
          (∫ u : UnitSphere d, f₀ (r • u.1) * ballModeFn hd (α, k) (r • u.1) ∂sphereVol d) := by
      filter_upwards [hgα_memLp.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with r hgr hr
      rw [RCLike.algebraMap_eq_ofReal, RCLike.ofReal_real_eq_id, id_eq,
        finrank_euclideanSpace_fin, hgr, smul_eq_mul]; dsimp only [gα]
      have hcongr_u : (fun u : UnitSphere d ↦ f₀ (r • u.1) * ballModeFn hd (α, k) (r • u.1)) =
          fun u ↦ (r ^ (1 - (d : ℝ) / 2) * Real.fourierBesselMode (ballNu d α.1) k r) *
            (f₀ (r • u.1) * Yα u) := by
        ext u; dsimp only [ballModeFn, Yα]
        rw [ballCartesianMode_smul_sphere hd k
          (MvPolynomial.mem_harmonicSubmodule_iff.mp (sphereHarmonicPoly_mem hd α)).1 hr.1 u]
        ring
      rw [hcongr_u, integral_const_mul, Real.fourierBesselEnvelope_def, Real.sqrt_eq_rpow]
      have hr1 : r ^ ((1 : ℝ) / 2) * r ^ (((d : ℝ) - 1) / 2) = r ^ ((d : ℝ) / 2) := by
        rw [← Real.rpow_add hr.1, show (1 : ℝ) / 2 + ((d : ℝ) - 1) / 2 = (d : ℝ) / 2 by ring]
      have hr2 : r ^ (d - 1) * r ^ (1 - (d : ℝ) / 2) = r ^ ((d : ℝ) / 2) := by
        rw [← Real.rpow_natCast r (d - 1), ← Real.rpow_add hr.1, Nat.cast_sub (by omega),
          show (d : ℝ) - (1 : ℕ) + (1 - (d : ℝ) / 2) = (d : ℝ) / 2 by push_cast; ring]
      linear_combination Real.fourierBesselMode (ballNu d α.1) k r *
        (∫ u, f₀ (r • u.1) * Yα u ∂sphereVol d) * (hr1 - hr2)
    rw [integral_congr_ae hae_g]
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
      ).exists_bound_of_continuousOn
      (contDiff_ballCartesianMode α.1 k (sphereHarmonicPoly hd α)).continuous.continuousOn
    have hprod_int : IntegrableOn (fun x ↦ f₀ x * ballModeFn hd (α, k) x)
        (ball (0 : EuclideanSpace ℝ (Fin d)) 1) volume := by
      refine (((hf_memLp.integrable one_le_two).norm).mul_const M).mono'
        (((hf_memLp.integrable one_le_two).aestronglyMeasurable.congr
          (ae_restrict_mem measurableSet_ball |>.mono fun x hx ↦ by rw [hf₀, indicator_of_mem hx])
          ).mul (contDiff_ballCartesianMode _ _ _).continuous.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [hf₀, indicator_of_mem hx, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM x (ball_subset_closedBall hx)) (abs_nonneg _)
    rw [← TauCeti.setIntegral_ball_zero_eq_integral_Ioo hprod_int, ← coe_unitBallOpen]
    have horth_ak := hf_orth (ballModeLp hd (α, k)) (Submodule.subset_span ⟨(α, k), rfl⟩)
    rw [L2.inner_def] at horth_ak; rw [← horth_ak]; refine integral_congr_ae ?_
    have hmem_open : ∀ᵐ x ∂volume.restrict (unitBallOpen d : Set (EuclideanSpace ℝ (Fin d))),
        x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [← coe_unitBallOpen]; exact ae_restrict_mem (unitBallOpen d).isOpen.measurableSet
    filter_upwards [coeFn_ballModeLp hd (α, k), hmem_open] with x hmode hx
    rw [hf₀, indicator_of_mem hx, hmode, real_inner_eq_re_inner, RCLike.inner_apply,
      conj_trivial, RCLike.re_to_real]
  filter_upwards [hgα_memLp.coeFn_toLp, hgα_zero ▸ Lp.coeFn_zero ℝ 2 _,
    ae_restrict_mem measurableSet_Ioo] with r hgr hz hr
  exact (mul_eq_zero.mp (hgr.symm.trans hz)).resolve_left (Real.rpow_pos_of_pos hr.1 _).ne'

private lemma orthogonal_span_ballModeLp_eq_bot {d : ℕ} (hd : 2 ≤ d) :
    (Submodule.span ℝ (Set.range (ballModeLp hd)))ᗮ = ⊥ := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  have : Fact (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) < ⊤) := ⟨measure_ball_lt_top⟩
  rw [Submodule.eq_bot_iff]; intro f hf_orth; rw [Submodule.mem_orthogonal] at hf_orth
  have hf_memLp : MemLp f 2 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
    rw [← coe_unitBallOpen]; exact Lp.memLp f
  let f₀ : EuclideanSpace ℝ (Fin d) → ℝ := (ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator f
  have hf₀_int : Integrable f₀ volume :=
    IntegrableOn.integrable_indicator (hf_memLp.integrable one_le_two) measurableSet_ball
  have hf₀2_int : Integrable (fun x ↦ (f₀ x) ^ 2) volume := by
    refine (IntegrableOn.integrable_indicator hf_memLp.integrable_sq measurableSet_ball).congr
      (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 <;> simp [f₀, hx]
  have hF_int : Integrable (fun q : UnitSphere d × Ioi (0 : ℝ) ↦ f₀ ((q.2 : ℝ) • q.1.1))
      ((sphereVol d).prod (Measure.volumeIoiPow (d - 1))) := by
    have h := (TauCeti.integrable_and_integral_eq_integral_prod_toSphere f₀ hf₀_int).1
    rwa [finrank_euclideanSpace_fin] at h
  have hF2_int : Integrable (fun q : UnitSphere d × Ioi (0 : ℝ) ↦ (f₀ ((q.2 : ℝ) • q.1.1)) ^ 2)
      ((sphereVol d).prod (Measure.volumeIoiPow (d - 1))) := by
    have h := (TauCeti.integrable_and_integral_eq_integral_prod_toSphere
      (fun x ↦ (f₀ x) ^ 2) hf₀2_int).1
    rwa [finrank_euclideanSpace_fin] at h
  have hslice_memLp : ∀ᵐ r : ℝ ∂volume.restrict (Ioo (0 : ℝ) 1),
      MemLp (fun u : UnitSphere d ↦ f₀ (r • u.1)) 2 (sphereVol d) := by
    have hae1 := (TauCeti.ae_volumeIoiPow_iff (d - 1)
      (fun r ↦ Integrable (fun u : UnitSphere d ↦ f₀ (r • u.1)) (sphereVol d))).mp
      hF_int.prod_left_ae
    have hae2 := (TauCeti.ae_volumeIoiPow_iff (d - 1)
      (fun r ↦ Integrable (fun u : UnitSphere d ↦ (f₀ (r • u.1)) ^ 2) (sphereVol d))).mp
      hF2_int.prod_left_ae
    filter_upwards [ae_restrict_of_ae hae1, ae_restrict_of_ae hae2,
      ae_restrict_mem measurableSet_Ioo] with r hr1 hr2 hrIoo
    exact (memLp_two_iff_integrable_sq (hr1 hrIoo.1).aestronglyMeasurable).mpr (hr2 hrIoo.1)
  have hrad_sq_int : Integrable
      (fun r : ℝ ↦ r ^ (d - 1) * ∫ u : UnitSphere d, (f₀ (r • u.1)) ^ 2 ∂sphereVol d)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (integrableOn_Ioi_of_integrable_volumeIoiPow (d - 1) hF2_int.integral_prod_right).mono_set
      Ioo_subset_Ioi_self
  have hall_zero : ∀ᵐ r : ℝ ∂volume.restrict (Ioo (0 : ℝ) 1), ∀ α : SphereHarmIdx d,
      ∫ u : UnitSphere d, f₀ (r • u.1) * MvPolynomial.sphereEval (sphereHarmonicPoly hd α) u
        ∂sphereVol d = 0 :=
    ae_all_iff.mpr (ae_sphere_harmonic_integral_eq_zero hd hf_orth hf_memLp rfl hF_int
      hslice_memLp hrad_sq_int)
  have hslice_sq_zero : ∀ᵐ r : ℝ ∂volume.restrict (Ioo (0 : ℝ) 1),
      r ^ (d - 1) • (∫ u : UnitSphere d, (f₀ (r • u.1)) ^ 2 ∂sphereVol d) = 0 := by
    filter_upwards [hslice_memLp, hall_zero] with r hmem hall
    have htoLp_zero : hmem.toLp (fun u : UnitSphere d ↦ f₀ (r • u.1)) = 0 := by
      refine (sphereHarmBasis hd).repr.injective ?_
      rw [map_zero]; ext α
      rw [lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply,
        ← toLp_sphereEval_sphereHarmonicPoly hd α, inner_toLp_slice_eq hmem, hall α]
    have hsq0 : ∫ u : UnitSphere d, (f₀ (r • u.1)) ^ 2 ∂sphereVol d = 0 := by
      rw [← norm_sq_toLp_slice_eq hmem, htoLp_zero, norm_zero, zero_pow two_ne_zero]
    rw [hsq0, smul_zero]
  refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
  rw [L2.inner_def]
  have heq_f₀ : ∫ x in (unitBallOpen d : Set (EuclideanSpace ℝ (Fin d))), ⟪f x, f x⟫_ℝ =
      ∫ x in (unitBallOpen d : Set (EuclideanSpace ℝ (Fin d))), (f₀ x) ^ 2 := by
    refine setIntegral_congr_fun (unitBallOpen d).isOpen.measurableSet fun x hx ↦ ?_
    rw [coe_unitBallOpen] at hx
    rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      show f₀ x = f x from indicator_of_mem hx f, sq]
  rw [heq_f₀, coe_unitBallOpen, TauCeti.setIntegral_ball_zero_eq_integral_Ioo hf₀2_int.integrableOn,
    finrank_euclideanSpace_fin]
  exact integral_eq_zero_of_ae hslice_sq_zero

private lemma besselZero_index_sub_quarter_le {ν R : ℝ} (hν : 0 ≤ ν) {k : ℕ} (hk1 : 1 ≤ k)
    (hle : paperBesselZero ν k ≤ R) : (k : ℝ) - 1 / 4 ≤ R := by
  rw [paperBesselZero_def] at hle
  have hw := Real.sqrt_sub_quarter_sq_add_sq_le_besselJOrderZero hν hk1
  have h1 : √(((k : ℝ) - 1 / 4) ^ 2) ≤ √(((k : ℝ) - 1 / 4) ^ 2 + ν ^ 2) :=
    Real.sqrt_le_sqrt (by linarith [sq_nonneg ν])
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  rw [Real.sqrt_sq (by linarith)] at h1
  exact (h1.trans hw).trans hle

private lemma nat_le_max_add_one_of_sq_le {n : ℕ} {R : ℝ} (h : (n : ℝ) ^ 2 ≤ R) :
    (n : ℝ) ≤ max 0 R + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · push_cast; linarith [le_max_left 0 R]
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hle : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    exact le_trans (hle.trans h) ((le_max_right 0 R).trans (by linarith))

private lemma finite_ballMode_sublevel {d : ℕ} (hd : 2 ≤ d) (R : ℝ) :
    {p : SphereHarmIdx d × ℕ | (ballFreq d p.1.1 p.2) ^ 2 ≤ R}.Finite := by
  set M : ℕ := ⌊max 0 R + 1⌋₊ + 1
  let embS : (Σ a : Fin M, Fin (sphericalMultiplicity d a.1)) → SphereHarmIdx d :=
    fun x ↦ ⟨x.1.1, x.2⟩
  refine ((Set.finite_range embS).prod (Set.finite_Iio M)).subset fun ⟨⟨m, j⟩, k⟩ hp ↦ ?_
  dsimp only [mem_ofPred_eq, ballFreq] at hp; rw [← paperBesselZero_def] at hp
  have hR0 : 0 ≤ R := (sq_nonneg _).trans hp
  have hle := Real.le_sqrt_of_sq_le hp
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hm_le : (m : ℝ) ≤ √R := by
    have hlt := lt_paperBesselZero (ballNu_nonneg hd m) (Nat.succ_pos k)
    dsimp only [ballNu] at hlt hle; linarith
  have hk_le : (k : ℝ) ≤ √R := by
    have hk1 := besselZero_index_sub_quarter_le (ballNu_nonneg hd m) (Nat.succ_pos k) hle
    push_cast at hk1; linarith
  exact ⟨⟨⟨⟨m, Nat.lt_succ_of_le (Nat.le_floor (nat_le_max_add_one_of_sq_le
      (by simpa only [Real.sq_sqrt hR0] using pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 2)))⟩, j⟩,
      rfl⟩,
    Nat.lt_succ_of_le (Nat.le_floor (nat_le_max_add_one_of_sq_le
      (by simpa only [Real.sq_sqrt hR0] using pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le 2)))⟩

/-- Unconditional Bessel-zero formula for $\mathcal{N}^{\mathrm{D}}_{\mathbb{B}^d}(\lambda)$ across
all dimensions $d \ge 2$ and real parameters $\lambda \in \mathbb{R}$, reflecting the evenness
$\mathcal{N}^{\mathrm{D}}_{\mathbb{B}^d}(-\lambda) =
\mathcal{N}^{\mathrm{D}}_{\mathbb{B}^d}(\lambda)$. -/
theorem dirichletFreqCounting_unitBallOpen_eq_finsum_abs {d : ℕ} (hd : 2 ≤ d) (lam : ℝ) :
    dirichletFreqCounting (unitBallOpen d) lam =
      ∑ᶠ m : ℕ, sphericalMultiplicity d m *
        {k : ℕ | 1 ≤ k ∧ paperBesselZero ((m : ℝ) + (d : ℝ) / 2 - 1) k ≤ |lam|}.ncard := by
  have hne0 : 0 < sphericalMultiplicity d 0 := by rw [sphericalMultiplicity_zero]; exact zero_lt_one
  have : Nonempty (SphereHarmIdx d) := ⟨⟨0, ⟨0, hne0⟩⟩⟩
  have : Infinite (SphereHarmIdx d × ℕ) := Prod.infinite_of_right
  let κ₀ : SphereHarmIdx d × ℕ → ℝ := fun p ↦ (ballFreq d p.1.1 p.2) ^ 2
  obtain ⟨e, he_mono⟩ := exists_equiv_monotone_comp_of_finite_setOf_le κ₀
    (finite_ballMode_sublevel hd)
  have he_tend := tendsto_comp_atTop_of_finite_setOf_le (finite_ballMode_sublevel hd) e.injective
  have horth_bot : (Submodule.span ℝ (Set.range (ballModeLp hd ∘ e)))ᗮ = ⊥ := by
    rw [e.surjective.range_comp]; exact orthogonal_span_ballModeLp_eq_bot hd
  let B : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (unitBallOpen d : Set (EuclideanSpace ℝ (Fin d))))) :=
    HilbertBasis.mkOfOrthogonalEqBot ((orthonormal_ballModeLp hd).comp e e.injective) horth_bot
  have hB_apply (n : ℕ) : B n = ballModeLp hd (e n) :=
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) n
  have hident := dirichletVariationalEigenvalue_and_counting_of_hilbertBasis
    (Omega := unitBallOpen d) (basis := B) he_mono he_tend (eigvec := ballModeW1p0 hd ∘ e)
    (fun n ↦ (hB_apply n).symm) (fun n w ↦ dirichletBilin_ballModeW1p0 hd (e n) w)
  rw [dirichletFreqCounting_def, hident.2.2.1 (lam ^ 2),
    show ({n : ℕ | (κ₀ ∘ e) n ≤ lam ^ 2}).ncard = ({p : SphereHarmIdx d × ℕ | κ₀ p ≤ lam ^ 2}).ncard
      by rw [← Set.ncard_image_of_injective _ e.injective]; congr 1; ext p; exact
        ⟨fun ⟨n, hn, hnp⟩ ↦ hnp ▸ hn, fun hp ↦ ⟨e.symm p, by simpa using hp, e.apply_symm_apply p⟩⟩]
  have hsq_iff (p : SphereHarmIdx d × ℕ) :
      κ₀ p ≤ lam ^ 2 ↔ paperBesselZero ((p.1.1 : ℝ) + (d : ℝ) / 2 - 1) (p.2 + 1) ≤ |lam| := by
    dsimp only [κ₀, ballFreq, ballNu]
    rw [← paperBesselZero_def, sq_le_sq,
      abs_of_pos (paperBesselZero_pos (ballNu_nonneg' hd p.1.1) (Nat.succ_pos p.2))]
  set M : ℕ := ⌊max 0 (lam ^ 2) + 1⌋₊ + 1
  let Sm0 : ℕ → Set ℕ := fun m ↦
    {k : ℕ | paperBesselZero ((m : ℝ) + (d : ℝ) / 2 - 1) (k + 1) ≤ |lam|}
  have hSm0_fin (m : ℕ) : (Sm0 m).Finite := by
    refine (Set.finite_Iio M).subset fun k (hk : paperBesselZero _ _ ≤ |lam|) ↦ ?_
    have hle := besselZero_index_sub_quarter_le (ballNu_nonneg' hd m) (Nat.succ_pos k) hk
    have hk_abs : (k : ℝ) ≤ |lam| := by push_cast at hle; linarith
    have hk_sq : (k : ℝ) ^ 2 ≤ lam ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (Nat.cast_nonneg k) hk_abs 2
    exact Nat.lt_succ_of_le (Nat.le_floor (nat_le_max_add_one_of_sq_le hk_sq))
  classical
  let emb : (Σ m : ℕ, Fin (sphericalMultiplicity d m) × ℕ) ↪ SphereHarmIdx d × ℕ :=
    ⟨fun x ↦ (⟨x.1, x.2.1⟩, x.2.2), fun ⟨ma, ja, ka⟩ ⟨mb, jb, kb⟩ h ↦ by
      injection h with h1 h2; cases h1; cases h2; rfl⟩
  let Fset : Finset (SphereHarmIdx d × ℕ) :=
    ((Finset.range M).sigma fun m ↦
      (Finset.univ : Finset (Fin (sphericalMultiplicity d m))) ×ˢ (hSm0_fin m).toFinset).map emb
  have hset_eq : {p : SphereHarmIdx d × ℕ | κ₀ p ≤ lam ^ 2} = (Fset : Set _) := by
    ext ⟨⟨m, j⟩, k⟩
    simp only [mem_ofPred_eq, hsq_iff, Fset, emb, Finset.mem_coe, Finset.mem_map, Finset.mem_sigma,
      Finset.mem_range, Finset.mem_product, Finset.mem_univ, Set.Finite.mem_toFinset, true_and]
    refine ⟨fun hk ↦ ?_, ?_⟩
    · have hlt_z := lt_paperBesselZero (ballNu_nonneg' hd m) (Nat.succ_pos k)
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hm_sq : (m : ℝ) ^ 2 ≤ lam ^ 2 := by
        have hm_le : (m : ℝ) ≤ |lam| := by linarith
        simpa only [sq_abs] using pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 2
      exact ⟨⟨m, j, k⟩, ⟨Nat.lt_succ_of_le (Nat.le_floor (nat_le_max_add_one_of_sq_le hm_sq)), hk⟩,
        rfl⟩
    · rintro ⟨⟨m', j', k'⟩, ⟨_, hk'⟩, heq⟩
      change ((⟨m', j'⟩ : SphereHarmIdx d), k') = ((⟨m, j⟩ : SphereHarmIdx d), k) at heq
      injection heq with h1 h2; cases h1; cases h2; exact hk'
  rw [hset_eq, Set.ncard_coe_finset, Finset.card_map, Finset.card_sigma]
  have hSm0_card (m : ℕ) : (hSm0_fin m).toFinset.card =
      {k : ℕ | 1 ≤ k ∧ paperBesselZero ((m : ℝ) + (d : ℝ) / 2 - 1) k ≤ |lam|}.ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset,
      ← Set.ncard_image_of_injective _ (fun _ _ h ↦ Nat.add_right_cancel (m := 1) h)]
    congr 1; ext k; simp only [mem_image, Sm0, mem_ofPred_eq]
    exact ⟨by rintro ⟨j, hj, rfl⟩; exact ⟨Nat.succ_pos j, hj⟩,
      fun ⟨hk1, hk⟩ ↦ ⟨k - 1, by rwa [Nat.sub_add_cancel hk1], Nat.sub_add_cancel hk1⟩⟩
  have hterm_eq (m : ℕ) : ((Finset.univ : Finset (Fin (sphericalMultiplicity d m))) ×ˢ
      (hSm0_fin m).toFinset).card = sphericalMultiplicity d m *
      {k : ℕ | 1 ≤ k ∧ paperBesselZero ((m : ℝ) + (d : ℝ) / 2 - 1) k ≤ |lam|}.ncard := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, hSm0_card]
  simp_rw [hterm_eq]; symm
  refine finsum_eq_sum_of_support_subset _ (s := Finset.range M) fun m hm ↦ ?_
  rw [Function.mem_support] at hm; rw [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  have hm_gt : max 0 (lam ^ 2) + 1 < (m : ℝ) := by
    have h2 : max 0 (lam ^ 2) + 1 < (⌊max 0 (lam ^ 2) + 1⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : (⌊max 0 (lam ^ 2) + 1⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast not_lt.mp hge
    linarith
  have habs_le : |lam| ≤ max 0 (lam ^ 2) + 1 := by
    by_cases h1 : |lam| ≤ 1
    · linarith [le_max_left 0 (lam ^ 2)]
    · have hsq : |lam| ≤ |lam| ^ 2 := by nlinarith
      rw [sq_abs] at hsq; linarith [le_max_right 0 (lam ^ 2)]
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hle_nu : |lam| ≤ (m : ℝ) + (d : ℝ) / 2 - 1 := by linarith
  rw [ncard_paperBesselZero_eq_zero_of_le (ballNu_nonneg' hd m) hle_nu, mul_zero] at hm
  exact hm rfl

end PolarHilbertBasis

/-! ### 3. Ball Dirichlet Counting Formulas and Shifted-Lattice Upper Bound -/

section CountingFormulas

/-- Exact Bessel-zero representation of the Dirichlet frequency counting function on the
$d$-dimensional unit ball $\mathbb{B}^d$ for $d \ge 2$ and $\lambda \ge 0$. -/
theorem dirichletFreqCounting_unitBallOpen_eq_finsum {d : ℕ} (hd : 2 ≤ d) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    dirichletFreqCounting (unitBallOpen d) lam =
      ∑ᶠ m : ℕ, sphericalMultiplicity d m *
        {k : ℕ | 1 ≤ k ∧ paperBesselZero ((m : ℝ) + (d : ℝ) / 2 - 1) k ≤ lam}.ncard := by
  rw [dirichletFreqCounting_unitBallOpen_eq_finsum_abs hd lam, abs_of_nonneg hlam]

/-- Finite-sum representation of $\mathcal{N}^{\mathrm{D}}_{\mathbb{B}^d}(\lambda)$ over angular
momentum shells $0 \le m \le \lfloor \lambda - d / 2 + 1 \rfloor_+$ for $d \ge 2$ and
$\lambda \ge 0$. -/
theorem dirichletFreqCounting_unitBallOpen_eq_sum {d : ℕ} (hd : 2 ≤ d) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    dirichletFreqCounting (unitBallOpen d) lam =
      ∑ m ∈ Finset.Icc 0 (Nat.floor (lam - (d : ℝ) / 2 + 1)),
        sphericalMultiplicity d m *
          {k : ℕ | 1 ≤ k ∧ paperBesselZero ((m : ℝ) + (d : ℝ) / 2 - 1) k ≤ lam}.ncard := by
  rw [dirichletFreqCounting_unitBallOpen_eq_finsum hd hlam,
    finsum_sphericalMultiplicity_mul_ncard_paperBesselZero_eq hd lam]
  split_ifs with hlt
  · have hfloor : Nat.floor (lam - (d : ℝ) / 2 + 1) = 0 := Nat.floor_of_nonpos (by linarith)
    rw [Finset.sum_empty, hfloor, Finset.Icc_self, Finset.sum_singleton, Nat.cast_zero, zero_add,
      ncard_paperBesselZero_eq_zero_of_le (by simpa using ballNu_nonneg' hd 0) hlt.le, mul_zero]
  · rfl

/-- Integer-floor finite-sum representation of $\mathcal{N}^{\mathrm{D}}_{\mathbb{B}^d}(\lambda)$
for $d \ge 2$ and $\lambda \ge 0$, evaluating to the empty sum when
$\lfloor \lambda - d / 2 + 1 \rfloor < 0$. -/
theorem dirichletFreqCounting_unitBallOpen_eq_int_sum {d : ℕ} (hd : 2 ≤ d) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    dirichletFreqCounting (unitBallOpen d) lam =
      ∑ m ∈ Finset.Icc (0 : ℤ) ⌊lam - (d : ℝ) / 2 + 1⌋,
        sphericalMultiplicity d m.toNat *
          {k : ℕ | 1 ≤ k ∧ paperBesselZero ((m.toNat : ℝ) + (d : ℝ) / 2 - 1) k ≤ lam}.ncard := by
  rw [dirichletFreqCounting_unitBallOpen_eq_finsum hd hlam,
    finsum_sphericalMultiplicity_mul_ncard_paperBesselZero_eq hd lam]
  split_ifs with hlt
  · have hneg : ⌊lam - (d : ℝ) / 2 + 1⌋ < 0 := Int.floor_lt.mpr (by push_cast; linarith)
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, Finset.sum_empty]
  · have hnn : 0 ≤ lam - (d : ℝ) / 2 + 1 := by linarith
    rw [← Int.natCast_floor_eq_floor hnn]
    refine Finset.sum_bij (fun (m : ℕ) _ ↦ (m : ℤ))
      (fun m hm ↦ Finset.mem_Icc.mpr ⟨Nat.cast_nonneg m,
        by exact_mod_cast (Finset.mem_Icc.mp hm).2⟩)
      (fun _ _ _ _ h ↦ Int.ofNat.inj h)
      (fun z hz ↦ ⟨z.toNat, Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩,
        Int.toNat_of_nonneg (Finset.mem_Icc.mp hz).1⟩)
      (fun m _ ↦ by simp)
    have hz1 := (Finset.mem_Icc.mp hz).1; have hz2 := (Finset.mem_Icc.mp hz).2; omega

/-- Low-frequency vanishing $\mathcal{N}^{\mathrm{D}}_{\mathbb{B}^d}(\lambda) = 0$ whenever
$d \ge 2$ and $0 \le \lambda < d / 2 - 1$. -/
theorem dirichletFreqCounting_unitBallOpen_eq_zero_of_lt {d : ℕ} (hd : 2 ≤ d) {lam : ℝ}
    (hlam : 0 ≤ lam) (hlt : lam < (d : ℝ) / 2 - 1) :
    dirichletFreqCounting (unitBallOpen d) lam = 0 := by
  rw [dirichletFreqCounting_unitBallOpen_eq_int_sum hd hlam]
  have hneg : ⌊lam - (d : ℝ) / 2 + 1⌋ < 0 := Int.floor_lt.mpr (by push_cast; linarith)
  rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- Planar specialization of $\mathcal{N}^{\mathrm{D}}_{\mathbb{D}}(\lambda)$ for $\lambda \ge 0$,
separating the radial $m = 0$ shell from the multiplicity-$2$ angular shells $1 \le m \le
\lfloor \lambda \rfloor$. -/
theorem dirichletFreqCounting_unitDiskOpen_eq {lam : ℝ} (hlam : 0 ≤ lam) :
    dirichletFreqCounting unitDiskOpen lam =
      {k : ℕ | 1 ≤ k ∧ paperBesselZero 0 k ≤ lam}.ncard +
        2 * ∑ m ∈ Finset.Icc 1 (Nat.floor lam),
          {k : ℕ | 1 ≤ k ∧ paperBesselZero (m : ℝ) k ≤ lam}.ncard := by
  rw [dirichletFreqCounting_unitBallOpen_eq_sum (le_rfl : 2 ≤ 2) hlam,
    show lam - (2 : ℕ) / 2 + 1 = lam by push_cast; ring,
    show Finset.Icc 0 (Nat.floor lam) = insert 0 (Finset.Icc 1 (Nat.floor lam)) by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp), sphericalMultiplicity_zero, one_mul,
    show ((0 : ℕ) : ℝ) + (2 : ℕ) / 2 - 1 = 0 by push_cast; ring]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [sphericalMultiplicity_two_pos (Finset.mem_Icc.mp hm).1,
    show (m : ℝ) + (2 : ℕ) / 2 - 1 = (m : ℝ) by push_cast; ring]

/-- **Non-asymptotic Dirichlet lattice-point upper bound on Euclidean balls**: for every dimension
$d \ge 2$ and $\lambda \ge 0$,
$\mathcal{N}^{\mathrm{D}}_{\mathbb{B}^d}(\lambda) \le P^{\mathrm{D}}_d(\lambda)$. -/
theorem dirichletFreqCounting_unitBallOpen_le_dirichletLatticeCount {d : ℕ} (hd : 2 ≤ d)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    dirichletFreqCounting (unitBallOpen d) lam ≤ dirichletLatticeCount d lam := by
  rw [dirichletFreqCounting_unitBallOpen_eq_finsum hd hlam]
  exact finsum_sphericalMultiplicity_mul_ncard_paperBesselZero_le hd lam

end CountingFormulas

/-! ### 4. Source Discrepancy Counterexamples -/

section ErrataCounterexamples

private lemma paperBesselZero_one_one_lt_four : paperBesselZero 1 1 < 4 := by
  have h := Real.besselJOrderZero_lt_add_half_sub_quarter_mul_pi
    (by norm_num : (1 / 2 : ℝ) < 1) (le_rfl : 1 ≤ 1)
  rw [paperBesselZero_def]; push_cast at h; linarith [Real.pi_lt_d2]

private lemma paperBesselZero_zero_one_lt_four : paperBesselZero 0 1 < 4 := by
  have hint := (Real.besselJOrderZero_lt_add_one_lt_succ (by norm_num : (-1 : ℝ) < 0)
    (le_rfl : 1 ≤ 1)).1
  rw [zero_add, ← paperBesselZero_def, ← paperBesselZero_def] at hint
  exact hint.trans paperBesselZero_one_one_lt_four

/-- Counterexample to omitting $\lambda \ge 0$ in the unit-ball Dirichlet Bessel-zero counting
formulas: on the unit disk $\mathbb{D}$ at $\lambda = -4 < 0$,
$\mathcal{N}^{\mathrm{D}}_{\mathbb{D}}(-4) = \mathcal{N}^{\mathrm{D}}_{\mathbb{D}}(4) > 0$, whereas
every Bessel-zero count $\#\{k \ge 1 : j_{\nu, k} \le -4\}$ vanishes since $j_{\nu, k} > 0$. -/
theorem dirichletFreqCounting_unitDiskOpen_neg_four_pos :
    0 < dirichletFreqCounting unitDiskOpen (-4) := by
  rw [dirichletFreqCounting_neg, dirichletFreqCounting_unitDiskOpen_eq (by norm_num : (0 : ℝ) ≤ 4)]
  have hfin : {k : ℕ | 1 ≤ k ∧ paperBesselZero 0 k ≤ 4}.Finite :=
    (Set.finite_Iio 6).subset fun k ⟨hk1, hk4⟩ ↦ by
      have hk_lt : (k : ℝ) < 6 := by linarith [besselZero_index_sub_quarter_le le_rfl hk1 hk4]
      exact_mod_cast hk_lt
  have hpos : 0 < {k : ℕ | 1 ≤ k ∧ paperBesselZero 0 k ≤ 4}.ncard :=
    (Set.ncard_pos hfin).mpr ⟨1, le_rfl, paperBesselZero_zero_one_lt_four.le⟩
  omega

/-- Summing the constant pair-set cardinality
$\#\{(m, k) \in \mathbb{N}^2 : 1 \le m \wedge 1 \le k \wedge j_{m, k} \le 4\}$ over
$1 \le m \le \lfloor 4 \rfloor_+$ strictly exceeds $\mathcal{N}^{\mathrm{D}}_{\mathbb{D}}(4)$. -/
theorem double_m_dirichlet_sum_gt_dirichletFreqCounting :
    dirichletFreqCounting unitDiskOpen 4 <
      {k : ℕ | 1 ≤ k ∧ paperBesselZero 0 k ≤ 4}.ncard +
        2 * Finset.sum (Finset.Icc 1 (Nat.floor (4 : ℝ)))
          (Function.const ℕ
            {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ paperBesselZero (p.1 : ℝ) p.2 ≤ 4}.ncard) := by
  rw [dirichletFreqCounting_unitDiskOpen_eq (by norm_num : (0 : ℝ) ≤ 4)]
  let Pset : Set (ℕ × ℕ) := {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ paperBesselZero (p.1 : ℝ) p.2 ≤ 4}
  have hP_fin : Pset.Finite :=
    ((Set.finite_Iio 5).prod (Set.finite_Iio 6)).subset fun ⟨m, k⟩ ⟨_, hk1, hle⟩ ↦ by
      have hm5 : (m : ℝ) < 5 := by
        linarith [(lt_paperBesselZero (Nat.cast_nonneg m) hk1).trans_le hle]
      have hk6 : (k : ℝ) < 6 := by
        linarith [besselZero_index_sub_quarter_le (Nat.cast_nonneg m) hk1 hle]
      exact ⟨by exact_mod_cast hm5, by exact_mod_cast hk6⟩
  have hP_pos : 0 < Pset.ncard := (Set.ncard_pos hP_fin).mpr
    ⟨(1, 1), le_rfl, le_rfl, by simpa using paperBesselZero_one_one_lt_four.le⟩
  have hfl : Nat.floor (4 : ℝ) = 4 := by norm_num
  have hrhs : Finset.sum (Finset.Icc 1 (Nat.floor (4 : ℝ))) (Function.const ℕ Pset.ncard) =
      4 * Pset.ncard := by
    rw [hfl]; change ∑ _ ∈ Finset.Icc 1 4, Pset.ncard = 4 * Pset.ncard
    rw [Finset.sum_const, show (Finset.Icc 1 4).card = 4 by decide, smul_eq_mul]
  have hshell_le (m : ℕ) (hm : 1 ≤ m) :
      {k : ℕ | 1 ≤ k ∧ paperBesselZero (m : ℝ) k ≤ 4}.ncard ≤ Pset.ncard := by
    have hinj : Function.Injective (fun k : ℕ ↦ (m, k)) := fun _ _ h ↦ (Prod.mk.inj h).2
    rw [← Set.ncard_image_of_injective _ hinj]
    exact Set.ncard_le_ncard (fun _ ⟨k, ⟨hk1, hle⟩, hmk⟩ ↦ hmk ▸ ⟨hm, hk1, hle⟩) hP_fin
  have hshell4 : {k : ℕ | 1 ≤ k ∧ paperBesselZero ((4 : ℕ) : ℝ) k ≤ 4}.ncard = 0 :=
    ncard_paperBesselZero_eq_zero_of_le (by positivity) (by norm_num)
  rw [hrhs, hfl, show Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  have := hshell_le 1 (by omega); have := hshell_le 2 (by omega); have := hshell_le 3 (by omega)
  rw [hshell4]; omega

end ErrataCounterexamples

end Papers.arxiv_2203_07696

end
