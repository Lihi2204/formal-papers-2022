module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Casadio Tarabusi, Massimo A.
   Picardello, "Spherical functions and spectrum of the Laplacian on semi-homogeneous trees",
   arXiv:2208.00910, https://arxiv.org/abs/2208.00910, DOI:
   https://doi.org/10.1007/s11118-025-10244-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00910.Spectra
public import Papers.arxiv_2208_00910.SphericalFunctions
public import Papers.arxiv_2208_00910.GeneralizedHittingAsymptotics
public import Papers.arxiv_2208_00910.GeneralizedHitting
public import Papers.arxiv_2208_00910.RadialWalk
public import PaperLib.Combinatorics.SimpleGraph.SemiHomogeneousTree

import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Connected.Basic

/-!
# Spectral Geometry: Ellipse Boundary, Connectedness Transition, and Non-Ellipticity

Formalization of Section 9 geometric spectral results of Casadio Tarabusi and Picardello
(`arXiv:2208.00910v1`) under standard Lean axioms:

1. **Ellipse boundary parametrization**: `sigmaBoundaryCurve` and exact identification with
   `frontier (sigmaEllipse qPlus qMinus p)` (`theo:the_spectrum_of_M1`).
2. **Connectedness transition**: Hölder-conjugate critical exponents `p_*` and `p^*`, exact
   origin-containment threshold (`rem:spectrum_in_the_variable_gamma^2`), isolatedness of `0` and
   left/right spectral split when `p_* < p < p^*`, and exact iff criterion for connectedness of
   `spectrum ℂ (laplacianCLM h p)`.
3. **Non-ellipticity of `S_p`** (repaired `prop:ellipses_and_their_squares`): exact identity
   `α^2 - η^2 - β^2 = -((q_+ - q_-) / ((q_+ + 1)(q_- + 1)))^2` and proof that neither
   `spectrum ℂ (laplacianCLM h p)` nor its punctured version equals a centered ellipse when
   `qPlus ≠ qMinus`.

## Source correspondence

`ArxiV-Semihomogeneous_spectra_2022-12-18.tex`:
Section 9 (`theo:the_spectrum_of_M1`, `rem:spectrum_in_the_variable_gamma^2`,
`prop:ellipses_and_their_squares`).
-/

public section

namespace Papers.arxiv_2208_00910

open SimpleGraph Filter Topology
open scoped ENNReal NNReal

private lemma one_lt_qmean_sg {qPlus qMinus : ℕ} (hp : 1 < qPlus) (hm : 1 < qMinus) :
    1 < qmean qPlus qMinus := by
  rw [qmean_def, Real.lt_sqrt zero_le_one, one_pow]
  exact_mod_cast lt_of_lt_of_le hp (Nat.le_mul_of_pos_right qPlus (zero_lt_one.trans hm))

/-! ### 1. Boundary Parametrization of $\Sigma_p$ -/

section BoundaryCurve

/-- Analytic boundary parametrization `b(θ)` of `sigmaEllipse qPlus qMinus p`
(`theo:the_spectrum_of_M1`). -/
noncomputable def sigmaBoundaryCurve (qPlus qMinus : ℕ) (p : ℝ≥0∞) (θ : ℝ) : ℂ :=
  ⟨sigmaCenter qPlus qMinus +
      (2 * qmean qPlus qMinus / (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1))) *
        Real.cosh ((1 - 2 / p.toReal) * Real.log (qmean qPlus qMinus)) * Real.cos θ,
    (2 * qmean qPlus qMinus / (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1))) *
      Real.sinh ((1 - 2 / p.toReal) * Real.log (qmean qPlus qMinus)) * Real.sin θ⟩

theorem sigmaBoundaryCurve_re (qPlus qMinus : ℕ) (p : ℝ≥0∞) (θ : ℝ) :
    (sigmaBoundaryCurve qPlus qMinus p θ).re =
      sigmaCenter qPlus qMinus +
        (2 * qmean qPlus qMinus / (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1))) *
          Real.cosh ((1 - 2 / p.toReal) * Real.log (qmean qPlus qMinus)) * Real.cos θ := by
  rfl

theorem sigmaBoundaryCurve_im (qPlus qMinus : ℕ) (p : ℝ≥0∞) (θ : ℝ) :
    (sigmaBoundaryCurve qPlus qMinus p θ).im =
      (2 * qmean qPlus qMinus / (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1))) *
        Real.sinh ((1 - 2 / p.toReal) * Real.log (qmean qPlus qMinus)) * Real.sin θ := by
  rfl

private lemma two_qmean_mul_cosh_div_eq_sigmaSemiMajor {qPlus qMinus : ℕ} (hp : 0 < qPlus)
    (hm : 0 < qMinus) (p : ℝ≥0∞) :
    (2 * qmean qPlus qMinus / (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1))) *
        Real.cosh ((1 - 2 / p.toReal) * Real.log (qmean qPlus qMinus)) =
      sigmaSemiMajor qPlus qMinus p := by
  have hqm_pos := qmean_pos hp hm
  have htau : tauExp p = |1 - 2 / p.toReal| := by rw [tauExp_def, abs_sub_comm]
  rw [sigmaSemiMajor_def, htau, Real.cosh_eq]
  have he1 : Real.exp ((1 - 2 / p.toReal) * Real.log (qmean qPlus qMinus)) =
      (qmean qPlus qMinus) ^ (1 - 2 / p.toReal) := by
    rw [Real.rpow_def_of_pos hqm_pos, mul_comm]
  have he2 : Real.exp (-((1 - 2 / p.toReal) * Real.log (qmean qPlus qMinus))) =
      (qmean qPlus qMinus) ^ (-(1 - 2 / p.toReal)) := by
    rw [Real.rpow_def_of_pos hqm_pos, neg_mul_eq_neg_mul, mul_comm]
  rw [he1, he2]
  rcases le_or_gt 0 (1 - 2 / p.toReal) with h | h
  · rw [abs_of_nonneg h]
    have ha : qmean qPlus qMinus * (qmean qPlus qMinus) ^ (1 - 2 / p.toReal) =
        (qmean qPlus qMinus) ^ (1 + (1 - 2 / p.toReal)) := by
      nth_rw 1 [← Real.rpow_one (qmean qPlus qMinus)]; rw [← Real.rpow_add hqm_pos]
    have hb : qmean qPlus qMinus * (qmean qPlus qMinus) ^ (-(1 - 2 / p.toReal)) =
        (qmean qPlus qMinus) ^ (1 - (1 - 2 / p.toReal)) := by
      nth_rw 1 [← Real.rpow_one (qmean qPlus qMinus)]
      rw [← Real.rpow_add hqm_pos, ← sub_eq_add_neg]
    linear_combination (ha + hb) / (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1))
  · rw [abs_of_neg h]
    have ha : qmean qPlus qMinus * (qmean qPlus qMinus) ^ (1 - 2 / p.toReal) =
        (qmean qPlus qMinus) ^ (1 - -(1 - 2 / p.toReal)) := by
      nth_rw 1 [← Real.rpow_one (qmean qPlus qMinus)]
      rw [← Real.rpow_add hqm_pos]; congr 1; ring
    have hb : qmean qPlus qMinus * (qmean qPlus qMinus) ^ (-(1 - 2 / p.toReal)) =
        (qmean qPlus qMinus) ^ (1 + -(1 - 2 / p.toReal)) := by
      nth_rw 1 [← Real.rpow_one (qmean qPlus qMinus)]; rw [← Real.rpow_add hqm_pos]
    linear_combination (ha + hb) / (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1))

private lemma two_qmean_mul_sinh_div_eq_pm_sigmaSemiMinor {qPlus qMinus : ℕ} (hp : 0 < qPlus)
    (hm : 0 < qMinus) (p : ℝ≥0∞) :
    |(2 * qmean qPlus qMinus / (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1))) *
        Real.sinh ((1 - 2 / p.toReal) * Real.log (qmean qPlus qMinus))| =
      sigmaSemiMinor qPlus qMinus p := by
  have hqm_pos := qmean_pos hp hm
  have hqm_ge1 : 1 ≤ qmean qPlus qMinus := by
    rw [qmean_def, Real.le_sqrt zero_le_one (by positivity), one_pow]
    exact_mod_cast le_trans hp (Nat.le_mul_of_pos_right qPlus hm)
  have hlog_nn : 0 ≤ Real.log (qmean qPlus qMinus) := Real.log_nonneg hqm_ge1
  have htau : tauExp p = |1 - 2 / p.toReal| := by rw [tauExp_def, abs_sub_comm]
  rw [abs_mul, abs_of_nonneg (by positivity :
      0 ≤ 2 * qmean qPlus qMinus / (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1))),
    sigmaSemiMinor_def, htau]
  have he1 : Real.exp ((1 - 2 / p.toReal) * Real.log (qmean qPlus qMinus)) =
      (qmean qPlus qMinus) ^ (1 - 2 / p.toReal) := by
    rw [Real.rpow_def_of_pos hqm_pos, mul_comm]
  have he2 : Real.exp (-((1 - 2 / p.toReal) * Real.log (qmean qPlus qMinus))) =
      (qmean qPlus qMinus) ^ (-(1 - 2 / p.toReal)) := by
    rw [Real.rpow_def_of_pos hqm_pos, neg_mul_eq_neg_mul, mul_comm]
  rcases le_or_gt 0 (1 - 2 / p.toReal) with h | h
  · have hsinh_nn : 0 ≤ Real.sinh ((1 - 2 / p.toReal) * Real.log (qmean qPlus qMinus)) := by
      rw [Real.sinh_eq]
      have harg_nn : 0 ≤ (1 - 2 / p.toReal) * Real.log (qmean qPlus qMinus) :=
        mul_nonneg h hlog_nn
      linarith [Real.one_le_exp harg_nn,
        Real.exp_le_one_iff.mpr
          (by linarith : -((1 - 2 / p.toReal) * Real.log (qmean qPlus qMinus)) ≤ 0)]
    rw [abs_of_nonneg hsinh_nn, abs_of_nonneg h, Real.sinh_eq, he1, he2]
    have ha : qmean qPlus qMinus * (qmean qPlus qMinus) ^ (1 - 2 / p.toReal) =
        (qmean qPlus qMinus) ^ (1 + (1 - 2 / p.toReal)) := by
      nth_rw 1 [← Real.rpow_one (qmean qPlus qMinus)]; rw [← Real.rpow_add hqm_pos]
    have hb : qmean qPlus qMinus * (qmean qPlus qMinus) ^ (-(1 - 2 / p.toReal)) =
        (qmean qPlus qMinus) ^ (1 - (1 - 2 / p.toReal)) := by
      nth_rw 1 [← Real.rpow_one (qmean qPlus qMinus)]
      rw [← Real.rpow_add hqm_pos, ← sub_eq_add_neg]
    linear_combination (ha - hb) / (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1))
  · have hsinh_np : Real.sinh ((1 - 2 / p.toReal) * Real.log (qmean qPlus qMinus)) ≤ 0 := by
      rw [Real.sinh_eq]
      have harg_np : (1 - 2 / p.toReal) * Real.log (qmean qPlus qMinus) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h.le hlog_nn
      linarith [Real.exp_le_one_iff.mpr harg_np,
        Real.one_le_exp (by linarith : 0 ≤ -((1 - 2 / p.toReal) * Real.log (qmean qPlus qMinus)))]
    rw [abs_of_nonpos hsinh_np, abs_of_neg h, Real.sinh_eq, he1, he2]
    have ha : qmean qPlus qMinus * (qmean qPlus qMinus) ^ (1 - 2 / p.toReal) =
        (qmean qPlus qMinus) ^ (1 - -(1 - 2 / p.toReal)) := by
      nth_rw 1 [← Real.rpow_one (qmean qPlus qMinus)]
      rw [← Real.rpow_add hqm_pos]; congr 1; ring
    have hb : qmean qPlus qMinus * (qmean qPlus qMinus) ^ (-(1 - 2 / p.toReal)) =
        (qmean qPlus qMinus) ^ (1 + -(1 - 2 / p.toReal)) := by
      nth_rw 1 [← Real.rpow_one (qmean qPlus qMinus)]; rw [← Real.rpow_add hqm_pos]
    linear_combination (hb - ha) / (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1))

private lemma sigmaSemiMinor_pos {qPlus qMinus : ℕ} (hp : 1 < qPlus) (hm : 1 < qMinus)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hne : p ≠ 2) : 0 < sigmaSemiMinor qPlus qMinus p := by
  have hqm_gt1 := one_lt_qmean_sg hp hm
  rw [sigmaSemiMinor_def]
  exact div_pos (sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_lt hqm_gt1
    (by linarith [tauExp_pos_of_ne_two hp1 hne]))) (by positivity)

private lemma sigmaSemiMajor_pos {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus)
    (p : ℝ≥0∞) : 0 < sigmaSemiMajor qPlus qMinus p := by
  have hqm_pos := qmean_pos hp hm
  rw [sigmaSemiMajor_def]
  exact div_pos (add_pos (Real.rpow_pos_of_pos hqm_pos _) (Real.rpow_pos_of_pos hqm_pos _))
    (by positivity)

/-- Every point on `sigmaBoundaryCurve qPlus qMinus p θ` belongs to
`sigmaEllipse qPlus qMinus p`. -/
theorem sigmaBoundaryCurve_mem_sigmaEllipse {qPlus qMinus : ℕ} (hp : 1 < qPlus)
    (hm : 1 < qMinus) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (θ : ℝ) :
    sigmaBoundaryCurve qPlus qMinus p θ ∈ sigmaEllipse qPlus qMinus p := by
  have hp0 : 0 < qPlus := by omega
  have hm0 : 0 < qMinus := by omega
  have hα := two_qmean_mul_cosh_div_eq_sigmaSemiMajor hp0 hm0 p
  have hβ := two_qmean_mul_sinh_div_eq_pm_sigmaSemiMinor hp0 hm0 p
  by_cases hp2 : p = 2
  · subst hp2
    rw [sigmaEllipse_two_eq hp0 hm0]
    have him0 : (sigmaBoundaryCurve qPlus qMinus 2 θ).im = 0 := by
      simp [sigmaBoundaryCurve_im]
    have hre_eq : (sigmaBoundaryCurve qPlus qMinus 2 θ).re =
        sigmaCenter qPlus qMinus + sigmaSemiMajor qPlus qMinus 2 * Real.cos θ := by
      rw [sigmaBoundaryCurve_re, hα]
    have hα2 : sigmaSemiMajor qPlus qMinus 2 =
        2 * qmean qPlus qMinus / (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)) := by
      rw [sigmaSemiMajor_def, tauExp_two, add_zero, sub_zero, Real.rpow_one]; ring
    have ha_sq : bandInner qPlus qMinus ^ 2 =
        sigmaCenter qPlus qMinus - sigmaSemiMajor qPlus qMinus 2 := by
      rw [bandInner_sq, sigmaCenter_def, hα2, qmean_def, Real.sqrt_mul (Nat.cast_nonneg _)]
      have : (Real.sqrt qPlus - Real.sqrt qMinus) ^ 2 =
          (qPlus : ℝ) + qMinus - 2 * (Real.sqrt qPlus * Real.sqrt qMinus) := by
        rw [sub_sq, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]; ring
      rw [this]; ring
    have hb_sq : bandOuter qPlus qMinus ^ 2 =
        sigmaCenter qPlus qMinus + sigmaSemiMajor qPlus qMinus 2 := by
      rw [bandOuter_sq, sigmaCenter_def, hα2, qmean_def, Real.sqrt_mul (Nat.cast_nonneg _)]
      have : (Real.sqrt qPlus + Real.sqrt qMinus) ^ 2 =
          (qPlus : ℝ) + qMinus + 2 * (Real.sqrt qPlus * Real.sqrt qMinus) := by
        rw [add_sq, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]; ring
      rw [this]; ring
    have hα_pos := sigmaSemiMajor_pos hp0 hm0 2
    refine ⟨him0, ?_, ?_⟩
    · rw [ha_sq, hre_eq]
      linarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) hα_pos.le]
    · rw [hb_sq, hre_eq]
      linarith [mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hα_pos.le]
  · rw [mem_sigmaEllipse_iff_cartesian hp hm hp1 hp2]
    have hα_pos := sigmaSemiMajor_pos hp0 hm0 p
    have hβ_pos := sigmaSemiMinor_pos hp hm hp1 hp2
    have hre : (sigmaBoundaryCurve qPlus qMinus p θ).re - sigmaCenter qPlus qMinus =
        sigmaSemiMajor qPlus qMinus p * Real.cos θ := by
      rw [sigmaBoundaryCurve_re, hα]; ring
    have him : |(sigmaBoundaryCurve qPlus qMinus p θ).im| =
        sigmaSemiMinor qPlus qMinus p * |Real.sin θ| := by
      rw [sigmaBoundaryCurve_im, abs_mul, hβ]
    rw [hre, mul_div_cancel_left₀ _ hα_pos.ne', ← sq_abs (_ / _), abs_div,
      abs_of_pos hβ_pos, him, mul_div_cancel_left₀ _ hβ_pos.ne', sq_abs, Real.cos_sq_add_sin_sq]

/-- Exact topological frontier of `sigmaEllipse qPlus qMinus p` (`theo:the_spectrum_of_M1`):
`frontier (sigmaEllipse qPlus qMinus p) = Set.range (sigmaBoundaryCurve qPlus qMinus p)`. -/
theorem frontier_sigmaEllipse_eq_range {qPlus qMinus : ℕ} (hp : 1 < qPlus) (hm : 1 < qMinus)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) :
    frontier (sigmaEllipse qPlus qMinus p) = Set.range (sigmaBoundaryCurve qPlus qMinus p) := by
  have hp0 : 0 < qPlus := by omega
  have hm0 : 0 < qMinus := by omega
  have hcl := isClosed_sigmaEllipse qPlus qMinus p
  have hα := two_qmean_mul_cosh_div_eq_sigmaSemiMajor hp0 hm0 p
  have hβ := two_qmean_mul_sinh_div_eq_pm_sigmaSemiMinor hp0 hm0 p
  by_cases hp2 : p = 2
  · subst hp2
    have hα2 : sigmaSemiMajor qPlus qMinus 2 =
        2 * qmean qPlus qMinus / (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)) := by
      rw [sigmaSemiMajor_def, tauExp_two, add_zero, sub_zero, Real.rpow_one]; ring
    have ha_sq : bandInner qPlus qMinus ^ 2 =
        sigmaCenter qPlus qMinus - sigmaSemiMajor qPlus qMinus 2 := by
      rw [bandInner_sq, sigmaCenter_def, hα2, qmean_def, Real.sqrt_mul (Nat.cast_nonneg _)]
      have : (Real.sqrt qPlus - Real.sqrt qMinus) ^ 2 =
          (qPlus : ℝ) + qMinus - 2 * (Real.sqrt qPlus * Real.sqrt qMinus) := by
        rw [sub_sq, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]; ring
      rw [this]; ring
    have hb_sq : bandOuter qPlus qMinus ^ 2 =
        sigmaCenter qPlus qMinus + sigmaSemiMajor qPlus qMinus 2 := by
      rw [bandOuter_sq, sigmaCenter_def, hα2, qmean_def, Real.sqrt_mul (Nat.cast_nonneg _)]
      have : (Real.sqrt qPlus + Real.sqrt qMinus) ^ 2 =
          (qPlus : ℝ) + qMinus + 2 * (Real.sqrt qPlus * Real.sqrt qMinus) := by
        rw [add_sq, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]; ring
      rw [this]; ring
    have hint : interior (sigmaEllipse qPlus qMinus 2) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro w hw
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior w hw
      have hpt : w + (r / 2 : ℝ) * Complex.I ∈ Metric.ball w r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I,
          mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith
      have hmem := interior_subset (hball hpt)
      rw [sigmaEllipse_two_eq hp0 hm0] at hmem
      have hw0 := interior_subset hw
      rw [sigmaEllipse_two_eq hp0 hm0] at hw0
      have him : (w + (r / 2 : ℝ) * Complex.I).im = 0 := hmem.1
      simp [hw0.1] at him
      linarith
    rw [hcl.frontier_eq, hint, Set.sdiff_empty]
    ext w; constructor
    · intro hw
      rw [sigmaEllipse_two_eq hp0 hm0, Set.mem_ofPred_eq, ha_sq, hb_sq] at hw
      have hα_pos := sigmaSemiMajor_pos hp0 hm0 2
      set x := (w.re - sigmaCenter qPlus qMinus) / sigmaSemiMajor qPlus qMinus 2
      have hx1 : -1 ≤ x := by dsimp [x]; rw [le_div_iff₀ hα_pos]; linarith [hw.2.1]
      have hx2 : x ≤ 1 := by dsimp [x]; rw [div_le_iff₀ hα_pos]; linarith [hw.2.2]
      refine ⟨Real.arccos x, Complex.ext ?_ ?_⟩
      · rw [sigmaBoundaryCurve_re, hα, Real.cos_arccos hx1 hx2]
        dsimp [x]; field_simp [hα_pos.ne']; ring
      · simp [sigmaBoundaryCurve_im, hw.1]
    · rintro ⟨θ, rfl⟩
      exact sigmaBoundaryCurve_mem_sigmaEllipse hp hm hp1 θ
  · have hα_pos := sigmaSemiMajor_pos hp0 hm0 p
    have hβ_pos := sigmaSemiMinor_pos hp hm hp1 hp2
    let f : ℂ → ℝ := fun w ↦
      ((w.re - sigmaCenter qPlus qMinus) / sigmaSemiMajor qPlus qMinus p) ^ 2 +
        (w.im / sigmaSemiMinor qPlus qMinus p) ^ 2
    have hf_cont : Continuous f := by
      dsimp [f]; fun_prop
    have hint : interior (sigmaEllipse qPlus qMinus p) = {w : ℂ | f w < 1} := by
      refine Set.Subset.antisymm ?_ ?_
      · intro w hw
        have hle : f w ≤ 1 :=
          (mem_sigmaEllipse_iff_cartesian hp hm hp1 hp2).mp (interior_subset hw)
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hlt
        · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior w hw
          have hnorm_pos : 0 < ‖w - (sigmaCenter qPlus qMinus : ℂ)‖ := by
            by_contra h0; push Not at h0
            have hw_eq : w = (sigmaCenter qPlus qMinus : ℂ) :=
              sub_eq_zero.mp (norm_le_zero_iff.mp h0)
            simp [f, hw_eq] at heq
          set t : ℝ := r / (2 * ‖w - (sigmaCenter qPlus qMinus : ℂ)‖)
          have ht_pos : 0 < t := div_pos hr (by positivity)
          let w' : ℂ := (sigmaCenter qPlus qMinus : ℂ) +
            ((1 + t : ℝ) : ℂ) * (w - (sigmaCenter qPlus qMinus : ℂ))
          have hw'_ball : w' ∈ Metric.ball w r := by
            rw [Metric.mem_ball, dist_eq_norm]
            have hsub : w' - w = (t : ℂ) * (w - (sigmaCenter qPlus qMinus : ℂ)) := by
              dsimp [w']; push_cast; ring
            rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
            dsimp [t]
            rw [show r / (2 * ‖w - (sigmaCenter qPlus qMinus : ℂ)‖) *
                ‖w - (sigmaCenter qPlus qMinus : ℂ)‖ = r / 2 by
              field_simp [hnorm_pos.ne']]
            linarith
          have hw'_le := (mem_sigmaEllipse_iff_cartesian hp hm hp1 hp2).mp
            (interior_subset (hball hw'_ball))
          have hr1 : w'.re - sigmaCenter qPlus qMinus =
              (1 + t) * (w.re - sigmaCenter qPlus qMinus) := by
            dsimp [w']; simp [Complex.mul_re]
          have hi1 : w'.im = (1 + t) * w.im := by
            dsimp [w']; simp [Complex.mul_im]
          have hfw' : ((w'.re - sigmaCenter qPlus qMinus) / sigmaSemiMajor qPlus qMinus p) ^ 2 +
              (w'.im / sigmaSemiMinor qPlus qMinus p) ^ 2 = (1 + t) ^ 2 * f w := by
            rw [hr1, hi1]; dsimp [f]; ring
          have hf_gt : 1 < (1 + t) ^ 2 * f w := by
            rw [heq, mul_one]; nlinarith
          linarith
      · exact interior_maximal
          (fun w hw ↦ (mem_sigmaEllipse_iff_cartesian hp hm hp1 hp2).mpr hw.le)
          (isOpen_lt hf_cont continuous_const)
    rw [hcl.frontier_eq, hint]
    ext w; constructor
    · rintro ⟨hw_mem, hw_not⟩
      have hle := (mem_sigmaEllipse_iff_cartesian hp hm hp1 hp2).mp hw_mem
      have hge : 1 ≤ f w := by simpa [Set.mem_ofPred_eq] using hw_not
      have heq1 : f w = 1 := le_antisymm hle hge
      set c₀ : ℝ := (2 * qmean qPlus qMinus / (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1))) *
        Real.sinh ((1 - 2 / p.toReal) * Real.log (qmean qPlus qMinus))
      have hc₀_ne : c₀ ≠ 0 := by
        intro hc0; rw [hc0, abs_zero] at hβ; exact hβ_pos.ne' hβ.symm
      let sgn : ℝ := if 0 ≤ c₀ then 1 else -1
      have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
      have hc₀_eq : c₀ = sgn * sigmaSemiMinor qPlus qMinus p := by
        dsimp [sgn]; split_ifs with hc
        · rw [one_mul, ← hβ, abs_of_nonneg hc]
        · rw [neg_one_mul, ← hβ, abs_of_neg (not_le.mp hc), neg_neg]
      let z : ℂ := ⟨(w.re - sigmaCenter qPlus qMinus) / sigmaSemiMajor qPlus qMinus p,
        w.im / c₀⟩
      have hznorm : ‖z‖ = 1 := by
        have hzsq : ‖z‖ ^ 2 = 1 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          dsimp [z]; rw [hc₀_eq]
          have hsq_eq : (w.im / (sgn * sigmaSemiMinor qPlus qMinus p)) ^ 2 =
              (w.im / sigmaSemiMinor qPlus qMinus p) ^ 2 := by
            rw [div_pow, mul_pow, hsgn_sq, one_mul, div_pow]
          calc ((w.re - sigmaCenter qPlus qMinus) / sigmaSemiMajor qPlus qMinus p) *
                  ((w.re - sigmaCenter qPlus qMinus) / sigmaSemiMajor qPlus qMinus p) +
                (w.im / (sgn * sigmaSemiMinor qPlus qMinus p)) *
                  (w.im / (sgn * sigmaSemiMinor qPlus qMinus p))
              = ((w.re - sigmaCenter qPlus qMinus) / sigmaSemiMajor qPlus qMinus p) ^ 2 +
                  (w.im / (sgn * sigmaSemiMinor qPlus qMinus p)) ^ 2 := by ring
            _ = f w := by dsimp [f]; rw [hsq_eq]
            _ = 1 := heq1
        nlinarith [norm_nonneg z]
      have hz_exp : Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z := by
        have h := Complex.norm_mul_exp_arg_mul_I z
        rwa [hznorm, Complex.ofReal_one, one_mul] at h
      refine ⟨Complex.arg z, Complex.ext ?_ ?_⟩
      · have hre := congrArg Complex.re hz_exp
        rw [Complex.exp_ofReal_mul_I_re] at hre
        rw [sigmaBoundaryCurve_re, hα, hre]
        dsimp [z]; field_simp [hα_pos.ne']; ring
      · have him := congrArg Complex.im hz_exp
        rw [Complex.exp_ofReal_mul_I_im] at him
        rw [sigmaBoundaryCurve_im, him]
        change c₀ * (w.im / c₀) = w.im
        exact mul_div_cancel₀ _ hc₀_ne
    · rintro ⟨θ, rfl⟩
      refine ⟨sigmaBoundaryCurve_mem_sigmaEllipse hp hm hp1 θ, ?_⟩
      simp only [Set.mem_ofPred_eq, not_lt, f]
      have hre : (sigmaBoundaryCurve qPlus qMinus p θ).re - sigmaCenter qPlus qMinus =
          sigmaSemiMajor qPlus qMinus p * Real.cos θ := by
        rw [sigmaBoundaryCurve_re, hα]; ring
      have him : |(sigmaBoundaryCurve qPlus qMinus p θ).im| =
          sigmaSemiMinor qPlus qMinus p * |Real.sin θ| := by
        rw [sigmaBoundaryCurve_im, abs_mul, hβ]
      rw [hre, mul_div_cancel_left₀ _ hα_pos.ne', ← sq_abs (_ / _), abs_div,
        abs_of_pos hβ_pos, him, mul_div_cancel_left₀ _ hβ_pos.ne', sq_abs, Real.cos_sq_add_sin_sq]

end BoundaryCurve

/-! ### 2. Origin Transition, Connectedness of $S_p$, and Non-Ellipticity -/

section ConnectednessAndNonEllipticity

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ}

private lemma pCrit_pos_of_one_lt {a b : ℕ} (ha : 1 < a) (hb : 1 < b) : 0 < pCrit a b := by
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  rw [pCrit_def, Real.log_mul ha0 hb0]
  exact div_pos (add_pos (Real.log_pos (by exact_mod_cast ha))
    (Real.log_pos (by exact_mod_cast hb))) (Real.log_pos (by exact_mod_cast hb))

private lemma one_lt_pCrit {a b : ℕ} (ha : 1 < a) (hb : 1 < b) : 1 < pCrit a b := by
  rw [pCrit_eq_one_add (by omega) hb]
  have hlt : 0 < Real.log (a : ℝ) / Real.log (b : ℝ) :=
    div_pos (Real.log_pos (by exact_mod_cast ha)) (Real.log_pos (by exact_mod_cast hb))
  linarith

/-- Critical exponents `p_* = pCrit (min q_+ q_-) (max q_+ q_-)` and
`p^* = pCrit (max q_+ q_-) (min q_+ q_-)` are exact Hölder conjugates
(`rem:spectrum_in_the_variable_gamma^2`). -/
theorem holderConjugate_pCrit_min_max {qPlus qMinus : ℕ} (hp : 1 < qPlus) (hm : 1 < qMinus) :
    ENNReal.HolderConjugate
      (ENNReal.ofReal (pCrit (min qPlus qMinus) (max qPlus qMinus)))
      (ENNReal.ofReal (pCrit (max qPlus qMinus) (min qPlus qMinus))) := by
  set m := min qPlus qMinus
  set M := max qPlus qMinus
  have hm1 : 1 < m := lt_min hp hm
  have hM1 : 1 < M := lt_max_of_lt_left hp
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hlp : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm1)
  have hlM : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hM1)
  have h1 : 1 < pCrit m M := one_lt_pCrit hm1 hM1
  have h2 : 1 < pCrit M m := one_lt_pCrit hM1 hm1
  have hp_inv : (ENNReal.ofReal (pCrit m M))⁻¹ = ENNReal.ofReal ((pCrit m M)⁻¹) :=
    (ENNReal.ofReal_inv_of_pos (zero_lt_one.trans h1)).symm
  have hq_inv : (ENNReal.ofReal (pCrit M m))⁻¹ = ENNReal.ofReal ((pCrit M m)⁻¹) :=
    (ENNReal.ofReal_inv_of_pos (zero_lt_one.trans h2)).symm
  rw [ENNReal.holderConjugate_iff, hp_inv, hq_inv,
    ← ENNReal.ofReal_add (inv_nonneg.mpr (zero_lt_one.trans h1).le)
      (inv_nonneg.mpr (zero_lt_one.trans h2).le)]
  have hsum : (pCrit m M)⁻¹ + (pCrit M m)⁻¹ = 1 := by
    rw [pCrit_def, pCrit_def, Real.log_mul hm0.ne' hM0.ne',
      Real.log_mul hM0.ne' hm0.ne', inv_div, inv_div]
    field_simp [(add_pos hlp hlM).ne']
    ring
  rw [hsum, ENNReal.ofReal_one]

/-- Exact origin-containment criterion `0 ∈ Σ_p ↔ p ≤ p_* ∨ p^* ≤ p`
(`rem:spectrum_in_the_variable_gamma^2`). -/
theorem zero_mem_sigmaEllipse_iff_pCrit {qPlus qMinus : ℕ} (hp : 1 < qPlus) (hm : 1 < qMinus)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) :
    (0 : ℂ) ∈ sigmaEllipse qPlus qMinus p ↔
      p ≤ ENNReal.ofReal (pCrit (min qPlus qMinus) (max qPlus qMinus)) ∨
        ENNReal.ofReal (pCrit (max qPlus qMinus) (min qPlus qMinus)) ≤ p := by
  have hp0 : 0 < qPlus := by omega
  have hm0 : 0 < qMinus := by omega
  set m := min qPlus qMinus
  set M := max qPlus qMinus
  have hm1 : 1 < m := lt_min hp hm
  have hM1 : 1 < M := lt_max_of_lt_left hp
  have hm_le_M : m ≤ M := min_le_max
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hlm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm1)
  have hlM : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hM1)
  have hlm_le_M : Real.log (m : ℝ) ≤ Real.log (M : ℝ) :=
    Real.log_le_log hm_pos (by exact_mod_cast hm_le_M)
  have hqm_pos := qmean_pos hp0 hm0
  have hlog_qm : Real.log (qmean qPlus qMinus) = (Real.log (m : ℝ) + Real.log (M : ℝ)) / 2 := by
    have hmul_mm : (m : ℝ) * (M : ℝ) = (qPlus : ℝ) * qMinus := by
      exact_mod_cast min_mul_max qPlus qMinus
    have h2 : 2 * Real.log (qmean qPlus qMinus) = Real.log (m : ℝ) + Real.log (M : ℝ) := by
      rw [show (2 : ℝ) * Real.log (qmean qPlus qMinus) =
          ((2 : ℕ) : ℝ) * Real.log (qmean qPlus qMinus) by norm_num, ← Real.log_pow,
        qmean_sq, ← hmul_mm, Real.log_mul hm_pos.ne' hM_pos.ne']
    linarith
  have hpstar_le2 : pCrit m M ≤ 2 := by
    rw [pCrit_eq_one_add (by omega) hM1]
    linarith [(div_le_one hlM).mpr hlm_le_M]
  have htwo_le_pcostar : 2 ≤ pCrit M m := by
    rw [pCrit_eq_one_add (by omega) hm1]
    linarith [(one_le_div hlm).mpr hlm_le_M]
  have hpstar_eq : pCrit m M = (Real.log (m : ℝ) + Real.log (M : ℝ)) / Real.log (M : ℝ) := by
    rw [pCrit_def, Real.log_mul hm_pos.ne' hM_pos.ne']
  have hpcostar_eq : pCrit M m = (Real.log (m : ℝ) + Real.log (M : ℝ)) / Real.log (m : ℝ) := by
    rw [pCrit_def, Real.log_mul hM_pos.ne' hm_pos.ne', add_comm (Real.log (M : ℝ))]
  rw [zero_mem_sigmaEllipse_iff hp0 hm0, ← Nat.cast_min,
    ← Real.log_le_log_iff (Real.rpow_pos_of_pos hqm_pos _) hm_pos, Real.log_rpow hqm_pos]
  rcases eq_or_ne p ∞ with rfl | hptop
  · simp only [tauExp_top, sub_self, zero_mul, le_top, or_true, iff_true]
    exact hlm.le
  · have hr1 : 1 ≤ p.toReal := by
      simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hptop).mpr hp1
    have hr0 : 0 < p.toReal := by linarith
    have hle1 : p ≤ ENNReal.ofReal (pCrit m M) ↔ p.toReal ≤ pCrit m M := by
      rw [← ENNReal.toReal_le_toReal hptop ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (pCrit_pos_of_one_lt hm1 hM1).le]
    have hle2 : ENNReal.ofReal (pCrit M m) ≤ p ↔ pCrit M m ≤ p.toReal := by
      rw [← ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hptop,
        ENNReal.toReal_ofReal (pCrit_pos_of_one_lt hM1 hm1).le]
    rw [hle1, hle2, hlog_qm]
    rcases le_or_gt p.toReal 2 with hr2 | hr2
    · have hτ : 1 - tauExp p = 2 - 2 / p.toReal := by
        rw [tauExp_def, abs_of_nonneg (sub_nonneg.mpr ((one_le_div hr0).mpr hr2))]; ring
      rw [hτ, show (2 - 2 / p.toReal) * ((Real.log (m : ℝ) + Real.log (M : ℝ)) / 2) =
          (Real.log (m : ℝ) + Real.log (M : ℝ)) -
            (Real.log (m : ℝ) + Real.log (M : ℝ)) / p.toReal by field_simp [hr0.ne']]
      constructor
      · intro h
        left; rw [hpstar_eq, le_div_iff₀ hlM]
        have h' : Real.log (M : ℝ) ≤ (Real.log (m : ℝ) + Real.log (M : ℝ)) / p.toReal := by
          linarith
        have hmul := (le_div_iff₀ hr0).mp h'
        linarith
      · rintro (h | h)
        · rw [hpstar_eq, le_div_iff₀ hlM] at h
          have h' : Real.log (M : ℝ) ≤ (Real.log (m : ℝ) + Real.log (M : ℝ)) / p.toReal :=
            (le_div_iff₀ hr0).mpr (by linarith)
          linarith
        · have hge2 : 2 ≤ p.toReal := htwo_le_pcostar.trans h
          have hpeq2 : p.toReal = 2 := le_antisymm hr2 hge2
          rw [hpcostar_eq, hpeq2, div_le_iff₀ hlm] at h
          have hmeqM : Real.log (m : ℝ) = Real.log (M : ℝ) := le_antisymm hlm_le_M (by linarith)
          rw [hpeq2, hmeqM]; ring_nf; exact le_rfl
    · have hτ : 1 - tauExp p = 2 / p.toReal := by
        rw [tauExp_def, abs_of_neg (by rw [sub_neg, div_lt_one hr0]; exact hr2)]; ring
      rw [hτ, show (2 / p.toReal) * ((Real.log (m : ℝ) + Real.log (M : ℝ)) / 2) =
          (Real.log (m : ℝ) + Real.log (M : ℝ)) / p.toReal by field_simp [hr0.ne']]
      constructor
      · intro h
        right; rw [hpcostar_eq, div_le_iff₀ hlm]
        have hmul := (div_le_iff₀ hr0).mp h
        linarith
      · rintro (h | h)
        · exact absurd (h.trans hpstar_le2) (not_le.mpr hr2)
        · rw [hpcostar_eq, div_le_iff₀ hlm] at h
          exact (div_le_iff₀ hr0).mpr (by linarith)

private lemma star_mem_sigmaEllipse_iff {qPlus qMinus : ℕ} (p : ℝ≥0∞) (w : ℂ) :
    star w ∈ sigmaEllipse qPlus qMinus p ↔ w ∈ sigmaEllipse qPlus qMinus p := by
  have hδ : deltaParam qPlus qMinus (star w) = star (deltaParam qPlus qMinus w) := by
    simp [deltaParam_def, Complex.conj_ofReal]
  have h1 : deltaParam qPlus qMinus (star w) + 1 = star (deltaParam qPlus qMinus w + 1) := by
    rw [hδ, star_add, star_one]
  have h2 : deltaParam qPlus qMinus (star w) - 1 = star (deltaParam qPlus qMinus w - 1) := by
    rw [hδ, star_sub, star_one]
  simp only [sigmaEllipse_def, Set.mem_ofPred_eq, h1, h2, norm_star]

private lemma sigmaEllipse_convex_geom (qPlus qMinus : ℕ) (p : ℝ≥0∞) :
    Convex ℝ (sigmaEllipse qPlus qMinus p) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rw [sigmaEllipse_def, Set.mem_ofPred_eq] at hw₁ hw₂ ⊢
  have hab' : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  have hδ : deltaParam qPlus qMinus (a • w₁ + b • w₂) =
      (a : ℂ) * deltaParam qPlus qMinus w₁ + (b : ℂ) * deltaParam qPlus qMinus w₂ := by
    simp only [deltaParam_def, Complex.real_smul]
    have hq_eq : (qPlus : ℂ) + (qMinus : ℂ) =
        ((a : ℂ) + (b : ℂ)) * ((qPlus : ℂ) + (qMinus : ℂ)) := by rw [hab', one_mul]
    conv_lhs => rw [hq_eq]
    ring
  have h1 : deltaParam qPlus qMinus (a • w₁ + b • w₂) + 1 =
      (a : ℂ) * (deltaParam qPlus qMinus w₁ + 1) + (b : ℂ) * (deltaParam qPlus qMinus w₂ + 1) := by
    rw [hδ]; linear_combination -hab'
  have h2 : deltaParam qPlus qMinus (a • w₁ + b • w₂) - 1 =
      (a : ℂ) * (deltaParam qPlus qMinus w₁ - 1) + (b : ℂ) * (deltaParam qPlus qMinus w₂ - 1) := by
    rw [hδ]; linear_combination hab'
  have ha' : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha]
  have hb' : ‖(b : ℂ)‖ = b := by rw [Complex.norm_real, Real.norm_of_nonneg hb]
  calc ‖deltaParam qPlus qMinus (a • w₁ + b • w₂) + 1‖ +
        ‖deltaParam qPlus qMinus (a • w₁ + b • w₂) - 1‖
      ≤ (a * ‖deltaParam qPlus qMinus w₁ + 1‖ + b * ‖deltaParam qPlus qMinus w₂ + 1‖) +
          (a * ‖deltaParam qPlus qMinus w₁ - 1‖ + b * ‖deltaParam qPlus qMinus w₂ - 1‖) := by
        rw [h1, h2]
        refine add_le_add ((norm_add_le _ _).trans ?_) ((norm_add_le _ _).trans ?_)
        · rw [norm_mul, norm_mul, ha', hb']
        · rw [norm_mul, norm_mul, ha', hb']
    _ = a * (‖deltaParam qPlus qMinus w₁ + 1‖ + ‖deltaParam qPlus qMinus w₁ - 1‖) +
          b * (‖deltaParam qPlus qMinus w₂ + 1‖ + ‖deltaParam qPlus qMinus w₂ - 1‖) := by ring
    _ ≤ a * ((qmean qPlus qMinus) ^ tauExp p + (qmean qPlus qMinus) ^ (-tauExp p)) +
          b * ((qmean qPlus qMinus) ^ tauExp p + (qmean qPlus qMinus) ^ (-tauExp p)) := by gcongr
    _ = (qmean qPlus qMinus) ^ tauExp p + (qmean qPlus qMinus) ^ (-tauExp p) := by
        rw [← add_mul, hab, one_mul]

private lemma sigmaCenter_mem_sigmaEllipse_geom {qPlus qMinus : ℕ} (hp : 0 < qPlus)
    (hm : 0 < qMinus) (p : ℝ≥0∞) :
    (sigmaCenter qPlus qMinus : ℂ) ∈ sigmaEllipse qPlus qMinus p := by
  have hδ0 : deltaParam qPlus qMinus (sigmaCenter qPlus qMinus : ℂ) = 0 := by
    rw [deltaParam_def, sigmaCenter_def]
    have hden : ((qPlus : ℂ) + 1) * ((qMinus : ℂ) + 1) ≠ 0 := by
      exact_mod_cast (by positivity : 0 < ((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)).ne'
    push_cast; field_simp [hden]; simp
  rw [sigmaEllipse_def, Set.mem_ofPred_eq, hδ0, zero_add, zero_sub, norm_one, norm_neg, norm_one]
  set c : ℝ := (qmean qPlus qMinus) ^ tauExp p
  have hc_ge1 : 1 ≤ c := Real.one_le_rpow (by
    rw [qmean_def, Real.le_sqrt zero_le_one (by positivity), one_pow]
    exact_mod_cast le_trans hp (Nat.le_mul_of_pos_right qPlus hm)) (tauExp_nonneg p)
  have hc_pos : 0 < c := zero_lt_one.trans_le hc_ge1
  rw [Real.rpow_neg (qmean_nonneg _ _)]
  have hsq : 0 ≤ (c - 1) ^ 2 / c := div_nonneg (sq_nonneg _) hc_pos.le
  have hid : c + c⁻¹ - (1 + 1) = (c - 1) ^ 2 / c := by field_simp [hc_pos.ne']; ring
  linarith

/-- Whenever `0 ∉ sigmaEllipse qPlus qMinus p`, every element of `sigmaEllipse qPlus qMinus p`
has strictly positive real part. -/
theorem re_pos_of_mem_sigmaEllipse {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus)
    {p : ℝ≥0∞} (hz : (0 : ℂ) ∉ sigmaEllipse qPlus qMinus p) {w : ℂ}
    (hw : w ∈ sigmaEllipse qPlus qMinus p) : 0 < w.re := by
  by_contra hle; push Not at hle
  have hw_conj : star w ∈ sigmaEllipse qPlus qMinus p := (star_mem_sigmaEllipse_iff p w).mpr hw
  have hw_re : (w.re : ℂ) ∈ sigmaEllipse qPlus qMinus p := by
    have hconv := sigmaEllipse_convex_geom qPlus qMinus p hw hw_conj
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hid : (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • star w = (w.re : ℂ) := by
      apply Complex.ext <;> simp [Complex.real_smul]; ring
    rwa [hid] at hconv
  have hc_pos : 0 < sigmaCenter qPlus qMinus := by rw [sigmaCenter_def]; positivity
  set t : ℝ := sigmaCenter qPlus qMinus / (sigmaCenter qPlus qMinus - w.re)
  have ht0 : 0 ≤ t := div_nonneg hc_pos.le (by linarith)
  have ht1 : t ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  have hconv0 := sigmaEllipse_convex_geom qPlus qMinus p hw_re
    (sigmaCenter_mem_sigmaEllipse_geom hp hm p) ht0 (by linarith : 0 ≤ 1 - t) (by ring)
  have hzero : t • (w.re : ℂ) + (1 - t) • (sigmaCenter qPlus qMinus : ℂ) = 0 := by
    have hden : sigmaCenter qPlus qMinus - w.re ≠ 0 := by linarith
    have hr : t * w.re + (1 - t) * sigmaCenter qPlus qMinus = 0 := by
      dsimp [t]; field_simp [hden]; ring
    calc t • (w.re : ℂ) + (1 - t) • (sigmaCenter qPlus qMinus : ℂ)
        = ((t * w.re + (1 - t) * sigmaCenter qPlus qMinus : ℝ) : ℂ) := by
          simp [Complex.real_smul]
      _ = 0 := by rw [hr, Complex.ofReal_zero]
  rw [hzero] at hconv0
  exact hz hconv0

/-- Connectedness dichotomy for `spectrum ℂ (laplacianCLM h p)` (`Sec:Spectrum_of_M1`):
the spectrum is connected iff `0 ∈ sigmaEllipse qPlus qMinus p`,
equivalently `q_+ = q_-` or `p ≤ p_*` or `p^* ≤ p`. -/
theorem isConnected_spectrum_laplacianCLM_iff (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hp : 1 < qPlus) (hm : 1 < qMinus) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsConnected (spectrum ℂ (laplacianCLM h p)) ↔ (0 : ℂ) ∈ sigmaEllipse qPlus qMinus p := by
  have hp0 : 0 < qPlus := by omega
  have hm0 : 0 < qMinus := by omega
  rw [spectrum_laplacianCLM_eq h hp hm p]
  set S : Set ℂ := {γ : ℂ | γ ^ 2 ∈ sigmaEllipse qPlus qMinus p} ∪ {0}
  constructor
  · intro hconn
    by_contra hz
    have h0_mem : (0 : ℂ) ∈ S := Or.inr rfl
    have hne : ∃ γ : ℂ, γ ^ 2 ∈ sigmaEllipse qPlus qMinus p := by
      refine ⟨Real.sqrt (sigmaCenter qPlus qMinus), ?_⟩
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by rw [sigmaCenter_def]; positivity)]
      exact sigmaCenter_mem_sigmaEllipse_geom hp0 hm0 p
    obtain ⟨γ₀, hγ₀⟩ := hne
    have hcl1 : IsClosed {γ : ℂ | γ ^ 2 ∈ sigmaEllipse qPlus qMinus p} :=
      (isClosed_sigmaEllipse qPlus qMinus p).preimage (continuous_pow 2)
    have hcl2 : IsClosed ({(0 : ℂ)} : Set ℂ) := isClosed_singleton
    have hdisj : {γ : ℂ | γ ^ 2 ∈ sigmaEllipse qPlus qMinus p} ∩ {0} = ∅ := by
      ext γ; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro hsq rfl
      exact hz (by simpa using hsq)
    have hnon : (S ∩ ({γ : ℂ | γ ^ 2 ∈ sigmaEllipse qPlus qMinus p} ∩ {0})).Nonempty :=
      isPreconnected_closed_iff.mp hconn.isPreconnected
        {γ : ℂ | γ ^ 2 ∈ sigmaEllipse qPlus qMinus p} {0} hcl1 hcl2
        Set.Subset.rfl ⟨γ₀, Or.inl hγ₀, hγ₀⟩ ⟨0, h0_mem, rfl⟩
    rw [hdisj, Set.inter_empty] at hnon
    exact hnon.ne_empty rfl
  · intro hz
    refine ⟨⟨0, Or.inr rfl⟩, isPreconnected_of_forall (0 : ℂ) fun γ hγ ↦ ?_⟩
    rcases hγ with hsq | rfl
    · let f : ℝ → ℂ := fun t ↦ (Real.sqrt (1 - t) : ℂ) * γ
      refine ⟨f '' Set.Icc 0 1, ?_, ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [f]⟩,
        ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [f]⟩,
        isPreconnected_Icc.image f (by fun_prop : Continuous f).continuousOn⟩
      rintro _ ⟨t, ht, rfl⟩
      left; change f t ^ 2 ∈ sigmaEllipse qPlus qMinus p
      have hconv := sigmaEllipse_convex_geom qPlus qMinus p hz hsq ht.1 (sub_nonneg.mpr ht.2)
        (by ring)
      simpa [f, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr ht.2),
        Complex.real_smul] using hconv
    · exact ⟨{0}, Set.singleton_subset_iff.mpr (Or.inr rfl), rfl, rfl, isPreconnected_singleton⟩

/-- Explicit `pCrit` form of `isConnected_spectrum_laplacianCLM_iff`. -/
theorem isConnected_spectrum_laplacianCLM_iff_pCrit
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hp : 1 < qPlus) (hm : 1 < qMinus)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsConnected (spectrum ℂ (laplacianCLM h p)) ↔
      p ≤ ENNReal.ofReal (pCrit (min qPlus qMinus) (max qPlus qMinus)) ∨
        ENNReal.ofReal (pCrit (max qPlus qMinus) (min qPlus qMinus)) ≤ p := by
  rw [isConnected_spectrum_laplacianCLM_iff h hp hm p,
    zero_mem_sigmaEllipse_iff_pCrit hp hm Fact.out]

/-- When `q_+ ≠ q_-` and `p_* < p < p^*`, `0` is an isolated point of
`spectrum ℂ (laplacianCLM h p)` and the remaining spectrum splits into symmetric nonempty closed
halves `{γ.re > 0}` and `{γ.re < 0}`. -/
theorem isolated_zero_and_split_spectrum_laplacianCLM
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hp : 1 < qPlus) (hm : 1 < qMinus)
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : ENNReal.ofReal (pCrit (min qPlus qMinus) (max qPlus qMinus)) < p)
    (hp2 : p < ENNReal.ofReal (pCrit (max qPlus qMinus) (min qPlus qMinus))) :
    (0 : ℂ) ∉ closure (spectrum ℂ (laplacianCLM h p) \ {0}) ∧
      (∀ γ ∈ spectrum ℂ (laplacianCLM h p) \ {0}, γ.re ≠ 0) ∧
      ({γ ∈ spectrum ℂ (laplacianCLM h p) | 0 < γ.re}.Nonempty ∧
        {γ ∈ spectrum ℂ (laplacianCLM h p) | γ.re < 0}.Nonempty) := by
  have hp0 : 0 < qPlus := by omega
  have hm0 : 0 < qMinus := by omega
  have hz : (0 : ℂ) ∉ sigmaEllipse qPlus qMinus p := by
    rw [zero_mem_sigmaEllipse_iff_pCrit hp hm Fact.out]
    exact not_or.mpr ⟨not_le.mpr hp1, not_le.mpr hp2⟩
  have hcl : IsClosed {γ : ℂ | γ ^ 2 ∈ sigmaEllipse qPlus qMinus p} :=
    (isClosed_sigmaEllipse qPlus qMinus p).preimage (continuous_pow 2)
  have hpunct : spectrum ℂ (laplacianCLM h p) \ {0} =
      {γ : ℂ | γ ^ 2 ∈ sigmaEllipse qPlus qMinus p} := by
    rw [spectrum_laplacianCLM_eq h hp hm p]
    ext γ; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hsq | rfl, hne⟩; exacts [hsq, absurd rfl hne]
    · intro hsq; refine ⟨Or.inl hsq, ?_⟩
      rintro rfl; rw [zero_pow two_ne_zero] at hsq; exact hz hsq
  have hpos_re : ∀ γ : ℂ, γ ^ 2 ∈ sigmaEllipse qPlus qMinus p → γ.re ≠ 0 := fun γ hsq hre0 ↦ by
    have hre := re_pos_of_mem_sigmaEllipse hp0 hm0 hz hsq
    have himsq : (γ ^ 2).re = -(γ.im ^ 2) := by
      simp [sq, Complex.mul_re, hre0]
    nlinarith [sq_nonneg γ.im]
  have hsqrt_pos : 0 < Real.sqrt (sigmaCenter qPlus qMinus) :=
    Real.sqrt_pos.mpr (by rw [sigmaCenter_def]; positivity)
  have hsqrt_mem : (Real.sqrt (sigmaCenter qPlus qMinus) : ℂ) ∈ spectrum ℂ (laplacianCLM h p) := by
    rw [spectrum_laplacianCLM_eq h hp hm p]; left
    change (Real.sqrt (sigmaCenter qPlus qMinus) : ℂ) ^ 2 ∈ sigmaEllipse qPlus qMinus p
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by rw [sigmaCenter_def]; positivity)]
    exact sigmaCenter_mem_sigmaEllipse_geom hp0 hm0 p
  have hneg_mem : (-Real.sqrt (sigmaCenter qPlus qMinus) : ℂ) ∈ spectrum ℂ (laplacianCLM h p) := by
    rw [mem_spectrum_laplacianCLM_neg_iff h p]
    simpa [Complex.ofReal_neg] using hsqrt_mem
  refine ⟨?_, fun γ hγ ↦ ?_, ⟨?_, ?_⟩⟩
  · rw [hpunct, hcl.closure_eq]
    simp only [Set.mem_ofPred_eq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact hz
  · rw [hpunct] at hγ; exact hpos_re γ hγ
  · exact ⟨Real.sqrt (sigmaCenter qPlus qMinus), hsqrt_mem, by simpa using hsqrt_pos⟩
  · exact ⟨-Real.sqrt (sigmaCenter qPlus qMinus), hneg_mem, by simpa using hsqrt_pos⟩

/-- Algebraic identity for squaring a centered ellipse `s(θ) = a cos θ + i b sin θ`
(`prop:ellipses_and_their_squares`, repairing the constant term `(a^2 - b^2)/2`). -/
theorem centeredEllipse_sq_param (a b θ : ℝ) :
    ((⟨a * Real.cos θ, b * Real.sin θ⟩ : ℂ)) ^ 2 =
      ⟨((a ^ 2 + b ^ 2) / 2) * Real.cos (2 * θ) + (a ^ 2 - b ^ 2) / 2,
        (a * b) * Real.sin (2 * θ)⟩ := by
  apply Complex.ext
  · simp only [sq, Complex.mul_re]
    rw [Real.cos_two_mul]
    linear_combination -b ^ 2 * Real.cos_sq_add_sin_sq θ
  · simp only [sq, Complex.mul_im]
    rw [Real.sin_two_mul]; ring

/-- Repaired eccentricity invariant for `Σ_p` (`prop:ellipses_and_their_squares`):
`α^2 - η^2 - β^2 = -((q_+ - q_-) / ((q_+ + 1)(q_- + 1)))^2`, independent of `p` and strictly
negative whenever `q_+ ≠ q_-`. -/
theorem sigmaSemiMajor_sq_sub_center_sq_sub_minor_sq (qPlus qMinus : ℕ) (p : ℝ≥0∞)
    (hp : 0 < qPlus) (hm : 0 < qMinus) :
    sigmaSemiMajor qPlus qMinus p ^ 2 - sigmaCenter qPlus qMinus ^ 2 -
        sigmaSemiMinor qPlus qMinus p ^ 2 =
      -((((qPlus : ℝ) - qMinus) / (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1))) ^ 2) := by
  have hqm_pos := qmean_pos hp hm
  have hpow : (qmean qPlus qMinus) ^ (1 + tauExp p) *
      (qmean qPlus qMinus) ^ (1 - tauExp p) = (qPlus : ℝ) * qMinus := by
    rw [← Real.rpow_add hqm_pos, show (1 + tauExp p) + (1 - tauExp p) = (2 : ℕ) by ring,
      Real.rpow_natCast, qmean_sq]
  rw [sigmaSemiMajor_def, sigmaCenter_def, sigmaSemiMinor_def]
  have hden_ne : (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)) ≠ 0 := by positivity
  field_simp [hden_ne]
  linear_combination 4 * hpow

private lemma centered_ellipse_absurd_of_contains_nonzero
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hp : 1 < qPlus) (hm : 1 < qMinus)
    (hne : qPlus ≠ qMinus) (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hsub_el : ∀ z : ℂ, z ≠ 0 → (z.re / a) ^ 2 + (z.im / b) ^ 2 ≤ 1 →
      z ∈ spectrum ℂ (laplacianCLM h p))
    (hsub_sp : ∀ z ∈ spectrum ℂ (laplacianCLM h p), z ≠ 0 →
      (z.re / a) ^ 2 + (z.im / b) ^ 2 ≤ 1) : False := by
  have hp0 : 0 < qPlus := by omega
  have hm0 : 0 < qMinus := by omega
  by_cases hp2 : p = 2
  · subst hp2
    have hib : (⟨0, b⟩ : ℂ) ∈ spectrum ℂ (laplacianCLM h 2) :=
      hsub_el ⟨0, b⟩ (fun h0 ↦ hb.ne' (congrArg Complex.im h0)) (by simp [div_self hb.ne'])
    rw [spectrum_laplacianCLM_two_eq h hp hm] at hib
    rcases hib with ⟨him, _⟩ | h0
    · have him0 : b = 0 := by simpa using him
      exact hb.ne' him0
    · exact hb.ne' (congrArg Complex.im h0)
  · have ha_mem : (a : ℂ) ∈ spectrum ℂ (laplacianCLM h p) :=
      hsub_el (a : ℂ) (Complex.ofReal_ne_zero.mpr ha.ne') (by simp [div_self ha.ne'])
    have hb_mem : (⟨0, b⟩ : ℂ) ∈ spectrum ℂ (laplacianCLM h p) :=
      hsub_el ⟨0, b⟩ (fun h0 ↦ hb.ne' (congrArg Complex.im h0)) (by simp [div_self hb.ne'])
    rw [spectrum_laplacianCLM_eq h hp hm p] at ha_mem hb_mem
    have ha_sq : (a : ℂ) ^ 2 ∈ sigmaEllipse qPlus qMinus p :=
      ha_mem.resolve_right (Complex.ofReal_ne_zero.mpr ha.ne')
    have hb_sq : (⟨0, b⟩ : ℂ) ^ 2 ∈ sigmaEllipse qPlus qMinus p :=
      hb_mem.resolve_right (fun h0 ↦ hb.ne' (congrArg Complex.im h0))
    rw [mem_sigmaEllipse_iff_cartesian hp hm Fact.out hp2] at ha_sq hb_sq
    have hα_pos := sigmaSemiMajor_pos hp0 hm0 p
    have hβ_pos := sigmaSemiMinor_pos hp hm Fact.out hp2
    have ha_re : ((a : ℂ) ^ 2).re = a ^ 2 := by simp [sq]
    have ha_im : ((a : ℂ) ^ 2).im = 0 := by simp [sq]
    have hb_re : ((⟨0, b⟩ : ℂ) ^ 2).re = -(b ^ 2) := by simp [sq, Complex.mul_re]
    have hb_im : ((⟨0, b⟩ : ℂ) ^ 2).im = 0 := by simp [sq, Complex.mul_im]
    rw [ha_re, ha_im, zero_div, zero_pow two_ne_zero, add_zero,
      sq_le_one_iff_abs_le_one, abs_div, abs_of_pos hα_pos, div_le_one hα_pos] at ha_sq
    rw [hb_re, hb_im, zero_div, zero_pow two_ne_zero, add_zero,
      sq_le_one_iff_abs_le_one, abs_div, abs_of_pos hα_pos, div_le_one hα_pos] at hb_sq
    have ha2_le : a ^ 2 ≤ sigmaCenter qPlus qMinus + sigmaSemiMajor qPlus qMinus p := by
      linarith [(abs_le.mp ha_sq).2]
    have hb2_le : b ^ 2 ≤ sigmaSemiMajor qPlus qMinus p - sigmaCenter qPlus qMinus := by
      linarith [(abs_le.mp hb_sq).1]
    let w₀ : ℂ := ⟨sigmaCenter qPlus qMinus, sigmaSemiMinor qPlus qMinus p⟩
    have hw₀_mem : w₀ ∈ sigmaEllipse qPlus qMinus p := by
      rw [mem_sigmaEllipse_iff_cartesian hp hm Fact.out hp2]
      simp [w₀, div_self hβ_pos.ne']
    have hcen_pos : 0 < sigmaCenter qPlus qMinus := by rw [sigmaCenter_def]; positivity
    have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ hcen_pos.ne' (congrArg Complex.re h0)
    obtain ⟨γ, hγ⟩ : ∃ γ : ℂ, γ ^ 2 = w₀ := by
      refine ⟨Complex.exp (Complex.log w₀ / 2), ?_⟩
      rw [← Complex.exp_nat_mul, show (2 : ℕ) * (Complex.log w₀ / 2) = Complex.log w₀ by ring,
        Complex.exp_log hw₀_ne]
    have hγ_ne : γ ≠ 0 := fun h0 ↦ hw₀_ne (by rw [← hγ, h0, zero_pow two_ne_zero])
    have hγ_spec : γ ∈ spectrum ℂ (laplacianCLM h p) := by
      rw [spectrum_laplacianCLM_eq h hp hm p]; left
      change γ ^ 2 ∈ sigmaEllipse qPlus qMinus p
      rwa [hγ]
    have hγ_cart : (γ.re / a) ^ 2 + (γ.im / b) ^ 2 ≤ 1 := hsub_sp γ hγ_spec hγ_ne
    have h2ab : 2 * |γ.re / a| * |γ.im / b| ≤ 1 := by
      have hsq : 0 ≤ (|γ.re / a| - |γ.im / b|) ^ 2 := sq_nonneg _
      have : (|γ.re / a| - |γ.im / b|) ^ 2 =
          (|γ.re / a| ^ 2 + |γ.im / b| ^ 2) - 2 * |γ.re / a| * |γ.im / b| := by ring
      rw [sq_abs, sq_abs] at this; linarith
    have hβ_le : sigmaSemiMinor qPlus qMinus p ≤ a * b := by
      have him_eq : (γ ^ 2).im = 2 * γ.re * γ.im := by simp [sq, Complex.mul_im]; ring
      have hmin_eq : sigmaSemiMinor qPlus qMinus p = |2 * γ.re * γ.im| := by
        rw [← him_eq, hγ]; simp [w₀, abs_of_pos hβ_pos]
      rw [hmin_eq, show |2 * γ.re * γ.im| = (a * b) * (2 * |γ.re / a| * |γ.im / b|) by
        rw [abs_mul, abs_mul, abs_div, abs_div, abs_of_pos ha, abs_of_pos hb,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        field_simp [ha.ne', hb.ne']]
      exact mul_le_of_le_one_right (by positivity) h2ab
    have hprod_le : sigmaSemiMinor qPlus qMinus p ^ 2 ≤
        sigmaSemiMajor qPlus qMinus p ^ 2 - sigmaCenter qPlus qMinus ^ 2 := by
      calc sigmaSemiMinor qPlus qMinus p ^ 2
          ≤ (a * b) ^ 2 := pow_le_pow_left₀ hβ_pos.le hβ_le 2
        _ = a ^ 2 * b ^ 2 := mul_pow a b 2
        _ ≤ (sigmaCenter qPlus qMinus + sigmaSemiMajor qPlus qMinus p) *
              (sigmaSemiMajor qPlus qMinus p - sigmaCenter qPlus qMinus) :=
            mul_le_mul ha2_le hb2_le (sq_nonneg b) (by positivity)
        _ = sigmaSemiMajor qPlus qMinus p ^ 2 - sigmaCenter qPlus qMinus ^ 2 := by ring
    have hid := sigmaSemiMajor_sq_sub_center_sq_sub_minor_sq qPlus qMinus p hp0 hm0
    have hdiff_ne : (qPlus : ℝ) - qMinus ≠ 0 := by
      intro h0; exact hne (Nat.cast_injective (sub_eq_zero.mp h0))
    have hneg : sigmaSemiMajor qPlus qMinus p ^ 2 - sigmaCenter qPlus qMinus ^ 2 -
        sigmaSemiMinor qPlus qMinus p ^ 2 < 0 := by
      rw [hid, neg_lt_zero]
      exact sq_pos_of_ne_zero (div_ne_zero hdiff_ne (by positivity))
    linarith

/-- Non-ellipticity of `S_p` (`prop:ellipses_and_their_squares`): for every strictly
semi-homogeneous tree (`qPlus ≠ qMinus`, `1 < qPlus`, `1 < qMinus`) and `1 ≤ p ≤ ∞`,
`spectrum ℂ (laplacianCLM h p)` is never a centered ellipse
`{z : ℂ | (z.re / a)^2 + (z.im / b)^2 ≤ 1}`. -/
theorem not_exists_centered_ellipse_spectrum_laplacianCLM
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hp : 1 < qPlus) (hm : 1 < qMinus)
    (hne : qPlus ≠ qMinus) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      spectrum ℂ (laplacianCLM h p) =
        {z : ℂ | (z.re / a) ^ 2 + (z.im / b) ^ 2 ≤ 1} := by
  rintro ⟨a, b, ha, hb, heq⟩
  exact centered_ellipse_absurd_of_contains_nonzero h hp hm hne p ha hb
    (fun z _ hz ↦ heq.symm.subset hz) (fun z hz _ ↦ heq.subset hz)

/-- Punctured non-ellipticity of `S_p` (`prop:ellipses_and_their_squares`): even after removing
the isolated point `{0}`, `spectrum ℂ (laplacianCLM h p) \ {0}` is never a centered ellipse
punctured at `{0}`. -/
theorem not_exists_centered_ellipse_punctured_spectrum_laplacianCLM
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hp : 1 < qPlus) (hm : 1 < qMinus)
    (hne : qPlus ≠ qMinus) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      spectrum ℂ (laplacianCLM h p) \ {0} =
        {z : ℂ | (z.re / a) ^ 2 + (z.im / b) ^ 2 ≤ 1} \ {0} := by
  rintro ⟨a, b, ha, hb, heq⟩
  refine centered_ellipse_absurd_of_contains_nonzero h hp hm hne p ha hb ?_ ?_
  · intro z hz0 hz
    have hmem : z ∈ spectrum ℂ (laplacianCLM h p) \ {0} := by
      rw [heq]; exact ⟨hz, hz0⟩
    exact hmem.1
  · intro z hz hz0
    have hmem : z ∈ {z : ℂ | (z.re / a) ^ 2 + (z.im / b) ^ 2 ≤ 1} \ {0} := by
      rw [← heq]; exact ⟨hz, hz0⟩
    exact hmem.1

end ConnectednessAndNonEllipticity

end Papers.arxiv_2208_00910
