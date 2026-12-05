module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Giulio Galise, Hitoshi
   Ishii, "Propagation of minima for nonlocal operators", arXiv:2208.08164 (v1),
   https://arxiv.org/abs/2208.08164v1, DOI: https://doi.org/10.1017/prm.2023.49. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.RayleighTrace
public import Papers.arxiv_2208_08164.Operators
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.Symmetric.Basic

/-!
# Integrability, Uniform Directional Estimates, and $s \to 1^-$ Limits

This module proves quadratic second-difference bounds, integrability and uniform directional
bounds for `dirFracIntegrand` and `dirFracOp` on spliced test functions (both for bounded
measurable functions and for globally Lipschitz functions when $s \in (1/2, 1)$), and the
$s \to 1^-$ convergence of the directional operator `dirFracOp`, the fractional truncated
Laplacian `fracTruncLaplacian`, and the fractional eigenvalue operator `fracEigenOp` to the
corresponding local Hessian operators.

## Main declarations

* `Papers.arxiv_2208_08164.secondDiff_bound_of_contDiffOn_closedBall`: uniform quadratic
  second-difference bound on `ball x₀ δ` for `φ ∈ C²(closedBall x₀ δ)`.
* `Papers.arxiv_2208_08164.integrableOn_dirFracIntegrand_testSplice_and_bound`:
  integrability and uniform directional bound on `testSplice u φ x₀ δ` for bounded measurable `u`.
* `Papers.arxiv_2208_08164.integrableOn_dirFracIntegrand_testSplice_lipschitz_and_bound`:
  integrability and uniform directional bound on `testSplice u φ x₀ δ` for globally Lipschitz `u`
  when `s ∈ (1/2, 1)`.
* `Papers.arxiv_2208_08164.tendsto_dirFracOp_one_uniform`,
  `Papers.arxiv_2208_08164.tendsto_dirFracOp_one`: uniform and pointwise $s \to 1^-$
  convergence of `dirFracOp s ξ u x` to $\langle D^2 u(x)\xi, \xi\rangle$.
* `Papers.arxiv_2208_08164.tendsto_fracTruncLaplacian_one`,
  `Papers.arxiv_2208_08164.tendsto_fracEigenOp_one`: $s \to 1^-$ convergence of
  `fracTruncLaplacian s k u x` to $\sum_{i=1}^k \lambda_i(D^2 u(x))$ and of
  `fracEigenOp s k u x` to $\lambda_k(D^2 u(x))$.

## Source correspondence

* `main.tex` (`arXiv:2208.08164v1`):
  Section 1, `\label{eq1}` (`tendsto_dirFracOp_one`), Section 1 introduction $s \to 1^-$ limits
  (`tendsto_fracTruncLaplacian_one`, `tendsto_fracEigenOp_one`), and Section 2 Remark
  `\label{rmk2}` integrability for Lipschitz functions
  (`integrableOn_dirFracIntegrand_testSplice_lipschitz_and_bound`).

## Formalization notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_08164

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace Topology

section EstimatesAndIntegrability

variable {N : ℕ}

private lemma le_mul_linear_of_hasDerivAt_bound {f f' : ℝ → ℝ} {τ C : ℝ} (hτ : 0 ≤ τ)
    (hf0 : f 0 = 0) (hf : ∀ t ∈ Icc (0 : ℝ) τ, HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) τ, f' t ≤ C) :
    f τ ≤ C * τ := by
  let q : ℝ → ℝ := fun t ↦ f t - C * t
  have hq : ∀ t ∈ Icc (0 : ℝ) τ, HasDerivAt q (f' t - C) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ C * r) C t := by simpa using (hasDerivAt_id t).const_mul C
    exact (hf t ht).sub hlin
  have hanti : AntitoneOn q (Icc 0 τ) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 τ)
      (fun t ht ↦ (hq t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hq t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht' : t ∈ Icc (0 : ℝ) τ := interior_subset ht
        rw [(hq t ht').deriv]
        linarith [hb t ht'])
  have hqτ : q τ ≤ q 0 := hanti ⟨le_rfl, hτ⟩ ⟨hτ, le_rfl⟩ hτ
  have hq0 : q 0 = 0 := by simp [q, hf0]
  rw [hq0] at hqτ
  linarith [show q τ = f τ - C * τ from rfl]

private lemma abs_le_half_mul_sq_of_second_deriv {h h' h'' : ℝ → ℝ} {τ M : ℝ} (hτ : 0 ≤ τ)
    (hh0 : h 0 = 0) (hh'0 : h' 0 = 0)
    (hd1 : ∀ t ∈ Icc (0 : ℝ) τ, HasDerivAt h (h' t) t)
    (hd2 : ∀ t ∈ Icc (0 : ℝ) τ, HasDerivAt h' (h'' t) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) τ, |h'' t| ≤ M) :
    |h τ| ≤ (M / 2) * τ ^ 2 := by
  have hh'_abs : ∀ t ∈ Icc (0 : ℝ) τ, |h' t| ≤ M * t := fun t ht ↦ by
    have hup := le_mul_linear_of_hasDerivAt_bound ht.1 hh'0
      (fun s hs ↦ hd2 s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs ↦ (abs_le.mp (hb s ⟨hs.1, hs.2.trans ht.2⟩)).2)
    have hlo := le_mul_linear_of_hasDerivAt_bound (f := fun s ↦ -h' s) (f' := fun s ↦ -h'' s)
      (C := M) ht.1 (by simp [hh'0])
      (fun s hs ↦ (hd2 s ⟨hs.1, hs.2.trans ht.2⟩).neg)
      (fun s hs ↦ by linarith [(abs_le.mp (hb s ⟨hs.1, hs.2.trans ht.2⟩)).1])
    exact abs_le.mpr ⟨by linarith, hup⟩
  have hup_q : h τ ≤ (M / 2) * τ ^ 2 := by
    let q : ℝ → ℝ := fun t ↦ h t - (M / 2) * t ^ 2
    have hq : ∀ t ∈ Icc (0 : ℝ) τ, HasDerivAt q (h' t - M * t) t := fun t ht ↦ by
      have hp := (hasDerivAt_pow 2 t).const_mul (M / 2)
      refine ((hd1 t ht).sub hp).congr_deriv ?_; ring
    have hanti : AntitoneOn q (Icc 0 τ) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 τ)
        (fun t ht ↦ (hq t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hq t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          have ht' : t ∈ Icc (0 : ℝ) τ := interior_subset ht
          rw [(hq t ht').deriv]
          linarith [(abs_le.mp (hh'_abs t ht')).2])
    have hqτ : q τ ≤ q 0 := hanti ⟨le_rfl, hτ⟩ ⟨hτ, le_rfl⟩ hτ
    have hq0 : q 0 = 0 := by simp [q, hh0]
    rw [hq0] at hqτ
    linarith [show q τ = h τ - (M / 2) * τ ^ 2 from rfl]
  have hlo_q : -h τ ≤ (M / 2) * τ ^ 2 := by
    let q : ℝ → ℝ := fun t ↦ -h t - (M / 2) * t ^ 2
    have hq : ∀ t ∈ Icc (0 : ℝ) τ, HasDerivAt q (-h' t - M * t) t := fun t ht ↦ by
      have hp := (hasDerivAt_pow 2 t).const_mul (M / 2)
      refine ((hd1 t ht).neg.sub hp).congr_deriv ?_; ring
    have hanti : AntitoneOn q (Icc 0 τ) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 τ)
        (fun t ht ↦ (hq t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hq t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          have ht' : t ∈ Icc (0 : ℝ) τ := interior_subset ht
          rw [(hq t ht').deriv]
          linarith [(abs_le.mp (hh'_abs t ht')).1])
    have hqτ : q τ ≤ q 0 := hanti ⟨le_rfl, hτ⟩ ⟨hτ, le_rfl⟩ hτ
    have hq0 : q 0 = 0 := by simp [q, hh0]
    rw [hq0] at hqτ
    linarith [show q τ = -h τ - (M / 2) * τ ^ 2 from rfl]
  exact abs_le.mpr ⟨by linarith, hup_q⟩

private lemma contDiffAt_ball_of_contDiffOn_closedBall {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ y : EuclideanSpace ℝ (Fin N)} {δ : ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Metric.closedBall x₀ δ)) (hy : y ∈ Metric.ball x₀ δ) :
    ContDiffAt ℝ 2 φ y :=
  (hφ.mono Metric.ball_subset_closedBall).contDiffAt (Metric.isOpen_ball.mem_nhds hy)

private lemma mem_ball_line_of_abs_lt {x₀ ξ : EuclideanSpace ℝ (Fin N)} {δ t : ℝ}
    (hξ : ‖ξ‖ ≤ 1) (ht : |t| < δ) :
    x₀ + t • ξ ∈ Metric.ball x₀ δ := by
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  calc |t| * ‖ξ‖ ≤ |t| * 1 := mul_le_mul_of_nonneg_left hξ (abs_nonneg t)
    _ = |t| := mul_one _
    _ < δ := ht

private lemma hasDerivAt_fderiv_line {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x ξ : EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (htp : ContDiffAt ℝ 2 u (x + t • ξ)) (htm : ContDiffAt ℝ 2 u (x - t • ξ)) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ u (x + s • ξ) ξ - fderiv ℝ u (x - s • ξ) ξ)
      (fderiv ℝ (fderiv ℝ u) (x + t • ξ) ξ ξ + fderiv ℝ (fderiv ℝ u) (x - t • ξ) ξ ξ) t := by
  have df1 : DifferentiableAt ℝ (fderiv ℝ u) (x + t • ξ) :=
    (htp.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have df2 : DifferentiableAt ℝ (fderiv ℝ u) (x - t • ξ) :=
    (htm.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hl1 : HasDerivAt (fun s : ℝ ↦ x + s • ξ) ξ t := by
    simpa using ((hasDerivAt_id t).smul_const ξ).const_add x
  have hl2 : HasDerivAt (fun s : ℝ ↦ x - s • ξ) (-ξ) t := by
    simpa using ((hasDerivAt_id t).smul_const ξ).const_sub x
  have d1 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ u (x + s • ξ) ξ)
      (fderiv ℝ (fderiv ℝ u) (x + t • ξ) ξ ξ) t := by
    have c := ((ContinuousLinearMap.apply ℝ ℝ ξ).hasFDerivAt.comp (x + t • ξ)
      df1.hasFDerivAt).comp_hasDerivAt t hl1
    simpa [Function.comp_def, ContinuousLinearMap.apply_apply] using c
  have d2 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ u (x - s • ξ) ξ)
      (-fderiv ℝ (fderiv ℝ u) (x - t • ξ) ξ ξ) t := by
    have c := ((ContinuousLinearMap.apply ℝ ℝ ξ).hasFDerivAt.comp (x - t • ξ)
      df2.hasFDerivAt).comp_hasDerivAt t hl2
    simpa [Function.comp_def, ContinuousLinearMap.apply_apply, map_neg] using c
  exact (d1.sub d2).congr_deriv (by ring)

private lemma abs_bilin_apply_le (B : EuclideanSpace ℝ (Fin N) →L[ℝ]
    EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) (ξ : EuclideanSpace ℝ (Fin N)) :
    |B ξ ξ| ≤ ‖B‖ * ‖ξ‖ ^ 2 := by
  rw [← Real.norm_eq_abs]
  calc ‖B ξ ξ‖ ≤ ‖B ξ‖ * ‖ξ‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖B‖ * ‖ξ‖ * ‖ξ‖ :=
      mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg ξ)
    _ = ‖B‖ * ‖ξ‖ ^ 2 := by ring

private lemma second_diff_deriv_aux {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ ξ : EuclideanSpace ℝ (Fin N)} {δ : ℝ} (hξ : ‖ξ‖ ≤ 1)
    (hφ : ContDiffOn ℝ 2 φ (Metric.closedBall x₀ δ))
    {K : ℝ} (hK : ∀ y ∈ Metric.ball x₀ δ, ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ K) :
    ∀ τ ∈ Ioo (0 : ℝ) δ, |φ (x₀ + τ • ξ) + φ (x₀ - τ • ξ) - 2 * φ x₀| ≤ K * τ ^ 2 := by
  intro τ hτ
  let h : ℝ → ℝ := fun t ↦ φ (x₀ + t • ξ) + φ (x₀ - t • ξ) - 2 * φ x₀
  let h' : ℝ → ℝ := fun t ↦ fderiv ℝ φ (x₀ + t • ξ) ξ - fderiv ℝ φ (x₀ - t • ξ) ξ
  let h'' : ℝ → ℝ := fun t ↦
    fderiv ℝ (fderiv ℝ φ) (x₀ + t • ξ) ξ ξ + fderiv ℝ (fderiv ℝ φ) (x₀ - t • ξ) ξ ξ
  have hmem_p : ∀ t ∈ Icc (0 : ℝ) τ, x₀ + t • ξ ∈ Metric.ball x₀ δ := fun t ht ↦
    mem_ball_line_of_abs_lt hξ (by rw [abs_of_nonneg ht.1]; exact lt_of_le_of_lt ht.2 hτ.2)
  have hmem_m : ∀ t ∈ Icc (0 : ℝ) τ, x₀ - t • ξ ∈ Metric.ball x₀ δ := fun t ht ↦ by
    rw [sub_eq_add_neg, ← neg_smul]
    exact mem_ball_line_of_abs_lt hξ
      (by rw [abs_neg, abs_of_nonneg ht.1]; exact lt_of_le_of_lt ht.2 hτ.2)
  have hd1 : ∀ t ∈ Icc (0 : ℝ) τ, HasDerivAt h (h' t) t := fun t ht ↦ by
    have hp := contDiffAt_ball_of_contDiffOn_closedBall hφ (hmem_p t ht)
    have hm := contDiffAt_ball_of_contDiffOn_closedBall hφ (hmem_m t ht)
    have hl1 : HasDerivAt (fun s : ℝ ↦ x₀ + s • ξ) ξ t := by
      simpa using ((hasDerivAt_id t).smul_const ξ).const_add x₀
    have hl2 : HasDerivAt (fun s : ℝ ↦ x₀ - s • ξ) (-ξ) t := by
      simpa using ((hasDerivAt_id t).smul_const ξ).const_sub x₀
    have d1 := (hp.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hl1
    have d2 := (hm.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hl2
    refine ((d1.add d2).sub_const (2 * φ x₀)).congr_deriv ?_
    simp [h', map_neg, sub_eq_add_neg]
  have hd2 : ∀ t ∈ Icc (0 : ℝ) τ, HasDerivAt h' (h'' t) t := fun t ht ↦
    hasDerivAt_fderiv_line (contDiffAt_ball_of_contDiffOn_closedBall hφ (hmem_p t ht))
      (contDiffAt_ball_of_contDiffOn_closedBall hφ (hmem_m t ht))
  have hb : ∀ t ∈ Icc (0 : ℝ) τ, |h'' t| ≤ 2 * K := fun t ht ↦ by
    have hK_nn : 0 ≤ K := (norm_nonneg _).trans (hK _ (hmem_p t ht))
    have hξ2 : ‖ξ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ξ]
    have b1 : |fderiv ℝ (fderiv ℝ φ) (x₀ + t • ξ) ξ ξ| ≤ K :=
      (abs_bilin_apply_le _ ξ).trans <|
        calc ‖fderiv ℝ (fderiv ℝ φ) (x₀ + t • ξ)‖ * ‖ξ‖ ^ 2
            ≤ K * 1 := by gcongr; exact hK _ (hmem_p t ht)
          _ = K := mul_one K
    have b2 : |fderiv ℝ (fderiv ℝ φ) (x₀ - t • ξ) ξ ξ| ≤ K :=
      (abs_bilin_apply_le _ ξ).trans <|
        calc ‖fderiv ℝ (fderiv ℝ φ) (x₀ - t • ξ)‖ * ‖ξ‖ ^ 2
            ≤ K * 1 := by gcongr; exact hK _ (hmem_m t ht)
          _ = K := mul_one K
    exact (abs_add_le _ _).trans (by linarith)
  have hres := abs_le_half_mul_sq_of_second_deriv hτ.1.le
    (by simp [h]; ring) (by simp [h']) hd1 hd2 hb
  simpa [h, show (2 * K) / 2 = K by ring] using hres

/-- Uniform second-difference quadratic bound on `ball x₀ δ` for any `φ ∈ C²(closedBall x₀ δ)`. -/
theorem secondDiff_bound_of_contDiffOn_closedBall {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {δ : ℝ} (hδ : 0 < δ)
    (hφ : ContDiffOn ℝ 2 φ (Metric.closedBall x₀ δ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ : EuclideanSpace ℝ (Fin N), ‖ξ‖ ≤ 1 →
      ∀ τ ∈ Ioo (0 : ℝ) δ, |φ (x₀ + τ • ξ) + φ (x₀ - τ • ξ) - 2 * φ x₀| ≤ K * τ ^ 2 := by
  by_cases hN : N = 0
  · subst hN
    refine ⟨0, le_rfl, fun ξ _ τ _ ↦ ?_⟩
    have hξ0 : ξ = 0 := Subsingleton.elim ξ 0
    simp [hξ0]
    ring_nf
  · have hint_ne : (interior (Metric.closedBall x₀ δ)).Nonempty := by
      rw [interior_closedBall x₀ hδ.ne']
      exact Metric.nonempty_ball.mpr hδ
    have hconv : Convex ℝ (Metric.closedBall x₀ δ) := convex_closedBall x₀ δ
    have huniq : UniqueDiffOn ℝ (Metric.closedBall x₀ δ) := uniqueDiffOn_convex hconv hint_ne
    have hcont2 : ContinuousOn (fderivWithin ℝ (fderivWithin ℝ φ (Metric.closedBall x₀ δ))
        (Metric.closedBall x₀ δ)) (Metric.closedBall x₀ δ) := by
      have h1 : ContDiffOn ℝ 1 (fderivWithin ℝ φ (Metric.closedBall x₀ δ))
          (Metric.closedBall x₀ δ) :=
        hφ.fderivWithin huniq (by norm_num)
      exact h1.continuousOn_fderivWithin huniq le_rfl
    obtain ⟨K, hK_bdd⟩ := (isCompact_closedBall x₀ δ).exists_bound_of_continuousOn hcont2
    have hK_nn : 0 ≤ K :=
      (norm_nonneg _).trans (hK_bdd x₀ (Metric.mem_closedBall_self hδ.le))
    have hK_ball : ∀ y ∈ Metric.ball x₀ δ, ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ K := fun y hy ↦ by
      have hy_cb : y ∈ Metric.closedBall x₀ δ := Metric.ball_subset_closedBall hy
      have hev : fderivWithin ℝ φ (Metric.closedBall x₀ δ) =ᶠ[𝓝 y] fderiv ℝ φ := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
        exact fderivWithin_eq_fderiv (huniq z (Metric.ball_subset_closedBall hz))
          ((contDiffAt_ball_of_contDiffOn_closedBall hφ hz).differentiableAt (by norm_num))
      have heq : fderivWithin ℝ (fderivWithin ℝ φ (Metric.closedBall x₀ δ))
          (Metric.closedBall x₀ δ) y = fderiv ℝ (fderiv ℝ φ) y := by
        have hda : DifferentiableAt ℝ (fderivWithin ℝ φ (Metric.closedBall x₀ δ)) y :=
          (((contDiffAt_ball_of_contDiffOn_closedBall hφ hy).fderiv_right (m := 1)
            (by norm_num)).differentiableAt one_ne_zero).congr_of_eventuallyEq hev
        rw [fderivWithin_eq_fderiv (huniq y hy_cb) hda, hev.fderiv_eq]
      rw [← heq]
      exact hK_bdd y hy_cb
    exact ⟨K, hK_nn, fun ξ hξ τ hτ ↦ second_diff_deriv_aux hξ hφ hK_ball τ hτ⟩

private lemma measurable_testSplice {u φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {δ : ℝ} (hu : Measurable u)
    (hφ : ContDiffOn ℝ 2 φ (Metric.closedBall x₀ δ)) :
    Measurable (testSplice u φ x₀ δ) := by
  classical
  have hφ_cont : ContinuousOn φ (Metric.ball x₀ δ) :=
    (hφ.mono Metric.ball_subset_closedBall).continuousOn
  have hpiece : Measurable (Set.piecewise (Metric.ball x₀ δ) φ (fun _ ↦ (0 : ℝ))) :=
    ContinuousOn.measurable_piecewise hφ_cont continuous_zero.continuousOn measurableSet_ball
  have heq : testSplice u φ x₀ δ =
      fun x ↦ Set.piecewise (Metric.ball x₀ δ) φ (fun _ ↦ (0 : ℝ)) x +
        if x ∈ Metric.ball x₀ δ then 0 else u x := by
    ext x
    by_cases hx : x ∈ Metric.ball x₀ δ <;> simp [Set.piecewise, hx]
  rw [heq]
  exact hpiece.add (Measurable.ite measurableSet_ball measurable_const hu)

private lemma aestronglyMeasurable_dirFracIntegrand (s : ℝ) (ξ : EuclideanSpace ℝ (Fin N))
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : Measurable ψ)
    (x₀ : EuclideanSpace ℝ (Fin N)) :
    AEStronglyMeasurable (dirFracIntegrand s ξ ψ x₀) volume := by
  have hp : Measurable fun τ : ℝ ↦ ψ (x₀ + τ • ξ) :=
    hψ.comp (continuous_const.add (continuous_id.smul continuous_const)).measurable
  have hm : Measurable fun τ : ℝ ↦ ψ (x₀ - τ • ξ) :=
    hψ.comp (continuous_const.sub (continuous_id.smul continuous_const)).measurable
  have hden : Measurable fun τ : ℝ ↦ τ ^ (1 + 2 * s) :=
    continuous_id.measurable.pow_const (1 + 2 * s)
  have heq : dirFracIntegrand s ξ ψ x₀ =
      fun τ ↦ (ψ (x₀ + τ • ξ) + ψ (x₀ - τ • ξ) - 2 * ψ x₀) / τ ^ (1 + 2 * s) := by
    ext τ; exact dirFracIntegrand_def s ξ ψ x₀ τ
  rw [heq]
  exact (((hp.add hm).sub measurable_const).div hden).aestronglyMeasurable

private lemma integrableOn_Ioc_rpow_of_lt_neg_one {α δ : ℝ} (hα : -1 < α) (hδ : 0 < δ) :
    IntegrableOn (fun τ : ℝ ↦ τ ^ α) (Ioc (0 : ℝ) δ) :=
  ((intervalIntegral.integrableOn_Ioo_rpow_iff hδ).mpr hα).congr_set_ae Ioo_ae_eq_Ioc.symm

private lemma integrableOn_Ioi_of_loc_and_far {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h1 : IntegrableOn f (Ioc (0 : ℝ) δ)) (h2 : IntegrableOn f (Ioi δ)) :
    IntegrableOn f (Ioi (0 : ℝ)) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi hδ.le]
  exact h1.union h2

private lemma abs_integral_Ioi_le_add {f g1 g2 : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf1 : IntegrableOn f (Ioc (0 : ℝ) δ)) (hf2 : IntegrableOn f (Ioi δ))
    (hg1 : IntegrableOn g1 (Ioc (0 : ℝ) δ)) (hg2 : IntegrableOn g2 (Ioi δ))
    (hb1 : ∀ᵐ τ ∂volume.restrict (Ioo (0 : ℝ) δ), ‖f τ‖ ≤ g1 τ)
    (hb2 : ∀ᵐ τ ∂volume.restrict (Ioi δ), ‖f τ‖ ≤ g2 τ) :
    |∫ τ in Ioi (0 : ℝ), f τ| ≤
      (∫ τ in Ioc (0 : ℝ) δ, g1 τ) + ∫ τ in Ioi δ, g2 τ := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi hδ.le]
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hf1 hf2]
  have hle1 : |∫ τ in Ioc (0 : ℝ) δ, f τ| ≤ ∫ τ in Ioc (0 : ℝ) δ, g1 τ := by
    have hnorm := norm_integral_le_integral_norm (μ := volume.restrict (Ioc (0 : ℝ) δ)) f
    have hb1' : ∀ᵐ τ ∂volume.restrict (Ioc (0 : ℝ) δ), ‖f τ‖ ≤ g1 τ := by
      rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hb1
    exact (Real.norm_eq_abs _ ▸ hnorm).trans (integral_mono_ae hf1.norm hg1 hb1')
  have hle2 : |∫ τ in Ioi δ, f τ| ≤ ∫ τ in Ioi δ, g2 τ := by
    have hnorm := norm_integral_le_integral_norm (μ := volume.restrict (Ioi δ)) f
    exact (Real.norm_eq_abs _ ▸ hnorm).trans (integral_mono_ae hf2.norm hg2 hb2)
  exact (abs_add_le _ _).trans (add_le_add hle1 hle2)

private lemma loc_bound_testSplice {s K δ : ℝ} (hδ : 0 < δ)
    {u φ : EuclideanSpace ℝ (Fin N) → ℝ} {x₀ ξ : EuclideanSpace ℝ (Fin N)} (hξ : ‖ξ‖ ≤ 1)
    (hK_diff : ∀ τ ∈ Ioo (0 : ℝ) δ, |φ (x₀ + τ • ξ) + φ (x₀ - τ • ξ) - 2 * φ x₀| ≤ K * τ ^ 2) :
    ∀ᵐ τ ∂volume.restrict (Ioo (0 : ℝ) δ),
      ‖dirFracIntegrand s ξ (testSplice u φ x₀ δ) x₀ τ‖ ≤ K * τ ^ (1 - 2 * s) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  have hp : x₀ + τ • ξ ∈ Metric.ball x₀ δ :=
    mem_ball_line_of_abs_lt hξ (by rw [abs_of_pos hτ.1]; exact hτ.2)
  have hm : x₀ - τ • ξ ∈ Metric.ball x₀ δ := by
    rw [sub_eq_add_neg, ← neg_smul]
    exact mem_ball_line_of_abs_lt hξ (by rw [abs_neg, abs_of_pos hτ.1]; exact hτ.2)
  rw [Real.norm_eq_abs, dirFracIntegrand_def, abs_div,
    abs_of_pos (Real.rpow_pos_of_pos hτ.1 _),
    testSplice_of_mem hp, testSplice_of_mem hm, testSplice_self hδ]
  have hrpow : τ ^ (1 - 2 * s) = τ ^ 2 / τ ^ (1 + 2 * s) := by
    rw [← Real.rpow_natCast τ 2, ← Real.rpow_sub hτ.1]; congr 1; ring
  rw [hrpow, mul_div_assoc']
  exact div_le_div_of_nonneg_right (hK_diff τ hτ) (Real.rpow_nonneg hτ.1.le _)

/-- Integrability and uniform directional bound for `dirFracIntegrand` and `dirFracOp` on the
spliced test function `testSplice u φ x₀ δ` when `u` is globally bounded and measurable and
`φ ∈ C²(closedBall x₀ δ)`. -/
theorem integrableOn_dirFracIntegrand_testSplice_and_bound {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {u φ : EuclideanSpace ℝ (Fin N) → ℝ} (hu_meas : Measurable u)
    {B : ℝ} (hu_bdd : ∀ x, |u x| ≤ B) {x₀ : EuclideanSpace ℝ (Fin N)} {δ : ℝ} (hδ : 0 < δ)
    (hφ : ContDiffOn ℝ 2 φ (Metric.closedBall x₀ δ)) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ ξ : EuclideanSpace ℝ (Fin N), ‖ξ‖ ≤ 1 →
        IntegrableOn (dirFracIntegrand s ξ (testSplice u φ x₀ δ) x₀) (Ioi (0 : ℝ))) ∧
      (∀ ξ : EuclideanSpace ℝ (Fin N), ‖ξ‖ ≤ 1 →
        |dirFracOp s ξ (testSplice u φ x₀ δ) x₀| ≤ M) := by
  obtain ⟨K, hK_nn, hK_diff⟩ := secondDiff_bound_of_contDiffOn_closedBall hδ hφ
  obtain ⟨Mφ, hMφ_bdd⟩ :=
    (isCompact_closedBall x₀ δ).exists_bound_of_continuousOn hφ.continuousOn
  have hMφ_nn : 0 ≤ Mφ :=
    (norm_nonneg _).trans (hMφ_bdd x₀ (Metric.mem_closedBall_self hδ.le))
  let C_tail : ℝ := 2 * max B Mφ + 2 * |φ x₀|
  have hC_tail_nn : 0 ≤ C_tail := by positivity
  let ψ := testSplice u φ x₀ δ
  have hψ_meas : Measurable ψ := measurable_testSplice hu_meas hφ
  have hψ_bdd : ∀ x, |ψ x| ≤ max B Mφ := fun x ↦ by
    dsimp only [ψ]
    by_cases hx : x ∈ Metric.ball x₀ δ
    · rw [testSplice_of_mem hx]
      exact (Real.norm_eq_abs _ ▸ hMφ_bdd x (Metric.ball_subset_closedBall hx)).trans
        (le_max_right B Mφ)
    · rw [testSplice_of_notMem hx]
      exact (hu_bdd x).trans (le_max_left B Mφ)
  let g1 : ℝ → ℝ := fun τ ↦ K * τ ^ (1 - 2 * s)
  let g2 : ℝ → ℝ := fun τ ↦ C_tail * τ ^ (-(1 + 2 * s))
  let M : ℝ := fractionalDirConst s * ((∫ τ in Ioc (0 : ℝ) δ, g1 τ) + ∫ τ in Ioi δ, g2 τ)
  have hg1_int : IntegrableOn g1 (Ioc (0 : ℝ) δ) :=
    (integrableOn_Ioc_rpow_of_lt_neg_one (by linarith [hs.2]) hδ).const_mul K
  have hg2_int : IntegrableOn g2 (Ioi δ) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith [hs.1]) hδ).const_mul C_tail
  have hI1_nn : 0 ≤ ∫ τ in Ioc (0 : ℝ) δ, g1 τ :=
    setIntegral_nonneg measurableSet_Ioc fun τ hτ ↦
      mul_nonneg hK_nn (Real.rpow_nonneg hτ.1.le _)
  have hI2_nn : 0 ≤ ∫ τ in Ioi δ, g2 τ :=
    setIntegral_nonneg measurableSet_Ioi fun τ hτ ↦
      mul_nonneg hC_tail_nn (Real.rpow_nonneg (hδ.trans hτ).le _)
  have hcs_pos : 0 < fractionalDirConst s := fractionalDirConst_pos hs
  have hM_nn : 0 ≤ M := mul_nonneg hcs_pos.le (add_nonneg hI1_nn hI2_nn)
  have hsplit : ∀ ξ : EuclideanSpace ℝ (Fin N), ‖ξ‖ ≤ 1 →
      IntegrableOn (dirFracIntegrand s ξ ψ x₀) (Ioc (0 : ℝ) δ) ∧
      IntegrableOn (dirFracIntegrand s ξ ψ x₀) (Ioi δ) ∧
      (∀ᵐ τ ∂volume.restrict (Ioo (0 : ℝ) δ), ‖dirFracIntegrand s ξ ψ x₀ τ‖ ≤ g1 τ) ∧
      (∀ᵐ τ ∂volume.restrict (Ioi δ), ‖dirFracIntegrand s ξ ψ x₀ τ‖ ≤ g2 τ) := by
    intro ξ hξ
    have hsm : AEStronglyMeasurable (dirFracIntegrand s ξ ψ x₀) volume :=
      aestronglyMeasurable_dirFracIntegrand s ξ hψ_meas x₀
    have hb1 : ∀ᵐ τ ∂volume.restrict (Ioo (0 : ℝ) δ),
        ‖dirFracIntegrand s ξ ψ x₀ τ‖ ≤ g1 τ :=
      loc_bound_testSplice hδ hξ (hK_diff ξ hξ)
    have hint1 : IntegrableOn (dirFracIntegrand s ξ ψ x₀) (Ioc (0 : ℝ) δ) :=
      IntegrableOn.congr_set_ae
        ((hg1_int.mono_set Ioo_subset_Ioc_self).mono' hsm.restrict hb1) Ioo_ae_eq_Ioc.symm
    have hb2 : ∀ᵐ τ ∂volume.restrict (Ioi δ), ‖dirFracIntegrand s ξ ψ x₀ τ‖ ≤ g2 τ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      have hτ_pos : 0 < τ := hδ.trans hτ
      rw [Real.norm_eq_abs, dirFracIntegrand_def, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos hτ_pos _), div_eq_mul_inv, ← Real.rpow_neg hτ_pos.le]
      have hnum : |ψ (x₀ + τ • ξ) + ψ (x₀ - τ • ξ) - 2 * ψ x₀| ≤ C_tail := by
        rw [show ψ x₀ = φ x₀ from testSplice_self hδ]
        have h1 := hψ_bdd (x₀ + τ • ξ)
        have h2 := hψ_bdd (x₀ - τ • ξ)
        calc |ψ (x₀ + τ • ξ) + ψ (x₀ - τ • ξ) - 2 * φ x₀|
            ≤ |ψ (x₀ + τ • ξ) + ψ (x₀ - τ • ξ)| + |2 * φ x₀| := abs_sub _ _
          _ ≤ (|ψ (x₀ + τ • ξ)| + |ψ (x₀ - τ • ξ)|) + 2 * |φ x₀| := by
              have h2φ : |2 * φ x₀| = 2 * |φ x₀| := by rw [abs_mul, abs_of_pos two_pos]
              linarith [abs_add_le (ψ (x₀ + τ • ξ)) (ψ (x₀ - τ • ξ))]
          _ ≤ (max B Mφ + max B Mφ) + 2 * |φ x₀| := by gcongr
          _ = C_tail := by dsimp [C_tail]; ring
      exact mul_le_mul_of_nonneg_right hnum (Real.rpow_nonneg hτ_pos.le _)
    have hint2 : IntegrableOn (dirFracIntegrand s ξ ψ x₀) (Ioi δ) :=
      hg2_int.mono' hsm.restrict hb2
    exact ⟨hint1, hint2, hb1, hb2⟩
  refine ⟨M, hM_nn, fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_⟩
  · obtain ⟨h1, h2, _, _⟩ := hsplit ξ hξ
    exact integrableOn_Ioi_of_loc_and_far hδ h1 h2
  · obtain ⟨h1, h2, hb1, hb2⟩ := hsplit ξ hξ
    rw [dirFracOp_def, abs_mul, abs_of_pos hcs_pos]
    exact mul_le_mul_of_nonneg_left
      (abs_integral_Ioi_le_add hδ h1 h2 hg1_int hg2_int hb1 hb2) hcs_pos.le

/-- Integrability and uniform directional bound for `dirFracIntegrand` and `dirFracOp` on the
spliced test function `testSplice u φ x₀ δ` when `s ∈ (1/2, 1)` and `u` is globally Lipschitz
(possibly unbounded) and `φ ∈ C²(closedBall x₀ δ)`. -/
theorem integrableOn_dirFracIntegrand_testSplice_lipschitz_and_bound
    {s : ℝ} (hs : s ∈ Ioo ((1 : ℝ) / 2) 1) {L : NNReal}
    {u φ : EuclideanSpace ℝ (Fin N) → ℝ} (hu_lip : LipschitzWith L u)
    {x₀ : EuclideanSpace ℝ (Fin N)} {δ : ℝ} (hδ : 0 < δ)
    (hφ : ContDiffOn ℝ 2 φ (Metric.closedBall x₀ δ)) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ ξ : EuclideanSpace ℝ (Fin N), ‖ξ‖ ≤ 1 →
        IntegrableOn (dirFracIntegrand s ξ (testSplice u φ x₀ δ) x₀) (Ioi (0 : ℝ))) ∧
      (∀ ξ : EuclideanSpace ℝ (Fin N), ‖ξ‖ ≤ 1 →
        |dirFracOp s ξ (testSplice u φ x₀ δ) x₀| ≤ M) := by
  have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  obtain ⟨K, hK_nn, hK_diff⟩ := secondDiff_bound_of_contDiffOn_closedBall hδ hφ
  obtain ⟨Mφ, hMφ_bdd⟩ :=
    (isCompact_closedBall x₀ δ).exists_bound_of_continuousOn hφ.continuousOn
  have hMφ_nn : 0 ≤ Mφ :=
    (norm_nonneg _).trans (hMφ_bdd x₀ (Metric.mem_closedBall_self hδ.le))
  let A_tail : ℝ := 2 * (L : ℝ) + (2 * (Mφ + |u x₀| + |φ x₀|)) / δ
  have hA_tail_nn : 0 ≤ A_tail := by positivity
  let ψ := testSplice u φ x₀ δ
  have hψ_meas : Measurable ψ := measurable_testSplice hu_lip.continuous.measurable hφ
  have hψ_growth : ∀ y, |ψ y - φ x₀| ≤ (L : ℝ) * ‖y - x₀‖ + (Mφ + |u x₀| + |φ x₀|) := fun y ↦ by
    dsimp only [ψ]
    by_cases hy : y ∈ Metric.ball x₀ δ
    · rw [testSplice_of_mem hy]
      have hy1 : |φ y| ≤ Mφ := Real.norm_eq_abs _ ▸ hMφ_bdd y (Metric.ball_subset_closedBall hy)
      calc |φ y - φ x₀| ≤ |φ y| + |φ x₀| := abs_sub _ _
        _ ≤ Mφ + |φ x₀| := by gcongr
        _ ≤ (L : ℝ) * ‖y - x₀‖ + (Mφ + |u x₀| + |φ x₀|) := by
            have : 0 ≤ (L : ℝ) * ‖y - x₀‖ + |u x₀| := by positivity
            linarith
    · rw [testSplice_of_notMem hy]
      have hlip : |u y - u x₀| ≤ (L : ℝ) * ‖y - x₀‖ := by
        simpa [Real.norm_eq_abs, dist_eq_norm] using hu_lip.dist_le_mul y x₀
      calc |u y - φ x₀|
          = |(u y - u x₀) + (u x₀ - φ x₀)| := by ring_nf
        _ ≤ |u y - u x₀| + |u x₀ - φ x₀| := abs_add_le _ _
        _ ≤ (L : ℝ) * ‖y - x₀‖ + (|u x₀| + |φ x₀|) := by
            have := abs_sub (u x₀) (φ x₀)
            linarith
        _ ≤ (L : ℝ) * ‖y - x₀‖ + (Mφ + |u x₀| + |φ x₀|) := by linarith
  let g1 : ℝ → ℝ := fun τ ↦ K * τ ^ (1 - 2 * s)
  let g2 : ℝ → ℝ := fun τ ↦ A_tail * τ ^ (-2 * s)
  let M : ℝ := fractionalDirConst s * ((∫ τ in Ioc (0 : ℝ) δ, g1 τ) + ∫ τ in Ioi δ, g2 τ)
  have hg1_int : IntegrableOn g1 (Ioc (0 : ℝ) δ) :=
    (integrableOn_Ioc_rpow_of_lt_neg_one (by linarith [hs.2]) hδ).const_mul K
  have hg2_int : IntegrableOn g2 (Ioi δ) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith [hs.1]) hδ).const_mul A_tail
  have hI1_nn : 0 ≤ ∫ τ in Ioc (0 : ℝ) δ, g1 τ :=
    setIntegral_nonneg measurableSet_Ioc fun τ hτ ↦
      mul_nonneg hK_nn (Real.rpow_nonneg hτ.1.le _)
  have hI2_nn : 0 ≤ ∫ τ in Ioi δ, g2 τ :=
    setIntegral_nonneg measurableSet_Ioi fun τ hτ ↦
      mul_nonneg hA_tail_nn (Real.rpow_nonneg (hδ.trans hτ).le _)
  have hcs_pos : 0 < fractionalDirConst s := fractionalDirConst_pos hs01
  have hM_nn : 0 ≤ M := mul_nonneg hcs_pos.le (add_nonneg hI1_nn hI2_nn)
  have hsplit : ∀ ξ : EuclideanSpace ℝ (Fin N), ‖ξ‖ ≤ 1 →
      IntegrableOn (dirFracIntegrand s ξ ψ x₀) (Ioc (0 : ℝ) δ) ∧
      IntegrableOn (dirFracIntegrand s ξ ψ x₀) (Ioi δ) ∧
      (∀ᵐ τ ∂volume.restrict (Ioo (0 : ℝ) δ), ‖dirFracIntegrand s ξ ψ x₀ τ‖ ≤ g1 τ) ∧
      (∀ᵐ τ ∂volume.restrict (Ioi δ), ‖dirFracIntegrand s ξ ψ x₀ τ‖ ≤ g2 τ) := by
    intro ξ hξ
    have hsm : AEStronglyMeasurable (dirFracIntegrand s ξ ψ x₀) volume :=
      aestronglyMeasurable_dirFracIntegrand s ξ hψ_meas x₀
    have hb1 : ∀ᵐ τ ∂volume.restrict (Ioo (0 : ℝ) δ),
        ‖dirFracIntegrand s ξ ψ x₀ τ‖ ≤ g1 τ :=
      loc_bound_testSplice hδ hξ (hK_diff ξ hξ)
    have hint1 : IntegrableOn (dirFracIntegrand s ξ ψ x₀) (Ioc (0 : ℝ) δ) :=
      IntegrableOn.congr_set_ae
        ((hg1_int.mono_set Ioo_subset_Ioc_self).mono' hsm.restrict hb1) Ioo_ae_eq_Ioc.symm
    have hb2 : ∀ᵐ τ ∂volume.restrict (Ioi δ), ‖dirFracIntegrand s ξ ψ x₀ τ‖ ≤ g2 τ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      have hτ_pos : 0 < τ := hδ.trans hτ
      have hn1 : ‖(x₀ + τ • ξ) - x₀‖ ≤ τ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ_pos.le]
        exact mul_le_of_le_one_right hτ_pos.le hξ
      have hn2 : ‖(x₀ - τ • ξ) - x₀‖ ≤ τ := by
        rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hτ_pos.le]
        exact mul_le_of_le_one_right hτ_pos.le hξ
      have hg1 : |ψ (x₀ + τ • ξ) - φ x₀| ≤ (L : ℝ) * τ + (Mφ + |u x₀| + |φ x₀|) :=
        (hψ_growth (x₀ + τ • ξ)).trans (by gcongr)
      have hg2 : |ψ (x₀ - τ • ξ) - φ x₀| ≤ (L : ℝ) * τ + (Mφ + |u x₀| + |φ x₀|) :=
        (hψ_growth (x₀ - τ • ξ)).trans (by gcongr)
      have hc_le : (Mφ + |u x₀| + |φ x₀|) ≤ ((Mφ + |u x₀| + |φ x₀|) / δ) * τ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        nlinarith [hτ.le, show 0 ≤ Mφ + |u x₀| + |φ x₀| by positivity]
      have hnum : |ψ (x₀ + τ • ξ) + ψ (x₀ - τ • ξ) - 2 * ψ x₀| ≤ A_tail * τ := by
        rw [show ψ x₀ = φ x₀ from testSplice_self hδ]
        have htri : |ψ (x₀ + τ • ξ) + ψ (x₀ - τ • ξ) - 2 * φ x₀| ≤
            |ψ (x₀ + τ • ξ) - φ x₀| + |ψ (x₀ - τ • ξ) - φ x₀| := by
          rw [show ψ (x₀ + τ • ξ) + ψ (x₀ - τ • ξ) - 2 * φ x₀ =
            (ψ (x₀ + τ • ξ) - φ x₀) + (ψ (x₀ - τ • ξ) - φ x₀) by ring]
          exact abs_add_le _ _
        calc |ψ (x₀ + τ • ξ) + ψ (x₀ - τ • ξ) - 2 * φ x₀|
            ≤ 2 * ((L : ℝ) * τ + (Mφ + |u x₀| + |φ x₀|)) := by linarith
          _ ≤ 2 * ((L : ℝ) * τ + ((Mφ + |u x₀| + |φ x₀|) / δ) * τ) := by linarith
          _ = A_tail * τ := by dsimp [A_tail]; ring
      rw [Real.norm_eq_abs, dirFracIntegrand_def, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos hτ_pos _)]
      have hrpow : τ ^ (-2 * s) = τ / τ ^ (1 + 2 * s) := by
        rw [eq_div_iff (Real.rpow_pos_of_pos hτ_pos _).ne', ← Real.rpow_add hτ_pos]
        conv_rhs => rw [← Real.rpow_one τ]
        congr 1; ring
      rw [show g2 τ = A_tail * (τ / τ ^ (1 + 2 * s)) from by dsimp [g2]; rw [hrpow],
        mul_div_assoc']
      exact div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hτ_pos.le _)
    have hint2 : IntegrableOn (dirFracIntegrand s ξ ψ x₀) (Ioi δ) :=
      hg2_int.mono' hsm.restrict hb2
    exact ⟨hint1, hint2, hb1, hb2⟩
  refine ⟨M, hM_nn, fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_⟩
  · obtain ⟨h1, h2, _, _⟩ := hsplit ξ hξ
    exact integrableOn_Ioi_of_loc_and_far hδ h1 h2
  · obtain ⟨h1, h2, hb1, hb2⟩ := hsplit ξ hξ
    rw [dirFracOp_def, abs_mul, abs_of_pos hcs_pos]
    exact mul_le_mul_of_nonneg_left
      (abs_integral_Ioi_le_add hδ h1 h2 hg1_int hg2_int hb1 hb2) hcs_pos.le

private lemma second_diff_local_taylor_uniform {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hu : ContDiffAt ℝ 2 u x)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ ξ : EuclideanSpace ℝ (Fin N), ‖ξ‖ ≤ R → ∀ τ ∈ Ioo (0 : ℝ) δ,
      |u (x + τ • ξ) + u (x - τ • ξ) - 2 * u x - τ ^ 2 * fderiv ℝ (fderiv ℝ u) x ξ ξ| ≤
        ε * τ ^ 2 := by
  have hcont2 : ContinuousAt (fderiv ℝ (fderiv ℝ u)) x :=
    ((hu.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have hev_c2 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 u y := hu.eventually (by norm_num)
  let ε' : ℝ := ε / (2 * R ^ 2)
  have hε'_pos : 0 < ε' := by positivity
  have hev_norm : ∀ᶠ y in 𝓝 x, ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) x‖ < ε' := by
    simpa only [dist_eq_norm] using hcont2.eventually (Metric.ball_mem_nhds _ hε'_pos)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (hev_c2.and hev_norm)
  let δ : ℝ := min (1 / 2) (r / (2 * R))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_lt : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨δ, ⟨hδ_pos, hδ_lt⟩, fun ξ hξ τ hτ ↦ ?_⟩
  let A := fderiv ℝ (fderiv ℝ u) x ξ ξ
  have hmem_ball : ∀ t : ℝ, |t| ≤ τ → x + t • ξ ∈ Metric.ball x r := fun t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have hδ_le : δ ≤ r / (2 * R) := min_le_right _ _
    calc |t| * ‖ξ‖ ≤ τ * R := mul_le_mul ht hξ (norm_nonneg ξ) hτ.1.le
      _ < δ * R := mul_lt_mul_of_pos_right hτ.2 hR
      _ ≤ (r / (2 * R)) * R := mul_le_mul_of_nonneg_right hδ_le hR.le
      _ = r / 2 := by field_simp [hR.ne']
      _ < r := half_lt_self hr_pos
  let h : ℝ → ℝ := fun t ↦ u (x + t • ξ) + u (x - t • ξ) - 2 * u x - t ^ 2 * A
  let h' : ℝ → ℝ := fun t ↦ fderiv ℝ u (x + t • ξ) ξ - fderiv ℝ u (x - t • ξ) ξ - 2 * t * A
  let h'' : ℝ → ℝ := fun t ↦
    fderiv ℝ (fderiv ℝ u) (x + t • ξ) ξ ξ + fderiv ℝ (fderiv ℝ u) (x - t • ξ) ξ ξ - 2 * A
  have hh_deriv : ∀ t ∈ Icc (0 : ℝ) τ, HasDerivAt h (h' t) t := fun t ht ↦ by
    have htp := (hr_sub (hmem_ball t (by rw [abs_of_nonneg ht.1]; exact ht.2))).1
    have htm := (hr_sub (hmem_ball (-t) (by rw [abs_neg, abs_of_nonneg ht.1]; exact ht.2))).1
    have htm' : ContDiffAt ℝ 2 u (x - t • ξ) := by simpa [sub_eq_add_neg, neg_smul] using htm
    have hl1 : HasDerivAt (fun s : ℝ ↦ x + s • ξ) ξ t := by
      simpa using ((hasDerivAt_id t).smul_const ξ).const_add x
    have hl2 : HasDerivAt (fun s : ℝ ↦ x - s • ξ) (-ξ) t := by
      simpa using ((hasDerivAt_id t).smul_const ξ).const_sub x
    have d1 := (htp.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hl1
    have d2 := (htm'.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hl2
    have d3 := (hasDerivAt_pow 2 t).mul_const A
    refine (((d1.add d2).sub_const (2 * u x)).sub d3).congr_deriv ?_
    simp [h', map_neg]; ring
  have hh'_deriv : ∀ t ∈ Icc (0 : ℝ) τ, HasDerivAt h' (h'' t) t := fun t ht ↦ by
    have htp := (hr_sub (hmem_ball t (by rw [abs_of_nonneg ht.1]; exact ht.2))).1
    have htm := (hr_sub (hmem_ball (-t) (by rw [abs_neg, abs_of_nonneg ht.1]; exact ht.2))).1
    have htm' : ContDiffAt ℝ 2 u (x - t • ξ) := by simpa [sub_eq_add_neg, neg_smul] using htm
    have d12 := hasDerivAt_fderiv_line htp htm'
    have d3 : HasDerivAt (fun s : ℝ ↦ 2 * s * A) (2 * A) t := by
      simpa [mul_assoc] using ((hasDerivAt_id t).const_mul 2).mul_const A
    exact (d12.sub d3).congr_deriv (by simp [h''])
  have hh''_bound : ∀ t ∈ Icc (0 : ℝ) τ, |h'' t| ≤ ε := fun t ht ↦ by
    have h1 := (hr_sub (hmem_ball t (by rw [abs_of_nonneg ht.1]; exact ht.2))).2
    have h2' := (hr_sub (hmem_ball (-t) (by rw [abs_neg, abs_of_nonneg ht.1]; exact ht.2))).2
    have h2 : ‖fderiv ℝ (fderiv ℝ u) (x - t • ξ) - fderiv ℝ (fderiv ℝ u) x‖ < ε' := by
      simpa [sub_eq_add_neg, neg_smul] using h2'
    have hξ2 : ‖ξ‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg ξ]
    have hdiff1 : |fderiv ℝ (fderiv ℝ u) (x + t • ξ) ξ ξ - A| ≤ ε' * R ^ 2 := by
      have heq : fderiv ℝ (fderiv ℝ u) (x + t • ξ) ξ ξ - A =
          (fderiv ℝ (fderiv ℝ u) (x + t • ξ) - fderiv ℝ (fderiv ℝ u) x) ξ ξ := by simp [A]
      rw [heq]
      exact (abs_bilin_apply_le _ ξ).trans (mul_le_mul h1.le hξ2 (sq_nonneg _) hε'_pos.le)
    have hdiff2 : |fderiv ℝ (fderiv ℝ u) (x - t • ξ) ξ ξ - A| ≤ ε' * R ^ 2 := by
      have heq : fderiv ℝ (fderiv ℝ u) (x - t • ξ) ξ ξ - A =
          (fderiv ℝ (fderiv ℝ u) (x - t • ξ) - fderiv ℝ (fderiv ℝ u) x) ξ ξ := by simp [A]
      rw [heq]
      exact (abs_bilin_apply_le _ ξ).trans (mul_le_mul h2.le hξ2 (sq_nonneg _) hε'_pos.le)
    have hsum : 2 * (ε' * R ^ 2) = ε := by dsimp [ε']; field_simp [hR.ne']
    have htri : |h'' t| ≤ |fderiv ℝ (fderiv ℝ u) (x + t • ξ) ξ ξ - A| +
        |fderiv ℝ (fderiv ℝ u) (x - t • ξ) ξ ξ - A| := by
      rw [show h'' t = (fderiv ℝ (fderiv ℝ u) (x + t • ξ) ξ ξ - A) +
        (fderiv ℝ (fderiv ℝ u) (x - t • ξ) ξ ξ - A) by dsimp [h'']; ring]
      exact abs_add_le _ _
    linarith
  have hres := abs_le_half_mul_sq_of_second_deriv hτ.1.le
    (by simp [h]; ring) (by simp [h']) hh_deriv hh'_deriv hh''_bound
  exact hres.trans (by nlinarith [sq_nonneg τ, hε])

private lemma tendsto_scaled_dirFracOp_one_uniform {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_meas : Measurable u) {B : ℝ} (hu_bdd : ∀ y, |u y| ≤ B)
    {x : EuclideanSpace ℝ (Fin N)} (hu_c2 : ContDiffAt ℝ 2 u x)
    {R : ℝ} (hR : 0 < R) :
    ∀ η > 0, ∀ᶠ s : ℝ in 𝓝[<] 1,
      ∀ ξ : EuclideanSpace ℝ (Fin N), ‖ξ‖ ≤ R →
        |((2 * (1 - s)) * ∫ τ in Ioi (0 : ℝ), dirFracIntegrand s ξ u x τ) -
          fderiv ℝ (fderiv ℝ u) x ξ ξ| < η := by
  intro η hη
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hu_bdd x)
  let ε := η / 4
  have hε : 0 < ε := by positivity
  obtain ⟨δ, hδ_ioo, hδ_taylor⟩ := second_diff_local_taylor_uniform hu_c2 hR hε
  have hδ_pos : 0 < δ := hδ_ioo.1
  let K₂ : ℝ := ‖fderiv ℝ (fderiv ℝ u) x‖ * R ^ 2
  have hK₂_nn : 0 ≤ K₂ := by positivity
  have hpow_lim : Tendsto (fun s : ℝ ↦ δ ^ (2 * (1 - s))) (𝓝[<] 1) (𝓝 1) := by
    have h1 : Tendsto (fun s : ℝ ↦ δ ^ (2 * (1 - s))) (𝓝 (1 : ℝ)) (𝓝 (δ ^ (2 * (1 - (1 : ℝ))))) :=
      (continuousAt_const.rpow (by fun_prop) (Or.inl hδ_pos.ne')).tendsto
    simpa using h1.mono_left nhdsWithin_le_nhds
  have hK_pow : Tendsto (fun s : ℝ ↦ K₂ * |δ ^ (2 * (1 - s)) - 1|) (𝓝[<] 1) (𝓝 0) := by
    have hsub : Tendsto (fun s : ℝ ↦ |δ ^ (2 * (1 - s)) - 1|) (𝓝[<] 1) (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ ↦ δ ^ (2 * (1 - s)) - 1) (𝓝[<] 1) (𝓝 (1 - (1 : ℝ))) :=
        hpow_lim.sub tendsto_const_nhds
      simpa only [sub_self, abs_zero] using h1.abs
    simpa only [mul_zero] using tendsto_const_nhds.mul hsub
  have htail_lim : Tendsto (fun s : ℝ ↦ (2 * (1 - s)) * ((4 * B) * (δ ^ (-2 * s) / (2 * s))))
      (𝓝[<] 1) (𝓝 0) := by
    have h0 : Tendsto (fun s : ℝ ↦ 2 * (1 - s)) (𝓝[<] 1) (𝓝 0) := by
      have hc : ContinuousAt (fun s : ℝ ↦ 2 * (1 - s)) 1 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun s : ℝ ↦ (4 * B) * (δ ^ (-2 * s) / (2 * s))) (𝓝[<] 1)
        (𝓝 ((4 * B) * (δ ^ (-2 * (1 : ℝ)) / (2 * (1 : ℝ))))) := by
      have hc : ContinuousAt (fun s : ℝ ↦ (4 * B) * (δ ^ (-2 * s) / (2 * s))) 1 :=
        continuousAt_const.mul ((continuousAt_const.rpow (by fun_prop)
          (Or.inl hδ_pos.ne')).div (by fun_prop) (by norm_num))
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa using h0.mul h1
  have hη4 : 0 < η / 4 := by positivity
  have hmem1 : Ioo ((1 : ℝ) / 2) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
  have hmem2 : ∀ᶠ s : ℝ in 𝓝[<] 1, abs (K₂ * |δ ^ (2 * (1 - s)) - 1|) < η / 4 := by
    simpa only [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.mp hK_pow (η / 4) hη4
  have hmem3 : ∀ᶠ s : ℝ in 𝓝[<] 1, |δ ^ (2 * (1 - s)) - 1| < 1 := by
    have hsub : Tendsto (fun s : ℝ ↦ δ ^ (2 * (1 - s)) - 1) (𝓝[<] 1) (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ ↦ δ ^ (2 * (1 - s)) - 1) (𝓝[<] 1) (𝓝 (1 - (1 : ℝ))) :=
        hpow_lim.sub tendsto_const_nhds
      simpa only [sub_self] using h1
    simpa only [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.mp hsub 1 zero_lt_one
  have hmem4 : ∀ᶠ s : ℝ in 𝓝[<] 1,
      |(2 * (1 - s)) * ((4 * B) * (δ ^ (-2 * s) / (2 * s)))| < η / 4 := by
    simpa only [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.mp htail_lim (η / 4) hη4
  filter_upwards [hmem1, hmem2, hmem3, hmem4] with s hs hKerr hδerr htailerr ξ hξ
  let A := fderiv ℝ (fderiv ℝ u) x ξ ξ
  have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
  have hsm : AEStronglyMeasurable (dirFracIntegrand s ξ u x) volume :=
    aestronglyMeasurable_dirFracIntegrand s ξ hu_meas x
  have hrem_int : IntegrableOn (fun τ : ℝ ↦ ε * τ ^ (1 - 2 * s)) (Ioc (0 : ℝ) δ) :=
    (integrableOn_Ioc_rpow_of_lt_neg_one (by linarith [hs.2]) hδ_pos).const_mul ε
  have hmodel_int : IntegrableOn (fun τ : ℝ ↦ A * τ ^ (1 - 2 * s)) (Ioc (0 : ℝ) δ) :=
    (integrableOn_Ioc_rpow_of_lt_neg_one (by linarith [hs.2]) hδ_pos).const_mul A
  have hloc_bound : ∀ᵐ τ ∂volume.restrict (Ioo (0 : ℝ) δ),
      ‖dirFracIntegrand s ξ u x τ - A * τ ^ (1 - 2 * s)‖ ≤ ε * τ ^ (1 - 2 * s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hdiff := hδ_taylor ξ hξ τ hτ
    have hrpow1 : τ ^ (1 - 2 * s) = τ ^ 2 / τ ^ (1 + 2 * s) := by
      rw [← Real.rpow_natCast τ 2, ← Real.rpow_sub hτ.1]; congr 1; ring
    have heq : dirFracIntegrand s ξ u x τ - A * τ ^ (1 - 2 * s) =
        (u (x + τ • ξ) + u (x - τ • ξ) - 2 * u x - τ ^ 2 * A) / τ ^ (1 + 2 * s) := by
      rw [dirFracIntegrand_def, hrpow1, mul_div_assoc', sub_div]
      ring
    rw [Real.norm_eq_abs, heq, abs_div, abs_of_pos (Real.rpow_pos_of_pos hτ.1 _), hrpow1,
      mul_div_assoc']
    exact div_le_div_of_nonneg_right hdiff (Real.rpow_nonneg hτ.1.le _)
  have hint_diff_loc : IntegrableOn (fun τ : ℝ ↦ dirFracIntegrand s ξ u x τ - A * τ ^ (1 - 2 * s))
      (Ioc (0 : ℝ) δ) := by
    have hsm_d : AEStronglyMeasurable
        (fun τ : ℝ ↦ dirFracIntegrand s ξ u x τ - A * τ ^ (1 - 2 * s)) volume :=
      hsm.sub (measurable_const.mul
        (continuous_id.measurable.pow_const (1 - 2 * s))).aestronglyMeasurable
    exact IntegrableOn.congr_set_ae
      ((hrem_int.mono_set Ioo_subset_Ioc_self).mono' hsm_d.restrict hloc_bound)
      Ioo_ae_eq_Ioc.symm
  have hint1 : IntegrableOn (dirFracIntegrand s ξ u x) (Ioc (0 : ℝ) δ) := by
    have hadd : IntegrableOn
        (fun τ : ℝ ↦ (dirFracIntegrand s ξ u x τ - A * τ ^ (1 - 2 * s)) + A * τ ^ (1 - 2 * s))
        (Ioc (0 : ℝ) δ) := hint_diff_loc.add hmodel_int
    simpa only [sub_add_cancel] using hadd
  have hfar_g_int : IntegrableOn (fun τ : ℝ ↦ (4 * B) * τ ^ (-(1 + 2 * s))) (Ioi δ) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith [hs01.1]) hδ_pos).const_mul (4 * B)
  have hfar_bound : ∀ᵐ τ ∂volume.restrict (Ioi δ),
      ‖dirFracIntegrand s ξ u x τ‖ ≤ (4 * B) * τ ^ (-(1 + 2 * s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hτ_pos : 0 < τ := hδ_pos.trans hτ
    rw [Real.norm_eq_abs, dirFracIntegrand_def, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos hτ_pos _), div_eq_mul_inv, ← Real.rpow_neg hτ_pos.le]
    have hnum : |u (x + τ • ξ) + u (x - τ • ξ) - 2 * u x| ≤ 4 * B := by
      have h1 := hu_bdd (x + τ • ξ)
      have h2 := hu_bdd (x - τ • ξ)
      have h3 := hu_bdd x
      calc |u (x + τ • ξ) + u (x - τ • ξ) - 2 * u x|
          ≤ |u (x + τ • ξ) + u (x - τ • ξ)| + |2 * u x| := abs_sub _ _
        _ ≤ (|u (x + τ • ξ)| + |u (x - τ • ξ)|) + 2 * |u x| := by
            have h2u : |2 * u x| = 2 * |u x| := by rw [abs_mul, abs_of_pos two_pos]
            linarith [abs_add_le (u (x + τ • ξ)) (u (x - τ • ξ))]
        _ ≤ (B + B) + 2 * B := by gcongr
        _ = 4 * B := by ring
    exact mul_le_mul_of_nonneg_right hnum (Real.rpow_nonneg hτ_pos.le _)
  have hint2 : IntegrableOn (dirFracIntegrand s ξ u x) (Ioi δ) :=
    hfar_g_int.mono' hsm.restrict hfar_bound
  have hrpow_int : ∫ τ in Ioc (0 : ℝ) δ, τ ^ (1 - 2 * s) = δ ^ (2 * (1 - s)) / (2 * (1 - s)) := by
    rw [← intervalIntegral.integral_of_le hδ_pos.le,
      integral_rpow (Or.inl (by linarith [hs.2])),
      Real.zero_rpow (by linarith [hs.2]), sub_zero,
      show (1 - 2 * s) + 1 = 2 * (1 - s) by ring]
  have hsplit_eq : ∫ τ in Ioi (0 : ℝ), dirFracIntegrand s ξ u x τ =
      (∫ τ in Ioc (0 : ℝ) δ, dirFracIntegrand s ξ u x τ) +
        ∫ τ in Ioi δ, dirFracIntegrand s ξ u x τ := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hδ_pos.le]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint1 hint2
  have hloc_split : ∫ τ in Ioc (0 : ℝ) δ, dirFracIntegrand s ξ u x τ =
      (∫ τ in Ioc (0 : ℝ) δ, dirFracIntegrand s ξ u x τ - A * τ ^ (1 - 2 * s)) +
        A * (δ ^ (2 * (1 - s)) / (2 * (1 - s))) := by
    have hadd := integral_add hint_diff_loc hmodel_int
    have hsub : (fun τ ↦ (dirFracIntegrand s ξ u x τ - A * τ ^ (1 - 2 * s)) +
        A * τ ^ (1 - 2 * s)) = dirFracIntegrand s ξ u x := by ext τ; ring
    rw [hsub] at hadd
    rw [hadd, integral_const_mul, hrpow_int]
  have hloc_err_le : |∫ τ in Ioc (0 : ℝ) δ,
      dirFracIntegrand s ξ u x τ - A * τ ^ (1 - 2 * s)| ≤
      ε * (δ ^ (2 * (1 - s)) / (2 * (1 - s))) := by
    have h1 : |∫ τ in Ioc (0 : ℝ) δ, dirFracIntegrand s ξ u x τ - A * τ ^ (1 - 2 * s)| ≤
        ∫ τ in Ioc (0 : ℝ) δ, ε * τ ^ (1 - 2 * s) := by
      have hn := norm_integral_le_integral_norm (μ := volume.restrict (Ioc (0 : ℝ) δ))
        (fun τ ↦ dirFracIntegrand s ξ u x τ - A * τ ^ (1 - 2 * s))
      have hb' : ∀ᵐ τ ∂volume.restrict (Ioc (0 : ℝ) δ),
          ‖dirFracIntegrand s ξ u x τ - A * τ ^ (1 - 2 * s)‖ ≤ ε * τ ^ (1 - 2 * s) := by
        rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hloc_bound
      exact (Real.norm_eq_abs _ ▸ hn).trans (integral_mono_ae hint_diff_loc.norm hrem_int hb')
    rwa [integral_const_mul, hrpow_int] at h1
  have hfar_int_val : ∫ τ in Ioi δ, τ ^ (-(1 + 2 * s)) = δ ^ (-2 * s) / (2 * s) := by
    have h := integral_Ioi_rpow_of_lt (a := -(1 + 2 * s)) (by linarith [hs01.1]) hδ_pos
    rw [h, show -(1 + 2 * s) + 1 = -2 * s by ring]
    ring
  have hfar_err_le : |∫ τ in Ioi δ, dirFracIntegrand s ξ u x τ| ≤
      (4 * B) * (δ ^ (-2 * s) / (2 * s)) := by
    have hn := norm_integral_le_integral_norm (μ := volume.restrict (Ioi δ))
      (dirFracIntegrand s ξ u x)
    have h1 := (Real.norm_eq_abs _ ▸ hn).trans
      (integral_mono_ae hint2.norm hfar_g_int hfar_bound)
    rwa [integral_const_mul, hfar_int_val] at h1
  rw [hsplit_eq, hloc_split]
  have hrew : (2 * (1 - s)) *
      (((∫ τ in Ioc (0 : ℝ) δ, dirFracIntegrand s ξ u x τ - A * τ ^ (1 - 2 * s)) +
        A * (δ ^ (2 * (1 - s)) / (2 * (1 - s)))) +
        ∫ τ in Ioi δ, dirFracIntegrand s ξ u x τ) - A =
      (2 * (1 - s)) *
        (∫ τ in Ioc (0 : ℝ) δ, dirFracIntegrand s ξ u x τ - A * τ ^ (1 - 2 * s)) +
      (A * δ ^ (2 * (1 - s)) - A) +
      (2 * (1 - s)) * (∫ τ in Ioi δ, dirFracIntegrand s ξ u x τ) := by
    field_simp [h1s_pos.ne']; ring
  rw [hrew]
  have t1 : |(2 * (1 - s)) *
      (∫ τ in Ioc (0 : ℝ) δ, dirFracIntegrand s ξ u x τ - A * τ ^ (1 - 2 * s))| ≤
      ε * δ ^ (2 * (1 - s)) := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * (1 - s))]
    calc (2 * (1 - s)) *
          |∫ τ in Ioc (0 : ℝ) δ, dirFracIntegrand s ξ u x τ - A * τ ^ (1 - 2 * s)|
        ≤ (2 * (1 - s)) * (ε * (δ ^ (2 * (1 - s)) / (2 * (1 - s)))) :=
          mul_le_mul_of_nonneg_left hloc_err_le (by linarith)
      _ = ε * δ ^ (2 * (1 - s)) := by field_simp [h1s_pos.ne']
  have t1' : ε * δ ^ (2 * (1 - s)) < 2 * ε := by
    have hlt2 : δ ^ (2 * (1 - s)) < 2 := by linarith [(abs_lt.mp hδerr).2]
    nlinarith [hε]
  have hA_le : |A| ≤ K₂ := by
    have hξ2 : ‖ξ‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg ξ]
    exact (abs_bilin_apply_le _ ξ).trans
      (mul_le_mul_of_nonneg_left hξ2 (norm_nonneg _))
  have t2 : |A * δ ^ (2 * (1 - s)) - A| < η / 4 := by
    have hfac : |A * δ ^ (2 * (1 - s)) - A| = |A| * |δ ^ (2 * (1 - s)) - 1| := by
      rw [show A * δ ^ (2 * (1 - s)) - A = A * (δ ^ (2 * (1 - s)) - 1) by ring, abs_mul]
    rw [hfac]
    rw [abs_of_nonneg (mul_nonneg hK₂_nn (abs_nonneg _))] at hKerr
    exact (mul_le_mul_of_nonneg_right hA_le (abs_nonneg _)).trans_lt hKerr
  have t3 : |(2 * (1 - s)) * (∫ τ in Ioi δ, dirFracIntegrand s ξ u x τ)| < η / 4 := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * (1 - s))]
    have hpos_rhs : 0 ≤ (2 * (1 - s)) * ((4 * B) * (δ ^ (-2 * s) / (2 * s))) := by
      have : 0 < 2 * s := by linarith [hs01.1]
      positivity
    rw [abs_of_nonneg hpos_rhs] at htailerr
    exact (mul_le_mul_of_nonneg_left hfar_err_le (by linarith)).trans_lt htailerr
  have htri : |(2 * (1 - s)) *
        (∫ τ in Ioc (0 : ℝ) δ, dirFracIntegrand s ξ u x τ - A * τ ^ (1 - 2 * s)) +
        (A * δ ^ (2 * (1 - s)) - A) +
        (2 * (1 - s)) * (∫ τ in Ioi δ, dirFracIntegrand s ξ u x τ)| ≤
      |(2 * (1 - s)) *
        (∫ τ in Ioc (0 : ℝ) δ, dirFracIntegrand s ξ u x τ - A * τ ^ (1 - 2 * s))| +
      |A * δ ^ (2 * (1 - s)) - A| +
      |(2 * (1 - s)) * (∫ τ in Ioi δ, dirFracIntegrand s ξ u x τ)| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have h2eps : 2 * ε = η / 2 := by dsimp [ε]; ring
  linarith [htri, t1, t1', t2, t3, h2eps]

/-- Uniform convergence of the 1D directional fractional operator as `s → 1⁻` over bounded
directions `‖ξ‖ ≤ R`: for any globally bounded measurable `u` that is `C²` at `x`,
`dirFracOp s ξ u x → ⟨D²u(x) ξ, ξ⟩` uniformly on `{ξ | ‖ξ‖ ≤ R}`. -/
theorem tendsto_dirFracOp_one_uniform {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_meas : Measurable u) {B : ℝ} (hu_bdd : ∀ y, |u y| ≤ B)
    {x : EuclideanSpace ℝ (Fin N)} (hu_c2 : ContDiffAt ℝ 2 u x)
    {R : ℝ} (hR : 0 < R) :
    ∀ ε > 0, ∀ᶠ s : ℝ in 𝓝[<] 1,
      ∀ ξ : EuclideanSpace ℝ (Fin N), ‖ξ‖ ≤ R →
        |dirFracOp s ξ u x - fderiv ℝ (fderiv ℝ u) x ξ ξ| < ε := by
  intro ε hε
  let K₂ : ℝ := ‖fderiv ℝ (fderiv ℝ u) x‖ * R ^ 2 + 1
  have hK₂_pos : 0 < K₂ := by positivity
  let η₁ : ℝ := min (ε / 2) 1
  have hη₁_pos : 0 < η₁ := lt_min (by positivity) zero_lt_one
  let η₂ : ℝ := ε / (2 * K₂)
  have hη₂_pos : 0 < η₂ := by positivity
  have h1 := tendsto_scaled_dirFracOp_one_uniform hu_meas hu_bdd hu_c2 hR η₁ hη₁_pos
  have h2 : ∀ᶠ s : ℝ in 𝓝[<] 1, |fractionalDirConst s / (2 * (1 - s)) - 1| < η₂ := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp tendsto_fractionalDirConst_div η₂ hη₂_pos
  have h3 : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
  filter_upwards [h1, h2, h3] with s hs1 hs2 hs3 ξ hξ
  let A := fderiv ℝ (fderiv ℝ u) x ξ ξ
  let S := (2 * (1 - s)) * ∫ τ in Ioi (0 : ℝ), dirFracIntegrand s ξ u x τ
  have h1s_ne : 1 - s ≠ 0 := sub_ne_zero.mpr hs3.2.ne'
  have hdir_eq : dirFracOp s ξ u x = (fractionalDirConst s / (2 * (1 - s))) * S := by
    rw [dirFracOp_def]
    dsimp only [S]
    field_simp [h1s_ne]
  have hS_err : |S - A| < η₁ := by
    dsimp only [S, A]
    exact hs1 ξ hξ
  have hA_le : |A| ≤ ‖fderiv ℝ (fderiv ℝ u) x‖ * R ^ 2 := by
    have hξ2 : ‖ξ‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg ξ]
    exact (abs_bilin_apply_le _ ξ).trans (mul_le_mul_of_nonneg_left hξ2 (norm_nonneg _))
  have hS_le : |S| ≤ K₂ := by
    have htri : |S| ≤ |A| + |S - A| := by
      simpa [add_sub_cancel] using abs_add_le A (S - A)
    have hη₁_le : η₁ ≤ 1 := min_le_right _ _
    dsimp only [K₂]
    linarith
  have hdecomp : dirFracOp s ξ u x - A =
      (fractionalDirConst s / (2 * (1 - s)) - 1) * S + (S - A) := by
    rw [hdir_eq]; ring
  rw [hdecomp]
  have hprod_lt : |(fractionalDirConst s / (2 * (1 - s)) - 1) * S| < ε / 2 := by
    rw [abs_mul]
    calc |fractionalDirConst s / (2 * (1 - s)) - 1| * |S|
        ≤ |fractionalDirConst s / (2 * (1 - s)) - 1| * K₂ :=
          mul_le_mul_of_nonneg_left hS_le (abs_nonneg _)
      _ < η₂ * K₂ := mul_lt_mul_of_pos_right hs2 hK₂_pos
      _ = ε / 2 := by dsimp only [η₂]; field_simp [hK₂_pos.ne']
  have hη₁_le2 : η₁ ≤ ε / 2 := min_le_left _ _
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- Convergence of the 1D fractional operator as `s → 1⁻` (Section 1):
for any globally bounded measurable `u` that is `C²` at `x`,
`dirFracOp s ξ u x → ⟨D²u(x) ξ, ξ⟩` as `s → 1⁻`. -/
theorem tendsto_dirFracOp_one {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_meas : Measurable u)
    {B : ℝ} (hu_bdd : ∀ y, |u y| ≤ B) {x ξ : EuclideanSpace ℝ (Fin N)}
    (hu_c2 : ContDiffAt ℝ 2 u x) :
    Tendsto (fun s : ℝ ↦ dirFracOp s ξ u x) (𝓝[<] 1)
      (𝓝 (fderiv ℝ (fderiv ℝ u) x ξ ξ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let R : ℝ := max 1 ‖ξ‖
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖ξ‖)
  filter_upwards [tendsto_dirFracOp_one_uniform hu_meas hu_bdd hu_c2 hR ε hε] with s hs
  rw [Real.dist_eq]
  exact hs ξ (le_max_right 1 ‖ξ‖)

/-- Convergence of the $k$-th fractional truncated Laplacian as `s → 1⁻` (Section 1):
for any globally bounded measurable `u` that is `C²` at `x` and `k ≤ N`,
`fracTruncLaplacian s k u x` converges to the sum of the `k` smallest eigenvalues of the Hessian
`TauCeti.hessianOperator u x`. -/
theorem tendsto_fracTruncLaplacian_one {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_meas : Measurable u) {B : ℝ} (hu_bdd : ∀ y, |u y| ≤ B)
    {x : EuclideanSpace ℝ (Fin N)} (hu_c2 : ContDiffAt ℝ 2 u x)
    {k : ℕ} (hk : k ≤ N) :
    Tendsto (fun s : ℝ ↦ fracTruncLaplacian s k u x) (𝓝[<] 1)
      (𝓝 (∑ i : Fin k,
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
          hu_c2.isSelfAdjoint_hessianOperator).eigenvaluesAsc
            finrank_euclideanSpace_fin (Fin.castLE hk i))) := by
  let H := TauCeti.hessianOperator u x
  have hH : (H : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hu_c2.isSelfAdjoint_hessianOperator
  let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := finrank_euclideanSpace_fin
  let L : ℝ := ∑ i : Fin k, hH.eigenvaluesAsc hn (Fin.castLE hk i)
  have hL_filter :
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < k), hH.eigenvaluesAsc hn j = L := by
    dsimp only [L]
    symm
    refine Finset.sum_nbij (fun i : Fin k ↦ Fin.castLE hk i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
    · intro i₁ _ i₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j hj
      have hjk : (j : ℕ) < k := (Finset.mem_filter.mp hj).2
      exact ⟨⟨j.val, hjk⟩, Finset.mem_univ _, Fin.ext rfl⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := ε / ((k : ℝ) + 1)
  have hη_pos : 0 < η := by positivity
  filter_upwards [tendsto_dirFracOp_one_uniform hu_meas hu_bdd hu_c2 zero_lt_one η hη_pos] with s hs
  rw [Real.dist_eq, fracTruncLaplacian_def]
  let S : Set ℝ := {r : ℝ | ∃ ξ : Fin k → EuclideanSpace ℝ (Fin N),
    Orthonormal ℝ ξ ∧ ∑ i : Fin k, dirFracOp s (ξ i) u x = r}
  have hlow : ∀ r ∈ S, L - (k : ℝ) * η ≤ r := by
    rintro r ⟨ξ, hξ, rfl⟩
    have hky : L ≤ ∑ i : Fin k, ⟪H (ξ i), ξ i⟫_ℝ := by
      have h1 := hH.sum_eigenvaluesAsc_le_sum_inner_apply_self hn hξ
      simpa only [ContinuousLinearMap.coe_coe, Fintype.card_fin, hL_filter] using h1
    have hsum : ∑ i : Fin k, (⟪H (ξ i), ξ i⟫_ℝ - η) ≤ ∑ i : Fin k, dirFracOp s (ξ i) u x := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := hs (ξ i) (hξ.1 i).le
      rw [← TauCeti.inner_hessianOperator_left] at hi
      linarith [(abs_lt.mp hi).1]
    have hsub : ∑ i : Fin k, (⟪H (ξ i), ξ i⟫_ℝ - η) =
        (∑ i : Fin k, ⟪H (ξ i), ξ i⟫_ℝ) - (k : ℝ) * η := by
      simp [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    linarith
  have hS_bdd : BddBelow S := ⟨L - (k : ℝ) * η, hlow⟩
  let b := hH.eigenvectorBasis hn
  let ξ₀ : Fin k → EuclideanSpace ℝ (Fin N) := fun i ↦ b (Fin.castLE hk i).rev
  have hξ₀_orth : Orthonormal ℝ ξ₀ := by
    refine b.orthonormal.comp _ ?_
    intro i₁ i₂ h
    have hrev : Fin.castLE hk i₁ = Fin.castLE hk i₂ := Fin.rev_inj.mp h
    exact Fin.ext (by simpa using congrArg Fin.val hrev)
  have hξ₀_sum : ∑ i : Fin k, ⟪H (ξ₀ i), ξ₀ i⟫_ℝ = L := by
    dsimp only [L]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heig : H (ξ₀ i) = hH.eigenvalues hn (Fin.castLE hk i).rev • ξ₀ i := by
      simpa only [ContinuousLinearMap.coe_coe, RCLike.ofReal_real_eq_id, id_eq] using
        hH.apply_eigenvectorBasis hn (Fin.castLE hk i).rev
    rw [heig, real_inner_smul_left, real_inner_self_eq_norm_sq, hξ₀_orth.1 i, one_pow, mul_one,
      LinearMap.IsSymmetric.eigenvaluesAsc_def]
  have hup : ∑ i : Fin k, dirFracOp s (ξ₀ i) u x ≤ L + (k : ℝ) * η := by
    have hsum : ∑ i : Fin k, dirFracOp s (ξ₀ i) u x ≤ ∑ i : Fin k, (⟪H (ξ₀ i), ξ₀ i⟫_ℝ + η) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := hs (ξ₀ i) (hξ₀_orth.1 i).le
      rw [← TauCeti.inner_hessianOperator_left] at hi
      linarith [(abs_lt.mp hi).2]
    have hadd : ∑ i : Fin k, (⟪H (ξ₀ i), ξ₀ i⟫_ℝ + η) =
        (∑ i : Fin k, ⟪H (ξ₀ i), ξ₀ i⟫_ℝ) + (k : ℝ) * η := by
      simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    linarith
  have hS_ne : S.Nonempty := ⟨_, ξ₀, hξ₀_orth, rfl⟩
  have hinf_ge : L - (k : ℝ) * η ≤ sInf S := le_csInf hS_ne hlow
  have hinf_le : sInf S ≤ L + (k : ℝ) * η := (csInf_le hS_bdd ⟨ξ₀, hξ₀_orth, rfl⟩).trans hup
  have hkη_lt : (k : ℝ) * η < ε := by
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    dsimp only [η]
    rw [mul_div_assoc', div_lt_iff₀ hk1_pos]
    nlinarith [hε]
  change |sInf S - L| < ε
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Convergence of the $k$-th fractional eigenvalue operator as `s → 1⁻` (Section 1):
for any globally bounded measurable `u` that is `C²` at `x` and `1 ≤ k ≤ N`,
`fracEigenOp s k u x` converges to the `k`-th smallest eigenvalue of the Hessian
`TauCeti.hessianOperator u x`. -/
theorem tendsto_fracEigenOp_one {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_meas : Measurable u) {B : ℝ} (hu_bdd : ∀ y, |u y| ≤ B)
    {x : EuclideanSpace ℝ (Fin N)} (hu_c2 : ContDiffAt ℝ 2 u x)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    Tendsto (fun s : ℝ ↦ fracEigenOp s k u x) (𝓝[<] 1)
      (𝓝 ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
          hu_c2.isSelfAdjoint_hessianOperator).eigenvaluesAsc
            finrank_euclideanSpace_fin ⟨k - 1, by omega⟩)) := by
  let H := TauCeti.hessianOperator u x
  have hH : (H : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hu_c2.isSelfAdjoint_hessianOperator
  let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := finrank_euclideanSpace_fin
  let k' : Fin N := ⟨k - 1, by omega⟩
  have hk'_succ : (k' : ℕ) + 1 = k := by dsimp [k']; omega
  let lam : ℝ := hH.eigenvaluesAsc hn k'
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := ε / 2
  have hη_pos : 0 < η := by positivity
  filter_upwards [tendsto_dirFracOp_one_uniform hu_meas hu_bdd hu_c2 zero_lt_one η hη_pos] with s hs
  rw [Real.dist_eq, fracEigenOp_def]
  have hdir_bdd : ∀ ξ : EuclideanSpace ℝ (Fin N), ‖ξ‖ = 1 →
      dirFracOp s ξ u x ≤ ‖H‖ + η := fun ξ hξ1 ↦ by
    have hclose := hs ξ hξ1.le
    rw [← TauCeti.inner_hessianOperator_left] at hclose
    have hHξ : |⟪H ξ, ξ⟫_ℝ| ≤ ‖H‖ := by
      calc |⟪H ξ, ξ⟫_ℝ| ≤ ‖H ξ‖ * ‖ξ‖ := abs_real_inner_le_norm (H ξ) ξ
        _ ≤ ‖H‖ * ‖ξ‖ * ‖ξ‖ :=
          mul_le_mul_of_nonneg_right (H.le_opNorm ξ) (norm_nonneg ξ)
        _ = ‖H‖ := by rw [hξ1]; ring
    linarith [(abs_lt.mp hclose).2, (abs_le.mp hHξ).2]
  let T : Set ℝ := {r : ℝ | ∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
    Module.finrank ℝ V = k ∧ subspaceDirSup s V u x = r}
  have hlow : ∀ r ∈ T, lam - η ≤ r := by
    rintro r ⟨V, hV, rfl⟩
    obtain ⟨ξ, hξV, hξ1, hξ_le⟩ :=
      hH.neg.exists_unit_vector_re_inner_le_eigenvalue hn k' V (by omega)
    have hlam_le : lam ≤ ⟪H ξ, ξ⟫_ℝ := by
      rw [LinearMap.IsSymmetric.eigenvalues_neg] at hξ_le
      simpa [lam, H] using hξ_le
    have hclose := hs ξ hξ1.le
    rw [← TauCeti.inner_hessianOperator_left] at hclose
    have hV_bdd : BddAbove {q : ℝ | ∃ ζ ∈ V, ‖ζ‖ = 1 ∧ dirFracOp s ζ u x = q} :=
      ⟨‖H‖ + η, fun _ ⟨ζ, _, hζ1, hq⟩ ↦ hq ▸ hdir_bdd ζ hζ1⟩
    rw [subspaceDirSup_def]
    exact (by linarith [(abs_lt.mp hclose).1] : lam - η ≤ dirFracOp s ξ u x).trans
      (le_csSup hV_bdd ⟨ξ, hξV, hξ1, rfl⟩)
  have hT_bdd : BddBelow T := ⟨lam - η, hlow⟩
  obtain ⟨V₀, hV₀_rank, hV₀_bound⟩ :=
    hH.neg.exists_submodule_forall_unit_eigenvalue_le_re_inner hn k'
  have hV₀_k : Module.finrank ℝ V₀ = k := by rw [hV₀_rank, hk'_succ]
  have hV₀_ne : {q : ℝ | ∃ ξ ∈ V₀, ‖ξ‖ = 1 ∧ dirFracOp s ξ u x = q}.Nonempty := by
    have hne_bot : V₀ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hV₀_k; omega
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
    refine ⟨_, ‖v‖⁻¹ • v, V₀.smul_mem _ hv, ?_, rfl⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn]
  have hsup_le : subspaceDirSup s V₀ u x ≤ lam + η := by
    rw [subspaceDirSup_def]
    refine csSup_le hV₀_ne ?_
    rintro _ ⟨ξ, hξV₀, hξ1, rfl⟩
    have hle := hV₀_bound ξ hξV₀ hξ1
    rw [LinearMap.IsSymmetric.eigenvalues_neg] at hle
    have hH_le : ⟪H ξ, ξ⟫_ℝ ≤ lam := by simpa [lam, H] using hle
    have hclose := hs ξ hξ1.le
    rw [← TauCeti.inner_hessianOperator_left] at hclose
    linarith [(abs_lt.mp hclose).2]
  have hT_ne : T.Nonempty := ⟨_, V₀, hV₀_k, rfl⟩
  have hinf_ge : lam - η ≤ sInf T := le_csInf hT_ne hlow
  have hinf_le : sInf T ≤ lam + η := (csInf_le hT_bdd ⟨V₀, hV₀_k, rfl⟩).trans hsup_le
  have hη_lt : η < ε := by dsimp only [η]; linarith
  change |sInf T - lam| < ε
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end EstimatesAndIntegrability

end Papers.arxiv_2208_08164
