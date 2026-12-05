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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2207_09791.ScreenedLaplaceTwoSubdomain

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Optimized Robin and Zeroth-Order Taylor Asymptotics for Screened Laplace Schwarz

Small-overlap equioscillation asymptotics, repaired optimal convergence rate `\eqref{OptRho}`, and
zeroth-order Taylor transmission asymptotics (including Appendix B `mapleTaylorEta.txt`) from
Section 2.1 of M. J. Gander and H. Zhang (2022), *Schwarz methods by domain truncation*
(`arXiv:2207.09791v1`), formalized under standard Lean axioms.

## Main declarations

* Optimized Robin asymptotics and repaired optimal rate: `slGeomConst`, `slGeomConst_transparent`,
  `slOptRobinParam`, `slOptRobinParam_transparent`, `hasDerivAt_slRhoUnbounded`,
  `slRhoUnbounded_deriv_asymptotic`, `tendsto_slRhoUnbounded_deriv_div`,
  `slRhoUnbounded_highFreq_asymptotic`, `slRho_lowFreq_asymptotic`, `slEquioscillation_iff`,
  `slOptRho_coeff_eq`, `slOptRho_repaired_asymptotic`.
* Taylor Robin parameters and small-overlap asymptotics: `slTaylorParamRight`, `slTaylorParamLeft`,
  `slDtNRight_taylor_isBigO`, `slDtNLeft_taylor_isBigO`, `sqrt_add_taylor_isBigO`,
  `slRhoUnbounded_taylor_asymptotic`, `slRhoUnbounded_taylor_deriv_asymptotic`, `slTaylor_coeff_ge`,
  `slTaylor_coeff_eq_iff`, `slRho_eq_reflection_perturbation`, `slRho_sub_unbounded_taylor_isBigO`,
  `slRho_taylor_asymptotic`, `slRho_taylor_opt_asymptotic`.
* Witnesses: `slTwoSubdomain_witness_positive`, `slTwoSubdomain_witness_negative`.

## Source correspondence

* `paper.tex` (`arXiv:2207.09791v1`), Section 2.1 (lines 1061–1225),
  and Appendix B `mapleTaylorEta.txt`:
* `\eqref{de}`, `\eqref{lfe}`, `\eqref{hfe}`, `\eqref{Cgeom}`, `\eqref{pstar}`, repaired
  `\eqref{OptRho}`, `\eqref{pstarunbounded}`: `slGeomConst`, `slOptRobinParam`, asymptotics,
  equioscillation system.
* `\eqref{pT}`, `\eqref{TaylorRho}`, `mapleTaylorEta.txt`: `slTaylorParamRight`,
  `slTaylorParamLeft`, `O(k^2)`/`O(k^4)` expansions, unbounded & bounded small-overlap asymptotics.

## Formalization Notes

* Statement discrepancy 1 (`paper.tex` `arXiv:2207.09791v1`, `\eqref{OptRho}`, line 1138):
  substituting `C_k = (C / 2)^(1/3)` and `C_p = (1 / 2) * (C / 2)^(2/3)` into
  `1 - (C / C_p) * L^(1/3)` yields leading coefficient `4 * (C / 2)^(1/3)` (`slOptRho_coeff_eq`,
  `slOptRho_repaired_asymptotic`), rather than `2 * (2 / C)^(2/3)` (witnessed at `C = 2` in
  `slTwoSubdomain_witness_negative`).
* Statement discrepancy 2 (`paper.tex` `arXiv:2207.09791v1`, line 1199): `L := X_2^l - X_1^r` is
  negative for overlapping subdomains `X_2^l < X_1^r`; all small-overlap asymptotics here use the
  positive overlap width `L = X_1^r - X_2^l > 0` (`X_1^r = X_2^l + L`, matching `mapleTaylorEta.txt`
  line 31).
-/

@[expose] public section

namespace Papers.arxiv_2207_09791

open Asymptotics Filter Set Topology

/-! ### 0. Private Analytic Helpers -/

private lemma isBigO_sub_linear_of_contDiffAt {g : ℝ → ℝ} {g0 g1 : ℝ}
    (hg : ContDiffAt ℝ 2 g 0) (h0 : g 0 = g0) (h1 : HasDerivAt g g1 0) :
    (fun x : ℝ ↦ g x - (g0 + g1 * x)) =O[𝓝 (0 : ℝ)] (fun x : ℝ ↦ x ^ 2) := by
  obtain ⟨u, hu_nhds, hu_cd⟩ := hg.contDiffOn (m := (2 : ℕ)) le_rfl (by simp)
  obtain ⟨r, hr, hball_sub⟩ := Metric.mem_nhds_iff.mp hu_nhds
  have hgon : ContDiffOn ℝ 2 g (Metric.ball 0 r) := hu_cd.mono hball_sub
  obtain ⟨C, hC_ev⟩ := (((hgon.deriv_of_isOpen (m := (1 : ℕ)) Metric.isOpen_ball
    (by norm_num)).differentiableOn (by simp)).differentiableAt
      (Metric.ball_mem_nhds 0 hr)).isBigO_sub.bound
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hC_ev
  set ε := min r δ; have hε_pos : 0 < ε := lt_min hr hδ_pos
  have hdiff_on : ∀ y ∈ Metric.ball (0 : ℝ) r, HasDerivAt g (deriv g y) y := fun y hy ↦
    ((hgon.differentiableOn (by norm_num)).differentiableAt
      (Metric.isOpen_ball.mem_nhds hy)).hasDerivAt
  refine IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε_pos] with x hx
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
  have hC_bd : ∀ y : ℝ, |y| < ε → |deriv g y - g1| ≤ C * |y| := fun y hy ↦ by
    simpa [h1.deriv, Real.norm_eq_abs] using hδ_ball (show dist y 0 < δ by
      rw [dist_zero_right, Real.norm_eq_abs]; exact lt_of_lt_of_le hy (min_le_right _ _))
  set h : ℝ → ℝ := fun y ↦ g y - (g0 + g1 * y); have hh0 : h 0 = 0 := by simp [h, h0]
  have hh_d : ∀ y : ℝ, |y| < ε → HasDerivAt h (deriv g y - g1) y := fun y hy ↦
    (hdiff_on y (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact lt_of_lt_of_le hy (min_le_left _ _))).fun_sub
      (by simpa using (hasDerivAt_const y g0).fun_add ((hasDerivAt_id y).const_mul g1))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq_abs]
  have hmvt : ∀ {a b : ℝ}, a < b → (a = 0 ∧ b = x ∨ a = x ∧ b = 0) → |h x| ≤ C * x ^ 2 := by
    intro a b hab hc0
    have hin : ∀ y ∈ Icc a b, |y| < ε := fun y hy ↦ by
      rw [abs_lt]; rcases hc0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        constructor <;> linarith [hy.1, hy.2, (abs_lt.mp hx).1, (abs_lt.mp hx).2]
    obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope h (fun y ↦ deriv g y - g1) hab
      (fun y hy ↦ (hh_d y (hin y hy)).continuousAt.continuousWithinAt)
      (fun y hy ↦ hh_d y (hin y (Ioo_subset_Icc_self hy)))
    have hc_abs : |c| < ε := hin c (Ioo_subset_Icc_self hc)
    have hhc : |c| ≤ |x| := by
      rcases hc0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [abs_of_pos hc.1, abs_of_pos hab]; linarith [hc.2]
      · rw [abs_of_neg hc.2, abs_of_neg hab]; linarith [hc.1]
    have hx_eq : h x = (deriv g c - g1) * x := by
      rcases hc0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hh0, sub_zero, sub_zero] at hsl; field_simp [hab.ne'] at hsl; linarith
      · rw [hh0, zero_sub, zero_sub] at hsl; field_simp [hab.ne] at hsl; linarith
    have hC_nn : 0 ≤ C := by
      have hc_pos : 0 < |c| := abs_pos.mpr (by
        rcases hc0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hc.1.ne', hc.2.ne])
      nlinarith [hC_bd c hc_abs, abs_nonneg (deriv g c - g1)]
    calc |h x| = |deriv g c - g1| * |x| := by rw [hx_eq, abs_mul]
      _ ≤ (C * |c|) * |x| := mul_le_mul_of_nonneg_right (hC_bd c hc_abs) (abs_nonneg x)
      _ ≤ (C * |x|) * |x| := by gcongr
      _ = C * x ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · exact hmvt hx_neg (Or.inr ⟨rfl, rfl⟩)
  · simp [h0]
  · exact hmvt hx_pos (Or.inl ⟨rfl, rfl⟩)

private lemma tendsto_rpow_one_third_nhdsGT_zero :
    Tendsto (fun L : ℝ ↦ L ^ (1 / 3 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)).tendsto 0
  rw [Real.zero_rpow (by norm_num)] at h; exact h.mono_left nhdsWithin_le_nhds
private lemma tendsto_sqrt_nhdsGT_zero : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := Real.continuous_sqrt.tendsto 0; rw [Real.sqrt_zero] at h
  exact h.mono_left nhdsWithin_le_nhds
private lemma rpow_one_third_identities {L : ℝ} (hL : 0 < L) :
    let ε := L ^ (1 / 3 : ℝ)
    0 < ε ∧ ε ^ 3 = L ∧ ε ^ 2 = L ^ (2 / 3 : ℝ) ∧ ε ^ 4 = L ^ (4 / 3 : ℝ) ∧
      ε⁻¹ = L ^ (-1 / 3 : ℝ) ∧ (ε ^ 2)⁻¹ = L ^ (-2 / 3 : ℝ) := by
  dsimp only
  refine ⟨Real.rpow_pos_of_pos hL _, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [← Real.rpow_natCast, ← Real.rpow_mul hL.le, ← Real.rpow_neg hL.le] <;> norm_num
private lemma exp_neg_le_four_div_sq {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 4 / x ^ 2 := by
  have h2 : x ^ 2 / 4 ≤ Real.exp x := by
    calc x ^ 2 / 4 = (x / 2) ^ 2 := by ring
      _ ≤ (Real.exp (x / 2)) ^ 2 := by gcongr; linarith [Real.add_one_le_exp (x / 2)]
      _ = Real.exp x := by rw [sq, ← Real.exp_add]; congr 1; ring
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos x) (by positivity)]; linarith
private lemma hasDerivAt_const_mul_id (c x : ℝ) : HasDerivAt (fun y : ℝ ↦ c * y) c x := by
  have h := (hasDerivAt_id x).const_mul c
  change HasDerivAt (fun y : ℝ ↦ c * y) (c * 1) x at h; rwa [mul_one] at h
private lemma hasDerivAt_sqrt_sq_add {k η : ℝ} (hs : 0 < k ^ 2 + η) :
    HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 + η)) (k / Real.sqrt (k ^ 2 + η)) k := by
  have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2 + η) (2 * k) k := by
    have h := (hasDerivAt_pow 2 k).fun_add (hasDerivAt_const k η)
    change HasDerivAt (fun x : ℝ ↦ x ^ 2 + η) _ k at h; convert h using 1; norm_num
  have h := (Real.hasDerivAt_sqrt hs.ne').comp k hp
  change HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 + η)) _ k at h
  convert h using 1; field_simp [(Real.sqrt_pos.mpr hs).ne']
private lemma hasDerivAt_mobius_var {s p : ℝ} (hsp : s + p ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ (y - p) / (y + p)) (2 * p / (s + p) ^ 2) s := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y - p) 1 s := by
    have h := (hasDerivAt_id s).fun_sub (hasDerivAt_const s p)
    change HasDerivAt (fun y : ℝ ↦ y - p) _ s at h; convert h using 1; ring
  have h2 : HasDerivAt (fun y : ℝ ↦ y + p) 1 s := by
    have h := (hasDerivAt_id s).fun_add (hasDerivAt_const s p)
    change HasDerivAt (fun y : ℝ ↦ y + p) _ s at h; convert h using 1; ring
  convert h1.fun_div h2 hsp using 1; ring
private lemma hasDerivAt_sqrt_poly {a η : ℝ} (ha : 0 < a) (n : ℕ) (hn : 2 ≤ n) :
    HasDerivAt (fun x : ℝ ↦ Real.sqrt (a ^ 2 + η * x ^ n)) 0 0 := by
  have hp : HasDerivAt (fun x : ℝ ↦ x ^ n) 0 0 := by
    have h := hasDerivAt_pow n (0 : ℝ); rw [zero_pow (by omega : n - 1 ≠ 0), mul_zero] at h; exact h
  have hpoly : HasDerivAt (fun x : ℝ ↦ a ^ 2 + η * x ^ n) 0 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (a ^ 2)).fun_add (hp.const_mul η)
    change HasDerivAt (fun x : ℝ ↦ a ^ 2 + η * x ^ n) _ 0 at h; convert h using 1; ring
  have hsqrt := (Real.hasDerivAt_sqrt (by
    rw [zero_pow (by omega), mul_zero, add_zero]; exact (pow_pos ha 2).ne' :
      a ^ 2 + η * (0 : ℝ) ^ n ≠ 0)).comp (0 : ℝ) hpoly
  change HasDerivAt (fun x : ℝ ↦ Real.sqrt (a ^ 2 + η * x ^ n)) _ 0 at hsqrt
  simpa only [mul_zero] using hsqrt
private lemma contDiffAt_sqrt_poly {a η : ℝ} (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) :
    ContDiffAt ℝ 2 (fun x : ℝ ↦ Real.sqrt (a ^ 2 + η * x ^ n)) 0 :=
  (Real.contDiffAt_sqrt (by
    rw [zero_pow (by omega), mul_zero, add_zero]; exact (pow_pos ha 2).ne')).comp 0
    (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.pow n)))
private lemma hasDerivAt_mobius_at_zero {v : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hv0 : v 0 = a)
    (hvd : HasDerivAt v 0 0) (p : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (v x - p * x) / (v x + p * x)) (-2 * p / a) 0 := by
  have h1 : HasDerivAt (fun x ↦ v x - p * x) (-p) 0 := by
    simpa only [zero_sub] using hvd.fun_sub (hasDerivAt_const_mul_id p 0)
  have h2 : HasDerivAt (fun x ↦ v x + p * x) p 0 := by
    simpa only [zero_add] using hvd.fun_add (hasDerivAt_const_mul_id p 0)
  have h := h1.fun_div h2 (by rw [hv0, mul_zero, add_zero]; exact ha.ne')
  rw [hv0, mul_zero, sub_zero, add_zero] at h; convert h using 1; field_simp [ha.ne']; ring
private lemma hasDerivAt_exp_neg_two_mul {v : ℝ → ℝ} {a : ℝ} (hv0 : v 0 = a)
    (hvd : HasDerivAt v 0 0) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-2 * x * v x)) (-2 * a) 0 := by
  have harg : HasDerivAt (fun x ↦ -2 * x * v x) (-2 * a) 0 := by
    simpa only [mul_zero, zero_mul, add_zero, hv0] using
      (hasDerivAt_const_mul_id (-2) 0).fun_mul hvd
  have h := (Real.hasDerivAt_exp (-2 * (0 : ℝ) * v 0)).comp (0 : ℝ) harg
  change HasDerivAt (fun x ↦ Real.exp (-2 * x * v x)) _ 0 at h
  simpa only [mul_zero, zero_mul, Real.exp_zero, one_mul] using h
private lemma eventually_pos_sqrt_poly {a η : ℝ} (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n)
    {φ : ℝ → ℝ} (hφ : Tendsto φ (𝓝[>] 0) (𝓝 0)) :
    ∀ᶠ L : ℝ in 𝓝[>] 0, 0 < a ^ 2 + η * (φ L) ^ n := by
  have ht : Tendsto (fun L ↦ a ^ 2 + η * (φ L) ^ n) (𝓝[>] 0) (𝓝 (a ^ 2 + η * (0 : ℝ) ^ n)) :=
    tendsto_const_nhds.add ((hφ.pow n).const_mul η)
  rw [zero_pow (by omega), mul_zero, add_zero] at ht
  exact ht.eventually (Ioi_mem_nhds (pow_pos ha 2))
private lemma eventually_pos_linear_pert {v φ : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hv0 : v 0 = a)
    (hvc : ContinuousAt v 0) (hφ : Tendsto φ (𝓝[>] 0) (𝓝 0)) (p : ℝ) :
    ∀ᶠ L : ℝ in 𝓝[>] 0, 0 < v (φ L) + p * φ L := by
  have ht : Tendsto (fun L ↦ v (φ L) + p * φ L) (𝓝[>] 0) (𝓝 (v 0 + p * 0)) :=
    (hvc.tendsto.comp hφ).add (hφ.const_mul p)
  rw [hv0, mul_zero, add_zero] at ht; exact ht.eventually (Ioi_mem_nhds ha)
private lemma tendsto_sqrt_sq_add_atTop (η : ℝ) :
    Tendsto (fun k : ℝ ↦ Real.sqrt (k ^ 2 + η)) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro b
  refine ⟨max 0 (Real.sqrt (max 0 (b ^ 2 - η))), fun k hk ↦ Real.le_sqrt_of_sq_le ?_⟩
  have hsq : max 0 (b ^ 2 - η) ≤ k ^ 2 := by
    calc max 0 (b ^ 2 - η) = (Real.sqrt (max 0 (b ^ 2 - η))) ^ 2 :=
          (Real.sq_sqrt (le_max_left _ _)).symm
      _ ≤ k ^ 2 := by gcongr; exact le_trans (le_max_right _ _) hk
  linarith [le_max_right (0 : ℝ) (b ^ 2 - η)]
private lemma isBigO_even_of_diff {φ : ℝ → ℝ} (hφ : DifferentiableAt ℝ φ 0) :
    (fun k : ℝ ↦ φ (k ^ 2) - φ 0) =O[𝓝 (0 : ℝ)] (fun k : ℝ ↦ k ^ 2) := by
  have hbig : (fun u : ℝ ↦ φ u - φ 0) =O[𝓝 (0 : ℝ)] (fun u : ℝ ↦ u) := by
    simpa only [sub_zero] using hφ.isBigO_sub
  exact hbig.comp_tendsto (by simpa using (continuous_pow 2).tendsto (0 : ℝ))
private lemma diffAt_dtN_rat {η p X sgn : ℝ} (hη : 0 < η)
    (hden : Real.tanh (Real.sqrt η * X) * p + sgn * Real.sqrt η ≠ 0) :
    DifferentiableAt ℝ (fun u : ℝ ↦
      Real.sqrt (u + η) * (Real.tanh (Real.sqrt (u + η) * X) * Real.sqrt (u + η) + sgn * p) /
        (Real.tanh (Real.sqrt (u + η) * X) * p + sgn * Real.sqrt (u + η))) 0 := by
  have hs : DifferentiableAt ℝ (fun u : ℝ ↦ Real.sqrt (u + η)) 0 :=
    (Real.hasDerivAt_sqrt (by linarith : (0 : ℝ) + η ≠ 0)).differentiableAt.comp 0
      (differentiableAt_id.fun_add (differentiableAt_const η))
  have htanh : DifferentiableAt ℝ Real.tanh (Real.sqrt (0 + η) * X) := by
    rw [show Real.tanh = fun y ↦ Real.sinh y / Real.cosh y from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.differentiable_sinh.differentiableAt.fun_div
      Real.differentiable_cosh.differentiableAt (Real.cosh_pos _).ne'
  have ht := htanh.comp 0 (hs.mul_const X)
  exact (hs.fun_mul ((ht.fun_mul hs).fun_add (differentiableAt_const (sgn * p)))).fun_div
    ((ht.mul_const p).fun_add (hs.const_mul sgn)) (by simpa using hden)
private lemma contDiffAt_and_hasDerivAt_affine_hyp (α₀ α₁ β₀ β₁ c₀ c₃ : ℝ) :
    let f : ℝ → ℝ := fun ε ↦
      (α₀ + α₁ * ε) * Real.sinh (c₀ + c₃ * ε ^ 3) + (β₀ + β₁ * ε) * Real.cosh (c₀ + c₃ * ε ^ 3)
    ContDiffAt ℝ 2 f 0 ∧ HasDerivAt f (α₁ * Real.sinh c₀ + β₁ * Real.cosh c₀) 0 := by
  dsimp only
  have ha_cd : ContDiffAt ℝ 2 (fun ε : ℝ ↦ c₀ + c₃ * ε ^ 3) 0 :=
    contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.pow 3))
  refine ⟨((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).mul
      (Real.contDiff_sinh.contDiffAt.comp 0 ha_cd)).add
    ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).mul
      (Real.contDiff_cosh.contDiffAt.comp 0 ha_cd)), ?_⟩
  have harg : HasDerivAt (fun ε : ℝ ↦ c₀ + c₃ * ε ^ 3) 0 0 := by
    have hcube : HasDerivAt (fun ε : ℝ ↦ ε ^ 3) 0 0 := by simpa using hasDerivAt_pow 3 (0 : ℝ)
    have h := (hasDerivAt_const (0 : ℝ) c₀).fun_add (hcube.const_mul c₃)
    change HasDerivAt (fun ε : ℝ ↦ c₀ + c₃ * ε ^ 3) _ 0 at h; convert h using 1; ring
  have hsh : HasDerivAt (fun ε : ℝ ↦ Real.sinh (c₀ + c₃ * ε ^ 3)) 0 0 := by
    have h := (Real.hasDerivAt_sinh _).comp (0 : ℝ) harg
    change HasDerivAt (fun ε : ℝ ↦ Real.sinh (c₀ + c₃ * ε ^ 3)) _ 0 at h
    simpa only [mul_zero] using h
  have hch : HasDerivAt (fun ε : ℝ ↦ Real.cosh (c₀ + c₃ * ε ^ 3)) 0 0 := by
    have h := (Real.hasDerivAt_cosh _).comp (0 : ℝ) harg
    change HasDerivAt (fun ε : ℝ ↦ Real.cosh (c₀ + c₃ * ε ^ 3)) _ 0 at h
    simpa only [mul_zero] using h
  have hlin : ∀ a₀ a₁ : ℝ, HasDerivAt (fun ε : ℝ ↦ a₀ + a₁ * ε) a₁ 0 := fun a₀ a₁ ↦ by
    have h := (hasDerivAt_const (0 : ℝ) a₀).fun_add (hasDerivAt_const_mul_id a₁ 0)
    change HasDerivAt (fun ε : ℝ ↦ a₀ + a₁ * ε) _ 0 at h; simpa only [zero_add] using h
  convert ((hlin α₀ α₁).fun_mul hsh).fun_add ((hlin β₀ β₁).fun_mul hch) using 1
  simp only [zero_pow (by norm_num : 3 ≠ 0), mul_zero, add_zero]


/-! ### 1. Optimized Robin Parameter Asymptotics and Repaired Optimal Rate -/

/-- Geometry constant `C` governing the low-frequency expansion of `slRho`. -/
noncomputable def slGeomConst (k_min η p_l p_r X2l : ℝ) : ℝ :=
  let s := Real.sqrt (k_min ^ 2 + η); let c_s := Real.cosh s; let s_s := Real.sinh s
  let c_sx := Real.cosh (s * X2l); let s_sx := Real.sinh (s * X2l)
  2 * s * ((k_min ^ 2 + p_l * p_r + η) * s_s + s * c_s * (p_l + p_r)) /
    (((s_s * p_r + s * c_s) * c_sx - (c_s * p_r + s_s * s) * s_sx) * (s_sx * p_l + c_sx * s))

theorem slGeomConst_def (k_min η p_l p_r X2l : ℝ) :
    slGeomConst k_min η p_l p_r X2l =
      let s := Real.sqrt (k_min ^ 2 + η); let c_s := Real.cosh s; let s_s := Real.sinh s
      let c_sx := Real.cosh (s * X2l); let s_sx := Real.sinh (s * X2l)
      2 * s * ((k_min ^ 2 + p_l * p_r + η) * s_s + s * c_s * (p_l + p_r)) /
        (((s_s * p_r + s * c_s) * c_sx - (c_s * p_r + s_s * s) * s_sx) *
          (s_sx * p_l + c_sx * s)) := rfl

/-- Unbounded-domain specialization of `slGeomConst`: setting `p_l = p_r = √(k_min^2 + η)`
simplifies `C` to `4 * √(k_min^2 + η)` independently of `X2l`. -/
theorem slGeomConst_transparent {k_min η : ℝ} (hs : 0 < k_min ^ 2 + η) (X2l : ℝ) :
    slGeomConst k_min η (Real.sqrt (k_min ^ 2 + η)) (Real.sqrt (k_min ^ 2 + η)) X2l =
      4 * Real.sqrt (k_min ^ 2 + η) := by
  rw [slGeomConst_def]; set s := Real.sqrt (k_min ^ 2 + η)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hs
  have h1 : Real.sinh s + Real.cosh s = Real.exp s := by rw [Real.sinh_eq, Real.cosh_eq]; ring
  have h2 : Real.cosh (s * X2l) - Real.sinh (s * X2l) = Real.exp (-(s * X2l)) := by
    rw [Real.sinh_eq, Real.cosh_eq]; ring
  have h3 : Real.sinh (s * X2l) + Real.cosh (s * X2l) = Real.exp (s * X2l) := by
    rw [Real.sinh_eq, Real.cosh_eq]; ring
  have hnum : 2 * s * ((k_min ^ 2 + s * s + η) * Real.sinh s + s * Real.cosh s * (s + s)) =
      4 * s ^ 3 * Real.exp s := by
    rw [← h1]; linear_combination -2 * s * Real.sinh s * Real.sq_sqrt hs.le
  have hden : ((Real.sinh s * s + s * Real.cosh s) * Real.cosh (s * X2l) -
        (Real.cosh s * s + Real.sinh s * s) * Real.sinh (s * X2l)) *
      (Real.sinh (s * X2l) * s + Real.cosh (s * X2l) * s) = s ^ 2 * Real.exp s := by
    rw [show (Real.sinh s * s + s * Real.cosh s) * Real.cosh (s * X2l) -
        (Real.cosh s * s + Real.sinh s * s) * Real.sinh (s * X2l) =
        s * Real.exp s * Real.exp (-(s * X2l)) by rw [← h1, ← h2]; ring,
      show Real.sinh (s * X2l) * s + Real.cosh (s * X2l) * s = s * Real.exp (s * X2l) by
        rw [← h3]; ring]
    have hexp : Real.exp (-(s * X2l)) * Real.exp (s * X2l) = 1 := by rw [← Real.exp_add]; simp
    linear_combination s ^ 2 * Real.exp s * hexp
  dsimp only; rw [hnum, hden]; field_simp [hs_pos.ne', Real.exp_ne_zero s]

/-- Asymptotically optimal symmetric Robin parameter `p^* = (1/2) (C/2)^(2/3) L^(-1/3)`. -/
noncomputable def slOptRobinParam (C L : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (C / 2) ^ (2 / 3 : ℝ) * L ^ (-1 / 3 : ℝ)

theorem slOptRobinParam_def (C L : ℝ) :
    slOptRobinParam C L = (1 / 2 : ℝ) * (C / 2) ^ (2 / 3 : ℝ) * L ^ (-1 / 3 : ℝ) := rfl

/-- Unbounded-domain specialization of `slOptRobinParam`: for `p_l = p_r = √(k_min^2 + η)`,
`slOptRobinParam` reduces to `(1/2) (4 (k_min^2 + η))^(1/3) L^(-1/3)`. -/
theorem slOptRobinParam_transparent {k_min η : ℝ} (hs : 0 < k_min ^ 2 + η) (X2l L : ℝ) :
    slOptRobinParam
        (slGeomConst k_min η (Real.sqrt (k_min ^ 2 + η)) (Real.sqrt (k_min ^ 2 + η)) X2l) L =
      (1 / 2 : ℝ) * (4 * (k_min ^ 2 + η)) ^ (1 / 3 : ℝ) * L ^ (-1 / 3 : ℝ) := by
  rw [slGeomConst_transparent hs X2l, slOptRobinParam_def,
    show 4 * Real.sqrt (k_min ^ 2 + η) / 2 = 2 * Real.sqrt (k_min ^ 2 + η) by ring,
    show (2 * Real.sqrt (k_min ^ 2 + η)) ^ (2 / 3 : ℝ) = (4 * (k_min ^ 2 + η)) ^ (1 / 3 : ℝ) by
      rw [show (2 / 3 : ℝ) = (2 : ℕ) * (1 / 3 : ℝ) by norm_num, Real.rpow_mul (by positivity),
        Real.rpow_natCast, mul_pow, Real.sq_sqrt hs.le]; norm_num]

/-- Exact frequency derivative of the symmetric unbounded convergence factor `slRhoUnbounded`. -/
theorem hasDerivAt_slRhoUnbounded {k η p L : ℝ}
    (hs : 0 < k ^ 2 + η) (hsp : Real.sqrt (k ^ 2 + η) + p ≠ 0) :
    let s := Real.sqrt (k ^ 2 + η)
    HasDerivAt (fun x : ℝ ↦ slRhoUnbounded x η p p L)
      ((k / s) * (2 * ((s - p) / (s + p) ^ 3) * (2 * p - L * (s ^ 2 - p ^ 2))) *
        Real.exp (-2 * L * s)) k := by
  dsimp only; set s := Real.sqrt (k ^ 2 + η)
  have hsq : HasDerivAt (fun y : ℝ ↦ ((y - p) / (y + p)) * ((y - p) / (y + p)))
      (4 * p * (s - p) / (s + p) ^ 3) s := by
    convert (hasDerivAt_mobius_var hsp).fun_mul (hasDerivAt_mobius_var hsp) using 1
    field_simp [hsp]; ring
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-2 * L * y))
      (-2 * L * Real.exp (-2 * L * s)) s := by
    have h := (Real.hasDerivAt_exp (-2 * L * s)).comp s (hasDerivAt_const_mul_id (-2 * L) s)
    change HasDerivAt (fun y : ℝ ↦ Real.exp (-2 * L * y)) _ s at h; convert h using 1; ring
  have hf : HasDerivAt (fun y : ℝ ↦ ((y - p) / (y + p)) * ((y - p) / (y + p)) *
        Real.exp (-2 * L * y))
      (2 * ((s - p) / (s + p) ^ 3) * (2 * p - L * (s ^ 2 - p ^ 2)) *
        Real.exp (-2 * L * s)) s := by
    convert hsq.fun_mul hexp using 1; field_simp [hsp]; ring
  have hcomp := hf.comp k (hasDerivAt_sqrt_sq_add hs)
  change HasDerivAt (fun x : ℝ ↦ slRhoUnbounded x η p p L) _ k at hcomp
  convert hcomp using 1; ring

/-- High-frequency derivative asymptotic of `slRhoUnbounded`: for `0 < C_k`, `0 < C_p`, and any
`η : ℝ`, along `k(L) = C_k L^(-2/3)` and `p(L) = C_p L^(-1/3)`, the frequency derivative satisfies
`∂_k slRhoUnbounded(k(L), η, p(L), p(L), L) = (2 (2 C_p - C_k^2) / C_k^2) L + O(L^(4/3))`
as `L → 0⁺`. -/
theorem slRhoUnbounded_deriv_asymptotic {C_k C_p : ℝ} (hCk : 0 < C_k) (hCp : 0 < C_p) (η : ℝ) :
    (fun L : ℝ ↦
      deriv (fun k ↦ slRhoUnbounded k η (C_p * L ^ (-1 / 3 : ℝ)) (C_p * L ^ (-1 / 3 : ℝ)) L)
        (C_k * L ^ (-2 / 3 : ℝ)) -
      (2 * (2 * C_p - C_k ^ 2) / C_k ^ 2) * L) =O[𝓝[>] (0 : ℝ)] (fun L : ℝ ↦ L ^ (4 / 3 : ℝ)) := by
  let u : ℝ → ℝ := fun ε ↦ Real.sqrt (C_k ^ 2 + η * ε ^ 4)
  let G : ℝ → ℝ := fun ε ↦ 2 * (C_k / u ε) * ((u ε - C_p * ε) / (u ε + C_p * ε) ^ 3) *
    (2 * C_p - (u ε) ^ 2 + C_p ^ 2 * ε ^ 2) * Real.exp (-2 * ε * u ε)
  have hu0 : u 0 = C_k := by simp [u, Real.sqrt_sq hCk.le]
  have hu_diff : DifferentiableAt ℝ u 0 := (hasDerivAt_sqrt_poly hCk 4 (by omega)).differentiableAt
  have hG_diff : DifferentiableAt ℝ G 0 := by
    have hden1 : u 0 ≠ 0 := by rw [hu0]; exact hCk.ne'
    have hden2 : (u 0 + C_p * 0) ^ 3 ≠ 0 := by rw [hu0]; positivity
    exact (((((differentiableAt_const C_k).fun_div hu_diff hden1).const_mul 2).fun_mul
      ((hu_diff.fun_sub (differentiableAt_id.const_mul C_p)).fun_div
        ((hu_diff.fun_add (differentiableAt_id.const_mul C_p)).pow 3)
        (by simpa only [Pi.pow_apply, id_eq] using hden2))).fun_mul
      (((differentiableAt_const _).fun_sub (hu_diff.pow 2)).fun_add
        ((differentiableAt_id.pow 2).const_mul (C_p ^ 2)))).fun_mul
      (((differentiableAt_id.const_mul (-2)).fun_mul hu_diff).exp)
  have hG0 : G 0 = 2 * (2 * C_p - C_k ^ 2) / C_k ^ 2 := by
    simp only [G, hu0, mul_zero, sub_zero, add_zero, zero_mul, zero_pow two_ne_zero, Real.exp_zero,
      mul_one, div_self hCk.ne']; field_simp [hCk.ne']
  have hG_big : (fun ε : ℝ ↦ G ε - G 0) =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
    simpa only [sub_zero] using hG_diff.isBigO_sub
  refine ((isBigO_refl (fun L : ℝ ↦ L) (𝓝[>] (0 : ℝ))).mul
    (hG_big.comp_tendsto tendsto_rpow_one_third_nhdsGT_zero)).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,
      eventually_pos_sqrt_poly hCk 4 (by omega) tendsto_rpow_one_third_nhdsGT_zero] with L hL hrad
    obtain ⟨hε, hε3, _, _, hεm1, hεm2⟩ := rpow_one_third_identities hL
    set ε := L ^ (1 / 3 : ℝ); have hε0 : ε ≠ 0 := hε.ne'
    have hsq_rad : (C_k * L ^ (-2 / 3 : ℝ)) ^ 2 + η = (C_k ^ 2 + η * ε ^ 4) / ε ^ 4 := by
      rw [← hεm2]; field_simp [hε0]
    have hpos_rad : 0 < (C_k * L ^ (-2 / 3 : ℝ)) ^ 2 + η := by rw [hsq_rad]; positivity
    have hs_eq : Real.sqrt ((C_k * L ^ (-2 / 3 : ℝ)) ^ 2 + η) = u ε / ε ^ 2 := by
      rw [hsq_rad, Real.sqrt_div hrad.le,
        show Real.sqrt (ε ^ 4) = ε ^ 2 by
          rw [show ε ^ 4 = (ε ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg ε)]]
    have hu_pos : 0 < u ε := Real.sqrt_pos.mpr hrad
    have hden_pos : 0 < u ε + C_p * ε := by positivity
    have hsp : Real.sqrt ((C_k * L ^ (-2 / 3 : ℝ)) ^ 2 + η) + C_p * L ^ (-1 / 3 : ℝ) ≠ 0 := by
      rw [hs_eq, ← hεm1]; positivity
    dsimp only [Function.comp_def]
    rw [show (L ^ (1 / 3 : ℝ)) = ε from rfl, (hasDerivAt_slRhoUnbounded hpos_rad hsp).deriv,
      hs_eq, ← hεm2, ← hεm1, show L = ε ^ 3 from hε3.symm, hG0,
      show Real.exp (-2 * ε ^ 3 * (u ε / ε ^ 2)) = Real.exp (-2 * ε * u ε) by
        congr 1; field_simp [hε0]]
    dsimp only [G]; field_simp [hε0, hu_pos.ne', hden_pos.ne', hCk.ne']; ring
  · filter_upwards [self_mem_nhdsWithin] with L hL
    dsimp only [Function.comp_def]; rw [← Real.rpow_one_add' hL.le (by norm_num)]; congr 1; norm_num

/-- Rescaled high-frequency derivative limit of `slRhoUnbounded`: for `0 < C_k`, `0 < C_p`, and
any `η : ℝ`, along `k(L) = C_k L^(-2/3)` and `p(L) = C_p L^(-1/3)`, the ratio
`∂_k slRhoUnbounded(k(L), η, p(L), p(L), L) / L` tends to `2 (2 C_p - C_k^2) / C_k^2` as
`L → 0⁺`. -/
theorem tendsto_slRhoUnbounded_deriv_div {C_k C_p : ℝ} (hCk : 0 < C_k) (hCp : 0 < C_p) (η : ℝ) :
    Tendsto (fun L : ℝ ↦
      deriv (fun k ↦ slRhoUnbounded k η (C_p * L ^ (-1 / 3 : ℝ)) (C_p * L ^ (-1 / 3 : ℝ)) L)
        (C_k * L ^ (-2 / 3 : ℝ)) / L) (𝓝[>] 0) (𝓝 (2 * (2 * C_p - C_k ^ 2) / C_k ^ 2)) := by
  set c0 := 2 * (2 * C_p - C_k ^ 2) / C_k ^ 2
  have hdiv : (fun L : ℝ ↦
      deriv (fun k ↦ slRhoUnbounded k η (C_p * L ^ (-1 / 3 : ℝ)) (C_p * L ^ (-1 / 3 : ℝ)) L)
        (C_k * L ^ (-2 / 3 : ℝ)) / L - c0) =O[𝓝[>] (0 : ℝ)] (fun L : ℝ ↦ L ^ (1 / 3 : ℝ)) := by
    refine ((slRhoUnbounded_deriv_asymptotic hCk hCp η).mul
      (isBigO_refl (fun L : ℝ ↦ L⁻¹) (𝓝[>] (0 : ℝ)))).congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with L hL
      simp only [c0]; field_simp [hL.ne', hCk.ne']
    · filter_upwards [self_mem_nhdsWithin] with L hL
      rw [← Real.rpow_neg_one, ← Real.rpow_add hL]; congr 1; norm_num
  simpa only [sub_add_cancel, zero_add] using
    (hdiv.trans_tendsto tendsto_rpow_one_third_nhdsGT_zero).add (tendsto_const_nhds (x := c0))

/-- High-frequency value asymptotic of `slRhoUnbounded`: for `0 < C_k`, `0 < C_p`, and any `η : ℝ`,
along `k(L) = C_k L^(-2/3)` and `p(L) = C_p L^(-1/3)`,
`slRhoUnbounded(k(L), η, p(L), p(L), L) = 1 - 2 ((C_k^2 + 2 C_p) / C_k) L^(1/3) + O(L^(2/3))`
as `L → 0⁺`. -/
theorem slRhoUnbounded_highFreq_asymptotic {C_k C_p : ℝ} (hCk : 0 < C_k) (hCp : 0 < C_p) (η : ℝ) :
    (fun L : ℝ ↦ slRhoUnbounded (C_k * L ^ (-2 / 3 : ℝ)) η (C_p * L ^ (-1 / 3 : ℝ))
      (C_p * L ^ (-1 / 3 : ℝ)) L - (1 - 2 * ((C_k ^ 2 + 2 * C_p) / C_k) * L ^ (1 / 3 : ℝ)))
      =O[𝓝[>] (0 : ℝ)] (fun L : ℝ ↦ L ^ (2 / 3 : ℝ)) := by
  let u : ℝ → ℝ := fun ε ↦ Real.sqrt (C_k ^ 2 + η * ε ^ 4)
  let F : ℝ → ℝ := fun ε ↦ ((u ε - C_p * ε) / (u ε + C_p * ε)) *
    ((u ε - C_p * ε) / (u ε + C_p * ε)) * Real.exp (-2 * ε * u ε)
  have hu0 : u 0 = C_k := by simp [u, Real.sqrt_sq hCk.le]
  have hu_cd : ContDiffAt ℝ 2 u 0 := contDiffAt_sqrt_poly hCk 4 (by omega)
  have hF_cd : ContDiffAt ℝ 2 F 0 := by
    have hq : ContDiffAt ℝ 2 (fun ε ↦ (u ε - C_p * ε) / (u ε + C_p * ε)) 0 :=
      (hu_cd.sub (contDiffAt_const.mul contDiffAt_id)).div
        (hu_cd.add (contDiffAt_const.mul contDiffAt_id)) (by rw [hu0]; positivity)
    exact (hq.mul hq).mul (((contDiffAt_const.mul contDiffAt_id).mul hu_cd).exp)
  have hu_d : HasDerivAt u 0 0 := hasDerivAt_sqrt_poly hCk 4 (by omega)
  have hF0 : F 0 = 1 := by simp [F, hu0, div_self hCk.ne']
  have hF_d : HasDerivAt F (-(2 * ((C_k ^ 2 + 2 * C_p) / C_k))) 0 := by
    have hq := hasDerivAt_mobius_at_zero hCk hu0 hu_d C_p
    have hprod := (hq.fun_mul hq).fun_mul (hasDerivAt_exp_neg_two_mul hu0 hu_d)
    simp only [hu0, mul_zero, sub_zero, add_zero, div_self hCk.ne', one_mul, zero_mul,
      Real.exp_zero, mul_one] at hprod
    convert hprod using 1; field_simp [hCk.ne']; ring
  refine ((isBigO_sub_linear_of_contDiffAt hF_cd hF0 hF_d).comp_tendsto
    tendsto_rpow_one_third_nhdsGT_zero).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,
      eventually_pos_sqrt_poly hCk 4 (by omega) tendsto_rpow_one_third_nhdsGT_zero] with L hL hrad
    obtain ⟨hε, hε3, _, _, hεm1, hεm2⟩ := rpow_one_third_identities hL
    set ε := L ^ (1 / 3 : ℝ); have hε0 : ε ≠ 0 := hε.ne'
    have hs_eq : Real.sqrt ((C_k * L ^ (-2 / 3 : ℝ)) ^ 2 + η) = u ε / ε ^ 2 := by
      rw [show (C_k * L ^ (-2 / 3 : ℝ)) ^ 2 + η = (C_k ^ 2 + η * ε ^ 4) / ε ^ 4 by
            rw [← hεm2]; field_simp [hε0], Real.sqrt_div hrad.le,
        show Real.sqrt (ε ^ 4) = ε ^ 2 by
          rw [show ε ^ 4 = (ε ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg ε)]]
    have hfrac : (u ε / ε ^ 2 - C_p * ε⁻¹) / (u ε / ε ^ 2 + C_p * ε⁻¹) =
        (u ε - C_p * ε) / (u ε + C_p * ε) := by
      have hden : u ε + C_p * ε ≠ 0 := (add_pos (Real.sqrt_pos.mpr hrad) (mul_pos hCp hε)).ne'
      have hden' : u ε / ε ^ 2 + C_p * ε⁻¹ ≠ 0 := by
        have : 0 < u ε := Real.sqrt_pos.mpr hrad; positivity
      field_simp [hε0, hden, hden']
    dsimp only [Function.comp_def, F]
    rw [slRhoUnbounded_def, hs_eq, ← hεm1, hfrac,
      show Real.exp (-2 * L * (u ε / ε ^ 2)) = Real.exp (-2 * ε * u ε) by
        rw [← hε3]; congr 1; field_simp [hε0]]; ring
  · filter_upwards [self_mem_nhdsWithin] with L hL
    exact (rpow_one_third_identities hL).2.2.1

private lemma slRho_rescaled_eq {k_min η p_l p_r C_p X2l ε : ℝ} (hCp : 0 < C_p) (hε : 0 < ε) :
    let s := Real.sqrt (k_min ^ 2 + η); let a := s * X2l; let b := s * (X2l - 1)
    let N1 := (-p_r + s ^ 2 / C_p * ε) * Real.sinh (b + s * ε ^ 3) +
      (s + -(p_r * s / C_p) * ε) * Real.cosh (b + s * ε ^ 3)
    let M1 := (p_l + s ^ 2 / C_p * ε) * Real.sinh (a + s * ε ^ 3) +
      (s + p_l * s / C_p * ε) * Real.cosh (a + s * ε ^ 3)
    let N2 := (p_l + -(s ^ 2 / C_p) * ε) * Real.sinh a + (s + -(p_l * s / C_p) * ε) * Real.cosh a
    let M2 := (-p_r + -(s ^ 2 / C_p) * ε) * Real.sinh b + (s + p_r * s / C_p * ε) * Real.cosh b
    slRho k_min η p_l p_r (C_p * ε⁻¹) (C_p * ε⁻¹) (X2l + ε ^ 3) X2l = (N1 * N2) / (M1 * M2) := by
  dsimp only
  set s := Real.sqrt (k_min ^ 2 + η); set a := s * X2l; set b := s * (X2l - 1)
  set p := C_p * ε⁻¹
  have hq : ε / C_p ≠ 0 := div_ne_zero hε.ne' hCp.ne'
  have hqp : (ε / C_p) * p = 1 := by simp only [p]; field_simp [hCp.ne', hε.ne']
  have hr1 : slRho1 k_min η p_l p_r p (X2l + ε ^ 3) =
      ((-p_r + s ^ 2 / C_p * ε) * Real.sinh (b + s * ε ^ 3) +
        (s + -(p_r * s / C_p) * ε) * Real.cosh (b + s * ε ^ 3)) /
      ((p_l + s ^ 2 / C_p * ε) * Real.sinh (a + s * ε ^ 3) +
        (s + p_l * s / C_p * ε) * Real.cosh (a + s * ε ^ 3)) := by
    rw [slRho1_def, ODE.robinDiffusiveRho1_def, show Real.sqrt (k_min ^ 2 + η) = s from rfl,
      show s * (X2l + ε ^ 3 - 1) = b + s * ε ^ 3 by simp only [b]; ring,
      show s * (X2l + ε ^ 3) = a + s * ε ^ 3 by simp only [a]; ring, ← mul_div_mul_left _ _ hq]
    congr 1 <;> [linear_combination (-p_r * Real.sinh (b + s * ε ^ 3) +
        s * Real.cosh (b + s * ε ^ 3)) * hqp;
      linear_combination (p_l * Real.sinh (a + s * ε ^ 3) +
        s * Real.cosh (a + s * ε ^ 3)) * hqp]
  have hr2 : slRho2 k_min η p_l p_r p X2l =
      ((p_l + -(s ^ 2 / C_p) * ε) * Real.sinh a + (s + -(p_l * s / C_p) * ε) * Real.cosh a) /
      ((-p_r + -(s ^ 2 / C_p) * ε) * Real.sinh b + (s + p_r * s / C_p * ε) * Real.cosh b) := by
    rw [slRho2_def, ODE.robinDiffusiveRho2_def, show Real.sqrt (k_min ^ 2 + η) = s from rfl,
      show s * X2l = a from rfl, show s * (X2l - 1) = b from rfl,
      ← mul_div_mul_left _ _ (neg_ne_zero.mpr hq)]
    congr 1 <;> [linear_combination (p_l * Real.sinh a + s * Real.cosh a) * hqp;
      linear_combination (-p_r * Real.sinh b + s * Real.cosh b) * hqp]
  rw [slRho_def, hr1, hr2, mul_div_mul_comm]

/-- Low-frequency bounded-domain asymptotic of `slRho`: for fixed `k_min`, `η` with
`0 ≤ k_min^2 + η`, `0 < C_p`, and nonvanishing denominator factors of `slGeomConst`,
`slRho k_min η p_l p_r (C_p L^(-1/3)) (C_p L^(-1/3)) (X2l + L) X2l` equals
`1 - (slGeomConst k_min η p_l p_r X2l / C_p) L^(1/3) + O(L^(2/3))` as `L → 0⁺`. -/
theorem slRho_lowFreq_asymptotic {k_min η p_l p_r C_p X2l : ℝ}
    (hη : 0 ≤ k_min ^ 2 + η) (hCp : 0 < C_p)
    (hDr : (Real.sinh (Real.sqrt (k_min ^ 2 + η)) * p_r +
          Real.sqrt (k_min ^ 2 + η) * Real.cosh (Real.sqrt (k_min ^ 2 + η))) *
        Real.cosh (Real.sqrt (k_min ^ 2 + η) * X2l) -
      (Real.cosh (Real.sqrt (k_min ^ 2 + η)) * p_r +
          Real.sinh (Real.sqrt (k_min ^ 2 + η)) * Real.sqrt (k_min ^ 2 + η)) *
        Real.sinh (Real.sqrt (k_min ^ 2 + η) * X2l) ≠ 0)
    (hDl : Real.sinh (Real.sqrt (k_min ^ 2 + η) * X2l) * p_l +
      Real.cosh (Real.sqrt (k_min ^ 2 + η) * X2l) * Real.sqrt (k_min ^ 2 + η) ≠ 0) :
    (fun L : ℝ ↦
      slRho k_min η p_l p_r (C_p * L ^ (-1 / 3 : ℝ)) (C_p * L ^ (-1 / 3 : ℝ)) (X2l + L) X2l -
        (1 - slGeomConst k_min η p_l p_r X2l / C_p * L ^ (1 / 3 : ℝ))) =O[𝓝[>] (0 : ℝ)]
      (fun L : ℝ ↦ L ^ (2 / 3 : ℝ)) := by
  set s := Real.sqrt (k_min ^ 2 + η); set a := s * X2l; set b := s * (X2l - 1)
  have hab : a - b = s := by simp only [a, b]; ring
  set Dr := s * Real.cosh b - p_r * Real.sinh b; set Dl := p_l * Real.sinh a + s * Real.cosh a
  have hDr_eq : (Real.sinh s * p_r + s * Real.cosh s) * Real.cosh a -
      (Real.cosh s * p_r + Real.sinh s * s) * Real.sinh a = Dr := by
    have hsh : Real.sinh s * Real.cosh a - Real.cosh s * Real.sinh a = -Real.sinh b := by
      rw [← Real.sinh_sub, show s - a = -b by simp only [a, b]; ring, Real.sinh_neg]
    have hch : Real.cosh s * Real.cosh a - Real.sinh s * Real.sinh a = Real.cosh b := by
      rw [← Real.cosh_sub, show s - a = -b by simp only [a, b]; ring, Real.cosh_neg]
    linear_combination p_r * hsh + s * hch
  have hDr0 : Dr ≠ 0 := hDr_eq ▸ hDr
  have hDl0 : Dl ≠ 0 := by simpa only [Dl, mul_comm] using hDl
  let N1 : ℝ → ℝ := fun ε ↦ (-p_r + s ^ 2 / C_p * ε) * Real.sinh (b + s * ε ^ 3) +
    (s + -(p_r * s / C_p) * ε) * Real.cosh (b + s * ε ^ 3)
  let M1 : ℝ → ℝ := fun ε ↦ (p_l + s ^ 2 / C_p * ε) * Real.sinh (a + s * ε ^ 3) +
    (s + p_l * s / C_p * ε) * Real.cosh (a + s * ε ^ 3)
  let N2 : ℝ → ℝ := fun ε ↦
    (p_l + -(s ^ 2 / C_p) * ε) * Real.sinh a + (s + -(p_l * s / C_p) * ε) * Real.cosh a
  let M2 : ℝ → ℝ := fun ε ↦
    (-p_r + -(s ^ 2 / C_p) * ε) * Real.sinh b + (s + p_r * s / C_p * ε) * Real.cosh b
  let g : ℝ → ℝ := fun ε ↦ (N1 ε * N2 ε) / (M1 ε * M2 ε)
  have hN10 : N1 0 = Dr := by simp [N1, Dr]; ring
  have hM10 : M1 0 = Dl := by simp [M1, Dl]
  have hN20 : N2 0 = Dl := by simp [N2, Dl]
  have hM20 : M2 0 = Dr := by simp [M2, Dr]; ring
  have hg0 : g 0 = 1 := by simp only [g, hN10, hM10, hN20, hM20]; field_simp [hDr0, hDl0]
  obtain ⟨hN1_cd, hN1_d0⟩ :=
    contDiffAt_and_hasDerivAt_affine_hyp (-p_r) (s ^ 2 / C_p) s (-(p_r * s / C_p)) b s
  obtain ⟨hM1_cd, hM1_d0⟩ :=
    contDiffAt_and_hasDerivAt_affine_hyp p_l (s ^ 2 / C_p) s (p_l * s / C_p) a s
  obtain ⟨hN2_cd, hN2_d0⟩ : ContDiffAt ℝ 2 N2 0 ∧
      HasDerivAt N2 (-(s ^ 2 / C_p) * Real.sinh a + -(p_l * s / C_p) * Real.cosh a) 0 := by
    simpa only [N2, zero_mul, add_zero] using
      contDiffAt_and_hasDerivAt_affine_hyp p_l (-(s ^ 2 / C_p)) s (-(p_l * s / C_p)) a 0
  obtain ⟨hM2_cd, hM2_d0⟩ : ContDiffAt ℝ 2 M2 0 ∧
      HasDerivAt M2 (-(s ^ 2 / C_p) * Real.sinh b + p_r * s / C_p * Real.cosh b) 0 := by
    simpa only [M2, zero_mul, add_zero] using
      contDiffAt_and_hasDerivAt_affine_hyp (-p_r) (-(s ^ 2 / C_p)) s (p_r * s / C_p) b 0
  have hg_cd : ContDiffAt ℝ 2 g 0 := (hN1_cd.mul hN2_cd).div (hM1_cd.mul hM2_cd)
    (by rw [hM10, hM20]; exact mul_ne_zero hDl0 hDr0)
  set N1' := (s ^ 2 * Real.sinh b - p_r * s * Real.cosh b) / C_p
  set M1' := (s ^ 2 * Real.sinh a + p_l * s * Real.cosh a) / C_p
  have hN1_d : HasDerivAt N1 N1' 0 := by convert hN1_d0 using 1; simp only [N1']; ring
  have hM1_d : HasDerivAt M1 M1' 0 := by convert hM1_d0 using 1; simp only [M1']; ring
  have hN2_d : HasDerivAt N2 (-M1') 0 := by convert hN2_d0 using 1; simp only [M1']; ring
  have hM2_d : HasDerivAt M2 (-N1') 0 := by convert hM2_d0 using 1; simp only [N1']; ring
  have hg_d : HasDerivAt g (-(slGeomConst k_min η p_l p_r X2l / C_p)) 0 := by
    have hd := (hN1_d.fun_mul hN2_d).fun_div (hM1_d.fun_mul hM2_d)
      (by rw [hM10, hM20]; exact mul_ne_zero hDl0 hDr0)
    rw [hN10, hN20, hM10, hM20] at hd; convert hd using 1
    rw [slGeomConst_def]; dsimp only
    rw [show (Real.sinh s * p_r + s * Real.cosh s) * Real.cosh a -
        (Real.cosh s * p_r + Real.sinh s * s) * Real.sinh a = Dr from hDr_eq,
      show Real.sinh a * p_l + Real.cosh a * s = Dl by simp only [Dl]; ring]
    have hcross : N1' * Dl - M1' * Dr =
        -(s * ((k_min ^ 2 + p_l * p_r + η) * Real.sinh s + s * Real.cosh s * (p_l + p_r))) /
          C_p := by
      simp only [N1', M1', Dl, Dr]
      rw [show Real.sinh s = Real.sinh a * Real.cosh b - Real.cosh a * Real.sinh b by
            rw [← Real.sinh_sub, hab],
        show Real.cosh s = Real.cosh a * Real.cosh b - Real.sinh a * Real.sinh b by
            rw [← Real.cosh_sub, hab]]
      field_simp [hCp.ne']
      linear_combination -s * (Real.sinh a * Real.cosh b - Real.cosh a * Real.sinh b) *
        Real.sq_sqrt hη
    rw [show (N1' * Dl + Dr * -M1') * (Dl * Dr) - Dr * Dl * (M1' * Dr + Dl * -N1') =
        2 * Dl * Dr * (N1' * Dl - M1' * Dr) by ring, hcross]
    field_simp [hDr0, hDl0, hCp.ne']; ring
  refine ((isBigO_sub_linear_of_contDiffAt hg_cd hg0 hg_d).comp_tendsto
    tendsto_rpow_one_third_nhdsGT_zero).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with L hL
    obtain ⟨hε, hε3, _, _, hεm1, _⟩ := rpow_one_third_identities hL
    dsimp only [Function.comp_def, g, N1, M1, N2, M2]
    rw [show X2l + L = X2l + (L ^ (1 / 3 : ℝ)) ^ 3 by rw [hε3], ← hεm1, slRho_rescaled_eq hCp hε]
    simp only [s, a, b]; ring
  · filter_upwards [self_mem_nhdsWithin] with L hL
    exact (rpow_one_third_identities hL).2.2.1

/-- Equioscillating leading asymptotic rate coefficient: for `0 < C`, at `C_k = (C / 2)^(1/3)` and
`C_p = (1/2) (C / 2)^(2/3)`, both the low-frequency ratio `C / C_p` and the high-frequency
coefficient `2 (C_k^2 + 2 C_p) / C_k` equal `4 * (C / 2)^(1/3)`. -/
theorem slOptRho_coeff_eq {C : ℝ} (hC : 0 < C) :
    let C_k := (C / 2) ^ (1 / 3 : ℝ); let C_p := (1 / 2 : ℝ) * (C / 2) ^ (2 / 3 : ℝ)
    C / C_p = 4 * (C / 2) ^ (1 / 3 : ℝ) ∧
      2 * (C_k ^ 2 + 2 * C_p) / C_k = 4 * (C / 2) ^ (1 / 3 : ℝ) := by
  dsimp only; have hC2 : 0 < C / 2 := half_pos hC
  have h1 : 0 < (C / 2) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hC2 _
  have h2 : 0 < (C / 2) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hC2 _
  have hprod : (C / 2) ^ (1 / 3 : ℝ) * (C / 2) ^ (2 / 3 : ℝ) = C / 2 := by
    rw [← Real.rpow_add hC2]; norm_num
  have hsq : ((C / 2) ^ (1 / 3 : ℝ)) ^ 2 = (C / 2) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hC2.le]; norm_num
  exact ⟨by field_simp [h2.ne']; linear_combination -4 * hprod,
    by rw [hsq]; field_simp [h1.ne']; linear_combination -4 * hsq⟩

/-- Unique positive solution of the asymptotic equioscillation system:
`2 (2 C_p - C_k^2) / C_k^2 = 0` and `C / C_p = 2 (C_k^2 + 2 C_p) / C_k` hold iff
`C_k = (C / 2)^(1/3)` and `C_p = (1/2) (C / 2)^(2/3)`. -/
theorem slEquioscillation_iff {C C_k C_p : ℝ} (hC : 0 < C) (hCk : 0 < C_k) (hCp : 0 < C_p) :
    (2 * (2 * C_p - C_k ^ 2) / C_k ^ 2 = 0 ∧ C / C_p = 2 * (C_k ^ 2 + 2 * C_p) / C_k) ↔
      C_k = (C / 2) ^ (1 / 3 : ℝ) ∧ C_p = (1 / 2 : ℝ) * (C / 2) ^ (2 / 3 : ℝ) := by
  have hC2 : 0 < C / 2 := half_pos hC; constructor
  · rintro ⟨h1, h2⟩
    have hCp_eq : 2 * C_p = C_k ^ 2 := by
      linarith [(div_eq_zero_iff.mp h1).resolve_right (pow_pos hCk 2).ne']
    have hCk3 : C_k ^ 3 = C / 2 := by
      rw [show C_p = C_k ^ 2 / 2 by linarith, show 2 * (C_k ^ 2 / 2) = C_k ^ 2 by ring] at h2
      field_simp [hCk.ne'] at h2; linarith
    have hCk_sol : C_k = (C / 2) ^ (1 / 3 : ℝ) := by
      rw [← hCk3, ← Real.rpow_natCast, ← Real.rpow_mul hCk.le]; norm_num
    exact ⟨hCk_sol, by
      rw [show C_p = (1 / 2 : ℝ) * C_k ^ 2 by linarith, hCk_sol,
        ← Real.rpow_natCast, ← Real.rpow_mul hC2.le]; norm_num⟩
  · rintro ⟨rfl, rfl⟩; obtain ⟨h1, h2⟩ := slOptRho_coeff_eq hC
    have hsq : ((C / 2) ^ (1 / 3 : ℝ)) ^ 2 = (C / 2) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hC2.le]; norm_num
    exact ⟨by rw [hsq]; ring, h1.trans h2.symm⟩

/-- Combined asymptotically optimal symmetric Robin Schwarz expansion: for `0 ≤ k_min^2 + η`,
nonvanishing denominator factors of `C = slGeomConst k_min η p_l p_r X2l`, and `0 < C`, with
`p^*(L) = slOptRobinParam C L` and `k^*(L) = (C / 2)^(1/3) L^(-2/3)`, both the low-frequency
bounded factor and high-frequency unbounded factor equal
`1 - 4 (C / 2)^(1/3) L^(1/3) + O(L^(2/3))` and the frequency derivative at `k^*(L)` is
`O(L^(4/3))` as `L → 0⁺`. -/
theorem slOptRho_repaired_asymptotic {k_min η p_l p_r X2l : ℝ} (hη : 0 ≤ k_min ^ 2 + η)
    (hDr : (Real.sinh (Real.sqrt (k_min ^ 2 + η)) * p_r +
          Real.sqrt (k_min ^ 2 + η) * Real.cosh (Real.sqrt (k_min ^ 2 + η))) *
        Real.cosh (Real.sqrt (k_min ^ 2 + η) * X2l) -
      (Real.cosh (Real.sqrt (k_min ^ 2 + η)) * p_r +
          Real.sinh (Real.sqrt (k_min ^ 2 + η)) * Real.sqrt (k_min ^ 2 + η)) *
        Real.sinh (Real.sqrt (k_min ^ 2 + η) * X2l) ≠ 0)
    (hDl : Real.sinh (Real.sqrt (k_min ^ 2 + η) * X2l) * p_l +
      Real.cosh (Real.sqrt (k_min ^ 2 + η) * X2l) * Real.sqrt (k_min ^ 2 + η) ≠ 0)
    (hC : 0 < slGeomConst k_min η p_l p_r X2l) :
    let C := slGeomConst k_min η p_l p_r X2l
    let k_opt : ℝ → ℝ := fun L ↦ (C / 2) ^ (1 / 3 : ℝ) * L ^ (-2 / 3 : ℝ)
    ((fun L : ℝ ↦ slRho k_min η p_l p_r (slOptRobinParam C L) (slOptRobinParam C L) (X2l + L) X2l -
      (1 - 4 * (C / 2) ^ (1 / 3 : ℝ) * L ^ (1 / 3 : ℝ))) =O[𝓝[>] (0 : ℝ)]
        (fun L : ℝ ↦ L ^ (2 / 3 : ℝ))) ∧
    ((fun L : ℝ ↦ slRhoUnbounded (k_opt L) η (slOptRobinParam C L) (slOptRobinParam C L) L -
      (1 - 4 * (C / 2) ^ (1 / 3 : ℝ) * L ^ (1 / 3 : ℝ))) =O[𝓝[>] (0 : ℝ)]
        (fun L : ℝ ↦ L ^ (2 / 3 : ℝ))) ∧
    ((fun L : ℝ ↦ deriv (fun k ↦ slRhoUnbounded k η (slOptRobinParam C L) (slOptRobinParam C L) L)
      (k_opt L)) =O[𝓝[>] (0 : ℝ)] (fun L : ℝ ↦ L ^ (4 / 3 : ℝ))) := by
  dsimp only; set C := slGeomConst k_min η p_l p_r X2l
  set C_k := (C / 2) ^ (1 / 3 : ℝ); set C_p := (1 / 2 : ℝ) * (C / 2) ^ (2 / 3 : ℝ)
  have hCk : 0 < C_k := Real.rpow_pos_of_pos (half_pos hC) _
  have hCp : 0 < C_p := mul_pos (by norm_num) (Real.rpow_pos_of_pos (half_pos hC) _)
  obtain ⟨hc1, hc2⟩ := slOptRho_coeff_eq hC
  have hequi := ((slEquioscillation_iff hC hCk hCp).mpr ⟨rfl, rfl⟩).1
  refine ⟨?_, ?_, ?_⟩
  · have h := slRho_lowFreq_asymptotic hη hCp hDr hDl
    rw [show slGeomConst k_min η p_l p_r X2l / C_p = 4 * C_k from hc1] at h; exact h
  · have h := slRhoUnbounded_highFreq_asymptotic hCk hCp η
    rw [show 2 * ((C_k ^ 2 + 2 * C_p) / C_k) = 4 * C_k by rw [← mul_div_assoc]; exact hc2] at h
    exact h
  · have h := slRhoUnbounded_deriv_asymptotic hCk hCp η
    rw [hequi] at h; simpa only [slOptRobinParam_def, zero_mul, sub_zero] using h

/-! ### 2. Zeroth-Order Taylor Robin Parameters and Small-Overlap Asymptotics -/

/-- Zeroth-order low-frequency Taylor Robin parameter at `X1r` (`slDtNRight` at `k = 0`). -/
noncomputable def slTaylorParamRight (η p_r X1r : ℝ) : ℝ :=
  ODE.robinDiffusiveDtNRight (Real.sqrt η) p_r X1r
theorem slTaylorParamRight_def (η p_r X1r : ℝ) :
    slTaylorParamRight η p_r X1r = ODE.robinDiffusiveDtNRight (Real.sqrt η) p_r X1r := rfl
@[simp, grind =] theorem slDtNRight_zero_freq (η p_r X1r : ℝ) :
    slDtNRight 0 η p_r X1r = slTaylorParamRight η p_r X1r := by
  simp [slDtNRight_def, slTaylorParamRight_def]

/-- Zeroth-order low-frequency Taylor Robin parameter at `X2l` (`slDtNLeft` at `k = 0`). -/
noncomputable def slTaylorParamLeft (η p_l X2l : ℝ) : ℝ :=
  ODE.robinDiffusiveDtNLeft (Real.sqrt η) p_l X2l
theorem slTaylorParamLeft_def (η p_l X2l : ℝ) :
    slTaylorParamLeft η p_l X2l = ODE.robinDiffusiveDtNLeft (Real.sqrt η) p_l X2l := rfl
@[simp, grind =] theorem slDtNLeft_zero_freq (η p_l X2l : ℝ) :
    slDtNLeft 0 η p_l X2l = slTaylorParamLeft η p_l X2l := by
  simp [slDtNLeft_def, slTaylorParamLeft_def]

/-- Low-frequency `O(k^2)` Taylor approximation of `slDtNRight` around `k = 0` for `0 < η` and
nonvanishing zero-frequency denominator `tanh(√η (X1r - 1)) p_r - √η ≠ 0`. -/
theorem slDtNRight_taylor_isBigO {η p_r X1r : ℝ} (hη : 0 < η)
    (hden : Real.tanh (Real.sqrt η * (X1r - 1)) * p_r - Real.sqrt η ≠ 0) :
    (fun k : ℝ ↦ slDtNRight k η p_r X1r - slTaylorParamRight η p_r X1r) =O[𝓝 (0 : ℝ)]
      (fun k : ℝ ↦ k ^ 2) := by
  have hd := diffAt_dtN_rat (X := X1r - 1) (p := p_r) (sgn := -1) hη
    (by simpa [sub_eq_add_neg] using hden)
  refine (isBigO_even_of_diff hd).congr'
    (Eventually.of_forall fun k ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  simp only [slDtNRight_def, slTaylorParamRight_def, ODE.robinDiffusiveDtNRight_def, zero_add]; ring

/-- Low-frequency `O(k^2)` Taylor approximation of `slDtNLeft` around `k = 0` for `0 < η` and
nonvanishing zero-frequency denominator `tanh(√η X2l) p_l + √η ≠ 0`. -/
theorem slDtNLeft_taylor_isBigO {η p_l X2l : ℝ} (hη : 0 < η)
    (hden : Real.tanh (Real.sqrt η * X2l) * p_l + Real.sqrt η ≠ 0) :
    (fun k : ℝ ↦ slDtNLeft k η p_l X2l - slTaylorParamLeft η p_l X2l) =O[𝓝 (0 : ℝ)]
      (fun k : ℝ ↦ k ^ 2) := by
  have hd := diffAt_dtN_rat (X := X2l) (p := p_l) (sgn := 1) hη (by simpa using hden)
  refine (isBigO_even_of_diff hd).congr'
    (Eventually.of_forall fun k ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  simp only [slDtNLeft_def, slTaylorParamLeft_def, ODE.robinDiffusiveDtNLeft_def, zero_add]; ring

/-- Exact low-frequency `O(k^4)` Taylor expansion of the unbounded DtN symbol:
`√(k^2 + η) = √η + (1 / (2 √η)) k^2 + O(k^4)` for `η > 0`. -/
theorem sqrt_add_taylor_isBigO {η : ℝ} (hη : 0 < η) :
    (fun k : ℝ ↦ Real.sqrt (k ^ 2 + η) - (Real.sqrt η + (1 / (2 * Real.sqrt η)) * k ^ 2)) =O[𝓝 0]
      (fun k : ℝ ↦ k ^ 4) := by
  have ha : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
  refine IsBigO.of_bound (1 / (8 * η * Real.sqrt η)) (Eventually.of_forall fun k ↦ ?_)
  set s := Real.sqrt (k ^ 2 + η); set a := Real.sqrt η
  have hs_ge : a ≤ s := Real.sqrt_le_sqrt (by linarith [sq_nonneg k])
  have hsum_pos : 0 < s + a := by linarith
  have hmul : (s - a) * (s + a) = k ^ 2 := by
    linarith [show s ^ 2 - a ^ 2 = k ^ 2 by
      rw [Real.sq_sqrt (by linarith [sq_nonneg k]), Real.sq_sqrt hη.le]; ring]
  have hexact : s - (a + (1 / (2 * a)) * k ^ 2) = -(k ^ 4 / (2 * a * (s + a) ^ 2)) := by
    rw [show s - (a + (1 / (2 * a)) * k ^ 2) = -(s - a) ^ 2 / (2 * a) by
      field_simp [ha.ne']; linear_combination hmul]
    field_simp [ha.ne', hsum_pos.ne']; linear_combination -((s - a) * (s + a) + k ^ 2) * hmul
  rw [hexact, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_div,
    abs_of_nonneg (by positivity : 0 ≤ k ^ 4), abs_of_pos (by positivity : 0 < 2 * a * (s + a) ^ 2)]
  have hden_ge : 8 * η * a ≤ 2 * a * (s + a) ^ 2 := by
    have hsq : 4 * η ≤ (s + a) ^ 2 := by
      calc 4 * η = (2 * a) ^ 2 := by rw [mul_pow, Real.sq_sqrt hη.le]; norm_num
        _ ≤ (s + a) ^ 2 := by gcongr; linarith
    nlinarith
  calc k ^ 4 / (2 * a * (s + a) ^ 2)
      ≤ k ^ 4 / (8 * η * a) := div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    _ = 1 / (8 * η * a) * k ^ 4 := by ring

/-- Small-overlap Taylor-parameter asymptotic on the unbounded domain: for `C_k > 0`,
`slRhoUnbounded (C_k / √L) η p1r p2l L = 1 - (2 (p1r + p2l) / C_k + 2 C_k) √L + O(L)`
as `L → 0⁺`. -/
theorem slRhoUnbounded_taylor_asymptotic {C_k : ℝ} (hCk : 0 < C_k) (η p1r p2l : ℝ) :
    (fun L : ℝ ↦ slRhoUnbounded (C_k / Real.sqrt L) η p1r p2l L -
      (1 - (2 * (p1r + p2l) / C_k + 2 * C_k) * Real.sqrt L)) =O[𝓝[>] (0 : ℝ)] (fun L : ℝ ↦ L) := by
  let v : ℝ → ℝ := fun δ ↦ Real.sqrt (C_k ^ 2 + η * δ ^ 2)
  let H : ℝ → ℝ := fun δ ↦ ((v δ - p1r * δ) / (v δ + p1r * δ)) *
    ((v δ - p2l * δ) / (v δ + p2l * δ)) * Real.exp (-2 * δ * v δ)
  have hv0 : v 0 = C_k := by simp [v, Real.sqrt_sq hCk.le]
  have hv_cd : ContDiffAt ℝ 2 v 0 := contDiffAt_sqrt_poly hCk 2 (by omega)
  have hH_cd : ContDiffAt ℝ 2 H 0 := by
    have hq : ∀ p : ℝ, ContDiffAt ℝ 2 (fun δ ↦ (v δ - p * δ) / (v δ + p * δ)) 0 := fun p ↦
      (hv_cd.sub (contDiffAt_const.mul contDiffAt_id)).div
        (hv_cd.add (contDiffAt_const.mul contDiffAt_id)) (by rw [hv0]; simp [hCk.ne'])
    exact ((hq p1r).mul (hq p2l)).mul (((contDiffAt_const.mul contDiffAt_id).mul hv_cd).exp)
  have hv_d : HasDerivAt v 0 0 := hasDerivAt_sqrt_poly hCk 2 (by omega)
  have hH0 : H 0 = 1 := by simp [H, hv0, div_self hCk.ne']
  have hH_d : HasDerivAt H (-(2 * (p1r + p2l) / C_k + 2 * C_k)) 0 := by
    have hprod := ((hasDerivAt_mobius_at_zero hCk hv0 hv_d p1r).fun_mul
      (hasDerivAt_mobius_at_zero hCk hv0 hv_d p2l)).fun_mul (hasDerivAt_exp_neg_two_mul hv0 hv_d)
    simp only [hv0, mul_zero, sub_zero, add_zero, div_self hCk.ne', one_mul, zero_mul,
      Real.exp_zero, mul_one] at hprod
    convert hprod using 1; field_simp [hCk.ne']; ring
  refine ((isBigO_sub_linear_of_contDiffAt hH_cd hH0 hH_d).comp_tendsto
    tendsto_sqrt_nhdsGT_zero).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,
      eventually_pos_sqrt_poly hCk 2 (by omega) tendsto_sqrt_nhdsGT_zero,
      eventually_pos_linear_pert hCk hv0 hv_cd.continuousAt tendsto_sqrt_nhdsGT_zero p1r,
      eventually_pos_linear_pert hCk hv0 hv_cd.continuousAt tendsto_sqrt_nhdsGT_zero p2l] with
        L hL hrad hden1 hden2
    set δ := Real.sqrt L; have hδ : 0 < δ := Real.sqrt_pos.mpr hL
    have hδ0 : δ ≠ 0 := hδ.ne'; have hδ2 : δ ^ 2 = L := Real.sq_sqrt hL.le
    have hs_eq : Real.sqrt ((C_k / δ) ^ 2 + η) = v δ / δ := by
      rw [show (C_k / δ) ^ 2 + η = (C_k ^ 2 + η * δ ^ 2) / δ ^ 2 by field_simp [hδ0],
        Real.sqrt_div hrad.le, Real.sqrt_sq hδ.le]
    have hq_eq : ∀ {p : ℝ}, 0 < v δ + p * δ →
        (v δ / δ - p) / (v δ / δ + p) = (v δ - p * δ) / (v δ + p * δ) := fun {p} hp ↦ by
      have hp' : v δ / δ + p ≠ 0 := by
        rw [show v δ / δ + p = (v δ + p * δ) / δ by field_simp [hδ0]]
        exact div_ne_zero hp.ne' hδ0
      field_simp [hδ0, hp.ne', hp']
    dsimp only [Function.comp_def, H]
    rw [slRhoUnbounded_def, hs_eq, hq_eq hden1, hq_eq hden2,
      show Real.exp (-2 * L * (v δ / δ)) = Real.exp (-2 * δ * v δ) by
        rw [← hδ2]; congr 1; field_simp [hδ0]]; ring
  · filter_upwards [self_mem_nhdsWithin] with L hL
    exact Real.sq_sqrt hL.le

/-- Derivative stationarity expansion for Taylor Robin parameters on the unbounded domain:
`∂_k slRhoUnbounded (C_k / √L) η p1r p2l L = 2 ((p1r + p2l) / C_k^2 - 1) L + O(L^(3/2))`
as `L → 0⁺`, whose leading coefficient vanishes at `C_k = √(p1r + p2l)`. -/
theorem slRhoUnbounded_taylor_deriv_asymptotic {C_k : ℝ} (hCk : 0 < C_k) (η p1r p2l : ℝ) :
    (fun L : ℝ ↦ deriv (fun k ↦ slRhoUnbounded k η p1r p2l L) (C_k / Real.sqrt L) -
      2 * ((p1r + p2l) / C_k ^ 2 - 1) * L) =O[𝓝[>] (0 : ℝ)] (fun L : ℝ ↦ L ^ (3 / 2 : ℝ)) := by
  let v : ℝ → ℝ := fun δ ↦ Real.sqrt (C_k ^ 2 + η * δ ^ 2)
  let G : ℝ → ℝ := fun δ ↦ (C_k / v δ) *
    (2 * p1r / (v δ + p1r * δ) ^ 2 * ((v δ - p2l * δ) / (v δ + p2l * δ)) +
      ((v δ - p1r * δ) / (v δ + p1r * δ)) * (2 * p2l / (v δ + p2l * δ) ^ 2) -
      2 * ((v δ - p1r * δ) / (v δ + p1r * δ)) * ((v δ - p2l * δ) / (v δ + p2l * δ))) *
    Real.exp (-2 * δ * v δ)
  have hv0 : v 0 = C_k := by simp [v, Real.sqrt_sq hCk.le]
  have hv_diff : DifferentiableAt ℝ v 0 := (hasDerivAt_sqrt_poly hCk 2 (by omega)).differentiableAt
  have hG_diff : DifferentiableAt ℝ G 0 := by
    have hq : ∀ p : ℝ, DifferentiableAt ℝ (fun δ ↦ (v δ - p * δ) / (v δ + p * δ)) 0 := fun p ↦
      (hv_diff.fun_sub (differentiableAt_id.const_mul p)).fun_div
        (hv_diff.fun_add (differentiableAt_id.const_mul p)) (by rw [hv0]; simp [hCk.ne'])
    have hr : ∀ p : ℝ, DifferentiableAt ℝ (fun δ ↦ 2 * p / (v δ + p * δ) ^ 2) 0 := fun p ↦
      (differentiableAt_const _).fun_div ((hv_diff.fun_add (differentiableAt_id.const_mul p)).pow 2)
        (by simpa only [Pi.pow_apply, id_eq] using pow_ne_zero 2 (by rw [hv0]; simp [hCk.ne']))
    exact (((differentiableAt_const _).fun_div hv_diff (by rw [hv0]; exact hCk.ne')).fun_mul
      ((((hr p1r).fun_mul (hq p2l)).fun_add ((hq p1r).fun_mul (hr p2l))).fun_sub
        (((hq p1r).const_mul 2).fun_mul (hq p2l)))).fun_mul
      (((differentiableAt_id.const_mul (-2)).fun_mul hv_diff).exp)
  have hG0 : G 0 = 2 * ((p1r + p2l) / C_k ^ 2 - 1) := by
    simp only [G, hv0, mul_zero, sub_zero, add_zero, zero_mul, Real.exp_zero, mul_one,
      div_self hCk.ne', one_mul]; field_simp [hCk.ne']
  have hG_big : (fun δ : ℝ ↦ G δ - G 0) =O[𝓝 (0 : ℝ)] (fun δ : ℝ ↦ δ) := by
    simpa only [sub_zero] using hG_diff.isBigO_sub
  refine ((isBigO_refl (fun L : ℝ ↦ L) (𝓝[>] (0 : ℝ))).mul
    (hG_big.comp_tendsto tendsto_sqrt_nhdsGT_zero)).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,
      eventually_pos_sqrt_poly hCk 2 (by omega) tendsto_sqrt_nhdsGT_zero,
      eventually_pos_linear_pert hCk hv0 hv_diff.continuousAt tendsto_sqrt_nhdsGT_zero p1r,
      eventually_pos_linear_pert hCk hv0 hv_diff.continuousAt tendsto_sqrt_nhdsGT_zero p2l] with
        L hL hrad hden1 hden2
    set δ := Real.sqrt L; have hδ : 0 < δ := Real.sqrt_pos.mpr hL
    have hδ0 : δ ≠ 0 := hδ.ne'; have hδ2 : δ ^ 2 = L := Real.sq_sqrt hL.le
    set k0 := C_k / δ
    have hrad_k0 : 0 < k0 ^ 2 + η := by
      rw [show k0 ^ 2 + η = (C_k ^ 2 + η * δ ^ 2) / δ ^ 2 by simp only [k0]; field_simp [hδ0]]
      positivity
    set s0 := Real.sqrt (k0 ^ 2 + η)
    have hs0_eq : s0 = v δ / δ := by
      simp only [s0, v]
      rw [show k0 ^ 2 + η = (C_k ^ 2 + η * δ ^ 2) / δ ^ 2 by simp only [k0]; field_simp [hδ0],
        Real.sqrt_div hrad.le, Real.sqrt_sq hδ.le]
    have hsp : ∀ {p : ℝ}, 0 < v δ + p * δ → s0 + p ≠ 0 := fun {p} hp ↦ by
      rw [hs0_eq, show v δ / δ + p = (v δ + p * δ) / δ by field_simp [hδ0]]
      exact div_ne_zero hp.ne' hδ0
    have hexp_d : HasDerivAt (fun y : ℝ ↦ Real.exp (-2 * L * y))
        (-2 * L * Real.exp (-2 * L * s0)) s0 := by
      have h := (Real.hasDerivAt_exp (-2 * L * s0)).comp s0 (hasDerivAt_const_mul_id (-2 * L) s0)
      change HasDerivAt (fun y : ℝ ↦ Real.exp (-2 * L * y)) _ s0 at h; convert h using 1; ring
    have hcomp := (((hasDerivAt_mobius_var (hsp hden1)).fun_mul
      (hasDerivAt_mobius_var (hsp hden2))).fun_mul hexp_d).comp k0 (hasDerivAt_sqrt_sq_add hrad_k0)
    change HasDerivAt (fun x : ℝ ↦ slRhoUnbounded x η p1r p2l L) _ k0 at hcomp
    dsimp only [Function.comp_def]
    rw [show Real.sqrt L = δ from rfl, hcomp.deriv, hG0, show Real.sqrt (k0 ^ 2 + η) = s0 from rfl,
      show Real.exp (-2 * L * s0) = Real.exp (-2 * δ * v δ) by
        rw [hs0_eq, ← hδ2]; congr 1; field_simp [hδ0], hs0_eq, show L = δ ^ 2 from hδ2.symm]
    have hv_pos : 0 < v δ := Real.sqrt_pos.mpr hrad
    dsimp only [G, k0]; field_simp [hδ0, hv_pos.ne', hden1.ne', hden2.ne']; ring
  · filter_upwards [self_mem_nhdsWithin] with L hL
    dsimp only [Function.comp_def]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hL.le (by norm_num)]; congr 1; norm_num

private lemma slTaylor_coeff_sub {p1r p2l C_k : ℝ} (hS : 0 < p1r + p2l) (hCk : 0 < C_k) :
    2 * (p1r + p2l) / C_k + 2 * C_k - 4 * Real.sqrt (p1r + p2l) =
      2 * (C_k - Real.sqrt (p1r + p2l)) ^ 2 / C_k := by
  field_simp [hCk.ne']
  rw [show 2 * (C_k - Real.sqrt (p1r + p2l)) ^ 2 =
      2 * C_k ^ 2 - 4 * C_k * Real.sqrt (p1r + p2l) + 2 * (Real.sqrt (p1r + p2l)) ^ 2 by ring,
    Real.sq_sqrt hS.le]; ring

/-- AM–GM lower bound on the Taylor rate coefficient: for `p1r + p2l > 0` and `C_k > 0`,
`4 √(p1r + p2l) ≤ 2 (p1r + p2l) / C_k + 2 C_k`. -/
theorem slTaylor_coeff_ge {p1r p2l C_k : ℝ} (hS : 0 < p1r + p2l) (hCk : 0 < C_k) :
    4 * Real.sqrt (p1r + p2l) ≤ 2 * (p1r + p2l) / C_k + 2 * C_k := by
  have hnn : 0 ≤ 2 * (C_k - Real.sqrt (p1r + p2l)) ^ 2 / C_k := by positivity
  linarith [slTaylor_coeff_sub hS hCk]

/-- Unique minimizer characterization for the Taylor rate coefficient: for `p1r + p2l > 0` and
`C_k > 0`, `2 (p1r + p2l) / C_k + 2 C_k = 4 √(p1r + p2l)` iff `C_k = √(p1r + p2l)`. -/
theorem slTaylor_coeff_eq_iff {p1r p2l C_k : ℝ} (hS : 0 < p1r + p2l) (hCk : 0 < C_k) :
    2 * (p1r + p2l) / C_k + 2 * C_k = 4 * Real.sqrt (p1r + p2l) ↔
      C_k = Real.sqrt (p1r + p2l) := by
  have hdiff := slTaylor_coeff_sub hS hCk
  constructor
  · intro heq
    have h0 : 2 * (C_k - Real.sqrt (p1r + p2l)) ^ 2 / C_k = 0 := by linarith
    have hsq0 : (C_k - Real.sqrt (p1r + p2l)) ^ 2 = 0 := by
      linarith [(div_eq_zero_iff.mp h0).resolve_right hCk.ne']
    linarith [sq_eq_zero_iff.mp hsq0]
  · rintro rfl; rw [sub_self, zero_pow two_ne_zero, mul_zero, zero_div] at hdiff; linarith

/-- Exact reflection-perturbation factorization of the bounded-domain convergence factor `slRho`:
separating the unbounded reflection factors `R_1, R_2` from exponentially damped outer-boundary
reflections `E_{1r}, E_{1l}, E_{2l}, E_{2r}`. -/
theorem slRho_eq_reflection_perturbation {k η p_l p_r σ1r σ2l X1r X2l : ℝ}
    (hpl : Real.sqrt (k ^ 2 + η) + p_l ≠ 0) (hpr : Real.sqrt (k ^ 2 + η) + p_r ≠ 0)
    (hσ1 : Real.sqrt (k ^ 2 + η) + σ1r ≠ 0) (hσ2 : Real.sqrt (k ^ 2 + η) + σ2l ≠ 0) :
    let s := Real.sqrt (k ^ 2 + η)
    let R1 := (s - σ1r) / (s + σ1r); let R2 := (s - σ2l) / (s + σ2l)
    let rl := (s - p_l) / (s + p_l); let rr := (s - p_r) / (s + p_r)
    let E1r := rr * Real.exp (-2 * s * (1 - X1r)); let E1l := rl * Real.exp (-2 * s * X1r)
    let E2l := rl * Real.exp (-2 * s * X2l); let E2r := rr * Real.exp (-2 * s * (1 - X2l))
    slRho k η p_l p_r σ1r σ2l X1r X2l =
      ((R1 - E1r) / (1 - R1 * E1l)) * ((R2 - E2l) / (1 - R2 * E2r)) *
        Real.exp (-2 * (X1r - X2l) * s) := by
  dsimp only; set s := Real.sqrt (k ^ 2 + η)
  set a1 := s * (1 - X1r); set b1 := s * X1r; set b2 := s * X2l; set a2 := s * (1 - X2l)
  have hexp_id : ∀ x : ℝ, Real.exp (-2 * x) = Real.exp (-x) / Real.exp x := fun x ↦ by
    rw [← Real.exp_sub]; congr 1; ring
  have hfac_n : ∀ {σ p x : ℝ}, s + p ≠ 0 → s + σ ≠ 0 →
      (s ^ 2 - σ * p) * Real.sinh x + Real.cosh x * s * (p - σ) =
        ((1 / 2 : ℝ) * (s + p) * (s + σ) * Real.exp x) *
          ((s - σ) / (s + σ) - (s - p) / (s + p) * Real.exp (-2 * x)) := fun {σ p x} hp hσ ↦ by
    rw [Real.sinh_eq, Real.cosh_eq, hexp_id x]; field_simp [hp, hσ, Real.exp_ne_zero x]; ring
  have hfac_d : ∀ {σ p x : ℝ}, s + p ≠ 0 → s + σ ≠ 0 →
      (s ^ 2 + σ * p) * Real.sinh x + Real.cosh x * s * (p + σ) =
        ((1 / 2 : ℝ) * (s + p) * (s + σ) * Real.exp x) *
          (1 - (s - σ) / (s + σ) * ((s - p) / (s + p) * Real.exp (-2 * x))) :=
    fun {σ p x} hp hσ ↦ by
      rw [Real.sinh_eq, Real.cosh_eq, hexp_id x]; field_simp [hp, hσ, Real.exp_ne_zero x]; ring
  have hnum1 : (s ^ 2 - σ1r * p_r) * Real.sinh (s * (X1r - 1)) -
      Real.cosh (s * (X1r - 1)) * s * (p_r - σ1r) =
      (-(1 / 2 : ℝ) * (s + p_r) * (s + σ1r) * Real.exp a1) *
        ((s - σ1r) / (s + σ1r) - (s - p_r) / (s + p_r) * Real.exp (-2 * s * (1 - X1r))) := by
    rw [show s * (X1r - 1) = -a1 by simp only [a1]; ring,
      show -2 * s * (1 - X1r) = -2 * a1 by simp only [a1]; ring, Real.sinh_neg, Real.cosh_neg]
    linear_combination -hfac_n (σ := σ1r) (p := p_r) (x := a1) hpr hσ1
  have hden2 : (s ^ 2 + σ2l * p_r) * Real.sinh (s * (X2l - 1)) -
      Real.cosh (s * (X2l - 1)) * s * (p_r + σ2l) =
      (-(1 / 2 : ℝ) * (s + p_r) * (s + σ2l) * Real.exp a2) *
        (1 - (s - σ2l) / (s + σ2l) * ((s - p_r) / (s + p_r) * Real.exp (-2 * s * (1 - X2l)))) := by
    rw [show s * (X2l - 1) = -a2 by simp only [a2]; ring,
      show -2 * s * (1 - X2l) = -2 * a2 by simp only [a2]; ring, Real.sinh_neg, Real.cosh_neg]
    linear_combination -hfac_d (σ := σ2l) (p := p_r) (x := a2) hpr hσ2
  rw [slRho_def, slRho1_def, slRho2_def, ODE.robinDiffusiveRho1_def, ODE.robinDiffusiveRho2_def,
    hnum1, hden2, show -2 * s * X1r = -2 * b1 by simp only [b1]; ring,
    show -2 * s * X2l = -2 * b2 by simp only [b2]; ring,
    hfac_d (σ := σ1r) (p := p_l) (x := b1) hpl hσ1,
    hfac_n (σ := σ2l) (p := p_l) (x := b2) hpl hσ2]
  set P1 := -(1 / 2 : ℝ) * (s + p_r) * (s + σ1r) * Real.exp a1
  set Q1 := (1 / 2 : ℝ) * (s + p_l) * (s + σ1r) * Real.exp b1
  set P2 := (1 / 2 : ℝ) * (s + p_l) * (s + σ2l) * Real.exp b2
  set Q2 := -(1 / 2 : ℝ) * (s + p_r) * (s + σ2l) * Real.exp a2
  have hpref : (P1 / Q1) * (P2 / Q2) = Real.exp (-2 * (X1r - X2l) * s) := by
    have hexp : Real.exp a1 * Real.exp b2 / (Real.exp b1 * Real.exp a2) =
        Real.exp (-2 * (X1r - X2l) * s) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]; congr 1; simp only [a1, b1, b2, a2]; ring
    rw [← hexp]; simp only [P1, Q1, P2, Q2]
    field_simp [hpl, hpr, hσ1, hσ2, Real.exp_ne_zero a2, Real.exp_ne_zero b1]
  rw [mul_div_mul_comm P1, mul_div_mul_comm P2, ← hpref]; ring

/-- Exponentially small difference between bounded-domain `slRho` and unbounded `slRhoUnbounded`
along the Taylor scaling `k = C_k / √L` with `0 < X2l < 1`: the difference is `O(L)` as `L → 0⁺`. -/
theorem slRho_sub_unbounded_taylor_isBigO {C_k X2l : ℝ} (hCk : 0 < C_k)
    (hX0 : 0 < X2l) (hX1 : X2l < 1) (η p_l p_r p1r p2l : ℝ) :
    (fun L : ℝ ↦
      slRho (C_k / Real.sqrt L) η p_l p_r p1r p2l (X2l + L) X2l -
        slRhoUnbounded (C_k / Real.sqrt L) η p1r p2l L) =O[𝓝[>] (0 : ℝ)] (fun L : ℝ ↦ L) := by
  set c := min X2l ((1 - X2l) / 2); have hc_pos : 0 < c := lt_min hX0 (by linarith)
  set M := max (max |p_l| |p_r|) (max |p1r| |p2l|)
  have hs_tend : Tendsto (fun L : ℝ ↦ Real.sqrt ((C_k / Real.sqrt L) ^ 2 + η)) (𝓝[>] 0) atTop :=
    (tendsto_sqrt_sq_add_atTop η).comp
      (((tendsto_inv_nhdsGT_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Real.sqrt tendsto_sqrt_nhdsGT_zero
          (by filter_upwards [self_mem_nhdsWithin] with L hL; exact Real.sqrt_pos.mpr hL))
        ).const_mul_atTop hCk).congr fun L ↦ (div_eq_mul_inv C_k (Real.sqrt L)).symm)
  have hs_large := hs_tend.eventually
    (eventually_gt_atTop (max (3 * M + 1) (Real.log 16 / (2 * c))))
  have hL_small : ∀ᶠ L : ℝ in 𝓝[>] 0, L < min ((1 - X2l) / 2) (C_k ^ 2 / (2 * (|η| + 1))) :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (lt_min (by linarith) (by positivity)))
  refine IsBigO.of_bound (480 / (c * C_k) ^ 2) ?_
  filter_upwards [self_mem_nhdsWithin, hs_large, hL_small] with L hL hs_big hL_lt
  have hL_pos : 0 < L := hL; set s := Real.sqrt ((C_k / Real.sqrt L) ^ 2 + η)
  have hs_gtM : 3 * M + 1 < s := lt_of_le_of_lt (le_max_left _ _) hs_big
  have hM_nn : 0 ≤ M := le_trans (le_trans (abs_nonneg p_l) (le_max_left _ _)) (le_max_left _ _)
  have hs_pos : 0 < s := by linarith
  have hL_half : L < (1 - X2l) / 2 := lt_of_lt_of_le hL_lt (min_le_left _ _)
  have hL_eta : L < C_k ^ 2 / (2 * (|η| + 1)) := lt_of_lt_of_le hL_lt (min_le_right _ _)
  have hfrac_le : ∀ q : ℝ, |q| ≤ M → s + q ≠ 0 ∧ |(s - q) / (s + q)| ≤ 2 := fun q hq ↦ by
    have hq_lo := neg_le_of_abs_le hq; have hq_hi := le_of_abs_le hq
    have hden_pos : 0 < s + q := by linarith
    refine ⟨hden_pos.ne', ?_⟩
    rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos, abs_le]; constructor <;> linarith
  obtain ⟨hpl_ne, hrl_le⟩ := hfrac_le p_l (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨hpr_ne, hrr_le⟩ := hfrac_le p_r (le_trans (le_max_right _ _) (le_max_left _ _))
  obtain ⟨hσ1_ne, hR1_le⟩ := hfrac_le p1r (le_trans (le_max_left _ _) (le_max_right _ _))
  obtain ⟨hσ2_ne, hR2_le⟩ := hfrac_le p2l (le_trans (le_max_right _ _) (le_max_right _ _))
  rw [slRho_eq_reflection_perturbation hpl_ne hpr_ne hσ1_ne hσ2_ne, slRhoUnbounded_def]
  simp only [add_sub_cancel_left]
  set R1 := (s - p1r) / (s + p1r); set R2 := (s - p2l) / (s + p2l)
  set rl := (s - p_l) / (s + p_l); set rr := (s - p_r) / (s + p_r)
  set E1r := rr * Real.exp (-2 * s * (1 - (X2l + L))); set E1l := rl * Real.exp (-2 * s * (X2l + L))
  set E2l := rl * Real.exp (-2 * s * X2l); set E2r := rr * Real.exp (-2 * s * (1 - X2l))
  set δE := Real.exp (-2 * c * s); have hδE_pos : 0 < δE := Real.exp_pos _
  have hδE_le : δE ≤ 1 / 16 := by
    have h := lt_of_le_of_lt (le_max_right _ _) hs_big; rw [div_lt_iff₀ (by positivity)] at h
    calc δE ≤ Real.exp (-Real.log 16) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / 16 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hE_bd : ∀ {r d : ℝ}, |r| ≤ 2 → c ≤ d → |r * Real.exp (-2 * s * d)| ≤ 2 * δE := fun hr hd ↦ by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hr (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (by norm_num)
  have hstep : ∀ R Ea Eb : ℝ, |R| ≤ 2 → |Ea| ≤ 2 * δE → |Eb| ≤ 2 * δE →
      |(R - Ea) / (1 - R * Eb) - R| ≤ 20 * δE ∧ |(R - Ea) / (1 - R * Eb)| ≤ 4 := by
    intro R Ea Eb hR hEa hEb
    have hREb : |R * Eb| ≤ 1 / 4 := by
      rw [abs_mul]; linarith [mul_le_mul hR hEb (abs_nonneg _) (by norm_num)]
    have hden_ge : 1 / 2 ≤ 1 - R * Eb := by linarith [(abs_le.mp hREb).2]
    have hden_pos : 0 < 1 - R * Eb := by linarith
    have hdiff_le : |(R - Ea) / (1 - R * Eb) - R| ≤ 20 * δE := by
      rw [show (R - Ea) / (1 - R * Eb) - R = (R ^ 2 * Eb - Ea) / (1 - R * Eb) by
            field_simp [hden_pos.ne']; ring, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
      have h1 : |R ^ 2 * Eb - Ea| ≤ |R ^ 2 * Eb| + |Ea| := abs_sub _ _
      rw [abs_mul, abs_pow] at h1
      have hR2 : |R| ^ 2 ≤ 4 := by nlinarith [abs_nonneg R]
      have h2 := mul_le_mul hR2 hEb (abs_nonneg _) (by norm_num)
      nlinarith
    have h4 : |(R - Ea) / (1 - R * Eb)| ≤ |(R - Ea) / (1 - R * Eb) - R| + |R| := by
      simpa only [sub_add_cancel] using abs_add_le ((R - Ea) / (1 - R * Eb) - R) R
    exact ⟨hdiff_le, by linarith⟩
  obtain ⟨hdiff1, hbd1⟩ := hstep R1 E1r E1l hR1_le
    (hE_bd hrr_le (le_trans (min_le_right _ _) (by linarith)))
    (hE_bd hrl_le (le_trans (min_le_left _ _) (by linarith)))
  obtain ⟨hdiff2, _⟩ := hstep R2 E2l E2r hR2_le
    (hE_bd hrl_le (min_le_left _ _)) (hE_bd hrr_le (le_trans (min_le_right _ _) (by linarith)))
  have hprod_diff :
      |((R1 - E1r) / (1 - R1 * E1l)) * ((R2 - E2l) / (1 - R2 * E2r)) - R1 * R2| ≤ 120 * δE := by
    set A1 := (R1 - E1r) / (1 - R1 * E1l); set A2 := (R2 - E2l) / (1 - R2 * E2r)
    have htri : |A1 * A2 - R1 * R2| ≤ |A1 * (A2 - R2)| + |(A1 - R1) * R2| := by
      rw [show A1 * A2 - R1 * R2 = A1 * (A2 - R2) + (A1 - R1) * R2 by ring]; exact abs_add_le _ _
    rw [abs_mul, abs_mul] at htri
    linarith [mul_le_mul hbd1 hdiff2 (abs_nonneg _) (by norm_num),
      mul_le_mul hdiff1 hR2_le (abs_nonneg _) (by positivity)]
  have hs_lo : C_k / (2 * Real.sqrt L) ≤ s := by
    have h2 : L * (2 * (|η| + 1)) < C_k ^ 2 := by rwa [lt_div_iff₀ (by positivity)] at hL_eta
    have hη_le : -(C_k ^ 2 / (2 * L)) ≤ η := by
      have h1 : |η| ≤ C_k ^ 2 / (2 * L) := by rw [le_div_iff₀ (by positivity)]; nlinarith
      linarith [neg_abs_le η]
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hL_pos.le]
    have hle1 : C_k ^ 2 / (4 * L) ≤ C_k ^ 2 / (2 * L) :=
      div_le_div_of_nonneg_left (sq_nonneg C_k) (by positivity) (by linarith)
    have heq1 : C_k ^ 2 / L - C_k ^ 2 / (2 * L) = C_k ^ 2 / (2 * L) := by
      field_simp [hL_pos.ne']; ring
    linarith
  have hδE_L : δE ≤ 4 * L / (c * C_k) ^ 2 := by
    have hexp_le : δE ≤ Real.exp (-(c * C_k / Real.sqrt L)) := Real.exp_le_exp.mpr <| by
      have : c * C_k / Real.sqrt L ≤ 2 * c * s := by
        rw [show c * C_k / Real.sqrt L = 2 * c * (C_k / (2 * Real.sqrt L)) by ring]; gcongr
      linarith
    calc δE ≤ Real.exp (-(c * C_k / Real.sqrt L)) := hexp_le
      _ ≤ 4 / (c * C_k / Real.sqrt L) ^ 2 := exp_neg_le_four_div_sq (by positivity)
      _ = 4 * L / (c * C_k) ^ 2 := by
          rw [div_pow, Real.sq_sqrt hL_pos.le]; field_simp [hL_pos.ne', hc_pos.ne', hCk.ne']
  have hexp_le1 : Real.exp (-2 * L * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hL_pos, ← sub_mul, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  have hfin := mul_le_mul hprod_diff hexp_le1 (Real.exp_pos _).le (by positivity)
  linarith [show 120 * (4 * L / (c * C_k) ^ 2) = 480 / (c * C_k) ^ 2 * L by ring]

/-- Rigorous bounded-domain small-overlap Taylor asymptotic for general `C_k > 0`:
`slRho (C_k / √L) η p_l p_r p1r p2l (X2l + L) X2l = 1 - (2 (p1r + p2l) / C_k + 2 C_k) √L + O(L)`
as `L → 0⁺`. -/
theorem slRho_taylor_asymptotic {C_k X2l : ℝ} (hCk : 0 < C_k) (hX0 : 0 < X2l) (hX1 : X2l < 1)
    (η p_l p_r p1r p2l : ℝ) :
    (fun L : ℝ ↦ slRho (C_k / Real.sqrt L) η p_l p_r p1r p2l (X2l + L) X2l -
      (1 - (2 * (p1r + p2l) / C_k + 2 * C_k) * Real.sqrt L)) =O[𝓝[>] (0 : ℝ)] (fun L : ℝ ↦ L) := by
  simpa only [sub_add_sub_cancel] using
    (slRho_sub_unbounded_taylor_isBigO hCk hX0 hX1 η p_l p_r p1r p2l).add
      (slRhoUnbounded_taylor_asymptotic hCk η p1r p2l)

/-- Bounded-domain small-overlap Taylor asymptotic at the stationary frequency scaling: for
`0 < p1r + p2l`, `0 < X2l < 1`, and any `η, p_l, p_r : ℝ`, along `k(L) = √(p1r + p2l) / √L`,
`slRho (√(p1r + p2l) / √L) η p_l p_r p1r p2l (X2l + L) X2l = 1 - 4 √(p1r + p2l) √L + O(L)`
as `L → 0⁺`. -/
theorem slRho_taylor_opt_asymptotic {p1r p2l X2l : ℝ} (hS : 0 < p1r + p2l)
    (hX0 : 0 < X2l) (hX1 : X2l < 1) (η p_l p_r : ℝ) :
    (fun L : ℝ ↦ slRho (Real.sqrt (p1r + p2l) / Real.sqrt L) η p_l p_r p1r p2l (X2l + L) X2l -
      (1 - 4 * Real.sqrt (p1r + p2l) * Real.sqrt L)) =O[𝓝[>] (0 : ℝ)] (fun L : ℝ ↦ L) := by
  have hCk : 0 < Real.sqrt (p1r + p2l) := Real.sqrt_pos.mpr hS
  simpa only [(slTaylor_coeff_eq_iff hS hCk).mpr rfl] using
    slRho_taylor_asymptotic hCk hX0 hX1 η p_l p_r p1r p2l

/-! ### 3. Concrete Positive and Negative Witnesses -/

/-- Concrete positive witness (`k = 0`, `η = 1`, `p_l = p_r = 1`, `X2l = 1/2`, `L = 1/2`):
exact ODE, outer BC, unbounded DtN vanishing, unbounded geometry constant `C = 4`, strict Robin
improvement over classical Schwarz, and non-overlapping Robin contraction. -/
theorem slTwoSubdomain_witness_positive :
    (∀ x : ℝ, (1 : ℝ) * slModeLeft 0 1 1 x - deriv (deriv (slModeLeft 0 1 1)) x +
      0 ^ 2 * slModeLeft 0 1 1 x = 0) ∧
    (-deriv (slModeLeft 0 1 1) 0 + 1 * slModeLeft 0 1 1 0 = 0) ∧
    slRhoUnbounded 0 1 1 1 (1 / 2) = 0 ∧ slGeomConst 0 1 1 1 (1 / 2) = 4 ∧
    |slRhoUnbounded 0 1 2 2 (1 / 2)| < slRhoClassical 0 1 (1 / 2) ∧
    slRhoClassical 0 1 (1 / 2) < 1 ∧ |slRhoUnbounded 0 1 2 2 0| < 1 := by
  have hs1 : Real.sqrt ((0 : ℝ) ^ 2 + 1) = 1 := by norm_num
  have hs_pos : 0 < Real.sqrt ((0 : ℝ) ^ 2 + 1) := by rw [hs1]; norm_num
  refine ⟨fun x ↦ slModeLeft_ode (by norm_num) 1 x, slModeLeft_outer_bc 0 1 1,
    by simpa only [hs1] using
      slRhoUnbounded_eq_zero_left (k := 0) (η := 1) (σ2l := 1) (by norm_num)
        (by rw [hs1]; norm_num) (1 / 2),
    by simpa only [hs1, mul_one] using
      slGeomConst_transparent (k_min := 0) (η := 1) (by norm_num) (1 / 2),
    abs_slRhoUnbounded_lt_classical (by norm_num) (by norm_num) hs_pos,
    slRhoClassical_lt_one (by norm_num) (by norm_num) (Or.inl (by norm_num)),
    abs_slRhoUnbounded_zero_lt_one (by norm_num) (by norm_num) hs_pos⟩

/-- Concrete negative witness: stagnation of `slRhoClassical` at `k = 0, η = 0, L = 1`,
non-vanishing of `slRhoUnbounded` at non-transparent parameter `p = 2`, and strict inequality
`4 * (2 / 2)^(1/3) ≠ 2 * (2 / 2)^(2/3)` at `C = 2`. -/
theorem slTwoSubdomain_witness_negative :
    slRhoClassical 0 0 1 = 1 ∧ slRhoUnbounded 0 1 2 2 (1 / 2) ≠ 0 ∧
    4 * ((2 : ℝ) / 2) ^ (1 / 3 : ℝ) ≠ 2 * ((2 : ℝ) / 2) ^ (2 / 3 : ℝ) := by
  refine ⟨slRhoClassical_zero_zero 1, ?_, by norm_num⟩
  rw [slRhoUnbounded_def, show Real.sqrt ((0 : ℝ) ^ 2 + 1) = 1 by norm_num]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by norm_num)) (Real.exp_ne_zero _)


end Papers.arxiv_2207_09791
