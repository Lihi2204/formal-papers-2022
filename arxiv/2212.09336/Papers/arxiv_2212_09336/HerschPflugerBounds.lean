module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahim Kargar, Oona Rainio, Matti Vuorinen,
   "Landen transformations applied to approximation", arXiv:2212.09336,
   https://arxiv.org/abs/2212.09336. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Homeomorph.Defs
public import Papers.arxiv_2212_09336.GrotzschModulus
public import Papers.arxiv_2212_09336.LandenSequence

import PaperLib.Analysis.Calculus.MonotoneRatio.LHopital
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Hersch–Pfluger Distortion Function and Bounds

This module formalizes the Hersch–Pfluger distortion function $\varphi_K$ and its functional
identities, homeomorphism properties, comparison lemmas, and refined upper and lower bounds
from Section 2 of Rahim Kargar, Oona Rainio, and Matti Vuorinen, *Landen transformations
applied to approximation* (`arXiv:2212.09336`).

## Main declarations

* `Papers.arxiv_2212_09336.herschPflugerPhi`: the Hersch–Pfluger distortion function
  $\varphi_K(r) = \mu^{-1}(\mu(r) / K)$ on $(0, 1)$, extended by $0$ for $r \le 0$ and $1$ for
  $r \ge 1$ (`\eqref{varphi}`).
* `Papers.arxiv_2212_09336.herschPflugerPhi_zero`,
  `Papers.arxiv_2212_09336.herschPflugerPhi_one`,
  `Papers.arxiv_2212_09336.herschPflugerPhi_of_mem_Ioo`,
  `Papers.arxiv_2212_09336.herschPflugerPhi_mem_Ioo`,
  `Papers.arxiv_2212_09336.strictMonoOn_herschPflugerPhi_Ioo`,
  `Papers.arxiv_2212_09336.strictMonoOn_herschPflugerPhi`,
  `Papers.arxiv_2212_09336.herschPflugerPhi_comp`,
  `Papers.arxiv_2212_09336.herschPflugerPhi_inv`,
  `Papers.arxiv_2212_09336.herschPflugerPhiHomeomorph`,
  `Papers.arxiv_2212_09336.herschPflugerPhiIccHomeomorph`: boundary values, invariance of
  $(0, 1)$ and $[0, 1]$, strict monotonicity, composition law
  $\varphi_{K_1}(\varphi_{K_2}(r)) = \varphi_{K_1 K_2}(r)$, inversion
  $\varphi_K(\varphi_{1/K}(r)) = r$, boundary limits, and the homeomorphisms
  $\varphi_K : (0, 1) \simeq_t (0, 1)$ and $\varphi_K : [0, 1] \simeq_t [0, 1]$.
* `Papers.arxiv_2212_09336.herschPflugerPhi_two_zpow`,
  `Papers.arxiv_2212_09336.herschPflugerPhi_sq_add_compl_sq`: exact evaluation
  $\varphi_{2^p}(r) = L(r, p)$ (`\eqref{varphi2}`) and the Pythagorean identity
  $\varphi_K(r)^2 + \varphi_{1/K}(r')^2 = 1$ (`\eqref{phiPyth}`).
* `Papers.arxiv_2212_09336.rpow_lt_herschPflugerPhi_lt`,
  `Papers.arxiv_2212_09336.rpow_le_herschPflugerPhi_le`: the classical distortion inequality
  $r^{1/K} < \varphi_K(r) < 4^{1 - 1/K} r^{1/K}$ for $K > 1$ and its non-strict form for $K \ge 1$
  (`\eqref{esti varphi}`).
* `Papers.arxiv_2212_09336.herschPflugerPhi_bounds_of_homeomorph`,
  `Papers.arxiv_2212_09336.herschPflugerPhi_bounds_of_clamped`,
  `Papers.arxiv_2212_09336.herschPflugerPhi_bounds_u1_v3`: comparison bounds from homeomorphic
  and clamped bounds on $\mu$ (Lemma 2.10, Corollary 2.11, and Example 2.12).
* `Papers.arxiv_2212_09336.avv_monotone_ratio_iff`,
  `Papers.arxiv_2212_09336.avv_inv_bounds_of_monotone_ratio`,
  `Papers.arxiv_2212_09336.not_avv_monotone_ratio_of_fixed_C`: the monotone-ratio equivalence
  and inverse-bound criterion of Anderson, Vamanamurthy, and Vuorinen (Lemma 2.13), together
  with a counterexample at fixed $C = e^{2\pi} > 1$.
* `Papers.arxiv_2212_09336.herschPflugerPhi_bounds_u1_v2`,
  `Papers.arxiv_2212_09336.tendsto_lowerBoundU1Inv_div_nhdsGT_one`,
  `Papers.arxiv_2212_09336.rpow_lt_u1Inv_lt_phi_lt_v2Inv_lt`: the refined bounds
  $u_1^{-1}(u_1(r)/K) < \varphi_K(r) < v_2^{-1}(v_2(r)/K)$, sharpness as $K \to 1^+$, and
  comparison with `\eqref{esti varphi}` (Lemma 2.14 and Remark 2.15).

## Source correspondence

* `pafa-KRV20240520.tex`:
  * Lines 446–451 (`\eqref{varphi}`): `herschPflugerPhi`, `herschPflugerPhi_zero`,
    `herschPflugerPhi_one`, `herschPflugerPhi_of_mem_Ioo`, `herschPflugerPhi_mem_Ioo`,
    `strictMonoOn_herschPflugerPhi_Ioo`, `strictMonoOn_herschPflugerPhi`,
    `herschPflugerPhi_comp`, `herschPflugerPhi_inv`, `herschPflugerPhiHomeomorph`,
    `herschPflugerPhiIccHomeomorph`.
  * Lines 451–454 (`\eqref{esti varphi}`): `rpow_lt_herschPflugerPhi_lt`,
    `rpow_le_herschPflugerPhi_le`.
  * Lines 457–461 (`\eqref{varphi2}`): `herschPflugerPhi_two_zpow`.
  * Lines 469–471 (`\eqref{phiPyth}`): `herschPflugerPhi_sq_add_compl_sq`.
  * Lines 557–575 (Lemma 2.10, `\eqref{ineq u mu v}`): `herschPflugerPhi_bounds_of_homeomorph`.
  * Lines 577–583 (Corollary 2.11): `herschPflugerPhi_bounds_of_clamped`.
  * Lines 585–591 (Example 2.12): `herschPflugerPhi_bounds_u1_v3`.
  * Lines 595–606 (Lemma 2.13): `avv_monotone_ratio_iff`,
    `avv_inv_bounds_of_monotone_ratio`, `not_avv_monotone_ratio_of_fixed_C`.
  * Lines 607–622 (Lemma 2.14): `herschPflugerPhi_bounds_u1_v2`,
    `tendsto_lowerBoundU1Inv_div_nhdsGT_one`.
  * Lines 642–648 (Remark 2.15): `rpow_lt_u1Inv_lt_phi_lt_v2Inv_lt`.

## Formalization Notes

* Lemma 2.13 (`\label{lemAVVB1.45Thm}`, `pafa-KRV20240520.tex`, lines 596–605): the backward
  implication requires $g(r) > C g(s)$ and $h(r) < C h(s)$ to hold for all $C > 1$ rather than
  a single fixed $C > 1$. This discrepancy is witnessed by `not_avv_monotone_ratio_of_fixed_C`
  and repaired in `avv_monotone_ratio_iff` (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2212_09336

open _root_.Real Filter Set
open scoped Topology

private lemma compl_mem_Ioo_of_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    √(1 - r ^ 2) ∈ Ioo (0 : ℝ) 1 := by
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  refine ⟨sqrt_pos.2 h1r2, ?_⟩
  calc √(1 - r ^ 2) < √1 := sqrt_lt_sqrt h1r2.le (by nlinarith [hr.1])
    _ = 1 := sqrt_one

private lemma grotzschMu_lt_iff_of_pos {r y : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hy : 0 < y) :
    grotzschMu r < y ↔ grotzschMuInv y < r := by
  have hmem := grotzschMuInv_mem_Ioo hy
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hle; push Not at hle
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq, grotzschMu_grotzschMuInv hy] at h; exact lt_irrefl _ h
    · linarith [strictAntiOn_grotzschMu hr hmem hlt, grotzschMu_grotzschMuInv hy]
  · rw [← grotzschMu_grotzschMuInv hy]
    exact strictAntiOn_grotzschMu hmem hr h

private lemma lt_grotzschMu_iff_of_pos {r y : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hy : 0 < y) :
    y < grotzschMu r ↔ r < grotzschMuInv y := by
  have hmem := grotzschMuInv_mem_Ioo hy
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hle; push Not at hle
    rcases hle.eq_or_lt with heq | hlt
    · rw [← heq, grotzschMu_grotzschMuInv hy] at h; exact lt_irrefl _ h
    · linarith [strictAntiOn_grotzschMu hmem hr hlt, grotzschMu_grotzschMuInv hy]
  · rw [← grotzschMu_grotzschMuInv hy]
    exact strictAntiOn_grotzschMu hr hmem h

/-! ### Definition, order properties, composition, and homeomorphisms -/

/-- The Hersch–Pfluger distortion function $\varphi_K(r) = \mu^{-1}(\mu(r) / K)$ on $(0, 1)$,
extended by $0$ for $r \le 0$ and $1$ for $r \ge 1$ (`\eqref{varphi}`). -/
noncomputable def herschPflugerPhi (K r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else if 1 ≤ r then 1 else grotzschMuInv (grotzschMu r / K)

@[simp]
theorem herschPflugerPhi_zero (K : ℝ) : herschPflugerPhi K 0 = 0 := by
  simp [herschPflugerPhi]

@[simp]
theorem herschPflugerPhi_one (K : ℝ) : herschPflugerPhi K 1 = 1 := by
  simp [herschPflugerPhi]

/-- On $(0, 1)$, $\varphi_K(r) = \mu^{-1}(\mu(r) / K)$ (`\eqref{varphi}`). -/
theorem herschPflugerPhi_of_mem_Ioo {K r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    herschPflugerPhi K r = grotzschMuInv (grotzschMu r / K) := by
  simp [herschPflugerPhi, not_le.2 hr.1, not_le.2 hr.2]

/-- For $K > 0$, $\varphi_K$ maps $(0, 1)$ into $(0, 1)$. -/
theorem herschPflugerPhi_mem_Ioo {K r : ℝ} (hK : 0 < K) (hr : r ∈ Ioo (0 : ℝ) 1) :
    herschPflugerPhi K r ∈ Ioo (0 : ℝ) 1 := by
  rw [herschPflugerPhi_of_mem_Ioo hr]
  exact grotzschMuInv_mem_Ioo (div_pos (grotzschMu_pos hr) hK)

/-- For $K > 0$, $\varphi_K$ maps $[0, 1]$ into $[0, 1]$. -/
theorem herschPflugerPhi_mem_Icc {K r : ℝ} (hK : 0 < K) (hr : r ∈ Icc (0 : ℝ) 1) :
    herschPflugerPhi K r ∈ Icc (0 : ℝ) 1 := by
  rcases hr.1.eq_or_lt with rfl | hr0
  · simp
  · rcases hr.2.eq_or_lt with rfl | hr1
    · simp
    · have h := herschPflugerPhi_mem_Ioo hK ⟨hr0, hr1⟩
      exact ⟨h.1.le, h.2.le⟩

/-- For $K > 0$, $\varphi_K$ is strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_herschPflugerPhi_Ioo {K : ℝ} (hK : 0 < K) :
    StrictMonoOn (herschPflugerPhi K) (Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rw [herschPflugerPhi_of_mem_Ioo hx, herschPflugerPhi_of_mem_Ioo hy]
  exact strictAntiOn_grotzschMuInv (div_pos (grotzschMu_pos hy) hK)
    (div_pos (grotzschMu_pos hx) hK)
    (div_lt_div_of_pos_right (strictAntiOn_grotzschMu hx hy hxy) hK)

/-- For $K > 0$, $\varphi_K$ is strictly increasing on $[0, 1]$. -/
theorem strictMonoOn_herschPflugerPhi {K : ℝ} (hK : 0 < K) :
    StrictMonoOn (herschPflugerPhi K) (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rcases hx.1.eq_or_lt with rfl | hx0
  · rw [herschPflugerPhi_zero]
    rcases hy.2.eq_or_lt with rfl | hy1
    · rw [herschPflugerPhi_one]; exact zero_lt_one
    · exact (herschPflugerPhi_mem_Ioo hK ⟨hxy, hy1⟩).1
  · rcases hy.2.eq_or_lt with rfl | hy1
    · rw [herschPflugerPhi_one]
      exact (herschPflugerPhi_mem_Ioo hK ⟨hx0, hxy⟩).2
    · exact strictMonoOn_herschPflugerPhi_Ioo hK ⟨hx0, hxy.trans hy1⟩ ⟨hx0.trans hxy, hy1⟩ hxy

/-- Identity law $\varphi_1(r) = r$ on $[0, 1]$. -/
theorem herschPflugerPhi_one_left {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    herschPflugerPhi 1 r = r := by
  rcases hr.1.eq_or_lt with rfl | hr0
  · simp
  · rcases hr.2.eq_or_lt with rfl | hr1
    · simp
    · rw [herschPflugerPhi_of_mem_Ioo ⟨hr0, hr1⟩, div_one,
        grotzschMuInv_grotzschMu ⟨hr0, hr1⟩]

/-- Semigroup composition law $\varphi_{K_1}(\varphi_{K_2}(r)) = \varphi_{K_1 K_2}(r)$ for
$K_1 \in \mathbb{R}$, $K_2 > 0$, and $r \in [0, 1]$. -/
theorem herschPflugerPhi_comp (K₁ : ℝ) {K₂ r : ℝ} (hK₂ : 0 < K₂)
    (hr : r ∈ Icc (0 : ℝ) 1) :
    herschPflugerPhi K₁ (herschPflugerPhi K₂ r) = herschPflugerPhi (K₁ * K₂) r := by
  rcases hr.1.eq_or_lt with rfl | hr0
  · simp
  · rcases hr.2.eq_or_lt with rfl | hr1
    · simp
    · have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨hr0, hr1⟩
      have hphi2 : herschPflugerPhi K₂ r ∈ Ioo (0 : ℝ) 1 := herschPflugerPhi_mem_Ioo hK₂ hr'
      rw [herschPflugerPhi_of_mem_Ioo hphi2, herschPflugerPhi_of_mem_Ioo hr',
        herschPflugerPhi_of_mem_Ioo hr',
        grotzschMu_grotzschMuInv (div_pos (grotzschMu_pos hr') hK₂), div_div, mul_comm K₂ K₁]

/-- Right inversion $\varphi_K(\varphi_{1/K}(r)) = r$ for $K > 0$ and $r \in [0, 1]$. -/
theorem herschPflugerPhi_inv {K r : ℝ} (hK : 0 < K) (hr : r ∈ Icc (0 : ℝ) 1) :
    herschPflugerPhi K (herschPflugerPhi K⁻¹ r) = r := by
  rw [herschPflugerPhi_comp K (inv_pos.2 hK) hr, mul_inv_cancel₀ hK.ne',
    herschPflugerPhi_one_left hr]

/-- Left inversion $\varphi_{1/K}(\varphi_K(r)) = r$ for $K > 0$ and $r \in [0, 1]$. -/
theorem herschPflugerPhi_inv_left {K r : ℝ} (hK : 0 < K) (hr : r ∈ Icc (0 : ℝ) 1) :
    herschPflugerPhi K⁻¹ (herschPflugerPhi K r) = r := by
  have h := herschPflugerPhi_inv (inv_pos.2 hK) hr
  rwa [inv_inv] at h

/-- $\lim_{y \to +\infty} \mu^{-1}(y) = 0$. -/
theorem tendsto_grotzschMuInv_atTop : Tendsto grotzschMuInv atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_lt1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ_mem : δ ∈ Ioo (0 : ℝ) 1 := ⟨hδ_pos, hδ_lt1⟩
  refine ⟨grotzschMu δ + 1, fun y hy ↦ ?_⟩
  have hy_gt : grotzschMu δ < y := by linarith
  have hy_pos : 0 < y := (grotzschMu_pos hδ_mem).trans hy_gt
  have hinv_pos : 0 < grotzschMuInv y := (grotzschMuInv_mem_Ioo hy_pos).1
  have hinv_lt : grotzschMuInv y < δ := (grotzschMu_lt_iff_of_pos hδ_mem hy_pos).1 hy_gt
  rw [Real.dist_eq, sub_zero, abs_of_pos hinv_pos]
  exact hinv_lt.trans_le ((min_le_left _ _).trans (by linarith))

/-- $\lim_{y \to 0^+} \mu^{-1}(y) = 1$. -/
theorem tendsto_grotzschMuInv_nhdsGT_zero : Tendsto grotzschMuInv (𝓝[>] 0) (𝓝 1) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set δ := max (1 - ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hδ_lt1 : δ < 1 := max_lt (by linarith) (by norm_num)
  have hδ_mem : δ ∈ Ioo (0 : ℝ) 1 := ⟨hδ_pos, hδ_lt1⟩
  refine ⟨grotzschMu δ, grotzschMu_pos hδ_mem, fun y hy0 hy_dist ↦ ?_⟩
  rw [mem_Ioi] at hy0
  rw [Real.dist_eq, sub_zero, abs_of_pos hy0] at hy_dist
  have hinv_gt : δ < grotzschMuInv y := (lt_grotzschMu_iff_of_pos hδ_mem hy0).1 hy_dist
  have hinv_lt1 : grotzschMuInv y < 1 := (grotzschMuInv_mem_Ioo hy0).2
  rw [Real.dist_eq, abs_lt]
  refine ⟨?_, by linarith⟩
  have hge : 1 - ε / 2 ≤ δ := le_max_left _ _
  linarith

/-- $\lim_{r \to 0^+} \varphi_K(r) = 0$ for $K > 0$. -/
theorem tendsto_herschPflugerPhi_nhdsGT_zero {K : ℝ} (hK : 0 < K) :
    Tendsto (herschPflugerPhi K) (𝓝[>] 0) (𝓝 0) := by
  have hdiv : Tendsto (fun r : ℝ ↦ grotzschMu r / K) (𝓝[>] 0) atTop :=
    tendsto_grotzschMu_nhdsGT_zero.atTop_div_const hK
  refine (tendsto_grotzschMuInv_atTop.comp hdiv).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  exact (herschPflugerPhi_of_mem_Ioo hr).symm

/-- $\lim_{r \to 1^-} \varphi_K(r) = 1$ for $K > 0$. -/
theorem tendsto_herschPflugerPhi_nhdsLT_one {K : ℝ} (hK : 0 < K) :
    Tendsto (herschPflugerPhi K) (𝓝[<] 1) (𝓝 1) := by
  have hdiv0 : Tendsto (fun r : ℝ ↦ grotzschMu r / K) (𝓝[<] 1) (𝓝 (0 / K)) :=
    tendsto_grotzschMu_nhdsLT_one.div_const K
  rw [zero_div] at hdiv0
  have hdiv : Tendsto (fun r : ℝ ↦ grotzschMu r / K) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hdiv0, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact div_pos (grotzschMu_pos hr) hK
  refine (tendsto_grotzschMuInv_nhdsGT_zero.comp hdiv).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact (herschPflugerPhi_of_mem_Ioo hr).symm

/-- For $K > 0$, $\varphi_K : (0, 1) \simeq_t (0, 1)$ is an order-preserving homeomorphism with
inverse $\varphi_{1/K}$. -/
noncomputable def herschPflugerPhiHomeomorph {K : ℝ} (hK : 0 < K) :
    Ioo (0 : ℝ) 1 ≃ₜ Ioo (0 : ℝ) 1 :=
  let mkCont : ∀ {M : ℝ} (hM : 0 < M), Continuous fun r : Ioo (0 : ℝ) 1 ↦
      (⟨herschPflugerPhi M r.1, herschPflugerPhi_mem_Ioo hM r.2⟩ : Ioo (0 : ℝ) 1) := by
    intro M hM
    let scale : Ioi (0 : ℝ) → Ioi (0 : ℝ) := fun y ↦ ⟨y.1 / M, div_pos y.2 hM⟩
    have hscale : Continuous scale := (continuous_subtype_val.div_const M).subtype_mk _
    have heq : (fun r : Ioo (0 : ℝ) 1 ↦
        (⟨herschPflugerPhi M r.1, herschPflugerPhi_mem_Ioo hM r.2⟩ : Ioo (0 : ℝ) 1)) =
        grotzschMuHomeomorph.symm ∘ scale ∘ grotzschMuHomeomorph := by
      ext r
      dsimp only [Function.comp_apply, scale]
      rw [herschPflugerPhi_of_mem_Ioo r.2]
      have hy : 0 < grotzschMu r.1 / M := div_pos (grotzschMu_pos r.2) hM
      have h1 := grotzschMu_grotzschMuInv hy
      have h2 : grotzschMu (grotzschMuHomeomorph.symm
          ⟨(grotzschMuHomeomorph r).1 / M, hy⟩).1 = grotzschMu r.1 / M :=
        congrArg Subtype.val
          (grotzschMuHomeomorph.apply_symm_apply ⟨(grotzschMuHomeomorph r).1 / M, hy⟩)
      exact strictAntiOn_grotzschMu.injOn (grotzschMuInv_mem_Ioo hy)
        (grotzschMuHomeomorph.symm ⟨(grotzschMuHomeomorph r).1 / M, hy⟩).2 (h1.trans h2.symm)
    rw [heq]
    exact grotzschMuHomeomorph.symm.continuous.comp (hscale.comp grotzschMuHomeomorph.continuous)
  { toFun := fun r ↦ ⟨herschPflugerPhi K r.1, herschPflugerPhi_mem_Ioo hK r.2⟩
    invFun := fun r ↦ ⟨herschPflugerPhi K⁻¹ r.1, herschPflugerPhi_mem_Ioo (inv_pos.2 hK) r.2⟩
    left_inv := fun r ↦ Subtype.ext (herschPflugerPhi_inv_left hK ⟨r.2.1.le, r.2.2.le⟩)
    right_inv := fun r ↦ Subtype.ext (herschPflugerPhi_inv hK ⟨r.2.1.le, r.2.2.le⟩)
    continuous_toFun := mkCont hK
    continuous_invFun := mkCont (inv_pos.2 hK) }

@[simp]
theorem herschPflugerPhiHomeomorph_apply {K : ℝ} (hK : 0 < K) (r : Ioo (0 : ℝ) 1) :
    ((herschPflugerPhiHomeomorph hK r : Ioo (0 : ℝ) 1) : ℝ) = herschPflugerPhi K r.1 := rfl

@[simp]
theorem herschPflugerPhiHomeomorph_symm {K : ℝ} (hK : 0 < K) :
    (herschPflugerPhiHomeomorph hK).symm = herschPflugerPhiHomeomorph (inv_pos.2 hK) := by
  ext r; rfl

/-- Continuity of $\varphi_K$ on $[0, 1]$ for $K > 0$. -/
theorem continuousOn_herschPflugerPhi {K : ℝ} (hK : 0 < K) :
    ContinuousOn (herschPflugerPhi K) (Icc (0 : ℝ) 1) := by
  intro r hr
  rcases hr.1.eq_or_lt with rfl | hr0
  · rw [← insert_left_Ioc zero_le_one, continuousWithinAt_insert_self, ContinuousWithinAt,
      herschPflugerPhi_zero]
    have hnhds : 𝓝[Ioc (0 : ℝ) 1] 0 ≤ 𝓝[>] 0 := by
      rw [nhdsWithin_le_iff]
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact ht.1
    exact (tendsto_herschPflugerPhi_nhdsGT_zero hK).mono_left hnhds
  · rcases hr.2.eq_or_lt with rfl | hr1
    · rw [← insert_right_Ico zero_le_one, continuousWithinAt_insert_self, ContinuousWithinAt,
        herschPflugerPhi_one]
      have hnhds : 𝓝[Ico (0 : ℝ) 1] 1 ≤ 𝓝[<] 1 := by
        rw [nhdsWithin_le_iff]
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact ht.2
      exact (tendsto_herschPflugerPhi_nhdsLT_one hK).mono_left hnhds
    · have hcont_ioo : ContinuousOn (herschPflugerPhi K) (Ioo (0 : ℝ) 1) :=
        continuousOn_iff_continuous_domRestrict.2
          (continuous_subtype_val.comp (herschPflugerPhiHomeomorph hK).continuous)
      exact (hcont_ioo.continuousAt (isOpen_Ioo.mem_nhds ⟨hr0, hr1⟩)).continuousWithinAt

/-- For $K > 0$, $\varphi_K : [0, 1] \simeq_t [0, 1]$ is an order-preserving homeomorphism with
inverse $\varphi_{1/K}$ (`\eqref{varphi}`). -/
noncomputable def herschPflugerPhiIccHomeomorph {K : ℝ} (hK : 0 < K) :
    Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1 where
  toFun r := ⟨herschPflugerPhi K r.1, herschPflugerPhi_mem_Icc hK r.2⟩
  invFun r := ⟨herschPflugerPhi K⁻¹ r.1, herschPflugerPhi_mem_Icc (inv_pos.2 hK) r.2⟩
  left_inv r := by
    ext
    exact herschPflugerPhi_inv_left hK r.2
  right_inv r := by
    ext
    exact herschPflugerPhi_inv hK r.2
  continuous_toFun :=
    (continuousOn_iff_continuous_domRestrict.1 (continuousOn_herschPflugerPhi hK)).subtype_mk _
  continuous_invFun :=
    (continuousOn_iff_continuous_domRestrict.1
      (continuousOn_herschPflugerPhi (inv_pos.2 hK))).subtype_mk _

@[simp]
theorem herschPflugerPhiIccHomeomorph_apply {K : ℝ} (hK : 0 < K) (r : Icc (0 : ℝ) 1) :
    ((herschPflugerPhiIccHomeomorph hK r : Icc (0 : ℝ) 1) : ℝ) = herschPflugerPhi K r.1 := rfl

@[simp]
theorem herschPflugerPhiIccHomeomorph_symm {K : ℝ} (hK : 0 < K) :
    (herschPflugerPhiIccHomeomorph hK).symm = herschPflugerPhiIccHomeomorph (inv_pos.2 hK) := by
  ext r; rfl

/-! ### Exact evaluation at powers of 2 and Pythagorean identity -/

/-- Exact evaluation at integer powers of $2$: $\varphi_{2^p}(r) = L(r, p)$ for $r \in (0, 1)$
and $p \in \mathbb{Z}$ (`\eqref{varphi2}`). -/
theorem herschPflugerPhi_two_zpow {p : ℤ} {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    herschPflugerPhi ((2 : ℝ) ^ p) r = landenSeq r p := by
  rw [herschPflugerPhi_of_mem_Ioo hr, grotzschMu_eq_two_zpow_mul hr p,
    mul_div_cancel_left₀ _ (zpow_ne_zero p two_ne_zero)]
  exact grotzschMuInv_grotzschMu (landenSeq_mem_Ioo hr p)

/-- Pythagorean functional identity $\varphi_K(r)^2 + \varphi_{1/K}(r')^2 = 1$ for $K > 0$ and
$r \in (0, 1)$, where $r' = \sqrt{1 - r^2}$ (`\eqref{phiPyth}`). -/
theorem herschPflugerPhi_sq_add_compl_sq {K r : ℝ} (hK : 0 < K) (hr : r ∈ Ioo (0 : ℝ) 1) :
    herschPflugerPhi K r ^ 2 + herschPflugerPhi K⁻¹ √(1 - r ^ 2) ^ 2 = 1 := by
  have hr' : √(1 - r ^ 2) ∈ Ioo (0 : ℝ) 1 := compl_mem_Ioo_of_mem_Ioo hr
  have hy : 0 < grotzschMu r / K := div_pos (grotzschMu_pos hr) hK
  have hmul := grotzschMu_mul_compl hr
  have heq : π ^ 2 / (4 * (grotzschMu r / K)) = grotzschMu √(1 - r ^ 2) / K⁻¹ := by
    have hmu : grotzschMu r ≠ 0 := (grotzschMu_pos hr).ne'
    field_simp [hK.ne', hmu]
    linarith
  rw [herschPflugerPhi_of_mem_Ioo hr, herschPflugerPhi_of_mem_Ioo hr', ← heq]
  exact grotzschMuInv_sq_add_sq hy

/-! ### Classical distortion inequality (`\eqref{esti varphi}`) -/

/-- Classical distortion inequality $r^{1/K} < \varphi_K(r) < 4^{1 - 1/K} r^{1/K}$ for $K > 1$
and $r \in (0, 1)$ (`\eqref{esti varphi}`). -/
theorem rpow_lt_herschPflugerPhi_lt {K r : ℝ} (hK : 1 < K) (hr : r ∈ Ioo (0 : ℝ) 1) :
    r ^ (1 / K) < herschPflugerPhi K r ∧ herschPflugerPhi K r < 4 ^ (1 - 1 / K) * r ^ (1 / K) := by
  have hK0 : 0 < K := by linarith
  set φ := herschPflugerPhi K r
  have hφ : φ ∈ Ioo (0 : ℝ) 1 := herschPflugerPhi_mem_Ioo hK0 hr
  have hmu_φ : grotzschMu φ = grotzschMu r / K := by
    dsimp only [φ]
    rw [herschPflugerPhi_of_mem_Ioo hr, grotzschMu_grotzschMuInv (div_pos (grotzschMu_pos hr) hK0)]
  have hr_lt_φ : r < φ := by
    have hlt_mu : grotzschMu φ < grotzschMu r := by
      rw [hmu_φ]
      exact div_lt_self (grotzschMu_pos hr) hK
    by_contra hle; push Not at hle
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq] at hlt_mu; exact lt_irrefl _ hlt_mu
    · linarith [strictAntiOn_grotzschMu hφ hr hlt]
  refine ⟨?_, ?_⟩
  · have hmono := strictMonoOn_grotzschMu_div_log_inv hr hφ hr_lt_φ
    dsimp only at hmono
    rw [hmu_φ] at hmono
    have hlogr : 0 < log (1 / r) := log_pos (one_lt_div hr.1 |>.2 hr.2)
    have hlogφ : 0 < log (1 / φ) := log_pos (one_lt_div hφ.1 |>.2 hφ.2)
    have h1 : log (1 / φ) < (1 / K) * log (1 / r) := by
      rw [div_lt_div_iff₀ hlogr hlogφ] at hmono
      have hmul : grotzschMu r * log (1 / φ) < grotzschMu r * ((1 / K) * log (1 / r)) := by
        linarith [show (grotzschMu r / K) * log (1 / r) = grotzschMu r * ((1 / K) * log (1 / r))
          by ring]
      exact lt_of_mul_lt_mul_left hmul (grotzschMu_pos hr).le
    rw [show (1 : ℝ) / φ = φ⁻¹ from one_div φ, log_inv,
      show (1 : ℝ) / r = r⁻¹ from one_div r, log_inv] at h1
    have hlog_lt : log (r ^ (1 / K)) < log φ := by
      rw [log_rpow hr.1]
      linarith
    exact (log_lt_log_iff (rpow_pos_of_pos hr.1 _) hφ.1).1 hlog_lt
  · have hanti := strictAntiOn_grotzschMu_add_log hr hφ hr_lt_φ
    dsimp only at hanti
    rw [hmu_φ] at hanti
    have hmem : grotzschMu r + log r ∈ Ioo 0 (log 4) := image_grotzschMu_add_log ▸ ⟨r, hr, rfl⟩
    have h1mK : 0 < 1 - 1 / K := by
      rw [sub_pos, div_lt_one hK0]
      exact hK
    have hlog_lt : log φ < log (4 ^ (1 - 1 / K) * r ^ (1 / K)) := by
      rw [log_mul (rpow_pos_of_pos (by norm_num) _).ne' (rpow_pos_of_pos hr.1 _).ne',
        log_rpow (by norm_num : (0 : ℝ) < 4), log_rpow hr.1]
      have hdecomp : grotzschMu r - grotzschMu r / K + log r =
          (1 - 1 / K) * (grotzschMu r + log r) + (1 / K) * log r := by ring
      have hbound : (1 - 1 / K) * (grotzschMu r + log r) < (1 - 1 / K) * log 4 :=
        mul_lt_mul_of_pos_left hmem.2 h1mK
      linarith
    exact (log_lt_log_iff hφ.1
      (mul_pos (rpow_pos_of_pos (by norm_num) _) (rpow_pos_of_pos hr.1 _))).1 hlog_lt

/-- Non-strict distortion inequality $r^{1/K} \le \varphi_K(r) \le 4^{1 - 1/K} r^{1/K}$ for
$K \ge 1$ and $r \in (0, 1)$, including the equality case $K = 1$ of `\eqref{esti varphi}`. -/
theorem rpow_le_herschPflugerPhi_le {K r : ℝ} (hK : 1 ≤ K) (hr : r ∈ Ioo (0 : ℝ) 1) :
    r ^ (1 / K) ≤ herschPflugerPhi K r ∧
      herschPflugerPhi K r ≤ 4 ^ (1 - 1 / K) * r ^ (1 / K) := by
  rcases hK.eq_or_lt with rfl | hK1
  · simp [herschPflugerPhi_one_left ⟨hr.1.le, hr.2.le⟩]
  · have h := rpow_lt_herschPflugerPhi_lt hK1 hr
    exact ⟨h.1.le, h.2.le⟩

/-! ### Comparison bounds: Lemma 2.10, Corollary 2.11, and Example 2.12 -/

/-- Lemma 2.10: if $u, v : (0, 1) \simeq_t (0, \infty)$ are strictly decreasing homeomorphisms
satisfying $u(r) < \mu(r) < v(r)$ (`\eqref{ineq u mu v}`), then
$u^{-1}(v(r) / K) < \varphi_K(r) < v^{-1}(u(r) / K)$ for all $K > 1$ and $r \in (0, 1)$. -/
theorem herschPflugerPhi_bounds_of_homeomorph
    {u v : Ioo (0 : ℝ) 1 ≃ₜ Ioi (0 : ℝ)} (hu : StrictAnti u) (hv : StrictAnti v)
    (huv : ∀ r : Ioo (0 : ℝ) 1, (u r : ℝ) < grotzschMu r.1 ∧ grotzschMu r.1 < (v r : ℝ))
    {K : ℝ} (hK : 1 < K) (r : Ioo (0 : ℝ) 1) :
    (u.symm ⟨(v r : ℝ) / K, div_pos (v r).2 (by linarith)⟩ : ℝ) < herschPflugerPhi K r.1 ∧
      herschPflugerPhi K r.1 < (v.symm ⟨(u r : ℝ) / K, div_pos (u r).2 (by linarith)⟩ : ℝ) := by
  have hK0 : 0 < K := by linarith
  have hu_inv : ∀ y : Ioi (0 : ℝ), (u.symm y : ℝ) < grotzschMuInv y.1 := by
    intro y
    set g : Ioo (0 : ℝ) 1 := ⟨grotzschMuInv y.1, grotzschMuInv_mem_Ioo y.2⟩
    by_contra hle; push Not at hle
    have hle' : g ≤ u.symm y := Subtype.mk_le_mk.2 hle
    have hu_le : (u (u.symm y) : ℝ) ≤ (u g : ℝ) := Subtype.mk_le_mk.1 (hu.antitone hle')
    have hux : (u (u.symm y) : ℝ) = y.1 := congrArg Subtype.val (u.apply_symm_apply y)
    have hlt : (u g : ℝ) < y.1 := by
      simpa only [g, grotzschMu_grotzschMuInv y.2] using (huv g).1
    linarith
  have hv_inv : ∀ y : Ioi (0 : ℝ), grotzschMuInv y.1 < (v.symm y : ℝ) := by
    intro y
    set g : Ioo (0 : ℝ) 1 := ⟨grotzschMuInv y.1, grotzschMuInv_mem_Ioo y.2⟩
    by_contra hle; push Not at hle
    have hle' : v.symm y ≤ g := Subtype.mk_le_mk.2 hle
    have hv_le : (v g : ℝ) ≤ (v (v.symm y) : ℝ) := Subtype.mk_le_mk.1 (hv.antitone hle')
    have hvx : (v (v.symm y) : ℝ) = y.1 := congrArg Subtype.val (v.apply_symm_apply y)
    have hlt : y.1 < (v g : ℝ) := by
      simpa only [g, grotzschMu_grotzschMuInv y.2] using (huv g).2
    linarith
  rw [herschPflugerPhi_of_mem_Ioo r.2]
  refine ⟨?_, ?_⟩
  · set y₁ : Ioi (0 : ℝ) := ⟨(v r : ℝ) / K, div_pos (v r).2 hK0⟩
    have h1 := hu_inv y₁
    have h2 : grotzschMuInv y₁.1 < grotzschMuInv (grotzschMu r.1 / K) :=
      strictAntiOn_grotzschMuInv (div_pos (grotzschMu_pos r.2) hK0) y₁.2
        (div_lt_div_of_pos_right (huv r).2 hK0)
    exact h1.trans h2
  · set y₂ : Ioi (0 : ℝ) := ⟨(u r : ℝ) / K, div_pos (u r).2 hK0⟩
    have h1 : grotzschMuInv (grotzschMu r.1 / K) < grotzschMuInv y₂.1 :=
      strictAntiOn_grotzschMuInv y₂.2 (div_pos (grotzschMu_pos r.2) hK0)
        (div_lt_div_of_pos_right (huv r).1 hK0)
    exact h1.trans (hv_inv y₂)

/-- Corollary 2.11: if $u : (0, 1) \simeq_t (0, \infty)$ and $v : (0, 1] \simeq_t [c, \infty)$
($c > 0$) are strictly decreasing homeomorphisms with $u(r) < \mu(r) < v(r)$, then
$u^{-1}(v(r) / K) < \varphi_K(r) < v^{-1}(\max\{u(r) / K, c\})$ for all $K > 1$ and
$r \in (0, 1)$. -/
theorem herschPflugerPhi_bounds_of_clamped
    {c : ℝ} (hc : 0 < c)
    {u : Ioo (0 : ℝ) 1 ≃ₜ Ioi (0 : ℝ)} {v : Ioc (0 : ℝ) 1 ≃ₜ Ici c}
    (hu : StrictAnti u) (hv : StrictAnti v)
    (huv : ∀ r : Ioo (0 : ℝ) 1,
      (u r : ℝ) < grotzschMu r.1 ∧ grotzschMu r.1 < (v ⟨r.1, ⟨r.2.1, r.2.2.le⟩⟩ : ℝ))
    {K : ℝ} (hK : 1 < K) (r : Ioo (0 : ℝ) 1) :
    (u.symm ⟨(v ⟨r.1, ⟨r.2.1, r.2.2.le⟩⟩ : ℝ) / K,
      div_pos (lt_of_lt_of_le hc (v ⟨r.1, ⟨r.2.1, r.2.2.le⟩⟩).2) (by linarith)⟩ : ℝ) <
      herschPflugerPhi K r.1 ∧
    herschPflugerPhi K r.1 <
      (v.symm ⟨max ((u r : ℝ) / K) c, le_max_right _ _⟩ : ℝ) := by
  have hK0 : 0 < K := by linarith
  refine ⟨?_, ?_⟩
  · set y₁ : Ioi (0 : ℝ) :=
      ⟨(v ⟨r.1, ⟨r.2.1, r.2.2.le⟩⟩ : ℝ) / K,
        div_pos (lt_of_lt_of_le hc (v ⟨r.1, ⟨r.2.1, r.2.2.le⟩⟩).2) hK0⟩
    set g : Ioo (0 : ℝ) 1 := ⟨grotzschMuInv y₁.1, grotzschMuInv_mem_Ioo y₁.2⟩
    have h1 : (u.symm y₁ : ℝ) < grotzschMuInv y₁.1 := by
      by_contra hle; push Not at hle
      have hle' : g ≤ u.symm y₁ := Subtype.mk_le_mk.2 hle
      have hu_le : (u (u.symm y₁) : ℝ) ≤ (u g : ℝ) := Subtype.mk_le_mk.1 (hu.antitone hle')
      have hux : (u (u.symm y₁) : ℝ) = y₁.1 := congrArg Subtype.val (u.apply_symm_apply y₁)
      have hlt : (u g : ℝ) < y₁.1 := by
        simpa only [g, grotzschMu_grotzschMuInv y₁.2] using (huv g).1
      linarith
    have h2 : grotzschMuInv y₁.1 < grotzschMuInv (grotzschMu r.1 / K) :=
      strictAntiOn_grotzschMuInv (div_pos (grotzschMu_pos r.2) hK0) y₁.2
        (div_lt_div_of_pos_right (huv r).2 hK0)
    rw [herschPflugerPhi_of_mem_Ioo r.2]
    exact h1.trans h2
  · set z : Ioc (0 : ℝ) 1 := v.symm ⟨max ((u r : ℝ) / K) c, le_max_right _ _⟩
    have hvz : (v z : ℝ) = max ((u r : ℝ) / K) c :=
      congrArg Subtype.val (v.apply_symm_apply ⟨max ((u r : ℝ) / K) c, le_max_right _ _⟩)
    rcases z.2.2.eq_or_lt with hz1 | hz1
    · calc herschPflugerPhi K r.1 < 1 := (herschPflugerPhi_mem_Ioo hK0 r.2).2
        _ = (z : ℝ) := hz1.symm
    · have hz_ioo : z.1 ∈ Ioo (0 : ℝ) 1 := ⟨z.2.1, hz1⟩
      have h1_mem : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
      have hz_lt_one : z < ⟨1, h1_mem⟩ := Subtype.mk_lt_mk.2 hz1
      have hv1_lt_hvz : (v ⟨1, h1_mem⟩ : ℝ) < (v z : ℝ) :=
        Subtype.mk_lt_mk.1 (hv hz_lt_one)
      have hc_lt_max : c < max ((u r : ℝ) / K) c :=
        lt_of_le_of_lt (v ⟨1, h1_mem⟩).2 (hvz ▸ hv1_lt_hvz)
      have hmax_eq : max ((u r : ℝ) / K) c = (u r : ℝ) / K := by
        rcases le_total ((u r : ℝ) / K) c with hle | hge
        · rw [max_eq_right hle] at hc_lt_max; exact absurd hc_lt_max (lt_irrefl c)
        · exact max_eq_left hge
      have hmu_z_lt : grotzschMu z.1 < grotzschMu r.1 / K := by
        calc grotzschMu z.1 < (v ⟨z.1, ⟨hz_ioo.1, hz_ioo.2.le⟩⟩ : ℝ) := (huv ⟨z.1, hz_ioo⟩).2
          _ = (v z : ℝ) := rfl
          _ = (u r : ℝ) / K := hvz.trans hmax_eq
          _ < grotzschMu r.1 / K := div_lt_div_of_pos_right (huv r).1 hK0
      have hphi_mem := herschPflugerPhi_mem_Ioo hK0 r.2
      have hmu_phi : grotzschMu (herschPflugerPhi K r.1) = grotzschMu r.1 / K := by
        rw [herschPflugerPhi_of_mem_Ioo r.2,
          grotzschMu_grotzschMuInv (div_pos (grotzschMu_pos r.2) hK0)]
      rw [← hmu_phi] at hmu_z_lt
      by_contra hle; push Not at hle
      rcases hle.eq_or_lt with heq | hlt
      · rw [heq] at hmu_z_lt; exact lt_irrefl _ hmu_z_lt
      · linarith [strictAntiOn_grotzschMu hz_ioo hphi_mem hlt]

private lemma upperBoundV3Inv_of_le_log_four {y : ℝ} (hy : y ≤ log 4) :
    upperBoundV3Inv y = 1 := by
  change 4 * exp (-max y (log 4)) = 1
  rw [max_eq_right hy, exp_neg, exp_log (by norm_num : (0 : ℝ) < 4)]
  norm_num

/-- Example 2.12: $u_1^{-1}(v_3(r) / K) < \varphi_K(r) < v_3^{-1}(\max\{u_1(r) / K, \log 4\})$
for all $K > 1$ and $r \in (0, 1)$. -/
theorem herschPflugerPhi_bounds_u1_v3 {K r : ℝ} (hK : 1 < K) (hr : r ∈ Ioo (0 : ℝ) 1) :
    lowerBoundU1Inv (upperBoundV3 r / K) < herschPflugerPhi K r ∧
      herschPflugerPhi K r < upperBoundV3Inv (max (lowerBoundU1 r / K) (log 4)) := by
  have hK0 : 0 < K := by linarith
  have hb1 := grotzschMu_bounds_one hr
  have hb2 := grotzschMu_bounds_two hr
  have hmu_lt_v3 : grotzschMu r < upperBoundV3 r := hb1.2.2.2.1.trans hb1.2.2.2.2
  have hu1_lt_mu : lowerBoundU1 r < grotzschMu r := hb2.2.1
  have hv3_pos : 0 < upperBoundV3 r := (grotzschMu_pos hr).trans hmu_lt_v3
  refine ⟨?_, ?_⟩
  · rw [herschPflugerPhi_of_mem_Ioo hr]
    exact (lowerBoundU1Inv_lt_grotzschMuInv (div_pos hv3_pos hK0)).trans
      (strictAntiOn_grotzschMuInv (div_pos (grotzschMu_pos hr) hK0) (div_pos hv3_pos hK0)
        (div_lt_div_of_pos_right hmu_lt_v3 hK0))
  · rcases le_or_gt (lowerBoundU1 r / K) (log 4) with hle | hgt
    · rw [max_eq_right hle, upperBoundV3Inv_of_le_log_four le_rfl]
      exact (herschPflugerPhi_mem_Ioo hK0 hr).2
    · rw [max_eq_left hgt.le, herschPflugerPhi_of_mem_Ioo hr]
      have hy_pos : 0 < lowerBoundU1 r / K :=
        (log_pos (by norm_num : (1 : ℝ) < 4)).trans hgt
      exact (strictAntiOn_grotzschMuInv hy_pos (div_pos (grotzschMu_pos hr) hK0)
        (div_lt_div_of_pos_right hu1_lt_mu hK0)).trans
        (grotzschMuInv_lt_upperBoundV3Inv hy_pos)

/-! ### Anderson–Vamanamurthy–Vuorinen Monotone Ratio Criterion (Lemma 2.13) -/

/-- Lemma 2.13 (`\label{lemAVVB1.45Thm}`, first part): for a strictly decreasing homeomorphism
$f : (0, 1) \simeq_t (0, \infty)$ and functions $g, h : \mathbb{R} \to \mathbb{R}$ with $g > 0$ on
$(0, 1)$, the inequalities $g(r) > C g(s)$ and $h(r) < C h(s)$ at $s = f^{-1}(f(r) / C)$ hold for
all $C > 1$ and $r \in (0, 1)$ if and only if $f(r) / g(r)$ and $h(r) / f(r)$ are strictly
increasing on $(0, 1)$. -/
theorem avv_monotone_ratio_iff
    {f : Ioo (0 : ℝ) 1 ≃ₜ Ioi (0 : ℝ)} (hf : StrictAnti f)
    {g h : ℝ → ℝ}
    (hg_pos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < g r) :
    (∀ C : ℝ, ∀ hC : 1 < C, ∀ r : Ioo (0 : ℝ) 1,
      let s := (f.symm ⟨(f r : ℝ) / C, div_pos (f r).2 (zero_lt_one.trans hC)⟩ : ℝ)
      g r.1 > C * g s ∧ h r.1 < C * h s) ↔
    StrictMonoOn
      (fun r : ℝ ↦ (if hr : r ∈ Ioo (0 : ℝ) 1 then (f ⟨r, hr⟩ : ℝ) else 0) / g r)
      (Ioo (0 : ℝ) 1) ∧
    StrictMonoOn
      (fun r : ℝ ↦ h r / (if hr : r ∈ Ioo (0 : ℝ) 1 then (f ⟨r, hr⟩ : ℝ) else 0))
      (Ioo (0 : ℝ) 1) := by
  constructor
  · intro H
    have hstep : ∀ x y : ℝ, ∀ (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1), x < y →
        g x > ((f ⟨x, hx⟩ : ℝ) / (f ⟨y, hy⟩ : ℝ)) * g y ∧
          h x < ((f ⟨x, hx⟩ : ℝ) / (f ⟨y, hy⟩ : ℝ)) * h y := by
      intro x y hx hy hxy
      set rx : Ioo (0 : ℝ) 1 := ⟨x, hx⟩
      set ry : Ioo (0 : ℝ) 1 := ⟨y, hy⟩
      have hC : 1 < (f rx : ℝ) / (f ry : ℝ) :=
        (one_lt_div (f ry).2).2 (Subtype.mk_lt_mk.1 (hf (Subtype.mk_lt_mk.2 hxy)))
      have hs_eq : f.symm ⟨(f rx : ℝ) / ((f rx : ℝ) / (f ry : ℝ)),
          div_pos (f rx).2 (zero_lt_one.trans hC)⟩ = ry := by
        apply f.injective; ext
        refine (congrArg Subtype.val (f.apply_symm_apply _)).trans ?_
        field_simp [(f rx).2.ne', (f ry).2.ne']
      simpa only [hs_eq] using H ((f rx : ℝ) / (f ry : ℝ)) hC rx
    refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
    · dsimp only; simp only [hx, hy, ↓reduceDIte]
      have hg_ineq := (hstep x y hx hy hxy).1
      have h1 : (f ⟨y, hy⟩ : ℝ) * (((f ⟨x, hx⟩ : ℝ) / (f ⟨y, hy⟩ : ℝ)) * g y) =
          (f ⟨x, hx⟩ : ℝ) * g y := by field_simp [(f ⟨y, hy⟩).2.ne']
      rw [div_lt_div_iff₀ (hg_pos x hx) (hg_pos y hy)]
      linarith [mul_lt_mul_of_pos_left hg_ineq (f ⟨y, hy⟩).2]
    · dsimp only; simp only [hx, hy, ↓reduceDIte]
      have hh_ineq := (hstep x y hx hy hxy).2
      have h1 : (((f ⟨x, hx⟩ : ℝ) / (f ⟨y, hy⟩ : ℝ)) * h y) * (f ⟨y, hy⟩ : ℝ) =
          h y * (f ⟨x, hx⟩ : ℝ) := by field_simp [(f ⟨y, hy⟩).2.ne']
      rw [div_lt_div_iff₀ (f ⟨x, hx⟩).2 (f ⟨y, hy⟩).2]
      linarith [mul_lt_mul_of_pos_right hh_ineq (f ⟨y, hy⟩).2]
  · rintro ⟨hfg, hhf⟩ C hC r
    have hC0 : 0 < C := by linarith
    set s : Ioo (0 : ℝ) 1 := f.symm ⟨(f r : ℝ) / C, div_pos (f r).2 hC0⟩
    have hfs : (f s : ℝ) = (f r : ℝ) / C := congrArg Subtype.val (f.apply_symm_apply _)
    have hfs_lt_fr : f s < f r := Subtype.mk_lt_mk.2 (hfs ▸ div_lt_self (f r).2 hC)
    have hr_lt_s : r.1 < s.1 := by
      by_contra hle; push Not at hle
      rcases hle.eq_or_lt with heq | hlt
      · have hrs : s = r := Subtype.ext heq
        rw [hrs] at hfs_lt_fr; exact lt_irrefl _ hfs_lt_fr
      · exact lt_asymm hfs_lt_fr (hf (Subtype.mk_lt_mk.2 hlt))
    refine ⟨?_, ?_⟩
    · have h1 := hfg r.2 s.2 hr_lt_s
      dsimp only at h1
      simp only [r.2, s.2, ↓reduceDIte] at h1
      rw [div_lt_div_iff₀ (hg_pos r.1 r.2) (hg_pos s.1 s.2), hfs] at h1
      have h2 : (f r : ℝ) * (C * g s.1) < (f r : ℝ) * g r.1 := by
        have heq : (f r : ℝ) * (C * g s.1) = C * ((f r : ℝ) * g s.1) := by ring
        have hmul := mul_lt_mul_of_pos_left h1 hC0
        have hcancel : C * ((f r : ℝ) / C * g r.1) = (f r : ℝ) * g r.1 := by
          field_simp [hC0.ne']
        linarith
      exact lt_of_mul_lt_mul_left h2 (f r).2.le
    · have h1 := hhf r.2 s.2 hr_lt_s
      dsimp only at h1
      simp only [r.2, s.2, ↓reduceDIte] at h1
      rw [div_lt_div_iff₀ (f r).2 (f s).2, hfs] at h1
      have h2 : (f r : ℝ) * h r.1 < (f r : ℝ) * (C * h s.1) := by
        have hmul := mul_lt_mul_of_pos_left h1 hC0
        have hcancel : C * (h r.1 * ((f r : ℝ) / C)) = (f r : ℝ) * h r.1 := by
          field_simp [hC0.ne']
        have hrhs : C * (h s.1 * (f r : ℝ)) = (f r : ℝ) * (C * h s.1) := by ring
        linarith
      exact lt_of_mul_lt_mul_left h2 (f r).2.le

/-- Lemma 2.13 (`\label{lemAVVB1.45Thm}`, second part): if $f(r) / g(r)$ and $h(r) / f(r)$ are
strictly increasing on $(0, 1)$, then $g^{-1}(g(r) / C) < s < h^{-1}(h(r) / C)$ at
$s = f^{-1}(f(r) / C)$ whenever those inverse values lie in $(0, 1)$. -/
theorem avv_inv_bounds_of_monotone_ratio
    {f : Ioo (0 : ℝ) 1 ≃ₜ Ioi (0 : ℝ)} (hf : StrictAnti f)
    {g h gInv hInv : ℝ → ℝ}
    (hg_anti : StrictAntiOn g (Ioo (0 : ℝ) 1))
    (hh_anti : StrictAntiOn h (Ioo (0 : ℝ) 1))
    (hg_pos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < g r)
    (hfg : StrictMonoOn
      (fun r : ℝ ↦ (if hr : r ∈ Ioo (0 : ℝ) 1 then (f ⟨r, hr⟩ : ℝ) else 0) / g r)
      (Ioo (0 : ℝ) 1))
    (hhf : StrictMonoOn
      (fun r : ℝ ↦ h r / (if hr : r ∈ Ioo (0 : ℝ) 1 then (f ⟨r, hr⟩ : ℝ) else 0))
      (Ioo (0 : ℝ) 1))
    {C : ℝ} (hC : 1 < C) (r : Ioo (0 : ℝ) 1)
    (hgInv_mem : gInv (g r.1 / C) ∈ Ioo (0 : ℝ) 1)
    (hgInv_eq : g (gInv (g r.1 / C)) = g r.1 / C)
    (hhInv_mem : hInv (h r.1 / C) ∈ Ioo (0 : ℝ) 1)
    (hhInv_eq : h (hInv (h r.1 / C)) = h r.1 / C) :
    let s := (f.symm ⟨(f r : ℝ) / C, div_pos (f r).2 (zero_lt_one.trans hC)⟩ : ℝ)
    gInv (g r.1 / C) < s ∧ s < hInv (h r.1 / C) := by
  have hC0 : 0 < C := by linarith
  obtain ⟨hg_ineq, hh_ineq⟩ := (avv_monotone_ratio_iff hf hg_pos).2 ⟨hfg, hhf⟩ C hC r
  set s : Ioo (0 : ℝ) 1 := f.symm ⟨(f r : ℝ) / C, div_pos (f r).2 hC0⟩
  refine ⟨?_, ?_⟩
  · have hgs_lt : g s.1 < g (gInv (g r.1 / C)) := by
      rw [hgInv_eq, lt_div_iff₀ hC0]
      linarith
    by_contra hle; push Not at hle
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq] at hgs_lt; exact lt_irrefl _ hgs_lt
    · linarith [hg_anti s.2 hgInv_mem hlt]
  · have hhs_gt : h (hInv (h r.1 / C)) < h s.1 := by
      rw [hhInv_eq, div_lt_iff₀ hC0]
      linarith
    by_contra hle; push Not at hle
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq] at hhs_gt; exact lt_irrefl _ hhs_gt
    · linarith [hh_anti hhInv_mem s.2 hlt]

private noncomputable def negLogHomeomorph : Ioo (0 : ℝ) 1 ≃ₜ Ioi (0 : ℝ) where
  toFun r := ⟨-log r.1, neg_pos.2 (log_neg r.2.1 r.2.2)⟩
  invFun y := ⟨exp (-y.1), exp_pos _, exp_lt_one_iff.2 (neg_lt_zero.2 y.2)⟩
  left_inv r := by ext; simp [exp_log r.2.1]
  right_inv y := by ext; simp
  continuous_toFun := by
    have hlog : ContinuousOn log (Ioo (0 : ℝ) 1) := continuousOn_log.mono fun r hr ↦ hr.1.ne'
    exact (continuousOn_iff_continuous_domRestrict.1 hlog.neg).subtype_mk _
  continuous_invFun := by
    have hexp : Continuous fun y : Ioi (0 : ℝ) ↦ exp (-y.1) :=
      continuous_exp.comp continuous_subtype_val.neg
    exact hexp.subtype_mk _

private noncomputable def oscDenom (t : ℝ) : ℝ :=
  2 + sin (log t) / 2 + 1 / (1 + t)

private lemma oscDenom_gt_one {t : ℝ} (ht : 0 < t) : 1 < oscDenom t := by
  have hsin : -1 ≤ sin (log t) := neg_one_le_sin _
  have hpos : 0 < 1 / (1 + t) := by positivity
  unfold oscDenom
  linarith

private lemma continuousOn_oscDenom : ContinuousOn oscDenom (Ioi (0 : ℝ)) := by
  have hlog : ContinuousOn log (Ioi (0 : ℝ)) := continuousOn_log.mono fun t ht ↦ ht.ne'
  unfold oscDenom
  exact (continuousOn_const.add ((continuous_sin.comp_continuousOn hlog).div_const 2)).add
    (continuousOn_const.div (continuous_const.add continuous_id).continuousOn
      fun t ht ↦ by linarith [mem_Ioi.1 ht])

private lemma strictMonoOn_div_oscDenom :
    StrictMonoOn (fun t : ℝ ↦ t / oscDenom t) (Ioi (0 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
    (continuousOn_id.div continuousOn_oscDenom fun t ht ↦
      (by linarith [oscDenom_gt_one ht] : oscDenom t ≠ 0)) ?_
  intro t ht
  rw [interior_Ioi, mem_Ioi] at ht
  have hden_pos : 0 < oscDenom t := by linarith [oscDenom_gt_one ht]
  have hd_sin : HasDerivAt (fun x : ℝ ↦ 2 + sin (log x) / 2) (cos (log t) * t⁻¹ / 2) t :=
    (((hasDerivAt_log ht.ne').sin).div_const 2).const_add 2
  have hd_inv : HasDerivAt (fun x : ℝ ↦ 1 / (1 + x)) (-1 / (1 + t) ^ 2) t := by
    convert ((hasDerivAt_id' t).const_add 1).inv (by linarith : 1 + t ≠ 0) using 1
    ext x; simp [one_div]
  have hd_den : HasDerivAt oscDenom (cos (log t) * t⁻¹ / 2 + -1 / (1 + t) ^ 2) t :=
    hd_sin.add hd_inv
  have hd_quot := (hasDerivAt_id' t).div hd_den hden_pos.ne'
  change 0 < deriv ((fun x : ℝ ↦ x) / oscDenom) t
  rw [hd_quot.deriv]
  have hnum_eq : 1 * oscDenom t - t * (cos (log t) * t⁻¹ / 2 + -1 / (1 + t) ^ 2) =
      2 + sin (log t) / 2 - cos (log t) / 2 + 1 / (1 + t) + t / (1 + t) ^ 2 := by
    unfold oscDenom; field_simp [ht.ne', (by linarith : 1 + t ≠ 0)]; ring
  rw [hnum_eq]
  have hsin : -1 ≤ sin (log t) := neg_one_le_sin _
  have hcos : cos (log t) ≤ 1 := cos_le_one _
  have hfrac : 0 < 1 / (1 + t) + t / (1 + t) ^ 2 := by positivity
  exact div_pos (by linarith) (sq_pos_of_pos hden_pos)

/-- Sharpness counterexample for Lemma 2.13: at the single fixed constant $C = e^{2\pi} > 1$,
there exist a strictly decreasing homeomorphism $f : (0, 1) \simeq_t (0, \infty)$ and strictly
decreasing continuous functions $g, h : (0, 1) \to (0, \infty)$ with $h(0^+) = \infty$ and
$g < f < h$ satisfying $g(r) > C g(s)$ and $h(r) < C h(s)$ at $s = f^{-1}(f(r) / C)$ for all
$r \in (0, 1)$, yet $f / g$ fails to be strictly increasing on $(0, 1)$. -/
theorem not_avv_monotone_ratio_of_fixed_C :
    ∃ (f : Ioo (0 : ℝ) 1 ≃ₜ Ioi (0 : ℝ)) (g h : ℝ → ℝ) (C : ℝ) (hC : 1 < C),
      StrictAnti f ∧
      StrictAntiOn g (Ioo (0 : ℝ) 1) ∧
      ContinuousOn g (Ioo (0 : ℝ) 1) ∧
      StrictAntiOn h (Ioo (0 : ℝ) 1) ∧
      ContinuousOn h (Ioo (0 : ℝ) 1) ∧
      Tendsto h (𝓝[>] 0) atTop ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, 0 < g r ∧ 0 < h r) ∧
      (∀ r : Ioo (0 : ℝ) 1, g r.1 < (f r : ℝ) ∧ (f r : ℝ) < h r.1) ∧
      (∀ r : Ioo (0 : ℝ) 1,
        let s := (f.symm ⟨(f r : ℝ) / C, div_pos (f r).2 (zero_lt_one.trans hC)⟩ : ℝ)
        g r.1 > C * g s ∧ h r.1 < C * h s) ∧
      ¬ StrictMonoOn
        (fun r : ℝ ↦ (if hr : r ∈ Ioo (0 : ℝ) 1 then (f ⟨r, hr⟩ : ℝ) else 0) / g r)
        (Ioo (0 : ℝ) 1) := by
  let g : ℝ → ℝ := fun r ↦ (-log r) / oscDenom (-log r)
  let h : ℝ → ℝ := fun r ↦ 2 * (-log r) + 1
  let C : ℝ := exp (2 * π)
  have hC : 1 < C := one_lt_exp_iff.2 (by positivity)
  have hC0 : 0 < C := by linarith
  have hlog : ContinuousOn log (Ioo (0 : ℝ) 1) := continuousOn_log.mono fun r hr ↦ hr.1.ne'
  have hneglog : ContinuousOn (fun r : ℝ ↦ -log r) (Ioo (0 : ℝ) 1) := hlog.neg
  refine ⟨negLogHomeomorph, g, h, C, hC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    exact Subtype.mk_lt_mk.2 (neg_lt_neg (log_lt_log x.2.1 (Subtype.mk_lt_mk.1 hxy)))
  · intro x hx y hy hxy
    exact strictMonoOn_div_oscDenom (neg_pos.2 (log_neg hy.1 hy.2))
      (neg_pos.2 (log_neg hx.1 hx.2)) (neg_lt_neg (log_lt_log hx.1 hxy))
  · exact hneglog.div
      (continuousOn_oscDenom.comp hneglog fun r hr ↦ neg_pos.2 (log_neg hr.1 hr.2))
      fun r hr ↦ (by linarith [oscDenom_gt_one (neg_pos.2 (log_neg hr.1 hr.2))])
  · intro x hx y hy hxy
    dsimp only [h]
    linarith [log_lt_log hx.1 hxy]
  · exact (continuousOn_const.mul hneglog).add continuousOn_const
  · rw [tendsto_atTop]
    intro b
    filter_upwards [tendsto_atBot.1 tendsto_log_nhdsGT_zero (-((b - 1) / 2))] with r hr
    dsimp only [h]; linarith
  · intro r hr
    have ht : 0 < -log r := neg_pos.2 (log_neg hr.1 hr.2)
    exact ⟨div_pos ht (by linarith [oscDenom_gt_one ht]), by dsimp only [h]; linarith⟩
  · intro r
    have ht : 0 < -log r.1 := neg_pos.2 (log_neg r.2.1 r.2.2)
    refine ⟨div_lt_self ht (oscDenom_gt_one ht), ?_⟩
    change -log r.1 < 2 * (-log r.1) + 1; linarith
  · intro r
    dsimp only
    set t := -log r.1
    have ht : 0 < t := neg_pos.2 (log_neg r.2.1 r.2.2)
    have hs_eq : (negLogHomeomorph.symm ⟨(negLogHomeomorph r : ℝ) / C,
        div_pos (negLogHomeomorph r).2 hC0⟩ : ℝ) = exp (-(t / C)) := rfl
    have hlogs : -log (exp (-(t / C))) = t / C := by rw [log_exp, neg_neg]
    refine ⟨?_, ?_⟩
    · have hsin_eq : sin (log (t / C)) = sin (log t) := by
        have hlog_div : log (t / C) = log t - 2 * π := by
          dsimp only [C]; rw [log_div ht.ne' (exp_pos _).ne', log_exp]
        rw [hlog_div, sin_sub_two_pi]
      have hfrac_lt : 1 / (1 + t) < 1 / (1 + t / C) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith [div_lt_self ht hC])
      have hden_lt : oscDenom t < oscDenom (t / C) := by unfold oscDenom; rw [hsin_eq]; linarith
      have hgs : g (exp (-(t / C))) = (t / C) / oscDenom (t / C) := by dsimp only [g]; rw [hlogs]
      rw [hs_eq, hgs]; change C * ((t / C) / oscDenom (t / C)) < t / oscDenom t
      have hden_t : 0 < oscDenom t := by linarith [oscDenom_gt_one ht]
      have hden_s : 0 < oscDenom (t / C) := by linarith [oscDenom_gt_one (div_pos ht hC0)]
      rw [show C * ((t / C) / oscDenom (t / C)) = t / oscDenom (t / C) by
        field_simp [hC0.ne', hden_s.ne']]
      exact div_lt_div_of_pos_left ht hden_t hden_lt
    · have hhs : h (exp (-(t / C))) = 2 * (t / C) + 1 := by dsimp only [h]; rw [hlogs]
      rw [hs_eq, hhs]; change 2 * t + 1 < C * (2 * (t / C) + 1)
      have hmul : C * (2 * (t / C) + 1) = 2 * t + C := by field_simp [hC0.ne']
      linarith
  · intro hmono
    set t₁ : ℝ := exp (3 * π / 2)
    set t₂ : ℝ := exp (5 * π / 2)
    have ht₁ : 0 < t₁ := exp_pos _
    have ht₂ : 0 < t₂ := exp_pos _
    set r₁ : ℝ := exp (-t₁)
    set r₂ : ℝ := exp (-t₂)
    have hr₁ : r₁ ∈ Ioo (0 : ℝ) 1 := ⟨exp_pos _, exp_lt_one_iff.2 (neg_lt_zero.2 ht₁)⟩
    have hr₂ : r₂ ∈ Ioo (0 : ℝ) 1 := ⟨exp_pos _, exp_lt_one_iff.2 (neg_lt_zero.2 ht₂)⟩
    have hr₂_lt_r₁ : r₂ < r₁ :=
      exp_lt_exp.2 (neg_lt_neg (exp_lt_exp.2 (by linarith [pi_pos])))
    have hratio : ∀ r ∈ Ioo (0 : ℝ) 1,
        (if hr : r ∈ Ioo (0 : ℝ) 1 then (negLogHomeomorph ⟨r, hr⟩ : ℝ) else 0) / g r =
          oscDenom (-log r) := by
      intro r hr
      simp only [hr, ↓reduceDIte]
      have ht : 0 < -log r := neg_pos.2 (log_neg hr.1 hr.2)
      have hden_ne : oscDenom (-log r) ≠ 0 := by linarith [oscDenom_gt_one ht]
      change (-log r) / ((-log r) / oscDenom (-log r)) = oscDenom (-log r)
      field_simp [ht.ne', hden_ne, (log_neg hr.1 hr.2).ne]
    have hlt := hmono hr₂ hr₁ hr₂_lt_r₁
    dsimp only at hlt
    rw [hratio r₂ hr₂, hratio r₁ hr₁, show -log r₁ = t₁ by simp [r₁],
      show -log r₂ = t₂ by simp [r₂]] at hlt
    have hden₁ : oscDenom t₁ = 3 / 2 + 1 / (1 + t₁) := by
      unfold oscDenom
      rw [show log t₁ = 3 * π / 2 from log_exp _,
        show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]; ring
    have hden₂ : oscDenom t₂ = 5 / 2 + 1 / (1 + t₂) := by
      unfold oscDenom
      rw [show log t₂ = 5 * π / 2 from log_exp _,
        show 5 * π / 2 = π / 2 + 2 * π by ring, sin_add_two_pi, sin_pi_div_two]; ring
    have hterm₁ : 1 / (1 + t₁) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hterm₂ : 0 < 1 / (1 + t₂) := by positivity
    rw [hden₁, hden₂] at hlt
    dsimp only [t₁, t₂] at *
    linarith [hterm₁, hterm₂]

/-! ### Refined bounds via $u_1$ and $v_2$: Lemma 2.14 and Remark 2.15 -/

private lemma lowerBoundU1_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < lowerBoundU1 r := by
  have hb1 := grotzschMu_bounds_one hr
  have hb2 := grotzschMu_bounds_two hr
  have hu4_pos : 0 < lowerBoundU4 r := by
    change 0 < log (1 / r)
    exact log_pos (one_lt_div hr.1 |>.2 hr.2)
  linarith

private lemma strictAntiOn_lowerBoundU1 : StrictAntiOn lowerBoundU1 (Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hx' := compl_mem_Ioo_of_mem_Ioo hx
  have hy' := compl_mem_Ioo_of_mem_Ioo hy
  have hc_lt : √(1 - y ^ 2) < √(1 - x ^ 2) :=
    sqrt_lt_sqrt (by nlinarith [hy.1, hy.2]) (by nlinarith [hx.1, hy.1])
  have hw_lt : √(1 - y ^ 2) ^ ((1 : ℝ) / 4) < √(1 - x ^ 2) ^ ((1 : ℝ) / 4) :=
    rpow_lt_rpow hy'.1.le hc_lt (by norm_num)
  have hwx : √(1 - x ^ 2) ^ ((1 : ℝ) / 4) ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [rpow_pos_of_pos hx'.1 ((1 : ℝ) / 4)],
      rpow_lt_one hx'.1.le hx'.2 (by norm_num)⟩
  have hwy : √(1 - y ^ 2) ^ ((1 : ℝ) / 4) ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [rpow_pos_of_pos hy'.1 ((1 : ℝ) / 4)],
      rpow_lt_one hy'.1.le hy'.2 (by norm_num)⟩
  change artanh (√(1 - y ^ 2) ^ ((1 : ℝ) / 4)) < artanh (√(1 - x ^ 2) ^ ((1 : ℝ) / 4))
  rw [artanh_eq_half_log ⟨hwy.1.le, hwy.2.le⟩, artanh_eq_half_log ⟨hwx.1.le, hwx.2.le⟩]
  have hwy1 : 0 < 1 + √(1 - y ^ 2) ^ ((1 : ℝ) / 4) := by linarith [hwy.1]
  have hwy2 : 0 < 1 - √(1 - y ^ 2) ^ ((1 : ℝ) / 4) := by linarith [hwy.2]
  have hwx2 : 0 < 1 - √(1 - x ^ 2) ^ ((1 : ℝ) / 4) := by linarith [hwx.2]
  refine mul_lt_mul_of_pos_left (log_lt_log (div_pos hwy1 hwy2) ?_) (by norm_num)
  rw [div_lt_div_iff₀ hwy2 hwx2]
  nlinarith

private lemma strictAntiOn_upperBoundV2 : StrictAntiOn upperBoundV2 (Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hx' := compl_mem_Ioo_of_mem_Ioo hx
  have hy' := compl_mem_Ioo_of_mem_Ioo hy
  have hc_lt : √(1 - y ^ 2) < √(1 - x ^ 2) :=
    sqrt_lt_sqrt (by nlinarith [hy.1, hy.2]) (by nlinarith [hx.1, hy.1])
  change log (2 * (1 + √(1 - y ^ 2)) / y) < log (2 * (1 + √(1 - x ^ 2)) / x)
  refine log_lt_log (div_pos (by linarith [hy'.1]) hy.1) ?_
  rw [div_lt_div_iff₀ hy.1 hx.1]
  nlinarith [hx.1, hy.1, hx'.1, hy'.1]

private lemma upperBoundV2Inv_of_le_log_two {y : ℝ} (hy : y ≤ log 2) :
    upperBoundV2Inv y = 1 := by
  change 4 * exp (max y (log 2)) / (4 + exp (2 * max y (log 2))) = 1
  rw [max_eq_right hy, two_mul, exp_add, exp_log zero_lt_two]
  norm_num

/-- Lemma 2.14: $u_1^{-1}(u_1(r) / K) < \varphi_K(r) < v_2^{-1}(v_2(r) / K)$ for all $K > 1$ and
$r \in (0, 1)$. -/
theorem herschPflugerPhi_bounds_u1_v2 {K r : ℝ} (hK : 1 < K) (hr : r ∈ Ioo (0 : ℝ) 1) :
    lowerBoundU1Inv (lowerBoundU1 r / K) < herschPflugerPhi K r ∧
      herschPflugerPhi K r < upperBoundV2Inv (upperBoundV2 r / K) := by
  have hK0 : 0 < K := by linarith
  set s := herschPflugerPhi K r
  have hs : s ∈ Ioo (0 : ℝ) 1 := herschPflugerPhi_mem_Ioo hK0 hr
  have hmu_s : grotzschMu s = grotzschMu r / K := by
    dsimp only [s]
    rw [herschPflugerPhi_of_mem_Ioo hr, grotzschMu_grotzschMuInv (div_pos (grotzschMu_pos hr) hK0)]
  have hr_lt_s : r < s := by
    have hlt_mu : grotzschMu s < grotzschMu r := hmu_s ▸ div_lt_self (grotzschMu_pos hr) hK
    by_contra hle; push Not at hle
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq] at hlt_mu; exact lt_irrefl _ hlt_mu
    · linarith [strictAntiOn_grotzschMu hs hr hlt]
  refine ⟨?_, ?_⟩
  · have hu1_mono := strictMonoOn_grotzschMu_div_lowerBoundU1 hr hs hr_lt_s
    dsimp only at hu1_mono
    rw [hmu_s] at hu1_mono
    have hu1r : 0 < lowerBoundU1 r := lowerBoundU1_pos hr
    have hu1s : 0 < lowerBoundU1 s := lowerBoundU1_pos hs
    have hu1_lt : lowerBoundU1 s < lowerBoundU1 r / K := by
      rw [div_lt_div_iff₀ hu1r hu1s] at hu1_mono
      have hmul : grotzschMu r * lowerBoundU1 s < grotzschMu r * (lowerBoundU1 r / K) := by
        linarith [show (grotzschMu r / K) * lowerBoundU1 r = grotzschMu r * (lowerBoundU1 r / K)
          by ring]
      exact lt_of_mul_lt_mul_left hmul (grotzschMu_pos hr).le
    have hy_pos : 0 < lowerBoundU1 r / K := div_pos hu1r hK0
    set w := lowerBoundU1Inv (lowerBoundU1 r / K)
    have hw_mem : w ∈ Ioo (0 : ℝ) 1 := lowerBoundU1Inv_mem_Ioo hy_pos
    have hw_eq : lowerBoundU1 w = lowerBoundU1 r / K := lowerBoundU1_lowerBoundU1Inv hy_pos
    rw [← hw_eq] at hu1_lt
    by_contra hle; push Not at hle
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq] at hu1_lt; exact lt_irrefl _ hu1_lt
    · linarith [strictAntiOn_lowerBoundU1 hs hw_mem hlt]
  · have hv2_mono := strictMonoOn_upperBoundV2_div_grotzschMu hr hs hr_lt_s
    dsimp only at hv2_mono
    rw [hmu_s] at hv2_mono
    have hmur : 0 < grotzschMu r := grotzschMu_pos hr
    have hmus : 0 < grotzschMu s := grotzschMu_pos hs
    have hv2_lt : upperBoundV2 r / K < upperBoundV2 s := by
      rw [div_lt_div_iff₀ hmur (div_pos hmur hK0)] at hv2_mono
      have hmul : grotzschMu r * (upperBoundV2 r / K) < grotzschMu r * upperBoundV2 s := by
        linarith [show upperBoundV2 r * (grotzschMu r / K) = grotzschMu r * (upperBoundV2 r / K)
          by ring]
      exact lt_of_mul_lt_mul_left hmul hmur.le
    rcases le_or_gt (upperBoundV2 r / K) (log 2) with hle | hgt
    · rw [upperBoundV2Inv_of_le_log_two hle]
      exact hs.2
    · set w := upperBoundV2Inv (upperBoundV2 r / K)
      have hw_mem : w ∈ Ioo (0 : ℝ) 1 := upperBoundV2Inv_mem_Ioo hgt
      have hw_eq : upperBoundV2 w = upperBoundV2 r / K := upperBoundV2_upperBoundV2Inv hgt
      rw [← hw_eq] at hv2_lt
      by_contra hle; push Not at hle
      rcases hle.eq_or_lt with heq | hlt
      · rw [heq] at hv2_lt; exact lt_irrefl _ hv2_lt
      · linarith [strictAntiOn_upperBoundV2 hw_mem hs hlt]

/-- Sharpness of the lower bound in Lemma 2.14: $u_1^{-1}(u_1(r) / K) \to r$ as $K \to 1^+$
for every $r \in (0, 1)$. -/
theorem tendsto_lowerBoundU1Inv_div_nhdsGT_one {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun K : ℝ ↦ lowerBoundU1Inv (lowerBoundU1 r / K)) (𝓝[>] 1) (𝓝 r) := by
  have hu1_pos : 0 < lowerBoundU1 r := lowerBoundU1_pos hr
  have hinv_eq : lowerBoundU1Inv (lowerBoundU1 r) = r :=
    strictAntiOn_lowerBoundU1.injOn (lowerBoundU1Inv_mem_Ioo hu1_pos) hr
      (lowerBoundU1_lowerBoundU1Inv hu1_pos)
  have hcont : Continuous lowerBoundU1Inv := by
    have heq : lowerBoundU1Inv =
        fun y : ℝ ↦ √(1 - ((exp y - exp (-y)) / (exp y + exp (-y))) ^ 8) := by
      ext y
      change √(1 - tanh y ^ 8) = _
      rw [Real.tanh_eq]
    rw [heq]
    have hnum : Continuous fun y : ℝ ↦ exp y - exp (-y) :=
      continuous_exp.sub (continuous_exp.comp continuous_neg)
    have hden : Continuous fun y : ℝ ↦ exp y + exp (-y) :=
      continuous_exp.add (continuous_exp.comp continuous_neg)
    have hden_ne : ∀ y : ℝ, exp y + exp (-y) ≠ 0 := fun y ↦
      (add_pos (exp_pos y) (exp_pos (-y))).ne'
    exact (continuous_const.sub ((hnum.div hden hden_ne).pow 8)).sqrt
  have hlim_div : Tendsto (fun K : ℝ ↦ lowerBoundU1 r / K) (𝓝[>] 1) (𝓝 (lowerBoundU1 r)) := by
    have h : Tendsto (fun K : ℝ ↦ lowerBoundU1 r / K) (𝓝 1) (𝓝 (lowerBoundU1 r / 1)) :=
      tendsto_const_nhds.div tendsto_id one_ne_zero
    rw [div_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hcomp : Tendsto (fun K : ℝ ↦ lowerBoundU1Inv (lowerBoundU1 r / K))
      (𝓝[>] 1) (𝓝 (lowerBoundU1Inv (lowerBoundU1 r))) :=
    (hcont.tendsto (lowerBoundU1 r)).comp hlim_div
  rwa [hinv_eq] at hcomp

private lemma hasDerivAt_artanh_of_Ioo {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt artanh (1 / (1 - x ^ 2)) x := by
  have h1mx : 0 < 1 - x := by linarith [hx.2]
  have h1px : 0 < 1 + x := by linarith [hx.1]
  have h1x2 : 0 < 1 - x ^ 2 := by nlinarith
  have hpos : 0 < (1 + x) / (1 - x) := div_pos h1px h1mx
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t) / (1 - t))
      ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) x :=
    ((hasDerivAt_id' x).const_add 1).div ((hasDerivAt_id' x).const_sub 1) h1mx.ne'
  have h2 : HasDerivAt (fun t : ℝ ↦ √((1 + t) / (1 - t)))
      (((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) * ((1 : ℝ) / 2) *
        ((1 + x) / (1 - x)) ^ ((1 : ℝ) / 2 - 1)) x := by
    simp_rw [sqrt_eq_rpow]
    exact h1.rpow_const (Or.inl hpos.ne')
  have h3 := HasDerivAt.log h2 (sqrt_pos.2 hpos).ne'
  refine h3.congr_deriv ?_
  have hsq : √((1 + x) / (1 - x)) ^ 2 = (1 + x) / (1 - x) := sq_sqrt hpos.le
  have hpow_half : ((1 + x) / (1 - x)) ^ ((1 : ℝ) / 2 - 1) =
      (√((1 + x) / (1 - x)))⁻¹ := by
    rw [show (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) by norm_num, rpow_neg hpos.le, ← sqrt_eq_rpow]
  rw [hpow_half]
  field_simp [h1mx.ne', h1px.ne', (sqrt_pos.2 hpos).ne']
  rw [hsq]
  field_simp [h1mx.ne', h1x2.ne']
  ring

private lemma strictMonoOn_lowerBoundU1_div_log_inv :
    StrictMonoOn (fun r : ℝ ↦ lowerBoundU1 r / log (1 / r)) (Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  set a := x / 2
  have ha0 : 0 < a := half_pos hx0
  have ha1 : a < 1 := by dsimp only [a]; linarith
  have hx_mem : x ∈ Ioo a 1 := ⟨by dsimp only [a]; linarith, hx1⟩
  have hy_mem : y ∈ Ioo a 1 := ⟨by dsimp only [a]; linarith, hy1⟩
  let f : ℝ → ℝ := fun r ↦ if r < 1 then artanh ((1 - r ^ 2) ^ ((1 : ℝ) / 8)) else 0
  let g : ℝ → ℝ := fun r ↦ if r < 1 then log (1 / r) else 0
  have hnhds : 𝓝[Ico a 1] (1 : ℝ) ≤ 𝓝[<] 1 := by
    rw [nhdsWithin_le_iff]
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ht.2
  have hinner_cont : Continuous fun r : ℝ ↦ (1 - r ^ 2) ^ ((1 : ℝ) / 8) :=
    (continuous_const.sub (continuous_id.pow 2)).rpow_const fun _ ↦ Or.inr (by norm_num)
  have hfc : ContinuousOn f (Icc a 1) := by
    intro r hr
    rcases hr.2.eq_or_lt with rfl | hr1
    · rw [← insert_right_Ico ha1.le, continuousWithinAt_insert_self, ContinuousWithinAt]
      have hf1 : f 1 = 0 := by simp [f]
      have hlim0 : Tendsto (fun t : ℝ ↦ artanh ((1 - t ^ 2) ^ ((1 : ℝ) / 8))) (𝓝[<] 1) (𝓝 0) := by
        have hc0 : ContinuousAt artanh ((1 - (1 : ℝ) ^ 2) ^ ((1 : ℝ) / 8)) := by
          have h0 : (1 - (1 : ℝ) ^ 2) ^ ((1 : ℝ) / 8) = 0 := by norm_num
          rw [h0]
          exact (hasDerivAt_artanh_of_Ioo ⟨by norm_num, by norm_num⟩).continuousAt
        have hcomp : Tendsto (fun t : ℝ ↦ artanh ((1 - t ^ 2) ^ ((1 : ℝ) / 8)))
            (𝓝[<] 1) (𝓝 (artanh ((1 - (1 : ℝ) ^ 2) ^ ((1 : ℝ) / 8)))) :=
          (ContinuousAt.comp (g := artanh)
            (f := fun t : ℝ ↦ (1 - t ^ 2) ^ ((1 : ℝ) / 8))
            hc0 (hinner_cont.continuousAt (x := 1))).tendsto.mono_left nhdsWithin_le_nhds
        simpa using hcomp
      rw [hf1]
      refine (hlim0.congr' ?_).mono_left hnhds
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
      simp [f, ht]
    · have hopen : Ioo (a / 2) 1 ∈ 𝓝 r := isOpen_Ioo.mem_nhds ⟨by linarith [hr.1], hr1⟩
      have hr0 : 0 < r := ha0.trans_le hr.1
      have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
      have hw_mem : (1 - r ^ 2) ^ ((1 : ℝ) / 8) ∈ Ioo (-1 : ℝ) 1 :=
        ⟨by linarith [rpow_pos_of_pos h1r2 ((1 : ℝ) / 8)],
          rpow_lt_one h1r2.le (by nlinarith) (by norm_num)⟩
      have hcat : ContinuousAt (fun t : ℝ ↦ artanh ((1 - t ^ 2) ^ ((1 : ℝ) / 8))) r :=
        ContinuousAt.comp (g := artanh) (f := fun t : ℝ ↦ (1 - t ^ 2) ^ ((1 : ℝ) / 8))
          (hasDerivAt_artanh_of_Ioo hw_mem).continuousAt (hinner_cont.continuousAt (x := r))
      exact (hcat.congr (by filter_upwards [hopen] with t ht; simp [f, ht.2])).continuousWithinAt
  have hgc : ContinuousOn g (Icc a 1) := by
    intro r hr
    rcases hr.2.eq_or_lt with rfl | hr1
    · rw [← insert_right_Ico ha1.le, continuousWithinAt_insert_self, ContinuousWithinAt]
      have hg1 : g 1 = 0 := by simp [g]
      have hlim0 : Tendsto (fun t : ℝ ↦ log (1 / t)) (𝓝[<] 1) (𝓝 0) := by
        have hc : ContinuousAt (fun t : ℝ ↦ log (1 / t)) 1 :=
          (continuousAt_const.div continuousAt_id one_ne_zero).log (by norm_num)
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      rw [hg1]
      refine (hlim0.congr' ?_).mono_left hnhds
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
      simp [g, ht]
    · have hopen : Ioo (a / 2) 1 ∈ 𝓝 r := isOpen_Ioo.mem_nhds ⟨by linarith [hr.1], hr1⟩
      have hr_pos : 0 < r := ha0.trans_le hr.1
      have hcat : ContinuousAt (fun t : ℝ ↦ log (1 / t)) r :=
        (continuousAt_const.div continuousAt_id hr_pos.ne').log (div_pos zero_lt_one hr_pos).ne'
      exact (hcat.congr (by filter_upwards [hopen] with t ht; simp [g, ht.2])).continuousWithinAt
  have hf_deriv : ∀ r ∈ Ioo a 1,
      HasDerivAt f
        ((1 / (1 - ((1 - r ^ 2) ^ ((1 : ℝ) / 8)) ^ 2)) *
          (((1 : ℝ) / 8) * (1 - r ^ 2) ^ ((1 : ℝ) / 8 - 1) * (-(2 * r)))) r := by
    intro r hr
    have hr0 : 0 < r := ha0.trans hr.1
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [hr.2]
    have hw_mem : (1 - r ^ 2) ^ ((1 : ℝ) / 8) ∈ Ioo (-1 : ℝ) 1 :=
      ⟨by linarith [rpow_pos_of_pos h1r2 ((1 : ℝ) / 8)],
        rpow_lt_one h1r2.le (by nlinarith) (by norm_num)⟩
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * r)) r := by
      simpa using ((hasDerivAt_id' r).pow 2).const_sub 1
    have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ ((1 : ℝ) / 8))
        (((1 : ℝ) / 8) * (1 - r ^ 2) ^ ((1 : ℝ) / 8 - 1) * (-(2 * r))) r := by
      convert hd1.rpow_const (Or.inl h1r2.ne') using 1
      ring
    have hd3 := (hasDerivAt_artanh_of_Ioo hw_mem).comp r hd2
    exact hd3.congr_of_eventuallyEq
      (by filter_upwards [isOpen_Ioo.mem_nhds ⟨hr0, hr.2⟩] with t ht; simp [f, ht.2])
  have hg_deriv : ∀ r ∈ Ioo a 1, HasDerivAt g (-(1 / r)) r := by
    intro r hr
    have hr_pos : 0 < r := ha0.trans hr.1
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 / t) ((0 * r - 1 * 1) / r ^ 2) r :=
      (hasDerivAt_const r 1).div (hasDerivAt_id' r) hr_pos.ne'
    have hd2 : HasDerivAt (fun t : ℝ ↦ log (1 / t)) (-(1 / r)) r := by
      refine (hd1.log (div_pos zero_lt_one hr_pos).ne').congr_deriv ?_
      field_simp [hr_pos.ne']
      ring
    exact hd2.congr_of_eventuallyEq
      (by filter_upwards [isOpen_Ioo.mem_nhds ⟨hr_pos, hr.2⟩] with t ht; simp [g, ht.2])
  have hfd : DifferentiableOn ℝ f (Ioo a 1) := fun r hr ↦
    (hf_deriv r hr).differentiableAt.differentiableWithinAt
  have hgd : DifferentiableOn ℝ g (Ioo a 1) := fun r hr ↦
    (hg_deriv r hr).differentiableAt.differentiableWithinAt
  have hg' : ∀ r ∈ Ioo a 1, deriv g r ≠ 0 := fun r hr ↦ by
    rw [(hg_deriv r hr).deriv]
    exact neg_ne_zero.2 (div_ne_zero one_ne_zero (ha0.trans hr.1).ne')
  have hratio_eq : ∀ r ∈ Ioo a 1,
      let w := (1 - r ^ 2) ^ ((1 : ℝ) / 8)
      deriv f r / deriv g r = (1 + w ^ 2 + w ^ 4 + w ^ 6) / (4 * w ^ 7) := by
    intro r hr
    dsimp only
    set w := (1 - r ^ 2) ^ ((1 : ℝ) / 8)
    have hr0 : 0 < r := ha0.trans hr.1
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [hr.2]
    have hw0 : 0 < w := rpow_pos_of_pos h1r2 _
    have hw1 : w < 1 := rpow_lt_one h1r2.le (by nlinarith) (by norm_num)
    have hw8 : w ^ 8 = 1 - r ^ 2 := by
      dsimp only [w]
      rw [← rpow_natCast, ← rpow_mul h1r2.le]
      norm_num [rpow_one]
    have h1w2 : 1 - w ^ 2 ≠ 0 := by nlinarith
    have hpow_rel : (1 - r ^ 2) ^ ((1 : ℝ) / 8 - 1) = w⁻¹ ^ 7 := by
      have hexp : (1 : ℝ) / 8 - 1 = ((1 : ℝ) / 8) * (-7 : ℤ) := by norm_num
      rw [hexp, rpow_mul h1r2.le, rpow_intCast, zpow_neg, inv_pow]
      rfl
    rw [(hf_deriv r hr).deriv, (hg_deriv r hr).deriv]
    change (1 / (1 - w ^ 2)) * ((1 / 8) * (1 - r ^ 2) ^ ((1 : ℝ) / 8 - 1) * (-(2 * r))) /
      -(1 / r) = (1 + w ^ 2 + w ^ 4 + w ^ 6) / (4 * w ^ 7)
    rw [hpow_rel]
    have hr2 : r ^ 2 = (1 - w ^ 2) * (1 + w ^ 2 + w ^ 4 + w ^ 6) := by
      linarith [hw8, show 1 - w ^ 8 = (1 - w ^ 2) * (1 + w ^ 2 + w ^ 4 + w ^ 6) by ring]
    field_simp [hr0.ne', hw0.ne', h1w2]
    rw [hr2]
    ring
  have hratio_mono : StrictMonoOn (fun r : ℝ ↦ deriv f r / deriv g r) (Ioo a 1) := by
    intro u hu v hv huv
    dsimp only
    rw [hratio_eq u hu, hratio_eq v hv]
    have hu_mem : u ∈ Ioo (0 : ℝ) 1 := ⟨ha0.trans hu.1, hu.2⟩
    have hv_mem : v ∈ Ioo (0 : ℝ) 1 := ⟨ha0.trans hv.1, hv.2⟩
    set wu := (1 - u ^ 2) ^ ((1 : ℝ) / 8)
    set wv := (1 - v ^ 2) ^ ((1 : ℝ) / 8)
    have hwu0 : 0 < wu := rpow_pos_of_pos (by nlinarith [hu_mem.1, hu_mem.2]) _
    have hwv0 : 0 < wv := rpow_pos_of_pos (by nlinarith [hv_mem.1, hv_mem.2]) _
    have hwv_lt_wu : wv < wu :=
      rpow_lt_rpow (by nlinarith [hv_mem.1, hv_mem.2]) (by nlinarith [hu_mem.1, hv_mem.1])
        (by norm_num)
    have heq_w : ∀ w : ℝ, w ≠ 0 →
        (1 + w ^ 2 + w ^ 4 + w ^ 6) / (4 * w ^ 7) =
          (w⁻¹ ^ 7 + w⁻¹ ^ 5 + w⁻¹ ^ 3 + w⁻¹) / 4 := by
      intro w hw
      field_simp [hw]
    rw [heq_w wu hwu0.ne', heq_w wv hwv0.ne']
    have hinv_lt : wu⁻¹ < wv⁻¹ := inv_strictAnti₀ hwv0 hwv_lt_wu
    have h1 : wu⁻¹ ^ 7 < wv⁻¹ ^ 7 := pow_lt_pow_left₀ hinv_lt (inv_nonneg.2 hwu0.le) (by norm_num)
    have h3 : wu⁻¹ ^ 5 < wv⁻¹ ^ 5 := pow_lt_pow_left₀ hinv_lt (inv_nonneg.2 hwu0.le) (by norm_num)
    have h5 : wu⁻¹ ^ 3 < wv⁻¹ ^ 3 := pow_lt_pow_left₀ hinv_lt (inv_nonneg.2 hwu0.le) (by norm_num)
    linarith
  have hmain := PaperLib.Real.strictMonoOn_div_of_deriv_div_right hfc hgc hfd hgd hg'
    (by simp [f]) (by simp [g]) hratio_mono hx_mem hy_mem hxy
  dsimp only [f, g] at hmain
  simp only [hx1, hy1, ↓reduceIte] at hmain
  have hu1_eq : ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      lowerBoundU1 r = artanh ((1 - r ^ 2) ^ ((1 : ℝ) / 8)) := by
    intro r hr0 hr1
    change artanh (√(1 - r ^ 2) ^ ((1 : ℝ) / 4)) = artanh ((1 - r ^ 2) ^ ((1 : ℝ) / 8))
    rw [sqrt_eq_rpow, ← rpow_mul (by nlinarith)]
    norm_num
  dsimp only
  rw [hu1_eq x hx0.le hx1.le, hu1_eq y hy0.le hy1.le]
  exact hmain

private lemma weighted_rpow_sum_gt {t a : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Ioo (0 : ℝ) 1) :
    (2 : ℝ) ^ t < 4 ^ (1 - t) * a ^ t + (2 - a) ^ t := by
  let ψ : ℝ → ℝ := fun x ↦ 4 ^ (1 - t) * x ^ t + (2 - x) ^ t
  have hmono : StrictMonoOn ψ (Icc (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1) ?_ ?_
    · refine ((continuousOn_const.mul (continuousOn_id.rpow_const fun x _ ↦
        Or.inr ht.1.le))).add ?_
      exact (continuous_const.sub continuous_id).continuousOn.rpow_const fun x _ ↦
        Or.inr ht.1.le
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := hx.1
      have h2x : 0 < 2 - x := by linarith [hx.2]
      have hd1 : HasDerivAt (fun z : ℝ ↦ 4 ^ (1 - t) * z ^ t)
          (4 ^ (1 - t) * (t * x ^ (t - 1))) x := by
        convert ((hasDerivAt_id' x).rpow_const (Or.inl hx0.ne')).const_mul (4 ^ (1 - t)) using 1
        ring
      have hd2 : HasDerivAt (fun z : ℝ ↦ (2 - z) ^ t) (t * (2 - x) ^ (t - 1) * (-1)) x := by
        convert (((hasDerivAt_id' x).const_sub 2).rpow_const (Or.inl h2x.ne')) using 1
        ring
      change 0 < deriv ((fun z : ℝ ↦ 4 ^ (1 - t) * z ^ t) + (fun z : ℝ ↦ (2 - z) ^ t)) x
      rw [(hd1.add hd2).deriv]
      have h4_gt : (1 : ℝ) < 4 ^ (1 - t) :=
        one_lt_rpow (by norm_num) (sub_pos.2 ht.2)
      have hpow_gt : (2 - x) ^ (t - 1) < x ^ (t - 1) :=
        rpow_lt_rpow_of_neg hx0 (by linarith [hx.2]) (sub_neg.2 ht.2)
      have hmul_gt : (2 - x) ^ (t - 1) < 4 ^ (1 - t) * x ^ (t - 1) := by
        simpa only [one_mul] using mul_lt_mul'' h4_gt hpow_gt zero_le_one (rpow_nonneg h2x.le _)
      have heq : 4 ^ (1 - t) * (t * x ^ (t - 1)) + t * (2 - x) ^ (t - 1) * (-1) =
          t * (4 ^ (1 - t) * x ^ (t - 1) - (2 - x) ^ (t - 1)) := by ring
      rw [heq]
      exact mul_pos ht.1 (by linarith)
  have hlt := hmono (left_mem_Icc.2 zero_le_one) ⟨ha.1.le, ha.2.le⟩ ha.1
  have h0 : ψ 0 = (2 : ℝ) ^ t := by
    dsimp only [ψ]
    rw [zero_rpow ht.1.ne', mul_zero, zero_add, sub_zero]
  linarith

/-- Remark 2.15: the bounds of Lemma 2.14 strictly refine the classical distortion inequality
`\eqref{esti varphi}`:
$r^{1/K} < u_1^{-1}(u_1(r) / K) < \varphi_K(r) < v_2^{-1}(v_2(r) / K) < 4^{1 - 1/K} r^{1/K}$
for all $K > 1$ and $r \in (0, 1)$. -/
theorem rpow_lt_u1Inv_lt_phi_lt_v2Inv_lt {K r : ℝ} (hK : 1 < K) (hr : r ∈ Ioo (0 : ℝ) 1) :
    r ^ (1 / K) < lowerBoundU1Inv (lowerBoundU1 r / K) ∧
      lowerBoundU1Inv (lowerBoundU1 r / K) < herschPflugerPhi K r ∧
      herschPflugerPhi K r < upperBoundV2Inv (upperBoundV2 r / K) ∧
      upperBoundV2Inv (upperBoundV2 r / K) < 4 ^ (1 - 1 / K) * r ^ (1 / K) := by
  obtain ⟨hmid1, hmid2⟩ := herschPflugerPhi_bounds_u1_v2 hK hr
  have hK0 : 0 < K := by linarith
  set t : ℝ := 1 / K
  have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨one_div_pos.2 hK0, (div_lt_one hK0).2 hK⟩
  refine ⟨?_, hmid1, hmid2, ?_⟩
  · set rt := r ^ (1 / K)
    have hrt : rt ∈ Ioo (0 : ℝ) 1 := ⟨rpow_pos_of_pos hr.1 _, rpow_lt_one hr.1.le hr.2 ht.1⟩
    have hr_lt_rt : r < rt := by
      simpa only [rpow_one] using rpow_lt_rpow_of_exponent_gt hr.1 hr.2 ht.2
    have hmono := strictMonoOn_lowerBoundU1_div_log_inv hr hrt hr_lt_rt
    dsimp only at hmono
    have hlogr : 0 < log (1 / r) := log_pos (one_lt_div hr.1 |>.2 hr.2)
    have hlogrt : log (1 / rt) = (1 / K) * log (1 / r) := by
      dsimp only [rt]
      rw [show (1 : ℝ) / (r ^ (1 / K)) = (r ^ (1 / K))⁻¹ from one_div _, log_inv,
        log_rpow hr.1, show (1 : ℝ) / r = r⁻¹ from one_div r, log_inv]
      ring
    rw [hlogrt] at hmono
    have hu1_lt : lowerBoundU1 r / K < lowerBoundU1 rt := by
      rw [div_lt_div_iff₀ hlogr (mul_pos ht.1 hlogr)] at hmono
      have hmul : log (1 / r) * (lowerBoundU1 r / K) < log (1 / r) * lowerBoundU1 rt := by
        linarith [show lowerBoundU1 r * ((1 / K) * log (1 / r)) =
          log (1 / r) * (lowerBoundU1 r / K) by ring]
      exact lt_of_mul_lt_mul_left hmul hlogr.le
    have hy_pos : 0 < lowerBoundU1 r / K := div_pos (lowerBoundU1_pos hr) hK0
    set w := lowerBoundU1Inv (lowerBoundU1 r / K)
    have hw_mem : w ∈ Ioo (0 : ℝ) 1 := lowerBoundU1Inv_mem_Ioo hy_pos
    have hw_eq : lowerBoundU1 w = lowerBoundU1 r / K := lowerBoundU1_lowerBoundU1Inv hy_pos
    rw [← hw_eq] at hu1_lt
    by_contra hle; push Not at hle
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq] at hu1_lt; exact lt_irrefl _ hu1_lt
    · linarith [strictAntiOn_lowerBoundU1 hw_mem hrt hlt]
  · set r' := √(1 - r ^ 2)
    have hr' : r' ∈ Ioo (0 : ℝ) 1 := compl_mem_Ioo_of_mem_Ioo hr
    have hA_gt2 : 2 < 2 * (1 + r') / r := by
      rw [lt_div_iff₀ hr.1]
      linarith [hr.2, hr'.1]
    have hv2_eq : upperBoundV2 r / K = log ((2 * (1 + r') / r) ^ t) := by
      change log (2 * (1 + r') / r) / K = _
      rw [log_rpow (by positivity)]
      dsimp only [t]
      ring
    set E := exp (max (upperBoundV2 r / K) (log 2))
    have hE_pos : 0 < E := exp_pos _
    have hinv_eq : upperBoundV2Inv (upperBoundV2 r / K) = 4 * E / (4 + E ^ 2) := by
      change 4 * exp (max (upperBoundV2 r / K) (log 2)) /
        (4 + exp (2 * max (upperBoundV2 r / K) (log 2))) = _
      rw [two_mul, exp_add, sq]
    rw [hinv_eq]
    rcases le_or_gt ((2 * (1 + r') / r) ^ t) 2 with hle | hgt
    · have hmax : max (upperBoundV2 r / K) (log 2) = log 2 := by
        rw [hv2_eq]
        exact max_eq_right (log_le_log (by positivity) hle)
      have hE2 : E = 2 := by
        dsimp only [E]
        rw [hmax, exp_log zero_lt_two]
      rw [hE2]
      have hlhs : 4 * (2 : ℝ) / (4 + 2 ^ 2) = 1 := by norm_num
      rw [hlhs]
      have h2t : (2 : ℝ) ^ t * (1 + r') ^ t ≤ 2 * r ^ t := by
        have h1 : (2 * (1 + r')) ^ t ≤ 2 * r ^ t := by
          rw [div_rpow (by positivity) hr.1.le, div_le_iff₀ (rpow_pos_of_pos hr.1 _)] at hle
          exact hle
        rwa [mul_rpow zero_le_two (by linarith [hr'.1])] at h1
      have hprod_gt : 1 < 4 ^ (1 - t) * r ^ t := by
        have hpos1 : (1 : ℝ) < 2 ^ (1 - t) := one_lt_rpow one_lt_two (sub_pos.2 ht.2)
        have hpos2 : (1 : ℝ) < (1 + r') ^ t := one_lt_rpow (by linarith [hr'.1]) ht.1
        have hmul1 : (1 : ℝ) < 2 ^ (1 - t) * (1 + r') ^ t := by
          simpa only [one_mul] using mul_lt_mul'' hpos1 hpos2 zero_le_one zero_le_one
        have h2_split : (2 : ℝ) = 2 ^ (1 - t) * 2 ^ t := by
          rw [← rpow_add zero_lt_two, sub_add_cancel, rpow_one]
        have hrel : 2 * (1 + r') ^ t ≤ 2 * (4 ^ (1 - t) * r ^ t) := by
          calc 2 * (1 + r') ^ t
              = (2 ^ (1 - t) * 2 ^ t) * (1 + r') ^ t := by rw [← h2_split]
            _ = 2 ^ (1 - t) * ((2 : ℝ) ^ t * (1 + r') ^ t) := by ring
            _ ≤ 2 ^ (1 - t) * (2 * r ^ t) :=
              mul_le_mul_of_nonneg_left h2t (rpow_nonneg zero_le_two _)
            _ = 2 * (2 ^ (1 - t) * r ^ t) := by ring
            _ ≤ 2 * (4 ^ (1 - t) * r ^ t) := by
              have hle4 : (2 : ℝ) ^ (1 - t) ≤ 4 ^ (1 - t) :=
                rpow_le_rpow zero_le_two (by norm_num) (sub_nonneg.2 ht.2.le)
              nlinarith [rpow_pos_of_pos hr.1 t]
        linarith
      exact hprod_gt
    · have hmax : max (upperBoundV2 r / K) (log 2) = upperBoundV2 r / K := by
        rw [hv2_eq]
        exact max_eq_left (log_le_log zero_lt_two hgt.le)
      have hE_eq : E = (2 * (1 + r') / r) ^ t := by
        dsimp only [E]
        rw [hmax, hv2_eq, exp_log (by positivity)]
      rw [hE_eq]
      have hr2 : r ^ 2 = (1 - r') * (1 + r') := by
        have hsq : r' ^ 2 = 1 - r ^ 2 := sq_sqrt (by nlinarith [hr.1, hr.2])
        linarith [show (1 - r') * (1 + r') = 1 - r' ^ 2 by ring]
      have h1mr'_mem : 1 - r' ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.2 hr'.2, sub_lt_self 1 hr'.1⟩
      have hweight := weighted_rpow_sum_gt ht h1mr'_mem
      rw [show 2 - (1 - r') = 1 + r' by ring] at hweight
      set p2 := (2 : ℝ) ^ t
      set p4 := (4 : ℝ) ^ (1 - t)
      set pa := (1 - r') ^ t
      set pb := (1 + r') ^ t
      set pr := r ^ t
      have hp2 : 0 < p2 := rpow_pos_of_pos zero_lt_two t
      have hp4 : 0 < p4 := rpow_pos_of_pos (by norm_num) (1 - t)
      have hpa : 0 < pa := rpow_pos_of_pos h1mr'_mem.1 t
      have hpb : 0 < pb := rpow_pos_of_pos (by linarith [hr'.1]) t
      have hpr : 0 < pr := rpow_pos_of_pos hr.1 t
      have hE_expand : (2 * (1 + r') / r) ^ t = p2 * pb / pr := by
        rw [div_rpow (by positivity) hr.1.le, mul_rpow zero_le_two (by linarith [hr'.1])]
      have hp2_sq : p2 ^ 2 * p4 = 4 := by
        dsimp only [p2, p4]
        rw [← rpow_two ((2 : ℝ) ^ t), ← rpow_mul zero_le_two,
          show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← rpow_mul zero_le_two,
          ← rpow_add zero_lt_two]
        have hexp : t * 2 + 2 * (1 - t) = 2 := by ring
        rw [hexp]
      have hpr_sq : pr ^ 2 = pa * pb := by
        dsimp only [pr, pa, pb]
        rw [← rpow_two (r ^ t), ← rpow_mul hr.1.le, mul_comm t 2, rpow_mul hr.1.le, rpow_two, hr2,
          mul_rpow h1mr'_mem.1.le (by linarith [hr'.1])]
      rw [hE_expand, div_lt_iff₀ (by positivity)]
      have hpr_ne : pr ≠ 0 := hpr.ne'
      have hident :
          p4 * pr * (4 + (p2 * pb / pr) ^ 2) - 4 * (p2 * pb / pr) =
            4 * pb * (p4 * pa + pb - p2) / pr := by
        field_simp [hpr_ne]
        calc p4 * (pr ^ 2 * 4 + p2 ^ 2 * pb ^ 2) - 4 * p2 * pb
            = p4 * (pa * pb) * 4 + (p2 ^ 2 * p4) * pb ^ 2 - 4 * p2 * pb := by rw [hpr_sq]; ring
          _ = 4 * pb * (p4 * pa + pb - p2) := by rw [hp2_sq]; ring
      have hpos : 0 < 4 * pb * (p4 * pa + pb - p2) / pr :=
        div_pos (mul_pos (mul_pos (by norm_num) hpb) (by linarith)) hpr
      linarith

end Papers.arxiv_2212_09336
