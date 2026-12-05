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

public import Papers.arxiv_2203_07696.SectorGeometry

import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Set.Card.Arithmetic
import Papers.arxiv_2203_07696.BallAndConePolya
import Papers.arxiv_2203_07696.DiskNeumann
import Papers.arxiv_2203_07696.PhaseBounds
import Papers.arxiv_2203_07696.SectorAnalytic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts
import TauCeti.Order.Northcott.Enumeration

/-!
# Neumann Separation of Variables, Rellich Compactness, and Pólya's Conjecture on Circular Sectors

Formalizes Neumann spectral identification, Rellich compactness
$W^{1, 2}(S_\alpha) \hookrightarrow L^2(S_\alpha)$, exact Bessel-derivative zero counting, slit-disk
bracketing, and the Neumann Pólya conjecture for planar open unit circular sectors
$S_\alpha \subset \mathbb{R}^2$ ($0 < \alpha \le 2\pi$) from Sections 1 and 9 of N. Filonov,
M. Levitin, I. Polterovich, and D. A. Sher, *Pólya's conjecture for Euclidean balls*
(`arXiv:2203.07696v4`):
1. **Neumann polar eigenmodes**: $\Phi_{m, j}(x) = \phi^{\mathrm{DB}}_{m\pi/\alpha, j}(\|x\|)\,
   c_{\alpha, m}(\theta(x)) \in W^{1, 2}(S_\alpha)$ satisfy the weak Neumann eigenvalue identity
   via radial/angular `Real.smoothTransition` cutoff integration by parts.
2. **Rellich compactness & counting**: polar Dini–Bessel/cosine Hilbert-basis completeness gives
   `isCompactOperator_valueL_sectorOpen` and `neumannFreqCounting_sectorOpen_eq`.
3. **Sector Neumann Pólya bound**: strict inequality $\alpha \lambda^2 / (8\pi) <
   \mathcal{N}^{\mathrm{N}}_{S_\alpha}(\lambda)$ on $[\pi, 2\pi]$, extended to $(0, 2\pi]$ via
   tiling with $\ell = \lfloor 2\pi / \alpha \rfloor$, plus slit-disk ($\alpha = 2\pi$) bracketing.

## Main declarations (`namespace Papers.«arxiv-2203.07696»`)

* `isCompactOperator_valueL_sectorOpen`, `neumannFreqCounting_sectorOpen_eq`,
  `neumannFreqCounting_sectorOpen_eq_abs`, `neumannFreqCounting_sectorOpen_zero`.
* `neumannFreqCounting_sectorOpen_gt_of_pi_le`, `neumannFreqCounting_sectorOpen_gt`,
  `satisfiesPolyaNeumann_sectorOpen`.
* `neumannFreqCounting_unitDiskOpen_le_sectorOpen_two_pi`,
  `neumannFreqCounting_sectorOpen_two_pi_gt_of_bracketing`.
* `neumannFreqCounting_sectorOpen_pi_neg_one_pos`,
  `sum_ncard_paperBesselDerivZero_sector_pi_neg_one_eq_zero`.

## Source correspondence

Corresponds to `polya_balls_journal_arXiv_v4.tex`:
* Section 1 (`\label{thm:polyasector}`, lines 404–410; Remark line 412, Neumann halves):
  `neumannFreqCounting_sectorOpen_gt`, `satisfiesPolyaNeumann_sectorOpen`,
  `neumannFreqCounting_unitDiskOpen_le_sectorOpen_two_pi`,
  `neumannFreqCounting_sectorOpen_two_pi_gt_of_bracketing`.
* Section 9 (`\label{sec:sectors}`, lines 1655–1740): `isCompactOperator_valueL_sectorOpen`,
  `neumannFreqCounting_sectorOpen_eq`, `neumannFreqCounting_sectorOpen_eq_abs`,
  `neumannFreqCounting_sectorOpen_zero`, `neumannFreqCounting_sectorOpen_gt_of_pi_le`,
  `neumannFreqCounting_sectorOpen_gt`, `satisfiesPolyaNeumann_sectorOpen`.

## Formalization notes

* **Missing $\lambda \ge 0$ guard (`polya_balls_journal_arXiv_v4.tex`, line 1667)**:
  $\mathcal{N}^{\mathrm{N}}_{S_\alpha}(\lambda) = \#\{k \ge 0 : \mu_k(S_\alpha) \le \lambda^2\}$
  (Section 1, line 235) is even in $\lambda$ with $\mathcal{N}^{\mathrm{N}}_{S_\pi}(-1) > 0$
  (`neumannFreqCounting_sectorOpen_pi_neg_one_pos`), whereas the literal sum at
  $\alpha = \pi, \lambda = -1$ is $0$ (`sum_ncard_paperBesselDerivZero_sector_pi_neg_one_eq_zero`);
  we guard `neumannFreqCounting_sectorOpen_eq` by `0 ≤ lam` and provide `|lam|` form
  `neumannFreqCounting_sectorOpen_eq_abs`.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_07696

open Filter Function MeasureTheory Metric PDE Set TauCeti TauCeti.PDE TopologicalSpace
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal Real Topology

private abbrev Plane2 := EuclideanSpace ℝ (Fin 2)
private abbrev SOp (α : ℝ) : Set Plane2 := (sectorOpen α : Set Plane2)
private abbrev W12S (α : ℝ) := W1p volume (sectorOpen α) 2
private abbrev ang (x : Plane2) : ℝ := sectorAngle x
private abbrev dbM (ν : ℝ) (j : ℕ) : ℝ → ℝ := Real.diniBesselMode ν j
private abbrev st := Real.smoothTransition

/-! ### 1. Smooth Cutoffs and Polar Compact-Support Helpers -/

section SmoothCutoffAndPolarHelpers
private lemma cd_st (n : ℕ) : ContDiff ℝ (n : WithTop ℕ∞) st :=
  Real.smoothTransition.contDiff (n := (n : ℕ∞))
private lemma cd_st' : ContDiff ℝ 1 (deriv st) :=
  ((cd_st 2).of_le (by norm_cast : (1 + 1 : WithTop ℕ∞) ≤ 2)).deriv'
private lemma deriv_st_zero {s : ℝ} (hs : s ≤ 0 ∨ 1 ≤ s) : deriv st s = 0 := by
  have hlt (t : ℝ) (ht : t < 0) : deriv st t = 0 :=
    ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Iio.mem_nhds ht) fun _ hy ↦
        Real.smoothTransition.zero_of_nonpos hy.le)).deriv
  have hgt (t : ℝ) (ht : 1 < t) : deriv st t = 0 :=
    ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun _ hy ↦
        Real.smoothTransition.one_of_one_le hy.le)).deriv
  rcases hs with hle | hge
  · rcases hle.lt_or_eq with h | rfl
    · exact hlt s h
    · exact tendsto_nhds_unique ((cd_st'.continuous.tendsto 0).comp
        (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg))
        (tendsto_const_nhds.congr fun n ↦ (hlt _ (neg_lt_zero.mpr (by positivity))).symm)
  · rcases hge.lt_or_eq with h | rfl
    · exact hgt s h
    · exact tendsto_nhds_unique ((cd_st'.continuous.tendsto 1).comp
        (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))))
        (tendsto_const_nhds.congr fun n ↦ (hgt _ (lt_add_of_pos_right 1 (by positivity))).symm)
private lemma exists_bd_st' : ∃ M ≥ 0, ∀ s : ℝ, |deriv st s| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (cd_st'.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  refine ⟨max M 0, le_max_right M 0, fun s ↦ ?_⟩
  rcases le_or_gt s 0 with h0 | h0
  · rw [deriv_st_zero (Or.inl h0), abs_zero]; exact le_max_right M 0
  · rcases le_or_gt 1 s with h1 | h1
    · rw [deriv_st_zero (Or.inr h1), abs_zero]; exact le_max_right M 0
    · exact (hM s ⟨h0.le, h1.le⟩).trans (le_max_left M 0)
private def sB : ℝ := exists_bd_st'.choose
private lemma sB_nn : 0 ≤ sB := exists_bd_st'.choose_spec.1
private lemma abs_st'_le (s : ℝ) : |deriv st s| ≤ sB := exists_bd_st'.choose_spec.2 s

private def sUp (c h t : ℝ) : ℝ := st ((t - c) / h)
private def sUpD (c h t : ℝ) : ℝ := (1 / h) * deriv st ((t - c) / h)
private def sWin (a b h t : ℝ) : ℝ := sUp a h t * (1 - sUp (b - h) h t)
private def sWinD (a b h t : ℝ) : ℝ :=
  sUpD a h t * (1 - sUp (b - h) h t) - sUp a h t * sUpD (b - h) h t
private lemma hasDerivAt_sUp (c h x : ℝ) : HasDerivAt (sUp c h) (sUpD c h x) x :=
  ((((cd_st 2).differentiable (by simp) ((x - c) / h)).hasDerivAt).comp x
    (((hasDerivAt_id x).sub_const c).div_const h)).congr_deriv (mul_comm _ _)
private lemma hasDerivAt_sWin (a b h t : ℝ) : HasDerivAt (sWin a b h) (sWinD a b h t) t :=
  ((hasDerivAt_sUp a h t).mul ((hasDerivAt_const t (1 : ℝ)).sub
    (hasDerivAt_sUp (b - h) h t))).congr_deriv (by unfold sWinD; simp only [Pi.sub_apply]; ring)
private lemma cd_sUp (c h : ℝ) : ContDiff ℝ 1 (sUp c h) :=
  (cd_st 1).comp ((contDiff_id.sub contDiff_const).div_const h)
private lemma cd_sUpD (c h : ℝ) : ContDiff ℝ 1 (sUpD c h) :=
  contDiff_const.mul (cd_st'.comp ((contDiff_id.sub contDiff_const).div_const h))
private lemma cd_sWin (a b h : ℝ) : ContDiff ℝ 1 (sWin a b h) :=
  (cd_sUp a h).mul (contDiff_const.sub (cd_sUp (b - h) h))
private lemma cont_sWinD (a b h : ℝ) : Continuous (sWinD a b h) :=
  ((cd_sUpD a h).continuous.mul (continuous_const.sub (cd_sUp (b - h) h).continuous)).sub
    ((cd_sUp a h).continuous.mul (cd_sUpD (b - h) h).continuous)
private lemma sUp_Icc (c h t : ℝ) : 0 ≤ sUp c h t ∧ sUp c h t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
private lemma one_sub_sUp_Icc (c h t : ℝ) : 0 ≤ 1 - sUp c h t ∧ 1 - sUp c h t ≤ 1 := by
  have := sUp_Icc c h t; exact ⟨by linarith, by linarith⟩
private lemma sWin_Icc (a b h t : ℝ) : 0 ≤ sWin a b h t ∧ sWin a b h t ≤ 1 := by
  obtain ⟨h1, h2⟩ := sUp_Icc a h t; obtain ⟨h3, h4⟩ := sUp_Icc (b - h) h t
  exact ⟨mul_nonneg h1 (by linarith), by unfold sWin; nlinarith⟩
private lemma sUp_zero {c h t : ℝ} (hh : 0 < h) (ht : t ≤ c) : sUp c h t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le)
private lemma sUp_one {c h t : ℝ} (hh : 0 < h) (ht : c + h ≤ t) : sUp c h t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div hh).mpr (by linarith))
private lemma sUpD_zero {c h t : ℝ} (hh : 0 < h) (ht : t ≤ c ∨ c + h ≤ t) : sUpD c h t = 0 := by
  unfold sUpD; rcases ht with ht | ht
  · rw [deriv_st_zero (Or.inl (div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le)), mul_zero]
  · rw [deriv_st_zero (Or.inr ((one_le_div hh).mpr (by linarith))), mul_zero]
private lemma abs_sUpD_le {c h : ℝ} (hh : 0 < h) (t : ℝ) : |sUpD c h t| ≤ sB / h := by
  unfold sUpD; rw [abs_mul, abs_of_pos (one_div_pos.mpr hh), one_div, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (abs_st'_le _) hh.le
private lemma sWin_zero {a b h t : ℝ} (hh : 0 < h) (ht : t ≤ a ∨ b ≤ t) : sWin a b h t = 0 := by
  unfold sWin; rcases ht with ht | ht
  · rw [sUp_zero hh ht, zero_mul]
  · rw [sUp_one (c := b - h) hh (by linarith), sub_self, mul_zero]
private lemma sWin_one {a b h t : ℝ} (hh : 0 < h) (h1 : a + h ≤ t) (h2 : t ≤ b - h) :
    sWin a b h t = 1 := by unfold sWin; rw [sUp_one hh h1, sUp_zero hh h2, sub_zero, mul_one]
private lemma sWinD_zero {a b h t : ℝ} (hh : 0 < h) (h1 : a + h ≤ t) (h2 : t ≤ b - h) :
    sWinD a b h t = 0 := by
  unfold sWinD; rw [sUpD_zero hh (Or.inr h1), sUpD_zero hh (Or.inl h2)]; ring

private def sEps (α : ℝ) (k : ℕ) : ℝ := min (α / 8) (1 / 8) / ((k : ℝ) + 2)
private lemma sEps_pos {α : ℝ} (hα0 : 0 < α) (k : ℕ) : 0 < sEps α k :=
  div_pos (lt_min (by positivity) (by norm_num)) (by positivity)
private lemma sEps_le_a {α : ℝ} (hα0 : 0 < α) (k : ℕ) : sEps α k ≤ α / 16 :=
  (div_le_div₀ (by positivity) (min_le_left _ _) (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) : sEps α k ≤ (α / 8) / 2).trans_eq (by ring)
private lemma sEps_le_16 (α : ℝ) (k : ℕ) : sEps α k ≤ 1 / 16 :=
  (div_le_div₀ (by norm_num) (min_le_right _ _) (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) : sEps α k ≤ (1 / 8 : ℝ) / 2).trans_eq (by ring)
private lemma tendsto_sEps (α : ℝ) : Tendsto (sEps α) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ ↦ min (α / 8) (1 / 8) * (1 / ((k : ℝ) + 1 + 1))) atTop (𝓝 0) := by
    simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)).const_mul (min (α / 8) (1 / 8))
  exact h1.congr fun k ↦ by unfold sEps; ring
private def sDel (n : ℕ) : ℝ := 1 / ((n : ℝ) + 9)
private lemma sDel_pos (n : ℕ) : 0 < sDel n := by unfold sDel; positivity
private lemma sDel_lt8 (n : ℕ) : sDel n < 1 / 8 :=
  one_div_lt_one_div_of_lt (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
private lemma tendsto_sDel : Tendsto sDel atTop (𝓝 0) :=
  ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 8)).congr
    fun n ↦ by unfold sDel; simp only [comp_apply, Nat.cast_add]; ring

private lemma isFin_SOp (α : ℝ) : IsFiniteMeasure (volume.restrict (SOp α)) :=
  isFiniteMeasure_restrict.mpr (isBounded_sectorOpen α).measure_lt_top.ne
private lemma polarSupport_props {α r₁ r₂ θ₁ θ₂ : ℝ} (hα2 : α ≤ 2 * π) (hr₁ : 0 < r₁)
    (hr₂ : r₂ < 1) (hθ₁ : 0 < θ₁) (hθ₂ : θ₂ < α) {F : Plane2 → ℝ}
    (hsupp : ∀ x : Plane2, F x ≠ 0 → ‖x‖ ∈ Icc r₁ r₂ ∧ ang x ∈ Icc θ₁ θ₂)
    (hcd_on : ContDiffOn ℝ 1 F (SOp α)) :
    ContDiff ℝ 1 F ∧ HasCompactSupport F ∧ tsupport F ⊆ SOp α := by
  have hcu : Continuous sectorUnpolar := by
    rw [show sectorUnpolar = fun p : ℝ × ℝ ↦ planeToComplex.symm
        (Complex.equivRealProdCLM.symm (p.2 * Real.cos p.1, p.2 * Real.sin p.1)) from
      funext fun p ↦ by rw [sectorUnpolar_def]; rfl]
    exact planeToComplex.symm.continuous.comp (Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_snd.mul (Real.continuous_cos.comp continuous_fst)).prodMk
        (continuous_snd.mul (Real.continuous_sin.comp continuous_fst))))
  let K : Set Plane2 := sectorUnpolar '' (Icc θ₁ θ₂ ×ˢ Icc r₁ r₂)
  have hKc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image hcu
  have hKs : K ⊆ SOp α := by
    rw [SOp, sectorOpen_eq_image_sectorUnpolar hα2]
    exact image_mono (prod_mono (fun _ hθ ↦ ⟨hθ₁.trans_le hθ.1, hθ.2.trans_lt hθ₂⟩)
      (fun _ hr ↦ ⟨hr₁.trans_le hr.1, hr.2.trans_lt hr₂⟩))
  have hFK : support F ⊆ K := fun x hx ↦ by
    obtain ⟨hr, hθ⟩ := hsupp x hx
    exact ⟨sectorPolar x, ⟨by simpa using hθ, by simpa using hr⟩, sectorUnpolar_sectorPolar x⟩
  refine ⟨?_, HasCompactSupport.of_support_subset_isCompact hKc hFK,
    (closure_minimal hFK hKc.isClosed).trans hKs⟩
  rw [contDiff_iff_contDiffAt]; intro x
  by_cases hx : x ∈ SOp α
  · exact hcd_on.contDiffAt ((sectorOpen α).isOpen.mem_nhds hx)
  · exact contDiffAt_const.congr_of_eventuallyEq (eventually_of_mem
      (hKc.isClosed.isOpen_compl.mem_nhds fun h ↦ hx (hKs h))
      fun _ hy ↦ by_contra fun h ↦ hy (hFK h))
private lemma setIntegral_div_w1p_eq_neg {α : ℝ} (w : W12S α) {G : Fin 2 → Plane2 → ℝ}
    (hG : ∀ i : Fin 2, ContDiff ℝ 1 (G i) ∧ HasCompactSupport (G i) ∧ tsupport (G i) ⊆ SOp α) :
    ∫ x in SOp α, (∑ i : Fin 2, lineDeriv ℝ (G i) x (EuclideanSpace.basisFun (Fin 2) ℝ i)) *
        W1p.value w x =
      -∫ x in SOp α, ∑ i : Fin 2, G i x *
        ⟪W1p.gradient w x, EuclideanSpace.basisFun (Fin 2) ℝ i⟫_ℝ := by
  let e : Fin 2 → Plane2 := fun i ↦ EuclideanSpace.basisFun (Fin 2) ℝ i
  have hLip (i : Fin 2) : ∃ L : ℝ≥0, LipschitzWith L (G i) := by
    obtain ⟨C, hC⟩ := (hG i).2.1.fderiv ℝ |>.isCompact.exists_bound_of_continuousOn
      ((hG i).1.continuous_fderiv one_ne_zero).continuousOn
    refine ⟨Real.toNNReal C, lipschitzOnWith_univ.mp
      (convex_univ.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
        (fun x _ ↦ ((hG i).1.differentiable one_ne_zero) x) fun x _ ↦ ?_)⟩
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    by_cases hx : x ∈ tsupport (fderiv ℝ (G i))
    · exact (hC x hx).trans (Real.le_coe_toNNReal C)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact NNReal.coe_nonneg _
  choose L hL using hLip
  have hc (i : Fin 2) := W1p.setIntegral_lineDeriv_mul_value_eq_neg
    ENNReal.ofNat_ne_top w (hL i) (hG i).2.1 (hG i).2.2 (e i)
  have hl (i : Fin 2) := W1p.integrable_lineDeriv_mul_value w (hL i) (hG i).2.1 (e i)
  have hr (i : Fin 2) := W1p.integrable_mul_inner_gradient w (hG i).1.continuous (hG i).2.1 (e i)
  simp_rw [Finset.sum_mul, Fin.sum_univ_two]
  rw [integral_add (hl 0) (hl 1), integral_add (hr 0) (hr 1), hc 0, hc 1]; ring
private lemma ne_zero_of_SOp {α : ℝ} {x : Plane2} (hx : x ∈ SOp α) : x ≠ 0 := fun h0 ↦ by
  have hs := (mem_sectorOpen_iff.mp hx).2.1; rw [h0, map_zero, neg_zero] at hs
  exact Complex.zero_notMem_slitPlane hs
private lemma norm_pos_of_SOp {α : ℝ} {x : Plane2} (hx : x ∈ SOp α) : 0 < ‖x‖ :=
  norm_pos_iff.mpr (ne_zero_of_SOp hx)
private lemma contOn_ang (α : ℝ) : ContinuousOn ang (SOp α) := fun _ hx ↦
  (contDiffAt_sectorAngle (mem_sectorOpen_iff.mp hx).2.1).continuousAt.continuousWithinAt
private lemma inner_grad_polarSep {x : Plane2} (hx : -planeToComplex x ∈ Complex.slitPlane)
    {f₁ g₁ f₂ g₂ : ℝ → ℝ} {f₁' g₁' f₂' g₂' : ℝ} (hf₁ : HasDerivAt f₁ f₁' ‖x‖)
    (hg₁ : HasDerivAt g₁ g₁' (ang x)) (hf₂ : HasDerivAt f₂ f₂' ‖x‖)
    (hg₂ : HasDerivAt g₂ g₂' (ang x)) :
    ⟪∇ (fun y ↦ f₁ ‖y‖ * g₁ (ang y)) x, ∇ (fun y ↦ f₂ ‖y‖ * g₂ (ang y)) x⟫_ℝ =
      (f₁' * g₁ (ang x)) * (f₂' * g₂ (ang x)) + (f₁ ‖x‖ * g₁') * (f₂ ‖x‖ * g₂') / ‖x‖ ^ 2 := by
  have hne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr fun h0 ↦ by
    rw [h0, map_zero, neg_zero] at hx; exact Complex.zero_notMem_slitPlane hx
  have hr : ⟪rot90 x, x⟫_ℝ = 0 := by rw [real_inner_comm, inner_self_rot90]
  rw [(hasGradientAt_polarSeparable hx hf₁ hg₁).gradient,
    (hasGradientAt_polarSeparable hx hf₂ hg₂).gradient, inner_add_left, inner_add_right,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right, inner_self_rot90, hr, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, norm_rot90]
  field_simp [hne]; ring
private lemma mul_Icc {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    0 ≤ a * b ∧ a * b ≤ 1 := ⟨mul_nonneg ha.1 hb.1, by nlinarith⟩
private lemma ev_sEps {α : ℝ} (hα0 : 0 < α) {x : Plane2} (hx : x ∈ SOp α) :
    ∀ᶠ k : ℕ in atTop, sUp (1 - 2 * sEps α k) (sEps α k) ‖x‖ = 0 ∧
      sUpD (1 - 2 * sEps α k) (sEps α k) ‖x‖ = 0 ∧
      sWin (sEps α k) (α - sEps α k) (sEps α k) (ang x) = 1 ∧
      sWinD (sEps α k) (α - sEps α k) (sEps α k) (ang x) = 0 := by
  have hr1 := (mem_sectorOpen_iff.mp hx).1; have hθα := (mem_sectorOpen_iff.mp hx).2.2
  have hθ0 := (sectorAngle_mem_Ioo (mem_sectorOpen_iff.mp hx).2.1).1
  filter_upwards [(tendsto_sEps α).eventually (Iio_mem_nhds (by linarith : 0 < (1 - ‖x‖) / 2)),
    (tendsto_sEps α).eventually (Iio_mem_nhds (by linarith : 0 < ang x / 2)),
    (tendsto_sEps α).eventually (Iio_mem_nhds (by linarith : 0 < (α - ang x) / 2))]
    with k hk1 hk2 hk3
  have hε0 := sEps_pos hα0 k
  exact ⟨sUp_zero hε0 (by linarith), sUpD_zero hε0 (Or.inl (by linarith)),
    sWin_one hε0 (by linarith) (by linarith), sWinD_zero hε0 (by linarith) (by linarith)⟩
private lemma inner_L2_eq_int {α : Type*} [MeasurableSpace α] {μ : Measure α} (f g : Lp ℝ 2 μ) :
    ⟪f, g⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]; exact integral_congr_ae (.of_forall fun _ ↦ by
    simp [RCLike.inner_apply, mul_comm])

end SmoothCutoffAndPolarHelpers
/-! ### 2. Polar Neumann Eigenmodes, $W^{1, 2}$ Membership, and Weak Eigenfunction Identity -/
section PolarEigenmodes
private def sOrd (α : ℝ) (m : ℕ) : ℝ := (m : ℝ) * π / α
private def cosAmp (α : ℝ) (m : ℕ) : ℝ := if m = 0 then 1 / √α else √(2 / α)
private def sEig (α : ℝ) (p : ℕ × ℕ) : ℝ := (Real.diniBesselOrderRoot (sOrd α p.1) p.2) ^ 2
private def sMode (α : ℝ) (m j : ℕ) (x : Plane2) : ℝ :=
  dbM (sOrd α m) j ‖x‖ * sectorCosMode α m (ang x)
private lemma sOrd_nn {α : ℝ} (hα0 : 0 < α) (m : ℕ) : 0 ≤ sOrd α m := by unfold sOrd; positivity
private lemma sOrd_zero (α : ℝ) : sOrd α 0 = 0 := by simp [sOrd]
private lemma half_le_sOrd_succ {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2 * π) (m : ℕ) :
    (1 / 2 : ℝ) ≤ sOrd α (m + 1) := by
  have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  exact (le_div_iff₀ hα0).mpr (by nlinarith [Real.pi_pos])
private lemma cosMode_eq (α : ℝ) (m : ℕ) (θ : ℝ) :
    sectorCosMode α m θ = cosAmp α m * Real.cos (sOrd α m * θ) := by
  rcases m with _ | m
  · simp [sectorCosMode_zero, cosAmp, sOrd]
  · simp only [sectorCosMode_succ, cosAmp, Nat.add_one_ne_zero, ↓reduceIte, sOrd]; congr 2; ring
private lemma cd_cosMode (α : ℝ) (m : ℕ) : ContDiff ℝ ∞ (sectorCosMode α m) := by
  rw [show sectorCosMode α m = fun θ ↦ cosAmp α m * Real.cos (sOrd α m * θ) from
    funext (cosMode_eq α m)]
  exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
private lemma hasDerivAt_cosMode (α : ℝ) (m : ℕ) (θ : ℝ) :
    HasDerivAt (sectorCosMode α m) (-(cosAmp α m * sOrd α m) * Real.sin (sOrd α m * θ)) θ := by
  rw [show sectorCosMode α m = fun t ↦ cosAmp α m * Real.cos (sOrd α m * t) from
    funext (cosMode_eq α m)]
  have harg : HasDerivAt (fun t : ℝ ↦ sOrd α m * t) (sOrd α m) θ := by
    simpa using (hasDerivAt_id θ).const_mul (sOrd α m)
  exact (((Real.hasDerivAt_cos _).comp θ harg).const_mul (cosAmp α m)).congr_deriv (by ring)
private lemma deriv2_cosMode (α : ℝ) (m : ℕ) (θ : ℝ) :
    deriv (deriv (sectorCosMode α m)) θ = -(sOrd α m) ^ 2 * sectorCosMode α m θ := by
  have hd : deriv (sectorCosMode α m) =
      fun t ↦ -(cosAmp α m * sOrd α m) * Real.sin (sOrd α m * t) :=
    funext fun t ↦ (hasDerivAt_cosMode α m t).deriv
  have harg : HasDerivAt (fun t : ℝ ↦ sOrd α m * t) (sOrd α m) θ := by
    simpa using (hasDerivAt_id θ).const_mul (sOrd α m)
  have hd2 : deriv (fun t : ℝ ↦ -(cosAmp α m * sOrd α m) * Real.sin (sOrd α m * t)) θ =
      -(cosAmp α m * sOrd α m) * (Real.cos (sOrd α m * θ) * sOrd α m) :=
    (((Real.hasDerivAt_sin _).comp θ harg).const_mul (-(cosAmp α m * sOrd α m))).deriv
  rw [hd, hd2, cosMode_eq]; ring
private lemma abs_sin_add_nat_pi (x : ℝ) (m : ℕ) : |Real.sin (x + (m : ℝ) * π)| = |Real.sin x| := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, Real.sin_add_pi, abs_neg, ih]
private lemma abs_sWinD_sin_le {α ε : ℝ} (hα0 : 0 < α) (hε0 : 0 < ε) (hε4 : 4 * ε ≤ α)
    (m : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 α) :
    |sWinD ε (α - ε) ε θ * Real.sin (sOrd α m * θ)| ≤ 2 * sB * sOrd α m := by
  have hν := sOrd_nn hα0 m; have hB := sB_nn
  unfold sWinD; rw [sub_mul, show α - ε - ε = α - 2 * ε by ring]
  rcases le_or_gt θ (2 * ε) with hle | hgt
  · rw [sUpD_zero (c := α - 2 * ε) hε0 (Or.inl (by linarith)), mul_zero, zero_mul, sub_zero]
    have hq := one_sub_sUp_Icc (α - 2 * ε) ε θ
    have hsin : |Real.sin (sOrd α m * θ)| ≤ sOrd α m * (2 * ε) :=
      ((Real.abs_sin_le_abs (x := sOrd α m * θ)).trans_eq
        (abs_of_nonneg (mul_nonneg hν hθ.1.le))).trans (mul_le_mul_of_nonneg_left hle hν)
    rw [abs_mul, abs_mul, abs_of_nonneg hq.1]
    exact (mul_le_mul (mul_le_mul (abs_sUpD_le hε0 θ) hq.2 hq.1 (by positivity))
      hsin (abs_nonneg _) (by positivity)).trans_eq (by field_simp [hε0.ne'])
  · rw [sUpD_zero (c := ε) hε0 (Or.inr (by linarith)), zero_mul, zero_mul, zero_sub, abs_neg]
    rcases le_or_gt θ (α - 2 * ε) with hle' | hgt'
    · rw [sUpD_zero (c := α - 2 * ε) hε0 (Or.inl hle'), mul_zero, zero_mul, abs_zero]; positivity
    · have hsin : |Real.sin (sOrd α m * θ)| ≤ sOrd α m * (2 * ε) := by
        rw [show sOrd α m * θ = sOrd α m * (θ - α) + (m : ℝ) * π by
          unfold sOrd; field_simp [hα0.ne']; ring, abs_sin_add_nat_pi]
        calc |Real.sin (sOrd α m * (θ - α))| ≤ |sOrd α m * (θ - α)| := Real.abs_sin_le_abs
          _ = sOrd α m * (α - θ) := by
              rw [abs_mul, abs_of_nonneg hν, abs_of_nonpos (by linarith [hθ.2])]; ring
          _ ≤ sOrd α m * (2 * ε) := mul_le_mul_of_nonneg_left (by linarith) hν
      have hq := sUp_Icc ε ε θ; rw [abs_mul, abs_mul, abs_of_nonneg hq.1]
      exact (mul_le_mul (mul_le_mul hq.2 (abs_sUpD_le hε0 θ) (abs_nonneg _) zero_le_one)
        hsin (abs_nonneg _) (by positivity)).trans_eq (by field_simp [hε0.ne'])

private lemma cdAt_sMode {α : ℝ} (hα0 : 0 < α) (m j : ℕ) {x : Plane2} (hx : x ∈ SOp α) :
    ContDiffAt ℝ ∞ (sMode α m j) x :=
  (((Real.contDiffOn_diniBesselMode (sOrd_nn hα0 m) j).contDiffAt
    (isOpen_Ioi.mem_nhds (norm_pos_of_SOp hx))).comp x (contDiffAt_norm ℝ (ne_zero_of_SOp hx))).mul
    ((cd_cosMode α m).contDiffAt.comp x (contDiffAt_sectorAngle (mem_sectorOpen_iff.mp hx).2.1))
private lemma cdOn_sMode {α : ℝ} (hα0 : 0 < α) (m j : ℕ) : ContDiffOn ℝ ∞ (sMode α m j) (SOp α) :=
  fun _ hx ↦ (cdAt_sMode hα0 m j hx).contDiffWithinAt
private lemma lap_sMode {α : ℝ} (hα0 : 0 < α) (m j : ℕ) {x : Plane2} (hx : x ∈ SOp α) :
    Δ (sMode α m j) x = -sEig α (m, j) * sMode α m j x := by
  have hr := norm_pos_of_SOp hx; have hν := sOrd_nn hα0 m
  have hR : ContDiffAt ℝ 2 (dbM (sOrd α m) j) ‖x‖ :=
    ((Real.contDiffOn_diniBesselMode hν j).contDiffAt (isOpen_Ioi.mem_nhds hr)).of_le (by simp)
  rw [show sMode α m j = fun y ↦ dbM (sOrd α m) j ‖y‖ * sectorCosMode α m (ang y) from rfl,
    laplacian_polarSeparable (mem_sectorOpen_iff.mp hx).2.1 hR
      ((cd_cosMode α m).of_le (by simp)).contDiffAt, deriv2_cosMode, sEig]
  have hrad : deriv (deriv (dbM (sOrd α m) j)) ‖x‖ + deriv (dbM (sOrd α m) j) ‖x‖ / ‖x‖ +
        dbM (sOrd α m) j ‖x‖ * (-(sOrd α m) ^ 2) / ‖x‖ ^ 2 =
      -(Real.diniBesselOrderRoot (sOrd α m) j) ^ 2 * dbM (sOrd α m) j ‖x‖ := by
    apply mul_left_cancel₀ (sq_pos_of_pos hr).ne'; field_simp [hr.ne']
    linarith [Real.diniBesselMode_ode hν j hr]
  linear_combination sectorCosMode α m (ang x) * hrad
private lemma db0_eq (j : ℕ) (r : ℝ) : dbM 0 j r =
    Real.besselJOrderReduced 0 ((Real.diniBesselOrderRoot 0 j * r) ^ 2) /
      √(Real.diniBesselNormSq 0 j) := by
  rw [dbM, Real.diniBesselMode_def, Real.besselJ_eq_rpow_mul_besselJOrderReduced, Real.rpow_zero,
    one_mul]
private lemma cd_db0 (j : ℕ) : ContDiff ℝ ∞ (dbM 0 j) := by
  rw [show dbM 0 j = fun r ↦ Real.besselJOrderReduced 0 ((Real.diniBesselOrderRoot 0 j * r) ^ 2) /
    √(Real.diniBesselNormSq 0 j) from funext (db0_eq j)]
  exact ((Real.contDiff_besselJOrderReduced 0).comp
    ((contDiff_const.mul contDiff_id).pow 2)).div_const _
private lemma deriv_db0_zero (j : ℕ) : deriv (dbM 0 j) 0 = 0 := by
  rw [show dbM 0 j = fun r ↦ Real.besselJOrderReduced 0 ((Real.diniBesselOrderRoot 0 j * r) ^ 2) /
    √(Real.diniBesselNormSq 0 j) from funext (db0_eq j)]
  have hsq : HasDerivAt (fun r : ℝ ↦ (Real.diniBesselOrderRoot 0 j * r) ^ 2) 0 0 := by
    simpa using (show HasDerivAt (fun r : ℝ ↦ Real.diniBesselOrderRoot 0 j * r)
      (Real.diniBesselOrderRoot 0 j) 0 by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (Real.diniBesselOrderRoot 0 j)).fun_pow 2
  exact (show HasDerivAt (fun r : ℝ ↦ Real.besselJOrderReduced 0
      ((Real.diniBesselOrderRoot 0 j * r) ^ 2) / √(Real.diniBesselNormSq 0 j)) 0 0 by
    simpa using (((Real.contDiff_besselJOrderReduced 0).differentiable (by simp)
      ((Real.diniBesselOrderRoot 0 j * 0) ^ 2)).hasDerivAt.comp 0 hsq).div_const _).deriv
private lemma db_pos_bounds {ν : ℝ} (hν : 0 < ν) (j : ℕ) :
    ∃ C ≥ 0, ∀ r ∈ Ioc (0 : ℝ) 1,
      |dbM ν j r| ≤ C * r ^ ν ∧ |deriv (dbM ν j) r| ≤ C * r ^ (ν - 1) := by
  set a := Real.diniBesselOrderRoot ν j
  have ha : 0 < a := (Real.diniBesselOrderRoot_pos_iff hν.le j).mpr (Or.inl hν.ne')
  let ψ : ℝ → ℝ := fun r ↦
    ((a / 2) ^ ν / √(Real.diniBesselNormSq ν j)) * Real.besselJOrderReduced ν ((a * r) ^ 2)
  have hψ_cd : ContDiff ℝ ∞ ψ := contDiff_const.mul ((Real.contDiff_besselJOrderReduced ν).comp
    ((contDiff_const.mul contDiff_id).pow 2))
  have hfac (r : ℝ) (hr : 0 < r) : dbM ν j r = r ^ ν * ψ r := by
    rw [dbM, Real.diniBesselMode_def, Real.besselJ_eq_rpow_mul_besselJOrderReduced,
      show a * r / 2 = (a / 2) * r by ring, Real.mul_rpow (by positivity) hr.le]
    dsimp only [ψ]; ring
  have hd (r : ℝ) (hr : 0 < r) : deriv (dbM ν j) r = ν * r ^ (ν - 1) * ψ r + r ^ ν * deriv ψ r :=
    (((Real.hasDerivAt_rpow_const (Or.inl hr.ne')).mul
      ((hψ_cd.differentiable (by simp) r).hasDerivAt)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioi.mem_nhds (show r ∈ Ioi (0 : ℝ) from hr))
        fun t ht ↦ hfac t ht)).deriv
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hψ_cd.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hψ_cd.continuous_deriv (by simp)).continuousOn (s := Icc (0 : ℝ) 1))
  set B₀ := max M₀ 0; set B₁ := max M₁ 0
  refine ⟨max B₀ (ν * B₀ + B₁), le_trans (le_max_right M₀ 0) (le_max_left _ _), fun r hr ↦ ?_⟩
  have hψr : |ψ r| ≤ B₀ := (hM₀ r ⟨hr.1.le, hr.2⟩).trans (le_max_left M₀ 0)
  have hdψr : |deriv ψ r| ≤ B₁ := (hM₁ r ⟨hr.1.le, hr.2⟩).trans (le_max_left M₁ 0)
  have hrν := Real.rpow_nonneg hr.1.le ν; have hrν1 := Real.rpow_nonneg hr.1.le (ν - 1)
  refine ⟨by rw [hfac r hr.1, abs_mul (r ^ ν) (ψ r), abs_of_nonneg hrν, mul_comm]; exact
    mul_le_mul_of_nonneg_right (hψr.trans (le_max_left _ _)) hrν, ?_⟩
  rw [hd r hr.1]
  have hrl : r ^ ν ≤ r ^ (ν - 1) := by
    rw [show r ^ ν = r ^ (ν - 1) * r by
      rw [Real.rpow_sub_one hr.1.ne' ν, div_mul_cancel₀ _ hr.1.ne']]
    exact mul_le_of_le_one_right hrν1 hr.2
  calc |ν * r ^ (ν - 1) * ψ r + r ^ ν * deriv ψ r|
      ≤ |ν * r ^ (ν - 1) * ψ r| + |r ^ ν * deriv ψ r| := abs_add_le _ _
    _ = ν * r ^ (ν - 1) * |ψ r| + r ^ ν * |deriv ψ r| := by
        rw [abs_mul (ν * r ^ (ν - 1)) (ψ r), abs_mul ν (r ^ (ν - 1)), abs_of_pos hν,
          abs_of_nonneg hrν1, abs_mul (r ^ ν) (deriv ψ r), abs_of_nonneg hrν]
    _ ≤ ν * r ^ (ν - 1) * B₀ + r ^ (ν - 1) * B₁ := by gcongr
    _ = (ν * B₀ + B₁) * r ^ (ν - 1) := by ring
    _ ≤ max B₀ (ν * B₀ + B₁) * r ^ (ν - 1) := mul_le_mul_of_nonneg_right (le_max_right _ _) hrν1
private lemma memLp_sMode {α : ℝ} (hα0 : 0 < α) (m j : ℕ) :
    MemLp (sMode α m j) 2 (volume.restrict (SOp α)) := by
  have := isFin_SOp α
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((Real.continuous_diniBesselMode (sOrd_nn hα0 m) j).continuousOn (s := Icc (0 : ℝ) 1))
  refine MemLp.of_bound (((cdOn_sMode hα0 m j).continuousOn).aestronglyMeasurable
    (sectorOpen α).isOpen.measurableSet) (max M 0 * |cosAmp α m|) ?_
  filter_upwards [ae_restrict_mem (sectorOpen α).isOpen.measurableSet] with x hx
  rw [sMode, cosMode_eq, Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul ((hM ‖x‖ ⟨norm_nonneg x, (mem_sectorOpen_iff.mp hx).1.le⟩).trans
    (le_max_left M 0)) (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    (by positivity) (le_max_right M 0)
private lemma int_norm_rpow {α ν : ℝ} (hα2 : α ≤ 2 * π) (hν : (1 / 2 : ℝ) ≤ ν) :
    Integrable (fun x : Plane2 ↦ ‖x‖ ^ (2 * ν - 2)) (volume.restrict (SOp α)) := by
  refine ⟨(continuous_norm.measurable.pow_const (2 * ν - 2)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]; have hmp := measurePreserving_sectorPolar hα2
  have hg : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.2 ^ (2 * ν - 2))) :=
    ENNReal.measurable_ofReal.comp (measurable_snd.pow_const (2 * ν - 2))
  have heq : ∫⁻ x in SOp α, ‖‖x‖ ^ (2 * ν - 2)‖ₑ = ∫⁻ p, ENNReal.ofReal (p.2 ^ (2 * ν - 2)) ∂
      ((volume.restrict (Ioo 0 α)).prod Real.radialMeasure) := by
    rw [← hmp.map_eq, lintegral_map hg hmp.measurable]
    exact lintegral_congr fun x ↦ by
      rw [sectorPolar_snd, Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg x) _)]
  rw [heq, lintegral_prod _ hg.aemeasurable]; dsimp only; rw [lintegral_const]
  have hrad : ∫⁻ r, ENNReal.ofReal (r ^ (2 * ν - 2)) ∂Real.radialMeasure ≤ 1 := by
    rw [Real.radialMeasure_def, lintegral_withDensity_eq_lintegral_mul _ ENNReal.measurable_ofReal
      (show Measurable fun r : ℝ ↦ ENNReal.ofReal (r ^ (2 * ν - 2)) from
        ENNReal.measurable_ofReal.comp (measurable_id.pow_const (2 * ν - 2)))]
    calc ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r * ENNReal.ofReal (r ^ (2 * ν - 2))
        ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, (1 : ℝ≥0∞) :=
          setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun r hr ↦ by
            rw [← ENNReal.ofReal_mul hr.1.le, ← ENNReal.ofReal_one]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [show r * r ^ (2 * ν - 2) = r ^ (2 * ν - 1) by
              rw [mul_comm, ← Real.rpow_add_one hr.1.ne']; congr 1; ring]
            exact Real.rpow_le_one hr.1.le hr.2.le (by linarith))
      _ = 1 := by simp [Real.volume_Ioo]
  have hang : (volume.restrict (Ioo (0 : ℝ) α)) univ < ⊤ := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  exact ENNReal.mul_lt_top (lt_of_le_of_lt hrad ENNReal.one_lt_top) hang
private lemma contOn_grad_sMode {α : ℝ} (hα0 : 0 < α) (m j : ℕ) :
    ContinuousOn (∇ (sMode α m j)) (SOp α) := by
  have hcd1 : ContDiffOn ℝ 1 (sMode α m j) (SOp α) := (cdOn_sMode hα0 m j).of_le (by simp)
  refine ((InnerProductSpace.toDual ℝ Plane2).symm.continuous.comp_continuousOn
    (hcd1.continuousOn_fderiv_of_isOpen (sectorOpen α).isOpen le_rfl)).congr fun x hx ↦
    ((hcd1.differentiableOn one_ne_zero x hx).differentiableAt
      ((sectorOpen α).isOpen.mem_nhds hx)).hasFDerivAt.hasGradientAt.gradient.symm
private lemma memLp_grad_sMode {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2 * π) (m j : ℕ) :
    MemLp (∇ (sMode α m j)) 2 (volume.restrict (SOp α)) := by
  have hm : AEStronglyMeasurable (∇ (sMode α m j)) (volume.restrict (SOp α)) :=
    (contOn_grad_sMode hα0 m j).aestronglyMeasurable (sectorOpen α).isOpen.measurableSet
  rw [memLp_two_iff_integrable_sq_norm hm]
  rcases m with _ | m
  · have := isFin_SOp α
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (((cd_db0 j).continuous_deriv (by simp)).continuousOn (s := Icc (0 : ℝ) 1))
    refine (integrable_const ((max M 0 / √α) ^ 2)).mono' (hm.norm.pow 2) ?_
    filter_upwards [ae_restrict_mem (sectorOpen α).isOpen.measurableSet] with x hx
    have hR : HasDerivAt (dbM (sOrd α 0) j) (deriv (dbM 0 j) ‖x‖) ‖x‖ := by
      rw [sOrd_zero]; exact ((cd_db0 j).differentiable (by simp) ‖x‖).hasDerivAt
    have hg : HasDerivAt (sectorCosMode α 0) 0 (ang x) := by
      simpa [sOrd_zero] using hasDerivAt_cosMode α 0 (ang x)
    rw [Real.norm_of_nonneg (sq_nonneg _), show sMode α 0 j = fun y ↦
        dbM (sOrd α 0) j ‖y‖ * sectorCosMode α 0 (ang y) from rfl,
      norm_sq_gradient_polarSeparable (mem_sectorOpen_iff.mp hx).2.1 hR hg, mul_zero, zero_div,
      zero_pow two_ne_zero, add_zero, sectorCosMode_zero, ← mul_div_assoc, mul_one, ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hα0)]
    exact div_le_div_of_nonneg_right
      ((hM ‖x‖ ⟨norm_nonneg x, (mem_sectorOpen_iff.mp hx).1.le⟩).trans (le_max_left M 0))
      (Real.sqrt_nonneg α)
  · set ν := sOrd α (m + 1); have hνh := half_le_sOrd_succ hα0 hα2 m
    have hνp : 0 < ν := by linarith
    obtain ⟨C, hC_nn, hC⟩ := db_pos_bounds hνp j
    set K := (C * |cosAmp α (m + 1)|) ^ 2 * (1 + ν ^ 2)
    refine ((int_norm_rpow hα2 hνh).const_mul K).mono' (hm.norm.pow 2) ?_
    filter_upwards [ae_restrict_mem (sectorOpen α).isOpen.measurableSet] with x hx
    have hr := norm_pos_of_SOp hx
    obtain ⟨hRb, hR'b⟩ := hC ‖x‖ ⟨hr, (mem_sectorOpen_iff.mp hx).1.le⟩
    have hR : HasDerivAt (dbM ν j) (deriv (dbM ν j) ‖x‖) ‖x‖ :=
      (((Real.contDiffOn_diniBesselMode hνp.le j).differentiableOn (by simp) ‖x‖
        hr).differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt
    have h1 : (deriv (dbM ν j) ‖x‖ * sectorCosMode α (m + 1) (ang x)) ^ 2 ≤
        (C * |cosAmp α (m + 1)| * ‖x‖ ^ (ν - 1)) ^ 2 := by
      rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [cosMode_eq, abs_mul, abs_mul]
      exact (mul_le_mul hR'b (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
        (by positivity) (by positivity)).trans_eq (by ring)
    have h2 : (dbM ν j ‖x‖ * (-(cosAmp α (m + 1) * ν) * Real.sin (ν * ang x)) / ‖x‖) ^ 2 ≤
        (C * |cosAmp α (m + 1)| * ν * ‖x‖ ^ (ν - 1)) ^ 2 := by
      rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [abs_div, abs_of_pos hr, abs_mul, abs_mul, abs_neg, abs_mul, abs_of_pos hνp]
      calc |dbM ν j ‖x‖| * (|cosAmp α (m + 1)| * ν * |Real.sin (ν * ang x)|) / ‖x‖
          ≤ (C * ‖x‖ ^ ν) * (|cosAmp α (m + 1)| * ν * 1) / ‖x‖ := by
            gcongr; exact Real.abs_sin_le_one _
        _ = C * |cosAmp α (m + 1)| * ν * ‖x‖ ^ (ν - 1) := by rw [Real.rpow_sub_one hr.ne' ν]; ring
    have hsq : (‖x‖ ^ (ν - 1)) ^ 2 = ‖x‖ ^ (2 * ν - 2) := by
      rw [← Real.rpow_natCast (‖x‖ ^ (ν - 1)) 2, ← Real.rpow_mul hr.le]; congr 1; push_cast; ring
    rw [Real.norm_of_nonneg (sq_nonneg _), show sMode α (m + 1) j = fun y ↦
        dbM ν j ‖y‖ * sectorCosMode α (m + 1) (ang y) from rfl,
      norm_sq_gradient_polarSeparable (mem_sectorOpen_iff.mp hx).2.1 hR
        (hasDerivAt_cosMode α (m + 1) (ang x))]
    exact (add_le_add h1 h2).trans_eq (by rw [← hsq]; dsimp only [K]; ring)
private lemma int_grad_ip {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2 * π) (m j : ℕ) (w : W12S α) :
    Integrable (fun x ↦ ⟪∇ (sMode α m j) x, W1p.gradient w x⟫_ℝ) (volume.restrict (SOp α)) :=
  ((memLp_grad_sMode hα0 hα2 m j).norm.integrable_mul (Lp.memLp (W1p.gradient w)).norm).mono'
    (((contOn_grad_sMode hα0 m j).aestronglyMeasurable (sectorOpen α).isOpen.measurableSet).inner
      (Lp.aestronglyMeasurable (W1p.gradient w)))
    (Eventually.of_forall fun _ ↦ norm_inner_le_norm _ _)

private lemma sum_lineDeriv_mul_fderiv {ζ Φ : Plane2 → ℝ} {x : Plane2}
    (hζ : DifferentiableAt ℝ ζ x) (hΦ : ContDiffAt ℝ 1 (fderiv ℝ Φ) x) :
    (∑ i : Fin 2, lineDeriv ℝ (fun y ↦ ζ y * fderiv ℝ Φ y (EuclideanSpace.basisFun (Fin 2) ℝ i))
        x (EuclideanSpace.basisFun (Fin 2) ℝ i)) = ζ x * Δ Φ x + ⟪∇ ζ x, ∇ Φ x⟫_ℝ := by
  let e : Fin 2 → Plane2 := fun i ↦ EuclideanSpace.basisFun (Fin 2) ℝ i
  have hld (i : Fin 2) : lineDeriv ℝ (fun y ↦ ζ y * fderiv ℝ Φ y (e i)) x (e i) =
      ζ x * fderiv ℝ (fun y ↦ fderiv ℝ Φ y (e i)) x (e i) + ⟪∇ ζ x, e i⟫_ℝ * ⟪e i, ∇ Φ x⟫_ℝ := by
    rw [((hζ.hasFDerivAt.fun_mul ((hΦ.clm_apply contDiffAt_const).differentiableAt
      one_ne_zero).hasFDerivAt).hasLineDerivAt (e i)).lineDeriv]
    simp only [add_apply, smul_apply, smul_eq_mul, ← inner_gradient_left,
      real_inner_comm (∇ Φ x) (e i)]; ring
  change (∑ i : Fin 2, lineDeriv ℝ (fun y ↦ ζ y * fderiv ℝ Φ y (e i)) x (e i)) = _
  simp_rw [hld, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ)
      (hΦ.differentiableAt one_ne_zero),
    (EuclideanSpace.basisFun (Fin 2) ℝ).sum_inner_mul_inner (∇ ζ x) (∇ Φ x)]
private lemma hibp_cutoff_step {α δ ε : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2 * π)
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (m j : ℕ) (w : W12S α) :
    ∫ x in SOp α, ((sUp δ δ ‖x‖ * (1 - sUp (1 - 2 * ε) ε ‖x‖)) * sWin ε (α - ε) ε (ang x) *
            (-sEig α (m, j) * sMode α m j x) +
          ((sUpD δ δ ‖x‖ * (1 - sUp (1 - 2 * ε) ε ‖x‖) - sUp δ δ ‖x‖ * sUpD (1 - 2 * ε) ε ‖x‖) *
              sWin ε (α - ε) ε (ang x) *
              (deriv (dbM (sOrd α m) j) ‖x‖ * sectorCosMode α m (ang x)) +
            (sUp δ δ ‖x‖ * (1 - sUp (1 - 2 * ε) ε ‖x‖) * sWinD ε (α - ε) ε (ang x)) *
              (dbM (sOrd α m) j ‖x‖ * (-(cosAmp α m * sOrd α m) * Real.sin (sOrd α m * ang x))) /
              ‖x‖ ^ 2)) * W1p.value w x =
      -∫ x in SOp α, (sUp δ δ ‖x‖ * (1 - sUp (1 - 2 * ε) ε ‖x‖)) * sWin ε (α - ε) ε (ang x) *
        ⟪∇ (sMode α m j) x, W1p.gradient w x⟫_ℝ := by
  let Φ := sMode α m j; let e : Fin 2 → Plane2 := fun i ↦ EuclideanSpace.basisFun (Fin 2) ℝ i
  let ζ : Plane2 → ℝ := fun y ↦
    (sUp δ δ ‖y‖ * (1 - sUp (1 - 2 * ε) ε ‖y‖)) * sWin ε (α - ε) ε (ang y)
  let F : Fin 2 → Plane2 → ℝ := fun i y ↦ ζ y * fderiv ℝ Φ y (e i)
  have hζ_cd : ContDiffOn ℝ 1 ζ (SOp α) := fun x hx ↦ by
    have hn := (contDiffAt_norm ℝ (ne_zero_of_SOp hx)).of_le (m := 1) (by norm_cast)
    have ha := (contDiffAt_sectorAngle (mem_sectorOpen_iff.mp hx).2.1).of_le (m := 1) (by simp)
    exact ((((cd_sUp δ δ).contDiffAt.comp x hn).mul ((contDiff_const.sub
      (cd_sUp (1 - 2 * ε) ε)).contDiffAt.comp x hn)).mul
      ((cd_sWin ε (α - ε) ε).contDiffAt.comp x ha)).contDiffWithinAt
  have hFp (i : Fin 2) : ContDiff ℝ 1 (F i) ∧ HasCompactSupport (F i) ∧ tsupport (F i) ⊆ SOp α := by
    refine polarSupport_props (r₁ := δ) (r₂ := 1 - ε) (θ₁ := ε) (θ₂ := α - ε) hα2 hδ0 (by linarith)
      hε0 (by linarith) (fun x hx ↦ ?_) fun x hx ↦ ?_
    · have hζn : ζ x ≠ 0 := left_ne_zero_of_mul hx; have hrn := left_ne_zero_of_mul hζn
      have hin := left_ne_zero_of_mul hrn; have hou := right_ne_zero_of_mul hrn
      have het := right_ne_zero_of_mul hζn
      exact ⟨⟨by by_contra h; exact hin (sUp_zero hδ0 (not_le.mp h).le),
        by by_contra h; exact hou (by rw [sUp_one hε0 (by linarith [not_le.mp h]), sub_self])⟩,
        ⟨by by_contra h; exact het (sWin_zero hε0 (Or.inl (not_le.mp h).le)),
        by by_contra h; exact het (sWin_zero hε0 (Or.inr (not_le.mp h).le))⟩⟩
    · exact ((hζ_cd.contDiffAt ((sectorOpen α).isOpen.mem_nhds hx)).mul
        (((cdAt_sMode hα0 m j hx).fderiv_right (m := 1) (by simp)).clm_apply
          contDiffAt_const)).contDiffWithinAt
  have hlhs_pt (x : Plane2) (hx : x ∈ SOp α) : (∑ i : Fin 2, lineDeriv ℝ (F i) x (e i)) =
      ζ x * (-sEig α (m, j) * Φ x) +
        ((sUpD δ δ ‖x‖ * (1 - sUp (1 - 2 * ε) ε ‖x‖) - sUp δ δ ‖x‖ * sUpD (1 - 2 * ε) ε ‖x‖) *
            sWin ε (α - ε) ε (ang x) * (deriv (dbM (sOrd α m) j) ‖x‖ * sectorCosMode α m (ang x)) +
          (sUp δ δ ‖x‖ * (1 - sUp (1 - 2 * ε) ε ‖x‖) * sWinD ε (α - ε) ε (ang x)) *
            (dbM (sOrd α m) j ‖x‖ * (-(cosAmp α m * sOrd α m) * Real.sin (sOrd α m * ang x))) /
            ‖x‖ ^ 2) := by
    have hr := norm_pos_of_SOp hx
    have hrad : HasDerivAt (fun r : ℝ ↦ sUp δ δ r * (1 - sUp (1 - 2 * ε) ε r))
        (sUpD δ δ ‖x‖ * (1 - sUp (1 - 2 * ε) ε ‖x‖) - sUp δ δ ‖x‖ * sUpD (1 - 2 * ε) ε ‖x‖) ‖x‖ :=
      ((hasDerivAt_sUp δ δ ‖x‖).mul ((hasDerivAt_const ‖x‖ (1 : ℝ)).sub
        (hasDerivAt_sUp (1 - 2 * ε) ε ‖x‖))).congr_deriv (by simp only [Pi.sub_apply]; ring)
    have hR : HasDerivAt (dbM (sOrd α m) j) (deriv (dbM (sOrd α m) j) ‖x‖) ‖x‖ :=
      (((Real.contDiffOn_diniBesselMode (sOrd_nn hα0 m) j).differentiableOn (by simp) ‖x‖
        hr).differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt
    have hin := inner_grad_polarSep (mem_sectorOpen_iff.mp hx).2.1 hrad
      (hasDerivAt_sWin ε (α - ε) ε (ang x)) hR (hasDerivAt_cosMode α m (ang x))
    calc (∑ i : Fin 2, lineDeriv ℝ (F i) x (e i))
        = ζ x * Δ Φ x + ⟪∇ ζ x, ∇ Φ x⟫_ℝ := sum_lineDeriv_mul_fderiv
            ((hζ_cd.contDiffAt ((sectorOpen α).isOpen.mem_nhds hx)).differentiableAt one_ne_zero)
            ((cdAt_sMode hα0 m j hx).fderiv_right (m := 1) (by simp))
      _ = _ := by rw [lap_sMode hα0 m j hx]; exact congrArg (_ + ·) hin
  have hl := setIntegral_congr_fun (μ := volume) (sectorOpen α).isOpen.measurableSet
    fun x hx ↦ congrArg (· * W1p.value w x) (hlhs_pt x hx)
  have hr : ∫ x in SOp α, ∑ i : Fin 2, F i x * ⟪W1p.gradient w x, e i⟫_ℝ =
      ∫ x in SOp α, ζ x * ⟪∇ Φ x, W1p.gradient w x⟫_ℝ :=
    setIntegral_congr_fun (sectorOpen α).isOpen.measurableSet fun x _ ↦ by
      simp only [F, mul_assoc, ← Finset.mul_sum]; congr 1
      have hc (i : Fin 2) : ⟪W1p.gradient w x, e i⟫_ℝ = ⟪e i, W1p.gradient w x⟫_ℝ :=
        real_inner_comm _ _
      simp_rw [← inner_gradient_left, hc]
      exact (EuclideanSpace.basisFun (Fin 2) ℝ).sum_inner_mul_inner (∇ Φ x) (W1p.gradient w x)
  rw [← hl, ← hr]; exact setIntegral_div_w1p_eq_neg w hFp
private lemma outer_cutoff_bd {α : ℝ} (hα0 : 0 < α) (m j : ℕ) :
    ∃ B ≥ 0, ∀ (k : ℕ) {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 →
      |sUpD (1 - 2 * sEps α k) (sEps α k) r * deriv (dbM (sOrd α m) j) r| ≤ B := by
  have hν := sOrd_nn hα0 m; have hSB := sB_nn
  have hR'_cd : ContDiffOn ℝ 2 (deriv (dbM (sOrd α m) j)) (Ioi 0) :=
    ((Real.contDiffOn_diniBesselMode hν j).of_le
      (show (2 + 1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).deriv_of_isOpen isOpen_Ioi (by simp)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hR'_cd.continuousOn_deriv_of_isOpen isOpen_Ioi (by simp)).mono
      fun _ (hr : _ ∈ Icc (1 / 2 : ℝ) 1) ↦ lt_of_lt_of_le (by norm_num) hr.1)
  set B₂ := max M 0
  refine ⟨2 * sB * B₂, by positivity, fun k r hr ↦ ?_⟩
  set ε := sEps α k; have hε0 := sEps_pos hα0 k; have hε16 := sEps_le_16 α k
  rcases le_or_gt r (1 - 2 * ε) with hle | hgt
  · rw [sUpD_zero hε0 (Or.inl hle), zero_mul, abs_zero]; positivity
  · rcases le_or_gt (1 - ε) r with hge | hlt
    · rw [sUpD_zero hε0 (Or.inr (by linarith)), zero_mul, abs_zero]; positivity
    · have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv (dbM (sOrd α m) j))
        (s := Icc (1 / 2 : ℝ) 1) (C := B₂) (fun t ht ↦ (hR'_cd.differentiableOn (by simp) t
          (lt_of_lt_of_le (by norm_num) ht.1)).differentiableAt
          (isOpen_Ioi.mem_nhds (lt_of_lt_of_le (by norm_num) ht.1)))
        (fun t ht ↦ (hM t ht).trans (le_max_left M 0)) (convex_Icc _ _) ⟨by norm_num, le_rfl⟩
        ⟨by linarith, hr.2.le⟩
      rw [Real.deriv_diniBesselMode_one hν j, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonpos (show r - 1 ≤ 0 by linarith [hr.2])] at hmv; rw [abs_mul]
      exact (mul_le_mul (abs_sUpD_le hε0 r) (hmv.trans (mul_le_mul_of_nonneg_left
        (show -(r - 1) ≤ 2 * ε by linarith) (le_max_right M 0))) (abs_nonneg _)
        (by positivity)).trans_eq (by
          rw [show (sB / ε) * (B₂ * (2 * ε)) = (2 * sB * B₂) * (ε / ε) by ring,
            div_self hε0.ne', mul_one])
private lemma shell_cutoff_bd {α δ : ℝ} (hα0 : 0 < α) (hδ0 : 0 < δ) (m j : ℕ) :
    ∃ Cb, ∀ (k : ℕ) {x : Plane2}, x ∈ SOp α →
      |((sUpD δ δ ‖x‖ * (1 - sUp (1 - 2 * sEps α k) (sEps α k) ‖x‖) -
          sUp δ δ ‖x‖ * sUpD (1 - 2 * sEps α k) (sEps α k) ‖x‖) *
          sWin (sEps α k) (α - sEps α k) (sEps α k) (ang x) *
          (deriv (dbM (sOrd α m) j) ‖x‖ * sectorCosMode α m (ang x)) +
        (sUp δ δ ‖x‖ * (1 - sUp (1 - 2 * sEps α k) (sEps α k) ‖x‖) *
          sWinD (sEps α k) (α - sEps α k) (sEps α k) (ang x)) *
          (dbM (sOrd α m) j ‖x‖ * (-(cosAmp α m * sOrd α m) * Real.sin (sOrd α m * ang x))) /
          ‖x‖ ^ 2)| ≤ Cb ∧
      |sUpD δ δ ‖x‖ * deriv (dbM (sOrd α m) j) ‖x‖ * sectorCosMode α m (ang x)| ≤ Cb := by
  set ν := sOrd α m; let R := dbM ν j; let g := sectorCosMode α m
  have hν := sOrd_nn hα0 m; have hSB := sB_nn
  have hR'c : ContinuousOn (deriv R) (Ioi 0) :=
    (Real.contDiffOn_diniBesselMode hν j).continuousOn_deriv_of_isOpen isOpen_Ioi (by simp)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((Real.continuous_diniBesselMode hν j).continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hR'c.mono fun _ (hr : _ ∈ Icc δ 1) ↦ hδ0.trans_le hr.1)
  obtain ⟨Bo, hBo, hχo⟩ := outer_cutoff_bd hα0 m j; set B₀ := max M₀ 0; set B₁ := max M₁ 0
  refine ⟨((sB / δ) * B₁ + Bo) * |cosAmp α m| + 2 * sB * B₀ * |cosAmp α m| * ν ^ 2 / δ ^ 2,
    fun k x hx ↦ ?_⟩
  have hrp := norm_pos_of_SOp hx; have hr1 := (mem_sectorOpen_iff.mp hx).1
  have hθm : ang x ∈ Ioo 0 α :=
    ⟨(sectorAngle_mem_Ioo (mem_sectorOpen_iff.mp hx).2.1).1, (mem_sectorOpen_iff.mp hx).2.2⟩
  have hci := sUp_Icc δ δ ‖x‖; have hco := one_sub_sUp_Icc (1 - 2 * sEps α k) (sEps α k) ‖x‖
  have het := sWin_Icc (sEps α k) (α - sEps α k) (sEps α k) (ang x); have hp1 := mul_Icc hci hco
  have hgb : |g (ang x)| ≤ |cosAmp α m| := by
    rw [show g (ang x) = cosAmp α m * Real.cos (ν * ang x) from cosMode_eq α m _, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hlim_bd : |sUpD δ δ ‖x‖ * deriv R ‖x‖| ≤ (sB / δ) * B₁ := by
    rcases le_or_gt ‖x‖ δ with hle | hgt
    · rw [sUpD_zero hδ0 (Or.inl hle), zero_mul, abs_zero]
      exact mul_nonneg (by positivity) (le_max_right M₁ 0)
    · rw [abs_mul]; exact mul_le_mul (abs_sUpD_le hδ0 ‖x‖)
        ((hM₁ ‖x‖ ⟨hgt.le, hr1.le⟩).trans (le_max_left M₁ 0)) (abs_nonneg _) (by positivity)
  have htail_nn : 0 ≤ 2 * sB * B₀ * |cosAmp α m| * ν ^ 2 / δ ^ 2 := div_nonneg (mul_nonneg
    (mul_nonneg (mul_nonneg (by positivity) (le_max_right M₀ 0)) (abs_nonneg _)) (sq_nonneg _))
    (sq_nonneg _)
  refine ⟨(abs_add_le _ _).trans (add_le_add ?_ ?_), ?_⟩
  · have h1 : |sUpD δ δ ‖x‖ * (1 - sUp (1 - 2 * sEps α k) (sEps α k) ‖x‖) * deriv R ‖x‖| ≤
        (sB / δ) * B₁ := by
      rw [show sUpD δ δ ‖x‖ * (1 - sUp (1 - 2 * sEps α k) (sEps α k) ‖x‖) * deriv R ‖x‖ =
        (1 - sUp (1 - 2 * sEps α k) (sEps α k) ‖x‖) * (sUpD δ δ ‖x‖ * deriv R ‖x‖) by ring,
        abs_mul, abs_of_nonneg hco.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hco.2).trans hlim_bd
    have h2 : |sUp δ δ ‖x‖ * (sUpD (1 - 2 * sEps α k) (sEps α k) ‖x‖ * deriv R ‖x‖)| ≤ Bo := by
      rw [abs_mul, abs_of_nonneg hci.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hci.2).trans (hχo k ⟨hrp, hr1⟩)
    rw [show (sUpD δ δ ‖x‖ * (1 - sUp (1 - 2 * sEps α k) (sEps α k) ‖x‖) -
          sUp δ δ ‖x‖ * sUpD (1 - 2 * sEps α k) (sEps α k) ‖x‖) *
          sWin (sEps α k) (α - sEps α k) (sEps α k) (ang x) * (deriv R ‖x‖ * g (ang x)) =
        (sUpD δ δ ‖x‖ * (1 - sUp (1 - 2 * sEps α k) (sEps α k) ‖x‖) * deriv R ‖x‖ -
          sUp δ δ ‖x‖ * (sUpD (1 - 2 * sEps α k) (sEps α k) ‖x‖ * deriv R ‖x‖)) *
          (sWin (sEps α k) (α - sEps α k) (sEps α k) (ang x) * g (ang x)) by ring,
      abs_mul, abs_mul, abs_of_nonneg het.1]
    exact mul_le_mul ((abs_sub _ _).trans (add_le_add h1 h2))
      ((mul_le_of_le_one_left (abs_nonneg _) het.2).trans hgb) (mul_nonneg het.1 (abs_nonneg _))
      (add_nonneg (mul_nonneg (by positivity) (le_max_right M₁ 0)) hBo)
  · rcases le_or_gt ‖x‖ δ with hle | hgt
    · rw [sUp_zero hδ0 hle, zero_mul, zero_mul, zero_mul, zero_div, abs_zero]; exact htail_nn
    · have hsin := abs_sWinD_sin_le hα0 (sEps_pos hα0 k) (by linarith [sEps_le_a hα0 k]) m hθm
      rw [show (sUp δ δ ‖x‖ * (1 - sUp (1 - 2 * sEps α k) (sEps α k) ‖x‖) *
            sWinD (sEps α k) (α - sEps α k) (sEps α k) (ang x)) *
          (R ‖x‖ * (-(cosAmp α m * ν) * Real.sin (ν * ang x))) / ‖x‖ ^ 2 =
        -(sUp δ δ ‖x‖ * (1 - sUp (1 - 2 * sEps α k) (sEps α k) ‖x‖)) * R ‖x‖ * (cosAmp α m * ν) *
          (sWinD (sEps α k) (α - sEps α k) (sEps α k) (ang x) * Real.sin (ν * ang x)) / ‖x‖ ^ 2 by
          ring, abs_div, abs_of_pos (sq_pos_of_pos hrp), abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_nonneg hp1.1, abs_mul, abs_of_nonneg hν]
      have hc1 : sUp δ δ ‖x‖ * (1 - sUp (1 - 2 * sEps α k) (sEps α k) ‖x‖) * |R ‖x‖| ≤ B₀ :=
        (mul_le_of_le_one_left (abs_nonneg _) hp1.2).trans
          ((hM₀ ‖x‖ ⟨hrp.le, hr1.le⟩).trans (le_max_left M₀ 0))
      exact div_le_div₀ (by positivity) ((mul_le_mul (mul_le_mul_of_nonneg_right hc1
        (mul_nonneg (abs_nonneg _) hν)) hsin (abs_nonneg _)
        (mul_nonneg (le_max_right M₀ 0) (by positivity))).trans_eq (by ring))
        (sq_pos_of_pos hδ0) (pow_le_pow_left₀ hδ0.le hgt.le 2)
  · have h2a : |sUpD δ δ ‖x‖ * deriv R ‖x‖ * g (ang x)| ≤ (sB / δ) * B₁ * |cosAmp α m| := by
      rw [abs_mul]; exact mul_le_mul hlim_bd hgb (abs_nonneg _)
        (mul_nonneg (by positivity) (le_max_right M₁ 0))
    linarith [mul_nonneg hBo (abs_nonneg (cosAmp α m))]
private lemma hibp_send_eps {α δ : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2 * π)
    (hδ0 : 0 < δ) (m j : ℕ) (w : W12S α) :
    (∫ x in SOp α, sUp δ δ ‖x‖ * (-sEig α (m, j) * sMode α m j x) * W1p.value w x) +
      (∫ x in SOp α, sUpD δ δ ‖x‖ * deriv (dbM (sOrd α m) j) ‖x‖ * sectorCosMode α m (ang x) *
          W1p.value w x) =
      -∫ x in SOp α, sUp δ δ ‖x‖ * ⟪∇ (sMode α m j) x, W1p.gradient w x⟫_ℝ := by
  let μ := volume.restrict (SOp α); have := isFin_SOp α
  set ν := sOrd α m; set κ := sEig α (m, j); let R := dbM ν j
  let g := sectorCosMode α m; let Φ := sMode α m j; have hν := sOrd_nn hα0 m
  have hR'c : ContinuousOn (deriv R) (Ioi 0) :=
    (Real.contDiffOn_diniBesselMode hν j).continuousOn_deriv_of_isOpen isOpen_Ioi (by simp)
  obtain ⟨Cb, hCb⟩ := shell_cutoff_bd hα0 hδ0 m j
  have hΦw := (memLp_sMode hα0 m j).integrable_mul (Lp.memLp (W1p.value w))
  have hwn := ((Lp.memLp (W1p.value w)).integrable one_le_two).norm
  have hgr := int_grad_ip hα0 hα2 m j w; have hθc := contOn_ang α
  have hR'm : ContinuousOn (fun x : Plane2 ↦ deriv R ‖x‖) (SOp α) :=
    hR'c.comp continuous_norm.continuousOn fun _ hx ↦ norm_pos_of_SOp hx
  have hgm : ContinuousOn (fun x : Plane2 ↦ g (ang x)) (SOp α) :=
    (cd_cosMode α m).continuous.continuousOn.comp hθc (mapsTo_univ _ _)
  have htl : Tendsto (fun k : ℕ ↦ ∫ x in SOp α,
        ((sUp δ δ ‖x‖ * (1 - sUp (1 - 2 * sEps α k) (sEps α k) ‖x‖)) *
            sWin (sEps α k) (α - sEps α k) (sEps α k) (ang x) * (-κ * Φ x) +
          ((sUpD δ δ ‖x‖ * (1 - sUp (1 - 2 * sEps α k) (sEps α k) ‖x‖) -
              sUp δ δ ‖x‖ * sUpD (1 - 2 * sEps α k) (sEps α k) ‖x‖) *
              sWin (sEps α k) (α - sEps α k) (sEps α k) (ang x) * (deriv R ‖x‖ * g (ang x)) +
            (sUp δ δ ‖x‖ * (1 - sUp (1 - 2 * sEps α k) (sEps α k) ‖x‖) *
                sWinD (sEps α k) (α - sEps α k) (sEps α k) (ang x)) *
              (R ‖x‖ * (-(cosAmp α m * ν) * Real.sin (ν * ang x))) / ‖x‖ ^ 2)) * W1p.value w x)
      atTop (𝓝 (∫ x in SOp α, (sUp δ δ ‖x‖ * (-κ * Φ x) +
        sUpD δ δ ‖x‖ * (deriv R ‖x‖ * g (ang x))) * W1p.value w x)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ |κ| * ‖Φ x * W1p.value w x‖ + Cb * ‖W1p.value w x‖)
      (fun k ↦ ?_) ((hΦw.norm.const_mul |κ|).add (hwn.const_mul Cb)) (fun k ↦ ?_) ?_
    · have hci : ContinuousOn (fun x : Plane2 ↦ sUp δ δ ‖x‖) (SOp α) :=
        ((cd_sUp δ δ).continuous.comp continuous_norm).continuousOn
      have hco : ContinuousOn (fun x : Plane2 ↦
          1 - sUp (1 - 2 * sEps α k) (sEps α k) ‖x‖) (SOp α) :=
        continuousOn_const.sub ((cd_sUp _ _).continuous.comp continuous_norm).continuousOn
      have het := (cd_sWin (sEps α k) (α - sEps α k) (sEps α k)).continuous.continuousOn.comp hθc
        (mapsTo_univ _ _)
      have h1 := ((hci.mul hco).mul het).mul
        ((continuousOn_const (c := -κ)).mul (cdOn_sMode hα0 m j).continuousOn)
      have h2 := (((((cd_sUpD δ δ).continuous.comp continuous_norm).continuousOn.mul hco).sub
        (hci.mul ((cd_sUpD (1 - 2 * sEps α k) (sEps α k)).continuous.comp
          continuous_norm).continuousOn)).mul het).mul (hR'm.mul hgm)
      have h3 := (((hci.mul hco).mul ((cont_sWinD (sEps α k) (α - sEps α k)
        (sEps α k)).continuousOn.comp hθc (mapsTo_univ _ _))).mul
        (((Real.continuous_diniBesselMode hν j).continuousOn.comp continuous_norm.continuousOn
          (mapsTo_univ _ _)).mul ((by fun_prop : Continuous fun θ : ℝ ↦
            -(cosAmp α m * ν) * Real.sin (ν * θ)).continuousOn.comp hθc (mapsTo_univ _ _)))).div
        (continuous_norm.pow 2).continuousOn fun _ hx ↦ (sq_pos_of_pos (norm_pos_of_SOp hx)).ne'
      exact ((h1.add (h2.add h3)).aestronglyMeasurable (sectorOpen α).isOpen.measurableSet).mul
        (Lp.aestronglyMeasurable (W1p.value w))
    · filter_upwards [ae_restrict_mem (sectorOpen α).isOpen.measurableSet] with x hx
      have hp2 := mul_Icc (mul_Icc (sUp_Icc δ δ ‖x‖)
        (one_sub_sUp_Icc (1 - 2 * sEps α k) (sEps α k) ‖x‖))
        (sWin_Icc (sEps α k) (α - sEps α k) (sEps α k) (ang x))
      rw [add_mul]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [show (sUp δ δ ‖x‖ * (1 - sUp (1 - 2 * sEps α k) (sEps α k) ‖x‖)) *
              sWin (sEps α k) (α - sEps α k) (sEps α k) (ang x) * (-κ * Φ x) * W1p.value w x =
            ((sUp δ δ ‖x‖ * (1 - sUp (1 - 2 * sEps α k) (sEps α k) ‖x‖)) *
              sWin (sEps α k) (α - sEps α k) (sEps α k) (ang x)) *
              -(κ * (Φ x * W1p.value w x)) by ring,
          norm_mul, Real.norm_of_nonneg hp2.1, norm_neg, norm_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (by positivity) hp2.2
      · rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hCb k hx).1 (norm_nonneg _)
    · filter_upwards [ae_restrict_mem (sectorOpen α).isOpen.measurableSet] with x hx
      exact tendsto_const_nhds.congr' ((ev_sEps hα0 hx).mono fun k ⟨h1, h2, h3, h4⟩ ↦ by
        simp [h1, h2, h3, h4])
  have htr : Tendsto (fun k : ℕ ↦ -∫ x in SOp α,
        (sUp δ δ ‖x‖ * (1 - sUp (1 - 2 * sEps α k) (sEps α k) ‖x‖)) *
          sWin (sEps α k) (α - sEps α k) (sEps α k) (ang x) * ⟪∇ Φ x, W1p.gradient w x⟫_ℝ)
      atTop (𝓝 (-∫ x in SOp α, sUp δ δ ‖x‖ * ⟪∇ Φ x, W1p.gradient w x⟫_ℝ)) := by
    refine Tendsto.neg (tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖⟪∇ Φ x, W1p.gradient w x⟫_ℝ‖) (fun k ↦ ?_) hgr.norm (fun k ↦ ?_) ?_)
    · exact (((((cd_sUp δ δ).continuous.comp continuous_norm).continuousOn.mul
        (continuousOn_const.sub ((cd_sUp _ _).continuous.comp continuous_norm).continuousOn)).mul
        ((cd_sWin (sEps α k) (α - sEps α k) (sEps α k)).continuous.continuousOn.comp hθc
          (mapsTo_univ _ _))).aestronglyMeasurable (sectorOpen α).isOpen.measurableSet).mul
        hgr.aestronglyMeasurable
    · filter_upwards with x
      have hp := mul_Icc (mul_Icc (sUp_Icc δ δ ‖x‖)
        (one_sub_sUp_Icc (1 - 2 * sEps α k) (sEps α k) ‖x‖))
        (sWin_Icc (sEps α k) (α - sEps α k) (sEps α k) (ang x))
      rw [norm_mul, Real.norm_of_nonneg hp.1]; exact mul_le_of_le_one_left (norm_nonneg _) hp.2
    · filter_upwards [ae_restrict_mem (sectorOpen α).isOpen.measurableSet] with x hx
      exact tendsto_const_nhds.congr' <| (ev_sEps hα0 hx).mono fun _ ⟨a, _, c, _⟩ ↦ by simp [a, c]
  have hlim := tendsto_nhds_unique htl
    (htr.congr fun k ↦ (hibp_cutoff_step hα0 hα2 hδ0 (sEps_pos hα0 k) m j w).symm)
  have hbk : Integrable (fun x ↦ sUp δ δ ‖x‖ * (-κ * Φ x) * W1p.value w x) μ := by
    refine (hΦw.norm.const_mul |κ|).mono' ((((cd_sUp δ δ).continuous.comp continuous_norm
      ).aestronglyMeasurable.mul (((cdOn_sMode hα0 m j).continuousOn.aestronglyMeasurable
        (sectorOpen α).isOpen.measurableSet).const_mul (-κ))).mul
        (Lp.aestronglyMeasurable (W1p.value w))) ?_
    filter_upwards with x; have hci := sUp_Icc δ δ ‖x‖
    rw [show sUp δ δ ‖x‖ * (-κ * Φ x) * W1p.value w x =
        sUp δ δ ‖x‖ * -(κ * (Φ x * W1p.value w x)) by ring,
      norm_mul, Real.norm_of_nonneg hci.1, norm_neg, norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (by positivity) hci.2
  have hin : Integrable (fun x ↦ sUpD δ δ ‖x‖ * deriv R ‖x‖ * g (ang x) * W1p.value w x) μ := by
    refine (hwn.const_mul Cb).mono' ((((((cd_sUpD δ δ).continuous.comp continuous_norm
      ).continuousOn.mul hR'm).mul hgm).aestronglyMeasurable
      (sectorOpen α).isOpen.measurableSet).mul (Lp.aestronglyMeasurable (W1p.value w))) ?_
    filter_upwards [ae_restrict_mem (sectorOpen α).isOpen.measurableSet] with x hx
    rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hCb 0 hx).2 (norm_nonneg _)
  exact (integral_add hbk hin).symm.trans ((integral_congr_ae (.of_forall fun _ ↦ by ring)).trans
    hlim)
private lemma tendsto_bdry_zero {α : ℝ} (hα0 : 0 < α) (j : ℕ) (w : W12S α) :
    Tendsto (fun n : ℕ ↦ ∫ x in SOp α, sUpD (sDel n) (sDel n) ‖x‖ * deriv (dbM (sOrd α 0) j) ‖x‖ *
        sectorCosMode α 0 (ang x) * W1p.value w x) atTop (𝓝 0) := by
  have := isFin_SOp α; have hRc := cd_db0 j; have hSB := sB_nn
  have hR'c : ContDiff ℝ 2 (deriv (dbM 0 j)) :=
    (hRc.of_le (show (2 + 1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).deriv'
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hR'c.continuous_deriv (by simp)).continuousOn (s := Icc (0 : ℝ) 1))
  set B := max M 0
  have hR'l : ∀ r ∈ Icc (0 : ℝ) 1, |deriv (dbM 0 j) r| ≤ B * r := fun r hr ↦ by
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv (dbM 0 j))
      (s := Icc (0 : ℝ) 1) (C := B) (fun t _ ↦ hR'c.differentiable (by simp) t)
      (fun t ht ↦ (hM t ht).trans (le_max_left M 0)) (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ hr
    rw [deriv_db0_zero j, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hr.1] at hmv; exact hmv
  have hwn := ((Lp.memLp (W1p.value w)).integrable one_le_two).norm
  rw [show (0 : ℝ) = ∫ _ in SOp α, (0 : ℝ) by simp]
  refine tendsto_integral_of_dominated_convergence (fun x ↦ (2 * sB * B / √α) * ‖W1p.value w x‖)
    (fun n ↦ ?_) (hwn.const_mul _) (fun n ↦ ?_) ?_
  · simp_rw [sOrd_zero, sectorCosMode_zero]
    exact (((((cd_sUpD _ _).continuous.comp continuous_norm).mul
      ((hRc.continuous_deriv (by simp)).comp continuous_norm)).mul
      continuous_const).aestronglyMeasurable).mul (Lp.aestronglyMeasurable (W1p.value w))
  · filter_upwards [ae_restrict_mem (sectorOpen α).isOpen.measurableSet] with x hx
    have hδ0 := sDel_pos n; rw [sOrd_zero, sectorCosMode_zero, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _); rw [Real.norm_eq_abs]
    rcases le_or_gt ‖x‖ (sDel n) with hle | hgt
    · rw [sUpD_zero hδ0 (Or.inl hle), zero_mul, zero_mul, abs_zero]
      exact div_nonneg (mul_nonneg (by positivity) (le_max_right M 0)) (Real.sqrt_nonneg α)
    · rcases le_or_gt (2 * sDel n) ‖x‖ with hge | hlt
      · rw [sUpD_zero hδ0 (Or.inr (by linarith)), zero_mul, zero_mul, abs_zero]
        exact div_nonneg (mul_nonneg (by positivity) (le_max_right M 0)) (Real.sqrt_nonneg α)
      · rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hα0))]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul (abs_sUpD_le hδ0 ‖x‖)
          ((hR'l ‖x‖ ⟨norm_nonneg x, (mem_sectorOpen_iff.mp hx).1.le⟩).trans
            (mul_le_mul_of_nonneg_left hlt.le (le_max_right M 0))) (abs_nonneg _) (by positivity))
          (by positivity)).trans_eq (by field_simp [hδ0.ne'])
  · filter_upwards [ae_restrict_mem (sectorOpen α).isOpen.measurableSet] with x hx
    refine tendsto_const_nhds.congr' ((tendsto_sDel.eventually
      (Iio_mem_nhds (by linarith [norm_pos_of_SOp hx] : 0 < ‖x‖ / 2))).mono fun n hn ↦ ?_)
    dsimp only; rw [sUpD_zero (sDel_pos n) (Or.inr (by linarith))]; ring

private lemma bdry_ang_flux_step {α δ ε : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2 * π)
    (hδ0 : 0 < δ) (hδ8 : δ < 1 / 8) (hε0 : 0 < ε) (m j : ℕ) (w : W12S α) :
    ∫ x in SOp α, (sUpD δ δ ‖x‖ * deriv (dbM (sOrd α (m + 1)) j) ‖x‖) *
          (sectorCosMode α (m + 1) (ang x) * sWin ε (α - ε) ε (ang x) +
            (cosAmp α (m + 1) / sOrd α (m + 1)) * Real.sin (sOrd α (m + 1) * ang x) *
              sWinD ε (α - ε) ε (ang x)) * W1p.value w x =
      -∫ x in SOp α, (sUpD δ δ ‖x‖ * deriv (dbM (sOrd α (m + 1)) j) ‖x‖) *
          ((cosAmp α (m + 1) / sOrd α (m + 1)) * Real.sin (sOrd α (m + 1) * ang x) *
            sWin ε (α - ε) ε (ang x)) * ⟪W1p.gradient w x, rot90 x⟫_ℝ := by
  set ν := sOrd α (m + 1); set c := cosAmp α (m + 1)
  have hνp : 0 < ν := lt_of_lt_of_le (by norm_num) (half_le_sOrd_succ hα0 hα2 m)
  let A : ℝ → ℝ := fun r ↦ sUpD δ δ r * deriv (dbM ν j) r
  let B : ℝ → ℝ := fun θ ↦ (c / ν) * Real.sin (ν * θ) * sWin ε (α - ε) ε θ
  let e : Fin 2 → Plane2 := fun i ↦ EuclideanSpace.basisFun (Fin 2) ℝ i
  let G : Fin 2 → Plane2 → ℝ := fun i y ↦ (A ‖y‖ * B (ang y)) * rot90 y i
  have hAc : ContDiffOn ℝ 1 A (Ioi 0) := (cd_sUpD δ δ).contDiffOn.mul
    (((Real.contDiffOn_diniBesselMode hνp.le j).of_le
      (show (1 + 1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).deriv_of_isOpen isOpen_Ioi (by simp))
  have hBc : ContDiff ℝ 1 B := ((contDiff_const.mul (Real.contDiff_sin.comp
    (contDiff_const.mul contDiff_id))).of_le (by norm_cast)).mul (cd_sWin ε (α - ε) ε)
  have hBd (θ : ℝ) : HasDerivAt B (sectorCosMode α (m + 1) θ * sWin ε (α - ε) ε θ +
      (c / ν) * Real.sin (ν * θ) * sWinD ε (α - ε) ε θ) θ := by
    have hsin : HasDerivAt (fun t : ℝ ↦ (c / ν) * Real.sin (ν * t)) (sectorCosMode α (m + 1) θ) θ :=
      (((Real.hasDerivAt_sin _).comp θ (by simpa using (hasDerivAt_id θ).const_mul ν)).const_mul
        (c / ν)).congr_deriv (by
          rw [cosMode_eq]; dsimp only [c, ν]
          rw [show (cosAmp α (m + 1) / sOrd α (m + 1)) * (Real.cos (sOrd α (m + 1) * θ) *
            sOrd α (m + 1)) = cosAmp α (m + 1) * Real.cos (sOrd α (m + 1) * θ) *
              (sOrd α (m + 1) / sOrd α (m + 1)) by ring, div_self hνp.ne', mul_one])
    exact (hsin.mul (hasDerivAt_sWin ε (α - ε) ε θ)).congr_deriv (by ring)
  have hGp (i : Fin 2) : ContDiff ℝ 1 (G i) ∧ HasCompactSupport (G i) ∧ tsupport (G i) ⊆ SOp α := by
    refine polarSupport_props (r₁ := δ) (r₂ := 2 * δ) (θ₁ := ε) (θ₂ := α - ε) hα2 hδ0 (by linarith)
      hε0 (by linarith) (fun x hx ↦ ?_) fun x hx ↦ ?_
    · have hAB := left_ne_zero_of_mul hx; have hAn := left_ne_zero_of_mul (left_ne_zero_of_mul hAB)
      have het := right_ne_zero_of_mul (right_ne_zero_of_mul hAB)
      exact ⟨⟨by by_contra h; exact hAn (sUpD_zero hδ0 (Or.inl (not_le.mp h).le)),
        by by_contra h; exact hAn (sUpD_zero hδ0 (Or.inr (by linarith [not_le.mp h])))⟩,
        ⟨by by_contra h; exact het (sWin_zero hε0 (Or.inl (not_le.mp h).le)),
        by by_contra h; exact het (sWin_zero hε0 (Or.inr (not_le.mp h).le))⟩⟩
    · have hn : ContDiffAt ℝ 1 (fun y : Plane2 ↦ ‖y‖) x :=
        (contDiffAt_norm ℝ (ne_zero_of_SOp hx)).of_le (by norm_cast)
      have ha : ContDiffAt ℝ 1 ang x :=
        (contDiffAt_sectorAngle (mem_sectorOpen_iff.mp hx).2.1).of_le (by simp)
      exact ((((hAc.contDiffAt (isOpen_Ioi.mem_nhds (norm_pos_of_SOp hx))).comp x hn).mul
        (hBc.contDiffAt.comp x ha)).mul
        ((EuclideanSpace.proj i).comp rot90.toContinuousLinearMap).contDiff.contDiffAt
        ).contDiffWithinAt
  have hl : ∫ x in SOp α, (∑ i : Fin 2, lineDeriv ℝ (G i) x (e i)) * W1p.value w x =
      ∫ x in SOp α, A ‖x‖ * (sectorCosMode α (m + 1) (ang x) * sWin ε (α - ε) ε (ang x) +
        (c / ν) * Real.sin (ν * ang x) * sWinD ε (α - ε) ε (ang x)) * W1p.value w x :=
    setIntegral_congr_fun (sectorOpen α).isOpen.measurableSet fun x hx ↦ by
      congr 1; have hr := norm_pos_of_SOp hx
      exact sum_lineDeriv_polarAngularField (mem_sectorOpen_iff.mp hx).2.1
        (((hAc.differentiableOn one_ne_zero ‖x‖ hr).differentiableAt
          (isOpen_Ioi.mem_nhds hr)).hasDerivAt) (hBd (ang x))
  have hr : ∫ x in SOp α, ∑ i : Fin 2, G i x * ⟪W1p.gradient w x, e i⟫_ℝ =
      ∫ x in SOp α, A ‖x‖ * B (ang x) * ⟪W1p.gradient w x, rot90 x⟫_ℝ :=
    setIntegral_congr_fun (sectorOpen α).isOpen.measurableSet fun x _ ↦ by
      simp only [G, mul_assoc, ← Finset.mul_sum]; congr 1; congr 1
      rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).sum_inner_mul_inner (W1p.gradient w x) (rot90 x)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm, EuclideanSpace.basisFun_inner]
  rw [← hl, ← hr]; exact setIntegral_div_w1p_eq_neg w hGp
private lemma bdry_eq_ang_flux {α δ : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2 * π)
    (hδ0 : 0 < δ) (hδ8 : δ < 1 / 8) (m j : ℕ) (w : W12S α) :
    ∫ x in SOp α, sUpD δ δ ‖x‖ * deriv (dbM (sOrd α (m + 1)) j) ‖x‖ *
        sectorCosMode α (m + 1) (ang x) * W1p.value w x =
      -∫ x in SOp α, sUpD δ δ ‖x‖ * deriv (dbM (sOrd α (m + 1)) j) ‖x‖ *
        ((cosAmp α (m + 1) / sOrd α (m + 1)) * Real.sin (sOrd α (m + 1) * ang x)) *
        ⟪W1p.gradient w x, rot90 x⟫_ℝ := by
  have := isFin_SOp α; set ν := sOrd α (m + 1); set c := cosAmp α (m + 1); have hSB := sB_nn
  have hνp : 0 < ν := lt_of_lt_of_le (by norm_num) (half_le_sOrd_succ hα0 hα2 m)
  let A : ℝ → ℝ := fun r ↦ sUpD δ δ r * deriv (dbM ν j) r
  have hAc : ContinuousOn A (Ioi 0) := (cd_sUpD δ δ).continuous.continuousOn.mul
    ((Real.contDiffOn_diniBesselMode hνp.le j).continuousOn_deriv_of_isOpen isOpen_Ioi (by simp))
  obtain ⟨Ma, hMa⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hAc.mono fun _ (hr : _ ∈ Icc δ (2 * δ)) ↦ hδ0.trans_le hr.1)
  set Ba := max Ma 0
  have hAb (r : ℝ) : |A r| ≤ Ba := by
    rcases le_or_gt r δ with hle | hgt
    · rw [show A r = 0 by dsimp only [A]; rw [sUpD_zero hδ0 (Or.inl hle), zero_mul], abs_zero]
      exact le_max_right Ma 0
    · rcases le_or_gt (2 * δ) r with hge | hlt
      · rw [show A r = 0 by dsimp only [A]; rw [sUpD_zero hδ0 (Or.inr (by linarith)), zero_mul],
          abs_zero]; exact le_max_right Ma 0
      · exact (hMa r ⟨hgt.le, hlt.le⟩).trans (le_max_left Ma 0)
  have hθc := contOn_ang α; have hAm : ContinuousOn (fun x : Plane2 ↦ A ‖x‖) (SOp α) :=
    hAc.comp continuous_norm.continuousOn fun _ hx ↦ norm_pos_of_SOp hx
  have hwn := ((Lp.memLp (W1p.value w)).integrable one_le_two).norm
  have hgwn := ((Lp.memLp (W1p.gradient w)).integrable one_le_two).norm
  have htl : Tendsto (fun k : ℕ ↦ ∫ x in SOp α, A ‖x‖ * (sectorCosMode α (m + 1) (ang x) *
          sWin (sEps α k) (α - sEps α k) (sEps α k) (ang x) +
        (c / ν) * Real.sin (ν * ang x) * sWinD (sEps α k) (α - sEps α k) (sEps α k) (ang x)) *
        W1p.value w x)
      atTop (𝓝 (∫ x in SOp α, A ‖x‖ * sectorCosMode α (m + 1) (ang x) * W1p.value w x)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ Ba * ((1 + 2 * sB) * |c|) * ‖W1p.value w x‖)
      (fun k ↦ ?_) (hwn.const_mul _) (fun k ↦ ?_) ?_
    · exact ((hAm.mul ((((cd_cosMode α (m + 1)).continuous.continuousOn.comp hθc
          (mapsTo_univ _ _)).mul ((cd_sWin (sEps α k) (α - sEps α k)
            (sEps α k)).continuous.continuousOn.comp hθc (mapsTo_univ _ _))).add
        (((by fun_prop : Continuous fun θ : ℝ ↦ (c / ν) * Real.sin (ν * θ)).continuousOn.comp hθc
          (mapsTo_univ _ _)).mul ((cont_sWinD (sEps α k) (α - sEps α k)
            (sEps α k)).continuousOn.comp hθc (mapsTo_univ _ _))))).aestronglyMeasurable
        (sectorOpen α).isOpen.measurableSet).mul (Lp.aestronglyMeasurable (W1p.value w))
    · filter_upwards [ae_restrict_mem (sectorOpen α).isOpen.measurableSet] with x hx
      have hθm : ang x ∈ Ioo 0 α :=
        ⟨(sectorAngle_mem_Ioo (mem_sectorOpen_iff.mp hx).2.1).1, (mem_sectorOpen_iff.mp hx).2.2⟩
      have het := sWin_Icc (sEps α k) (α - sEps α k) (sEps α k) (ang x)
      have hsin := abs_sWinD_sin_le hα0 (sEps_pos hα0 k) (by linarith [sEps_le_a hα0 k]) (m + 1) hθm
      rw [norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul (hAb ‖x‖) ((abs_add_le _ _).trans ?_) (abs_nonneg _) (le_max_right Ma 0)
      have ht1 : |sectorCosMode α (m + 1) (ang x) * sWin (sEps α k) (α - sEps α k) (sEps α k)
            (ang x)| ≤ |c| := by
        rw [cosMode_eq, abs_mul, abs_mul, abs_of_nonneg het.1]
        exact (mul_le_of_le_one_right (by positivity) het.2).trans
          (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
      have ht2 : |(c / ν) * Real.sin (ν * ang x) *
            sWinD (sEps α k) (α - sEps α k) (sEps α k) (ang x)| ≤ 2 * sB * |c| := by
        rw [show (c / ν) * Real.sin (ν * ang x) * sWinD (sEps α k) (α - sEps α k) (sEps α k)
              (ang x) = (c / ν) * (sWinD (sEps α k) (α - sEps α k) (sEps α k) (ang x) *
                Real.sin (ν * ang x)) by ring, abs_mul, abs_div, abs_of_pos hνp]
        exact (mul_le_mul_of_nonneg_left hsin (by positivity)).trans_eq (by
          change |c| / ν * (2 * sB * ν) = 2 * sB * |c|
          rw [show |c| / ν * (2 * sB * ν) = 2 * sB * |c| * (ν / ν) by ring,
            div_self hνp.ne', mul_one])
      linarith
    · filter_upwards [ae_restrict_mem (sectorOpen α).isOpen.measurableSet] with x hx
      exact tendsto_const_nhds.congr' <| (ev_sEps hα0 hx).mono fun _ ⟨_, _, c, d⟩ ↦ by simp [c, d]
  have htr : Tendsto (fun k : ℕ ↦ -∫ x in SOp α, A ‖x‖ * ((c / ν) * Real.sin (ν * ang x) *
          sWin (sEps α k) (α - sEps α k) (sEps α k) (ang x)) * ⟪W1p.gradient w x, rot90 x⟫_ℝ)
      atTop (𝓝 (-∫ x in SOp α, A ‖x‖ * ((c / ν) * Real.sin (ν * ang x)) *
        ⟪W1p.gradient w x, rot90 x⟫_ℝ)) := by
    refine Tendsto.neg (tendsto_integral_of_dominated_convergence
      (fun x ↦ Ba * (|c| / ν) * ‖W1p.gradient w x‖) (fun k ↦ ?_)
      (hgwn.const_mul (Ba * (|c| / ν))) (fun k ↦ ?_) ?_)
    · exact ((hAm.mul (((by fun_prop : Continuous fun θ : ℝ ↦ (c / ν) * Real.sin (ν * θ)
          ).continuousOn.comp hθc (mapsTo_univ _ _)).mul
        ((cd_sWin (sEps α k) (α - sEps α k) (sEps α k)).continuous.continuousOn.comp hθc
          (mapsTo_univ _ _)))).aestronglyMeasurable (sectorOpen α).isOpen.measurableSet).mul
        ((Lp.aestronglyMeasurable (W1p.gradient w)).inner rot90.continuous.aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem (sectorOpen α).isOpen.measurableSet] with x hx
      have het := sWin_Icc (sEps α k) (α - sEps α k) (sEps α k) (ang x); rw [norm_mul]
      have h1 : ‖A ‖x‖ * ((c / ν) * Real.sin (ν * ang x) *
            sWin (sEps α k) (α - sEps α k) (sEps α k) (ang x))‖ ≤ Ba * (|c| / ν) := by
        rw [Real.norm_eq_abs, abs_mul (A ‖x‖), abs_mul ((c / ν) * _), abs_mul (c / ν),
          abs_div, abs_of_pos hνp, abs_of_nonneg het.1]
        exact mul_le_mul (hAb ‖x‖) ((mul_le_of_le_one_right (by positivity) het.2).trans
          (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)))
          (mul_nonneg (by positivity) het.1) (le_max_right Ma 0)
      have h2 : ‖⟪W1p.gradient w x, rot90 x⟫_ℝ‖ ≤ ‖W1p.gradient w x‖ :=
        (norm_inner_le_norm _ _).trans <| norm_rot90 x ▸
          mul_le_of_le_one_right (norm_nonneg _) (mem_sectorOpen_iff.mp hx).1.le
      exact mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (le_max_right Ma 0) (by positivity))
    · filter_upwards [ae_restrict_mem (sectorOpen α).isOpen.measurableSet] with x hx
      exact tendsto_const_nhds.congr' ((ev_sEps hα0 hx).mono fun k ⟨_, _, h3, _⟩ ↦ by simp [h3])
  exact tendsto_nhds_unique htl
    (htr.congr fun k ↦ (bdry_ang_flux_step hα0 hα2 hδ0 hδ8 (sEps_pos hα0 k) m j w).symm)
private lemma annulus_grad_le {α δ : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2 * π)
    (hδ0 : 0 < δ) (hδ8 : δ < 1 / 8) (w : W12S α) :
    ∫ x in SOp α, ({y : Plane2 | ‖y‖ ∈ Icc δ (2 * δ)}).indicator (1 : Plane2 → ℝ) x *
        ‖W1p.gradient w x‖ ≤ √(2 * α) * δ * ‖W1p.gradient w‖ := by
  let μ := volume.restrict (SOp α); have := isFin_SOp α
  let Sδ : Set Plane2 := {y : Plane2 | ‖y‖ ∈ Icc δ (2 * δ)}; let fδ := Sδ.indicator (1 : Plane2 → ℝ)
  have hSm : MeasurableSet Sδ := continuous_norm.measurable measurableSet_Icc
  have hfm : MemLp fδ 2 μ := MemLp.of_bound (measurable_const.indicator hSm).aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by dsimp only [fδ]; by_cases h : x ∈ Sδ <;> simp [h])
  have hgwm : MemLp (fun x ↦ ‖W1p.gradient w x‖) 2 μ := (Lp.memLp (W1p.gradient w)).norm
  have hgn : ‖hgwm.toLp (fun x ↦ ‖W1p.gradient w x‖)‖ = ‖W1p.gradient w‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_L2_eq_int, L2.inner_def]
    exact integral_congr_ae (hgwm.coeFn_toLp.mono fun _ hx ↦ by
      dsimp only; rw [hx, real_inner_self_eq_norm_sq, sq])
  have hcs : ∫ x, fδ x * ‖W1p.gradient w x‖ ∂μ ≤ ‖hfm.toLp fδ‖ * ‖W1p.gradient w‖ := by
    have h1 := abs_real_inner_le_norm (hfm.toLp fδ) (hgwm.toLp (fun x ↦ ‖W1p.gradient w x‖))
    rw [inner_L2_eq_int, hgn] at h1
    have hc : ∫ x, (hfm.toLp fδ) x * (hgwm.toLp _) x ∂μ = ∫ x, fδ x * ‖W1p.gradient w x‖ ∂μ :=
      integral_congr_ae (by filter_upwards [hfm.coeFn_toLp, hgwm.coeFn_toLp] with _ a b; rw [a, b])
    rwa [hc, abs_of_nonneg (integral_nonneg fun x ↦ mul_nonneg
      (by dsimp only [fδ]; by_cases h : x ∈ Sδ <;> simp [h]) (norm_nonneg _))] at h1
  refine hcs.trans (mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_)
    (norm_nonneg _))
  rw [← real_inner_self_eq_norm_sq, inner_L2_eq_int]
  have hc : ∫ x, (hfm.toLp fδ) x * (hfm.toLp fδ) x ∂μ = ∫ x, fδ x ∂μ :=
    integral_congr_ae (hfm.coeFn_toLp.mono fun x hx ↦ by
      dsimp only; rw [hx]; dsimp only [fδ]; by_cases h : x ∈ Sδ <;> simp [h])
  rw [hc, show ∫ x, fδ x ∂μ = μ.real Sδ from integral_indicator_one hSm, mul_pow,
    Real.sq_sqrt (by positivity)]
  have hmb : μ Sδ ≤ ENNReal.ofReal (2 * α * δ ^ 2) := by
    rw [show Sδ = sectorPolar ⁻¹' (univ ×ˢ Icc δ (2 * δ)) by ext y; simp [Sδ],
      (measurePreserving_sectorPolar hα2).measure_preimage
        (MeasurableSet.univ.prod measurableSet_Icc).nullMeasurableSet, Measure.prod_prod,
      Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
    have hsub : Icc δ (2 * δ) ⊆ Ioo (0 : ℝ) 1 := fun _ hr ↦
      ⟨hδ0.trans_le hr.1, hr.2.trans_lt (by linarith)⟩
    have hrl : Real.radialMeasure (Icc δ (2 * δ)) ≤ ENNReal.ofReal (2 * δ ^ 2) := by
      rw [Real.radialMeasure_def, withDensity_apply _ measurableSet_Icc,
        Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr hsub]
      calc ∫⁻ r in Icc δ (2 * δ), ENNReal.ofReal r
          ≤ ∫⁻ _ in Icc δ (2 * δ), ENNReal.ofReal (2 * δ) := setLIntegral_mono_ae'
            measurableSet_Icc (Eventually.of_forall fun _ hr ↦ ENNReal.ofReal_le_ofReal hr.2)
        _ = ENNReal.ofReal (2 * δ) * volume (Icc δ (2 * δ)) := setLIntegral_const _ _
        _ = ENNReal.ofReal (2 * δ ^ 2) := by
            rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    exact (mul_le_mul_right hrl _).trans_eq (by rw [← ENNReal.ofReal_mul hα0.le]; congr 1; ring)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmb).trans_eq
    (ENNReal.toReal_ofReal (by positivity))
private lemma tendsto_bdry_pos {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2 * π) (m j : ℕ) (w : W12S α) :
    Tendsto (fun n : ℕ ↦ ∫ x in SOp α, sUpD (sDel n) (sDel n) ‖x‖ *
        deriv (dbM (sOrd α (m + 1)) j) ‖x‖ * sectorCosMode α (m + 1) (ang x) * W1p.value w x)
      atTop (𝓝 0) := by
  let μ := volume.restrict (SOp α); have := isFin_SOp α
  set ν := sOrd α (m + 1); set c := cosAmp α (m + 1); have hSB := sB_nn
  have hνp : 0 < ν := lt_of_lt_of_le (by norm_num) (half_le_sOrd_succ hα0 hα2 m)
  obtain ⟨Cr, hCn, hCr⟩ := db_pos_bounds hνp j
  set Ct := sB * Cr * (|c| / ν) * √(2 * α) * ‖W1p.gradient w‖
  have hlim : Tendsto (fun n : ℕ ↦ Ct * (2 * sDel n) ^ ν) atTop (𝓝 0) := by
    have hc : Continuous fun t : ℝ ↦ t ^ ν := continuous_id.rpow_const fun _ ↦ Or.inr hνp.le
    have h2 := (hc.tendsto 0).comp (by simpa using tendsto_sDel.const_mul (2 : ℝ))
    rw [Real.zero_rpow hνp.ne'] at h2; simpa using h2.const_mul Ct
  refine squeeze_zero_norm (fun n ↦ ?_) hlim
  set δ := sDel n; have hδ0 := sDel_pos n; have hδ8 := sDel_lt8 n
  rw [bdry_eq_ang_flux hα0 hα2 hδ0 hδ8 m j w, norm_neg]
  let Sδ : Set Plane2 := {y : Plane2 | ‖y‖ ∈ Icc δ (2 * δ)}; let fδ := Sδ.indicator (1 : Plane2 → ℝ)
  have hSm : MeasurableSet Sδ := continuous_norm.measurable measurableSet_Icc
  have hfm : MemLp fδ 2 μ := MemLp.of_bound (measurable_const.indicator hSm).aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by dsimp only [fδ]; by_cases h : x ∈ Sδ <;> simp [h])
  have hrhs := (hfm.integrable_mul (Lp.memLp (W1p.gradient w)).norm).const_mul
    (sB * Cr * (|c| / ν) * (2 * δ) ^ ν / δ)
  have hfδ_nn (x : Plane2) : 0 ≤ fδ x := by dsimp only [fδ]; by_cases h : x ∈ Sδ <;> simp [h]
  have hpt : ∀ᵐ x ∂μ, ‖sUpD δ δ ‖x‖ * deriv (dbM ν j) ‖x‖ * ((c / ν) * Real.sin (ν * ang x)) *
          ⟪W1p.gradient w x, rot90 x⟫_ℝ‖ ≤
        (sB * Cr * (|c| / ν) * (2 * δ) ^ ν / δ) * (fδ x * ‖W1p.gradient w x‖) := by
    filter_upwards [ae_restrict_mem (sectorOpen α).isOpen.measurableSet] with x hx
    have hrp := norm_pos_of_SOp hx
    rcases le_or_gt ‖x‖ δ with hle | hgt
    · rw [sUpD_zero hδ0 (Or.inl hle), zero_mul, zero_mul, zero_mul, norm_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (hfδ_nn x) (norm_nonneg _))
    · rcases le_or_gt (2 * δ) ‖x‖ with hge | hlt
      · rw [sUpD_zero hδ0 (Or.inr (by linarith)), zero_mul, zero_mul, zero_mul, norm_zero]
        exact mul_nonneg (by positivity) (mul_nonneg (hfδ_nn x) (norm_nonneg _))
      · have hf1 : fδ x = 1 := indicator_of_mem (show x ∈ Sδ from ⟨hgt.le, hlt.le⟩) _
        rw [hf1, one_mul, norm_mul, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hνp]
        have hip : ‖⟪W1p.gradient w x, rot90 x⟫_ℝ‖ ≤ ‖W1p.gradient w x‖ * ‖x‖ := by
          simpa [norm_rot90] using abs_real_inner_le_norm (W1p.gradient w x) (rot90 x)
        calc |sUpD δ δ ‖x‖| * |deriv (dbM ν j) ‖x‖| * (|c| / ν * |Real.sin (ν * ang x)|) *
              ‖⟪W1p.gradient w x, rot90 x⟫_ℝ‖
            ≤ (sB / δ) * (Cr * ‖x‖ ^ (ν - 1)) * (|c| / ν) * (‖W1p.gradient w x‖ * ‖x‖) :=
              mul_le_mul (mul_le_mul (mul_le_mul (abs_sUpD_le hδ0 ‖x‖)
                (hCr ‖x‖ ⟨hrp, (mem_sectorOpen_iff.mp hx).1.le⟩).2 (abs_nonneg _) (by positivity))
                (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)) (by positivity)
                (by positivity)) hip (norm_nonneg _) (by positivity)
          _ = (sB * Cr * (|c| / ν) / δ) * (‖x‖ ^ (ν - 1) * ‖x‖) * ‖W1p.gradient w x‖ := by ring
          _ ≤ (sB * Cr * (|c| / ν) * (2 * δ) ^ ν / δ) * ‖W1p.gradient w x‖ := by
              rw [Real.rpow_sub_one hrp.ne' ν, div_mul_cancel₀ _ hrp.ne',
                show sB * Cr * (|c| / ν) * (2 * δ) ^ ν / δ =
                  (sB * Cr * (|c| / ν) / δ) * (2 * δ) ^ ν by ring]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow hrp.le hlt.le hνp.le) (by positivity)) (norm_nonneg _)
  calc ‖∫ x in SOp α, sUpD δ δ ‖x‖ * deriv (dbM ν j) ‖x‖ * ((c / ν) * Real.sin (ν * ang x)) *
            ⟪W1p.gradient w x, rot90 x⟫_ℝ‖
      ≤ ∫ x in SOp α, ‖sUpD δ δ ‖x‖ * deriv (dbM ν j) ‖x‖ * ((c / ν) * Real.sin (ν * ang x)) *
            ⟪W1p.gradient w x, rot90 x⟫_ℝ‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (sB * Cr * (|c| / ν) * (2 * δ) ^ ν / δ) * (fδ x * ‖W1p.gradient w x‖) ∂μ := by
        refine integral_mono_ae (hrhs.mono' ?_ (hpt.mono fun _ hx ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hx)) hrhs hpt
        have hR'm : ContinuousOn (fun x : Plane2 ↦ deriv (dbM ν j) ‖x‖) (SOp α) :=
          ((Real.contDiffOn_diniBesselMode hνp.le j).continuousOn_deriv_of_isOpen isOpen_Ioi
            (by simp)).comp continuous_norm.continuousOn fun _ hx ↦ norm_pos_of_SOp hx
        exact (((((cd_sUpD δ δ).continuous.comp continuous_norm).continuousOn.mul hR'm).mul
          ((by fun_prop : Continuous fun θ : ℝ ↦ (c / ν) * Real.sin (ν * θ)).continuousOn.comp
            (contOn_ang α) (mapsTo_univ _ _))).aestronglyMeasurable
            (sectorOpen α).isOpen.measurableSet |>.mul
          ((Lp.aestronglyMeasurable (W1p.gradient w)).inner
            rot90.continuous.aestronglyMeasurable)).norm
    _ = (sB * Cr * (|c| / ν) * (2 * δ) ^ ν / δ) * ∫ x, fδ x * ‖W1p.gradient w x‖ ∂μ :=
        integral_const_mul _ _
    _ ≤ (sB * Cr * (|c| / ν) * (2 * δ) ^ ν / δ) * (√(2 * α) * δ * ‖W1p.gradient w‖) :=
        mul_le_mul_of_nonneg_left (annulus_grad_le hα0 hα2 hδ0 hδ8 w) (by positivity)
    _ = Ct * (2 * δ) ^ ν := by
        dsimp only [Ct]; rw [div_mul_eq_mul_div, mul_div_assoc,
          show (√(2 * α) * δ * ‖W1p.gradient w‖) / δ = √(2 * α) * ‖W1p.gradient w‖ by
            rw [mul_right_comm, mul_div_cancel_right₀ _ hδ0.ne']]; ring

private lemma int_grad_sMode_eq {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2 * π) (m j : ℕ) (w : W12S α) :
    ∫ x in SOp α, ⟪∇ (sMode α m j) x, W1p.gradient w x⟫_ℝ =
      sEig α (m, j) * ∫ x in SOp α, sMode α m j x * W1p.value w x := by
  set κ := sEig α (m, j); let Φ := sMode α m j
  have hΦw := (memLp_sMode hα0 m j).integrable_mul (Lp.memLp (W1p.value w))
  have hgr := int_grad_ip hα0 hα2 m j w
  have hpt (x : Plane2) (hx : x ∈ SOp α) :
      Tendsto (fun n : ℕ ↦ sUp (sDel n) (sDel n) ‖x‖) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((tendsto_sDel.eventually (Iio_mem_nhds
      (by linarith [norm_pos_of_SOp hx] : 0 < ‖x‖ / 2))).mono fun n hn ↦
      (sUp_one (sDel_pos n) (by linarith)).symm)
  have htb : Tendsto (fun n : ℕ ↦ ∫ x in SOp α,
        sUp (sDel n) (sDel n) ‖x‖ * (-κ * Φ x) * W1p.value w x)
      atTop (𝓝 (∫ x in SOp α, (-κ * Φ x) * W1p.value w x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ |κ| * ‖Φ x * W1p.value w x‖)
      (fun n ↦ (((cd_sUp (sDel n) (sDel n)).continuous.comp continuous_norm
          ).aestronglyMeasurable.mul (((cdOn_sMode hα0 m j).continuousOn.aestronglyMeasurable
          (sectorOpen α).isOpen.measurableSet).const_mul (-κ))).mul
          (Lp.aestronglyMeasurable (W1p.value w)))
      (hΦw.norm.const_mul |κ|) (fun n ↦ ?_) ?_
    · filter_upwards with x; have hci := sUp_Icc (sDel n) (sDel n) ‖x‖
      rw [show sUp (sDel n) (sDel n) ‖x‖ * (-κ * Φ x) * W1p.value w x =
          sUp (sDel n) (sDel n) ‖x‖ * -(κ * (Φ x * W1p.value w x)) by ring,
        norm_mul, Real.norm_of_nonneg hci.1, norm_neg, norm_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (by positivity) hci.2
    · filter_upwards [ae_restrict_mem (sectorOpen α).isOpen.measurableSet] with x hx
      simpa using ((hpt x hx).mul_const (-κ * Φ x)).mul_const (W1p.value w x)
  have hti : Tendsto (fun n : ℕ ↦ ∫ x in SOp α, sUpD (sDel n) (sDel n) ‖x‖ *
        deriv (dbM (sOrd α m) j) ‖x‖ * sectorCosMode α m (ang x) * W1p.value w x) atTop (𝓝 0) := by
    rcases m with _ | m
    · exact tendsto_bdry_zero hα0 j w
    · exact tendsto_bdry_pos hα0 hα2 m j w
  have htr : Tendsto (fun n : ℕ ↦ -∫ x in SOp α,
        sUp (sDel n) (sDel n) ‖x‖ * ⟪∇ Φ x, W1p.gradient w x⟫_ℝ)
      atTop (𝓝 (-∫ x in SOp α, ⟪∇ Φ x, W1p.gradient w x⟫_ℝ)) := by
    refine Tendsto.neg (tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖⟪∇ Φ x, W1p.gradient w x⟫_ℝ‖)
      (fun n ↦ ((cd_sUp (sDel n) (sDel n)).continuous.comp continuous_norm
        ).aestronglyMeasurable.mul hgr.aestronglyMeasurable) hgr.norm (fun n ↦ ?_) ?_)
    · filter_upwards with x; have hci := sUp_Icc (sDel n) (sDel n) ‖x‖
      rw [norm_mul, Real.norm_of_nonneg hci.1]; exact mul_le_of_le_one_left (norm_nonneg _) hci.2
    · filter_upwards [ae_restrict_mem (sectorOpen α).isOpen.measurableSet] with x hx
      simpa using (hpt x hx).mul_const _
  have hlim := tendsto_nhds_unique (htb.add hti)
    (htr.congr fun n ↦ (hibp_send_eps hα0 hα2 (sDel_pos n) m j w).symm)
  rw [add_zero] at hlim; simp_rw [mul_assoc, integral_const_mul (-κ)] at hlim; linarith

private lemma exists_w1p_eig_sector {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2 * π) (m j : ℕ) :
    ∃ u : W12S α, (W1p.value u : Plane2 → ℝ) =ᵐ[volume.restrict (SOp α)] sMode α m j ∧
      ∀ w : W12S α, neumannDirichletBilin (sectorOpen α) u w =
        sEig α (m, j) * neumannL2Bilin (sectorOpen α) u w := by
  obtain ⟨u, huv, hug⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn (mu := volume)
    (Omega := sectorOpen α) (p := 2) ((cdOn_sMode hα0 m j).of_le (by simp))
    (memLp_sMode hα0 m j) (memLp_grad_sMode hα0 hα2 m j)
  refine ⟨u, huv, fun w ↦ ?_⟩
  rw [neumannDirichletBilin_apply, neumannL2Bilin_apply, L2.inner_def, inner_L2_eq_int]
  have hge : ∫ x in SOp α, ⟪W1p.gradient u x, W1p.gradient w x⟫_ℝ =
      ∫ x in SOp α, ⟪∇ (sMode α m j) x, W1p.gradient w x⟫_ℝ :=
    integral_congr_ae (hug.mono fun _ hx ↦ by dsimp only; rw [hx])
  have hve : ∫ x in SOp α, W1p.value u x * W1p.value w x =
      ∫ x in SOp α, sMode α m j x * W1p.value w x :=
    integral_congr_ae (huv.mono fun _ hx ↦ by dsimp only; rw [hx])
  simpa only [hge, hve] using int_grad_sMode_eq hα0 hα2 m j w
end PolarEigenmodes
/-! ### 3. Rellich Compactness and Separation-of-Variables Counting Formula -/
section SeparationOfVariablesCounting

private lemma finite_dbRoot_le {ν : ℝ} (hν : 0 ≤ ν) (L : ℝ) :
    {j : ℕ | Real.diniBesselOrderRoot ν j ≤ L}.Finite := by
  have ht := Real.tendsto_diniBesselOrderRoot_atTop hν; rw [← Nat.cofinite_eq_atTop] at ht
  exact (eventually_cofinite.mp (tendsto_atTop.mp ht (L + 1))).subset fun j (hj : _ ≤ L) ↦ by
    change ¬ L + 1 ≤ Real.diniBesselOrderRoot ν j; linarith
private lemma finite_sEig_le {α : ℝ} (hα0 : 0 < α) (M : ℝ) :
    {p : ℕ × ℕ | sEig α p ≤ M}.Finite := by
  rcases lt_or_ge M 0 with hM | hM
  · exact finite_empty.subset fun p (h : sEig α p ≤ M) ↦ by
      have : 0 ≤ sEig α p := sq_nonneg _; linarith
  · set L := √M
    refine ((Finset.finite_toSet (Finset.Icc 0 ⌊α * L / π⌋₊)).biUnion fun m _ ↦
      (finite_singleton m).prod (finite_dbRoot_le (sOrd_nn hα0 m) L)).subset ?_
    rintro ⟨m, j⟩ (h : (Real.diniBesselOrderRoot (sOrd α m) j) ^ 2 ≤ M)
    have hrl : Real.diniBesselOrderRoot (sOrd α m) j ≤ L := Real.le_sqrt_of_sq_le h
    have hνl : sOrd α m ≤ L := (le_paperBesselDerivZero (sOrd_nn hα0 m) (Nat.le_add_left 1 j)).trans
      ((paperBesselDerivZero_succ_eq_diniBesselOrderRoot _ j).trans_le hrl)
    exact mem_biUnion (Finset.mem_Icc.mpr ⟨Nat.zero_le m, Nat.le_floor
      ((le_div_iff₀ Real.pi_pos).mpr (by linarith [(div_le_iff₀ hα0).mp hνl]))⟩) ⟨rfl, hrl⟩
private lemma exists_neumannEig_sectorOpen {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2 * π) :
    IsCompactOperator (W1p.valueL (mu := volume) (Omega := sectorOpen α) (p := 2)) ∧
      ∃ e : ℕ ≃ ℕ × ℕ, Monotone (sEig α ∘ e) ∧
        ∀ k : ℕ, neumannEigenvalue (sectorOpen α) k = sEig α (e k) := by
  obtain ⟨bp, hbp⟩ := exists_sector_polar_hilbertBasis hα2 (sectorCosHilbertBasis hα0)
    (fun m ↦ Real.diniBesselWeightedHilbertBasis ℝ (sOrd_nn hα0 m))
  obtain ⟨e, hmono⟩ := exists_equiv_monotone_comp_of_finite_setOf_le (sEig α) (finite_sEig_le hα0)
  have htend := tendsto_comp_atTop_of_finite_setOf_le (finite_sEig_le hα0) e.injective
  let bn : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (SOp α))) :=
    HilbertBasis.mk (bp.orthonormal.comp e e.injective)
      (by rw [e.surjective.range_comp, bp.dense_span])
  have heig_at (k : ℕ) : ∃ u : W12S α, W1p.value u = bn k ∧ ∀ w : W12S α,
      neumannDirichletBilin (sectorOpen α) u w =
        sEig α (e k) * neumannL2Bilin (sectorOpen α) u w := by
    obtain ⟨u, huv, hue⟩ := exists_w1p_eig_sector hα0 hα2 (e k).1 (e k).2
    refine ⟨u, ?_, hue⟩
    rw [show bn k = bp (e k) by simp only [bn, HilbertBasis.coe_mk, comp_apply], hbp]
    refine Lp.ext ?_
    have hdb : (Real.diniBesselWeightedHilbertBasis ℝ (sOrd_nn hα0 (e k).1) (e k).2 : ℝ → ℝ) =ᵐ[
        Real.radialMeasure] dbM (sOrd α (e k).1) (e k).2 := by
      rw [Real.coe_diniBesselWeightedHilbertBasis]
      exact (Real.coeFn_diniBesselModeLp ℝ (sOrd_nn hα0 (e k).1) (e k).2).mono
        fun _ hr ↦ by simpa using hr
    filter_upwards [huv, coeFn_compSectorPolar_prodMul hα2 (coeFn_sectorCosHilbertBasis hα0 (e k).1)
      hdb] with _ h1 h2
    exact h1.trans ((mul_comm _ _).trans h2.symm)
  choose ev hval heig using heig_at
  exact ⟨isCompactOperator_valueL_of_neumann_hilbertBasis bn (fun _ ↦ sq_nonneg _) hmono htend hval
      heig, e, hmono, (neumannEigenvalue_and_counting_of_hilbertBasis hmono htend hval heig).1⟩

/-- Rellich compactness of $W^{1, 2}(S_\alpha) \hookrightarrow L^2(S_\alpha)$ on every planar open
unit circular sector `sectorOpen α` ($0 < \alpha \le 2\pi$), deduced from its orthonormal
Dini–Bessel / cosine Neumann eigenbasis. -/
theorem isCompactOperator_valueL_sectorOpen {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2 * Real.pi) :
    IsCompactOperator (TauCeti.W1p.valueL (mu := volume) (Omega := sectorOpen α) (p := 2)) :=
  (exists_neumannEig_sectorOpen hα0 hα2).1

/-- **Planar circular-sector Neumann separation-of-variables counting formula**
($0 < \alpha \le 2\pi$, $\lambda \ge 0$):
$$\mathcal{N}^{\mathrm{N}}_{S_\alpha}(\lambda) =
  \sum_{m = 0}^{\lfloor \alpha \lambda / \pi \rfloor}
    \#\{k \ge 1 : j'_{m\pi / \alpha, k} \le \lambda\}.$$ -/
theorem neumannFreqCounting_sectorOpen_eq {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2 * Real.pi)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    neumannFreqCounting (sectorOpen α) lam =
      ∑ m ∈ Finset.Icc 0 ⌊α * lam / Real.pi⌋₊,
        ({k : ℕ | 1 ≤ k ∧ paperBesselDerivZero ((m : ℝ) * Real.pi / α) k ≤ lam}).ncard := by
  obtain ⟨e, _, heig⟩ := (exists_neumannEig_sectorOpen hα0 hα2).2
  rw [neumannFreqCounting_def, neumannCountingLe_def]
  have hbij : ({k : ℕ | neumannEigenvalue (sectorOpen α) k ≤ lam ^ 2}).ncard =
      ({p : ℕ × ℕ | sEig α p ≤ lam ^ 2}).ncard :=
    ncard_congr (fun k _ ↦ e k) (fun k (hk : neumannEigenvalue (sectorOpen α) k ≤ lam ^ 2) ↦ by
        change sEig α (e k) ≤ lam ^ 2; rwa [← heig k])
      (fun _ _ _ _ h ↦ e.injective h) (fun p (hp : sEig α p ≤ lam ^ 2) ↦ ⟨e.symm p, by
        change neumannEigenvalue (sectorOpen α) (e.symm p) ≤ lam ^ 2
        rwa [heig (e.symm p), e.apply_symm_apply], e.apply_symm_apply p⟩)
  rw [hbij]
  let fib (m : ℕ) : Set (ℕ × ℕ) :=
    ({m} : Set ℕ) ×ˢ {j : ℕ | paperBesselDerivZero ((m : ℝ) * π / α) (j + 1) ≤ lam}
  have hset : {p : ℕ × ℕ | sEig α p ≤ lam ^ 2} =
      ⋃ m ∈ (Finset.Icc 0 ⌊α * lam / π⌋₊ : Set ℕ), fib m := by
    ext ⟨m, j⟩
    simp only [fib, mem_ofPred_eq, sEig, mem_iUnion, Finset.mem_coe, Finset.mem_Icc, Nat.zero_le,
      true_and, mem_prod, mem_singleton_iff]
    rw [sq_le_sq₀ (Real.diniBesselOrderRoot_nonneg (sOrd_nn hα0 m) j) hlam,
      ← paperBesselDerivZero_succ_eq_diniBesselOrderRoot]
    refine ⟨fun hj ↦ ?_, fun ⟨_, _, rfl, hj⟩ ↦ hj⟩
    have hνl : (m : ℝ) * π / α ≤ lam :=
      (le_paperBesselDerivZero (sOrd_nn hα0 m) (Nat.le_add_left 1 j)).trans hj
    exact ⟨m, Nat.le_floor ((le_div_iff₀ Real.pi_pos).mpr
      (by linarith [(div_le_iff₀ hα0).mp hνl])), rfl, hj⟩
  have hff (m : ℕ) : (fib m).Finite := (finite_singleton m).prod <| by
    simpa only [paperBesselDerivZero_succ_eq_diniBesselOrderRoot] using
      finite_dbRoot_le (show 0 ≤ (m : ℝ) * π / α from sOrd_nn hα0 m) lam
  have hd : (Finset.Icc 0 ⌊α * lam / π⌋₊ : Set ℕ).PairwiseDisjoint fib :=
    fun _ _ _ _ hne ↦ disjoint_left.mpr fun ⟨_, _⟩ ⟨h1, _⟩ ⟨h2, _⟩ ↦
      hne ((mem_singleton_iff.mp h1).symm.trans (mem_singleton_iff.mp h2))
  rw [hset, (Finset.finite_toSet _).ncard_biUnion (fun m _ ↦ hff m) hd, finsum_mem_coe_finset]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only [fib]; rw [ncard_prod, ncard_singleton, one_mul]
  exact ncard_congr (fun j _ ↦ j + 1)
    (fun j (hj : paperBesselDerivZero ((m : ℝ) * π / α) (j + 1) ≤ lam) ↦ ⟨Nat.le_add_left 1 j, hj⟩)
    (fun _ _ _ _ h ↦ Nat.add_right_cancel h) fun k ⟨hk1, hk_le⟩ ↦ ⟨k - 1, by
      change paperBesselDerivZero ((m : ℝ) * π / α) (k - 1 + 1) ≤ lam
      rwa [Nat.sub_add_cancel hk1], Nat.sub_add_cancel hk1⟩

/-- **Unconditional planar circular-sector Neumann counting formula** ($0 < \alpha \le 2\pi$,
$\lambda \in \mathbb{R}$):
$$\mathcal{N}^{\mathrm{N}}_{S_\alpha}(\lambda) =
  \sum_{m = 0}^{\lfloor \alpha |\lambda| / \pi \rfloor}
    \#\{k \ge 1 : j'_{m\pi / \alpha, k} \le |\lambda|\}.$$ -/
theorem neumannFreqCounting_sectorOpen_eq_abs {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2 * Real.pi)
    (lam : ℝ) :
    neumannFreqCounting (sectorOpen α) lam =
      ∑ m ∈ Finset.Icc 0 ⌊α * |lam| / Real.pi⌋₊,
        ({k : ℕ | 1 ≤ k ∧ paperBesselDerivZero ((m : ℝ) * Real.pi / α) k ≤ |lam|}).ncard := by
  rw [← neumannFreqCounting_abs, neumannFreqCounting_sectorOpen_eq hα0 hα2 (abs_nonneg lam)]

/-- At frequency $\lambda = 0$, $\mathcal{N}^{\mathrm{N}}_{S_\alpha}(0) = 1$ for every
$0 < \alpha \le 2\pi$. -/
@[simp, grind =]
theorem neumannFreqCounting_sectorOpen_zero {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2 * Real.pi) :
    neumannFreqCounting (sectorOpen α) 0 = 1 := by
  rw [neumannFreqCounting_sectorOpen_eq hα0 hα2 le_rfl]
  simp [ncard_paperBesselDerivZero_zero_zero]

end SeparationOfVariablesCounting

/-! ### 4. Neumann Pólya Conjecture for Circular Sectors, Bracketing, and Source Erratum -/

section SectorNeumannPolya

/-- **Strict Neumann Pólya inequality for sectors containing a half-disk**: for
$\alpha \in [\pi, 2\pi]$ and $\lambda > 0$,
$\alpha \lambda^2 / (8\pi) < \mathcal{N}^{\mathrm{N}}_{S_\alpha}(\lambda)$. -/
theorem neumannFreqCounting_sectorOpen_gt_of_pi_le {α lam : ℝ} (hα1 : Real.pi ≤ α)
    (hα2 : α ≤ 2 * Real.pi) (hlam : 0 < lam) :
    α * lam ^ 2 / (8 * Real.pi) < (neumannFreqCounting (sectorOpen α) lam : ℝ) := by
  rw [neumannFreqCounting_sectorOpen_eq (Real.pi_pos.trans_le hα1) hα2 hlam.le]
  exact sum_ncard_paperBesselDerivZero_sector_gt hα1 hα2 hlam

/-- **Strict Neumann Pólya inequality for arbitrary planar circular sectors**: for every
$0 < \alpha \le 2\pi$ and every $\lambda > 0$,
$\alpha \lambda^2 / (8\pi) < \mathcal{N}^{\mathrm{N}}_{S_\alpha}(\lambda)$. -/
theorem neumannFreqCounting_sectorOpen_gt {α lam : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2 * Real.pi)
    (hlam : 0 < lam) :
    α * lam ^ 2 / (8 * Real.pi) < (neumannFreqCounting (sectorOpen α) lam : ℝ) := by
  by_cases hα1 : π ≤ α
  · exact neumannFreqCounting_sectorOpen_gt_of_pi_le hα1 hα2 hlam
  · push Not at hα1; let ℓ : ℕ := ⌊2 * π / α⌋₊
    have hℓ2 : 2 ≤ ℓ := Nat.le_floor ((le_div_iff₀ hα0).mpr (by norm_num; linarith))
    have hℓα2 : (ℓ : ℝ) * α ≤ 2 * π := (le_div_iff₀ hα0).mp (Nat.floor_le (by positivity))
    have hℓα1 : π ≤ (ℓ : ℝ) * α := by
      have hm : 2 * π < ((ℓ : ℝ) + 1) * α := (div_lt_iff₀ hα0).mp (Nat.lt_floor_add_one (2 * π / α))
      linarith
    have hs := strict_freqPolyaNeumann_of_isCongruentOpenTiling (d := 2) (by omega)
      (isBounded_sectorOpen ((ℓ : ℝ) * α))
      (isCompactOperator_valueL_sectorOpen (Real.pi_pos.trans_le hℓα1) hℓα2)
      (isCompactOperator_valueL_sectorOpen hα0 hα2)
      (fun μ hμ ↦ by
        rw [weylTerm_sectorOpen (Real.pi_pos.trans_le hℓα1).le hℓα2 μ]
        exact neumannFreqCounting_sectorOpen_gt_of_pi_le hℓα1 hℓα2 hμ)
      (isCongruentOpenTiling_sectorOpen_mul (by omega : 1 ≤ ℓ) hℓα2) lam hlam
    rwa [weylTerm_sectorOpen hα0.le hα2 lam] at hs
/-- Every planar open unit circular sector `sectorOpen α` ($0 < \alpha \le 2\pi$) satisfies
Pólya's conjecture for the Neumann Laplacian. -/
theorem satisfiesPolyaNeumann_sectorOpen {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2 * Real.pi) :
    TauCeti.PDE.SatisfiesPolyaNeumann (sectorOpen α) := by
  refine satisfiesPolyaNeumann_of_strict_freqCounting (by omega) fun lam hlam ↦ ?_
  rw [weylTerm_sectorOpen hα0.le hα2 lam]; exact neumannFreqCounting_sectorOpen_gt hα0 hα2 hlam
/-- Neumann bracketing between the unit disk and the slit disk (`sectorOpen (2 * π)`):
$\mathcal{N}^{\mathrm{N}}_{\mathbb{D}}(\lambda) \le
\mathcal{N}^{\mathrm{N}}_{S_{2\pi}}(\lambda)$ for every $\lambda \in \mathbb{R}$. -/
theorem neumannFreqCounting_unitDiskOpen_le_sectorOpen_two_pi (lam : ℝ) :
    neumannFreqCounting unitDiskOpen lam ≤ neumannFreqCounting (sectorOpen (2 * Real.pi)) lam := by
  have htil : IsCongruentOpenTiling (sectorOpen (2 * π)) unitDiskOpen 1 := by
    simpa using isCongruentOpenTiling_sectorOpen_unitDiskOpen (le_rfl : 1 ≤ 1)
  have hle := neumannFreqCounting_le_mul_of_isCongruentOpenTiling (d := 2) (by omega)
    isCompactOperator_valueL_unitDiskOpen
    (isCompactOperator_valueL_sectorOpen (by positivity) le_rfl) htil lam
  rw [Nat.cast_one, one_mul] at hle; exact_mod_cast hle
/-- Direct Neumann-bracketing proof of the strict Neumann Pólya inequality on the slit disk
`sectorOpen (2 * π)` from the planar unit disk, for every $\lambda > 0$. -/
theorem neumannFreqCounting_sectorOpen_two_pi_gt_of_bracketing {lam : ℝ} (hlam : 0 < lam) :
    2 * Real.pi * lam ^ 2 / (8 * Real.pi) <
      (neumannFreqCounting (sectorOpen (2 * Real.pi)) lam : ℝ) := by
  have hd := sq_div_four_lt_neumannFreqCounting_unitDiskOpen hlam
  have hle : (neumannFreqCounting unitDiskOpen lam : ℝ) ≤
      (neumannFreqCounting (sectorOpen (2 * π)) lam : ℝ) :=
    Nat.cast_le.mpr (neumannFreqCounting_unitDiskOpen_le_sectorOpen_two_pi lam)
  have hw : 2 * π * lam ^ 2 / (8 * π) = lam ^ 2 / 4 := by field_simp [Real.pi_pos.ne']; ring
  linarith
/-- Counterexample to omitting $\lambda \ge 0$ in the sector Neumann Bessel-derivative zero
counting formula: $\mathcal{N}^{\mathrm{N}}_{S_\pi}(-1) > 0$. -/
theorem neumannFreqCounting_sectorOpen_pi_neg_one_pos :
    0 < neumannFreqCounting (sectorOpen Real.pi) (-1) :=
  one_le_neumannFreqCounting (by omega) sectorOpen_pi_nonempty
    (isBounded_sectorOpen π).measure_lt_top
    (isCompactOperator_valueL_sectorOpen Real.pi_pos (by linarith [Real.pi_pos])) (-1)
/-- Companion to `neumannFreqCounting_sectorOpen_pi_neg_one_pos`: at $\alpha = \pi$ and
$\lambda = -1$, the literal Bessel-derivative zero sum evaluates to $0$. -/
theorem sum_ncard_paperBesselDerivZero_sector_pi_neg_one_eq_zero :
    (∑ m ∈ Finset.Icc 0 ⌊Real.pi * (-1) / Real.pi⌋₊,
      ({k : ℕ | 1 ≤ k ∧ paperBesselDerivZero ((m : ℝ) * Real.pi / Real.pi) k ≤ -1}).ncard) = 0 := by
  have hfl : ⌊π * (-1) / π⌋₊ = 0 :=
    Nat.floor_eq_zero.mpr (by rw [mul_neg_one, neg_div, div_self Real.pi_pos.ne']; norm_num)
  rw [hfl, Finset.Icc_self, Finset.sum_singleton, Nat.cast_zero, zero_mul, zero_div]
  exact ncard_paperBesselDerivZero_neg_one_eq_zero
end SectorNeumannPolya
end Papers.arxiv_2203_07696
end
