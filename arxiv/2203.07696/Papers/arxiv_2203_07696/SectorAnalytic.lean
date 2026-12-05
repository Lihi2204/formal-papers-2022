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

public import Papers.arxiv_2203_07696.ConvexNeumann
public import Papers.arxiv_2203_07696.PhaseBounds

import PaperLib.Analysis.SpecialFunctions.BesselPhaseBounds.NeumannBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2203_07696.ConvexDirichlet
import Papers.arxiv_2203_07696.RationalCert

/-!
# Analytic Phase Profiles and Bessel-Zero Counting Bounds for Planar Sectors (`arXiv:2203.07696v4`)

Analytic phase properties and one-indexed Bessel and Bessel-derivative zero-sum bounds for planar
circular sectors $S_\alpha$ of aperture $\alpha \in [\pi, 2\pi]$ from Section 9 of N. Filonov,
M. Levitin, I. Polterovich, and D. A. Sher, *Pólya's conjecture for Euclidean balls*
(`arXiv:2203.07696v4`):

1. **Rescaled sector phase profile (`sectorLatticeFunc`)**: definition
   $g_{\lambda, \alpha}(t) = G_\lambda(\pi t / \alpha)$, endpoint evaluations at $t = 0$ and
   $t = \alpha \lambda / \pi$, nonnegativity, strict antitonicity, antitonicity, convexity,
   continuity, within-interval derivative formula, $\frac{1}{2}$-Lipschitz continuity for
   $\alpha \ge \pi$, and the Weyl integral identity
   $\int_0^{\alpha \lambda / \pi} g_{\lambda, \alpha}(t)\,dt = \alpha \lambda^2 / (8\pi)$.
2. **Dirichlet sector Bessel-zero sum bounds**: upper comparison against the shifted floor sum of
   `sectorLatticeFunc` and strict Weyl upper bound
   $\sum_{m = 1}^{\lfloor \alpha \lambda / \pi \rfloor} \#\{k \ge 1 : j_{m\pi/\alpha, k} \le
   \lambda\} < \alpha \lambda^2 / (8\pi)$ for $\alpha \ge \pi$ and $\lambda > 0$.
3. **Low-frequency Neumann Bessel-root and sector count bounds**: uniform root enclosure
   $j'_{\nu, 1} < \sqrt{8\nu}$ for $\nu \in [1 / 2, 3]$ via Olver's Neumann phase-comparison zero,
   and strict low-frequency sector count inequality for $\alpha \in [\pi, 2\pi]$ and
   $0 < \lambda \le 2 \sqrt{6\pi / \alpha}$.
4. **High-frequency Neumann floor-sum and sector count bounds**: lower comparison by the `+ 3 / 4`
   floor sum of `sectorLatticeFunc`, explicit `neumannTailIndex` formula and upper bound, global
   convex Neumann lower bound, and strict Weyl lower bound for $\alpha \ge \pi$ and
   $\lambda \ge 2\sqrt{3}$ via $r_1(\pi / 3) < 2\sqrt{3}$.
5. **Combined half-disk-containing Neumann bound and specialization witnesses**: unconditional
   strict inequality across all $\lambda > 0$ and $\alpha \in [\pi, 2\pi]$, together with concrete
   half-disk ($\alpha = \pi$) specializations and a sharpness witness at $\lambda = \pi / 4$.

## Main declarations

* `Papers.«arxiv-2203.07696».sectorLatticeFunc`, `Papers.«arxiv-2203.07696».sectorLatticeFunc_def`,
  `Papers.«arxiv-2203.07696».sectorLatticeFunc_zero`,
  `Papers.«arxiv-2203.07696».sectorLatticeFunc_end`,
  `Papers.«arxiv-2203.07696».sectorLatticeFunc_nonneg`,
  `Papers.«arxiv-2203.07696».strictAntiOn_sectorLatticeFunc`,
  `Papers.«arxiv-2203.07696».antitoneOn_sectorLatticeFunc`,
  `Papers.«arxiv-2203.07696».convexOn_sectorLatticeFunc`,
  `Papers.«arxiv-2203.07696».continuousOn_sectorLatticeFunc`,
  `Papers.«arxiv-2203.07696».hasDerivWithinAt_sectorLatticeFunc`,
  `Papers.«arxiv-2203.07696».abs_sectorLatticeFunc_sub_le`,
  `Papers.«arxiv-2203.07696».integral_sectorLatticeFunc`.
* `Papers.«arxiv-2203.07696».sum_ncard_paperBesselZero_sector_le_sum_floor`,
  `Papers.«arxiv-2203.07696».sum_floor_sectorLatticeFunc_dirichlet_lt`,
  `Papers.«arxiv-2203.07696».sum_ncard_paperBesselZero_sector_lt`.
* `Papers.«arxiv-2203.07696».paperBesselDerivZero_one_lt_sqrt_eight_mul`,
  `Papers.«arxiv-2203.07696».sum_ncard_paperBesselDerivZero_sector_gt_of_le_lowFreq`.
* `Papers.«arxiv-2203.07696».sum_floor_sectorLatticeFunc_le_sum_ncard_paperBesselDerivZero_sector`,
  `Papers.«arxiv-2203.07696».neumannTailIndex_sectorLatticeFunc_eq`,
  `Papers.«arxiv-2203.07696».neumannTailIndex_sectorLatticeFunc_lt`,
  `Papers.«arxiv-2203.07696».sector_neumann_convex_bound_ge`,
  `Papers.«arxiv-2203.07696».sum_floor_sectorLatticeFunc_neumann_gt`,
  `Papers.«arxiv-2203.07696».sum_ncard_paperBesselDerivZero_sector_gt_of_two_mul_sqrt_three_le`.
* `Papers.«arxiv-2203.07696».sum_ncard_paperBesselDerivZero_sector_gt`,
  `Papers.«arxiv-2203.07696».sum_ncard_paperBesselZero_halfDisk_lt`,
  `Papers.«arxiv-2203.07696».sum_ncard_paperBesselDerivZero_halfDisk_gt`,
  `Papers.«arxiv-2203.07696».not_neumannTailIndex_sectorLatticeFunc_lt_at_pi_div_four`.

## Source correspondence

Corresponds to `polya_balls_journal_arXiv_v4.tex`, Section 9
(`\label{sec:sectors}`, lines 1671–1734):
* Lines 1676–1693 (`g_{\lambda, \alpha}` profile, derivative enclosure, and integral evaluation):
  `sectorLatticeFunc`, `strictAntiOn_sectorLatticeFunc`, `antitoneOn_sectorLatticeFunc`,
  `convexOn_sectorLatticeFunc`, `continuousOn_sectorLatticeFunc`,
  `hasDerivWithinAt_sectorLatticeFunc`, `abs_sectorLatticeFunc_sub_le`,
  `integral_sectorLatticeFunc`.
* `\eqref{eq:NDsectineq}` and lines 1671–1695:
  `sum_ncard_paperBesselZero_sector_le_sum_floor`, `sum_floor_sectorLatticeFunc_dirichlet_lt`,
  `sum_ncard_paperBesselZero_sector_lt`, `sum_ncard_paperBesselZero_halfDisk_lt`.
* `\eqref{eq:lambdaNsecmin}` and lines 1697–1701:
  `paperBesselDerivZero_one_lt_sqrt_eight_mul`,
  `sum_ncard_paperBesselDerivZero_sector_gt_of_le_lowFreq`.
* `\eqref{eq:NNsectineq}`, `\eqref{eq:bMsector}`, and lines 1703–1734:
  `sum_floor_sectorLatticeFunc_le_sum_ncard_paperBesselDerivZero_sector`,
  `neumannTailIndex_sectorLatticeFunc_eq`, `neumannTailIndex_sectorLatticeFunc_lt`,
  `sector_neumann_convex_bound_ge`, `sum_floor_sectorLatticeFunc_neumann_gt`,
  `sum_ncard_paperBesselDerivZero_sector_gt_of_two_mul_sqrt_three_le`,
  `sum_ncard_paperBesselDerivZero_sector_gt`, `sum_ncard_paperBesselDerivZero_halfDisk_gt`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2203_07696

open Filter MeasureTheory Set
open scoped BigOperators Topology

/-! ### 1. Rescaled Sector Phase Profile `sectorLatticeFunc` -/

section SectorPhaseProfile

/-- Rescaled sector lattice phase profile $g_{\lambda, \alpha}(t) = G_\lambda(\pi t / \alpha)$. -/
def sectorLatticeFunc (lam α t : ℝ) : ℝ :=
  latticePhase lam (Real.pi * t / α)

/-- Unfolding formula for `sectorLatticeFunc`. -/
theorem sectorLatticeFunc_def (lam α t : ℝ) :
    sectorLatticeFunc lam α t = latticePhase lam (Real.pi * t / α) :=
  rfl

@[simp, grind =]
theorem sectorLatticeFunc_zero {lam α : ℝ} (hlam : 0 ≤ lam) :
    sectorLatticeFunc lam α 0 = lam / Real.pi := by
  rw [sectorLatticeFunc_def, mul_zero, zero_div, latticePhase_zero hlam]

@[simp, grind =]
theorem sectorLatticeFunc_end {lam α : ℝ} (hα : 0 < α) :
    sectorLatticeFunc lam α (α * lam / Real.pi) = 0 := by
  have harg : Real.pi * (α * lam / Real.pi) / α = lam := by field_simp [hα.ne', Real.pi_pos.ne']
  rw [sectorLatticeFunc_def, harg, latticePhase_self]

/-- Nonnegativity $0 \le g_{\lambda, \alpha}(t)$ across all $\lambda, \alpha, t \in \mathbb{R}$. -/
theorem sectorLatticeFunc_nonneg (lam α t : ℝ) : 0 ≤ sectorLatticeFunc lam α t :=
  latticePhase_nonneg lam (Real.pi * t / α)

private lemma mapsTo_pi_mul_div_Icc {lam α : ℝ} (hα : 0 < α) :
    MapsTo (fun t : ℝ ↦ Real.pi * t / α) (Set.Icc 0 (α * lam / Real.pi)) (Set.Icc 0 lam) := by
  intro t ht
  refine ⟨div_nonneg (mul_nonneg Real.pi_pos.le ht.1) hα.le, (div_le_iff₀ hα).mpr ?_⟩
  have hmul := mul_le_mul_of_nonneg_left ht.2 Real.pi_pos.le
  have hrhs : Real.pi * (α * lam / Real.pi) = lam * α := by field_simp [Real.pi_pos.ne']
  linarith

/-- Strict antitonicity of `sectorLatticeFunc lam α` on $[0, \alpha \lambda / \pi]$ for
$\alpha > 0$ and $\lambda > 0$. -/
theorem strictAntiOn_sectorLatticeFunc {lam α : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    StrictAntiOn (sectorLatticeFunc lam α) (Set.Icc 0 (α * lam / Real.pi)) := fun _ ha _ hb hab ↦
  strictAntiOn_latticePhase hlam (mapsTo_pi_mul_div_Icc hα ha) (mapsTo_pi_mul_div_Icc hα hb)
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab Real.pi_pos) hα)

/-- Antitonicity of `sectorLatticeFunc lam α` on $[0, \alpha \lambda / \pi]$ for $\alpha > 0$. -/
theorem antitoneOn_sectorLatticeFunc {lam α : ℝ} (hα : 0 < α) :
    AntitoneOn (sectorLatticeFunc lam α) (Set.Icc 0 (α * lam / Real.pi)) := fun _ ha _ hb hab ↦
  antitoneOn_latticePhase lam (div_nonneg (mul_nonneg Real.pi_pos.le ha.1) hα.le)
    (div_nonneg (mul_nonneg Real.pi_pos.le hb.1) hα.le)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab Real.pi_pos.le) hα.le)

/-- Convexity of `sectorLatticeFunc lam α` on $[0, \alpha \lambda / \pi]$ for $\alpha > 0$. -/
theorem convexOn_sectorLatticeFunc {lam α : ℝ} (hα : 0 < α) :
    ConvexOn ℝ (Set.Icc 0 (α * lam / Real.pi)) (sectorLatticeFunc lam α) := by
  refine ⟨convex_Icc 0 (α * lam / Real.pi), fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [sectorLatticeFunc_def, sectorLatticeFunc_def, sectorLatticeFunc_def,
    show Real.pi * (a • x + b • y) / α = a • (Real.pi * x / α) + b • (Real.pi * y / α) by
      simp only [smul_eq_mul]; ring]
  exact (convexOn_Ici_latticePhase lam).2
    (div_nonneg (mul_nonneg Real.pi_pos.le hx.1) hα.le)
    (div_nonneg (mul_nonneg Real.pi_pos.le hy.1) hα.le) ha hb hab

/-- Continuity of `sectorLatticeFunc lam α` on $[0, \alpha \lambda / \pi]$ for $\alpha > 0$. -/
theorem continuousOn_sectorLatticeFunc {lam α : ℝ} (hα : 0 < α) :
    ContinuousOn (sectorLatticeFunc lam α) (Set.Icc 0 (α * lam / Real.pi)) :=
  ((continuousOn_Ici_latticePhase lam).comp
    (by fun_prop : ContinuousOn (fun t : ℝ ↦ Real.pi * t / α) (Set.Icc 0 (α * lam / Real.pi)))
    fun _ ht ↦ div_nonneg (mul_nonneg Real.pi_pos.le ht.1) hα.le).congr fun _ _ ↦ rfl

private lemma hasDerivWithinAt_sectorLatticeFunc_Icc {lam α t : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (ht : t ∈ Set.Icc 0 (α * lam / Real.pi)) :
    HasDerivWithinAt (sectorLatticeFunc lam α)
      (-Real.arccos (Real.pi * t / (α * lam)) / α) (Set.Icc 0 (α * lam / Real.pi)) t := by
  have hlin : HasDerivWithinAt (fun u : ℝ ↦ Real.pi * u / α) (Real.pi / α)
      (Set.Icc 0 (α * lam / Real.pi)) t :=
    (((hasDerivAt_id' t).const_mul Real.pi).div_const α).hasDerivWithinAt.congr_deriv (by ring)
  refine (((hasDerivWithinAt_latticePhase hlam (mapsTo_pi_mul_div_Icc hα ht)).comp t hlin
    (mapsTo_pi_mul_div_Icc hα)).congr (fun _ _ ↦ rfl) rfl).congr_deriv ?_
  rw [div_div]; field_simp [hα.ne', Real.pi_pos.ne']

/-- Within-domain derivative
$g'_{\lambda, \alpha}(t) = -\arccos(\pi t / (\alpha \lambda)) / \alpha$ on
$[0, \alpha \lambda / \pi)$ for $\alpha > 0$ and $\lambda > 0$. -/
theorem hasDerivWithinAt_sectorLatticeFunc {lam α t : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (ht : t ∈ Set.Ico 0 (α * lam / Real.pi)) :
    HasDerivWithinAt (sectorLatticeFunc lam α)
      (-Real.arccos (Real.pi * t / (α * lam)) / α) (Set.Ico 0 (α * lam / Real.pi)) t :=
  (hasDerivWithinAt_sectorLatticeFunc_Icc hα hlam ⟨ht.1, ht.2.le⟩).mono Set.Ico_subset_Icc_self

/-- Uniform $\frac{1}{2}$-Lipschitz bound
$|g_{\lambda, \alpha}(z) - g_{\lambda, \alpha}(w)| \le \frac{1}{2} |z - w|$ on
$[0, \alpha \lambda / \pi]$ whenever $\alpha \ge \pi$ and $\lambda \ge 0$. -/
theorem abs_sectorLatticeFunc_sub_le {lam α : ℝ} (hα : Real.pi ≤ α) (hlam : 0 ≤ lam)
    {z w : ℝ} (hz : z ∈ Set.Icc 0 (α * lam / Real.pi))
    (hw : w ∈ Set.Icc 0 (α * lam / Real.pi)) :
    |sectorLatticeFunc lam α z - sectorLatticeFunc lam α w| ≤ (1 / 2) * |z - w| := by
  have hα_pos : 0 < α := Real.pi_pos.trans_le hα
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · rw [mul_zero, zero_div] at hz hw
    obtain rfl : z = 0 := le_antisymm hz.2 hz.1
    obtain rfl : w = 0 := le_antisymm hw.2 hw.1
    simp
  · have hbound : ∀ t ∈ Set.Icc 0 (α * lam / Real.pi),
        ‖-Real.arccos (Real.pi * t / (α * lam)) / α‖ ≤ (1 / 2 : ℝ) := fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (Real.arccos_nonneg _),
        abs_of_pos hα_pos, div_le_iff₀ hα_pos]
      have harc : Real.arccos (Real.pi * t / (α * lam)) ≤ Real.arccos 0 :=
        Real.arccos_le_arccos (div_nonneg (mul_nonneg Real.pi_pos.le ht.1) (by positivity))
      rw [Real.arccos_zero] at harc; linarith
    simpa [Real.norm_eq_abs] using
      (convex_Icc 0 (α * lam / Real.pi)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t ht ↦ hasDerivWithinAt_sectorLatticeFunc_Icc hα_pos hlam_pos ht) hbound hw hz

/-- Exact sector phase integral
$\int_0^{\alpha \lambda / \pi} g_{\lambda, \alpha}(t)\,dt = \alpha \lambda^2 / (8\pi)$ for
$\alpha > 0$ and $\lambda \ge 0$. -/
theorem integral_sectorLatticeFunc {lam α : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) :
    (∫ t in (0 : ℝ)..(α * lam / Real.pi), sectorLatticeFunc lam α t) =
      α * lam ^ 2 / (8 * Real.pi) := by
  have hc : Real.pi / α ≠ 0 := div_ne_zero Real.pi_pos.ne' hα.ne'
  have heq : sectorLatticeFunc lam α = fun t : ℝ ↦ latticePhase lam ((Real.pi / α) * t) := by
    ext t; rw [sectorLatticeFunc_def, div_mul_eq_mul_div]
  have hend : (Real.pi / α) * (α * lam / Real.pi) = lam := by field_simp [hα.ne', Real.pi_pos.ne']
  rw [heq, intervalIntegral.integral_comp_mul_left (latticePhase lam) hc, mul_zero, hend,
    integral_latticePhase hlam, smul_eq_mul, inv_div]
  field_simp [Real.pi_pos.ne']

end SectorPhaseProfile

/-! ### 2. Dirichlet Half-Disk-Containing Sector Bounds -/

section SectorDirichlet

/-- Upper enclosure of the planar sector Dirichlet Bessel-zero count by the shifted floor sum of
`sectorLatticeFunc` for $\alpha > 0$ and $\lambda \ge 0$. -/
theorem sum_ncard_paperBesselZero_sector_le_sum_floor {lam α : ℝ} (hα : 0 < α)
    (hlam : 0 ≤ lam) :
    (∑ m ∈ Finset.Icc 1 ⌊α * lam / Real.pi⌋₊,
      {k : ℕ | 1 ≤ k ∧ paperBesselZero ((m : ℝ) * Real.pi / α) k ≤ lam}.ncard) ≤
      ∑ m ∈ Finset.Icc 1 ⌊α * lam / Real.pi⌋₊, ⌊sectorLatticeFunc lam α (m : ℝ) + 1 / 4⌋₊ := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · rw [mul_zero, zero_div, Nat.floor_zero]; simp
  · refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm_le : (m : ℝ) ≤ α * lam / Real.pi :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans (Nat.floor_le (by positivity))
    have hmem : (m : ℝ) * Real.pi / α ∈ Set.Icc 0 lam := by
      simpa only [mul_comm Real.pi (m : ℝ)] using
        mapsTo_pi_mul_div_Icc hα ⟨Nat.cast_nonneg m, hm_le⟩
    refine (ncard_paperBesselZero_le_floor hmem.1).trans_eq ?_
    rw [dirichletPhaseBound_eq, Real.realBesselPhase_of_ge hmem.1 hmem.2, sectorLatticeFunc_def,
      mul_comm Real.pi (m : ℝ), latticePhase_of_mem_Icc hlam_pos hmem]

/-- Strict Dirichlet floor-sum Weyl inequality
$\sum_{m = 1}^{\lfloor \alpha \lambda / \pi \rfloor}
\lfloor g_{\lambda, \alpha}(m) + 1 / 4 \rfloor < \alpha \lambda^2 / (8\pi)$ for $\alpha \ge \pi$
and $\lambda > 0$. -/
theorem sum_floor_sectorLatticeFunc_dirichlet_lt {lam α : ℝ} (hα : Real.pi ≤ α)
    (hlam : 0 < lam) :
    (∑ m ∈ Finset.Icc 1 ⌊α * lam / Real.pi⌋₊,
      (⌊sectorLatticeFunc lam α (m : ℝ) + 1 / 4⌋₊ : ℝ)) < α * lam ^ 2 / (8 * Real.pi) := by
  have hα_pos : 0 < α := Real.pi_pos.trans_le hα
  have hb_pos : 0 < α * lam / Real.pi := div_pos (mul_pos hα_pos hlam) Real.pi_pos
  have hg0_pos : 0 < sectorLatticeFunc lam α 0 := by
    rw [sectorLatticeFunc_zero hlam.le]; exact div_pos hlam Real.pi_pos
  have hlt := dirichlet_convex_lattice_half_sum_lt hb_pos
    (fun t _ ↦ sectorLatticeFunc_nonneg lam α t) (antitoneOn_sectorLatticeFunc hα_pos)
    (convexOn_sectorLatticeFunc hα_pos) hg0_pos (sectorLatticeFunc_end hα_pos)
    (fun _ hz _ hw ↦ abs_sectorLatticeFunc_sub_le hα hlam.le hz hw)
  rwa [integral_sectorLatticeFunc hα_pos hlam.le] at hlt

/-- **Dirichlet Bessel-zero count bound for sectors containing a half-disk**: for $\alpha \ge \pi$
and $\lambda > 0$,
$$\sum_{m = 1}^{\lfloor \alpha \lambda / \pi \rfloor}
  \#\{k \in \mathbb{N} : j_{m\pi/\alpha, k} \le \lambda\} < \frac{\alpha \lambda^2}{8\pi}.$$ -/
theorem sum_ncard_paperBesselZero_sector_lt {lam α : ℝ} (hα : Real.pi ≤ α) (hlam : 0 < lam) :
    ((∑ m ∈ Finset.Icc 1 ⌊α * lam / Real.pi⌋₊,
      {k : ℕ | 1 ≤ k ∧ paperBesselZero ((m : ℝ) * Real.pi / α) k ≤ lam}.ncard : ℕ) : ℝ) <
      α * lam ^ 2 / (8 * Real.pi) := by
  have hle : ((∑ m ∈ Finset.Icc 1 ⌊α * lam / Real.pi⌋₊,
      {k : ℕ | 1 ≤ k ∧ paperBesselZero ((m : ℝ) * Real.pi / α) k ≤ lam}.ncard : ℕ) : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 ⌊α * lam / Real.pi⌋₊,
        (⌊sectorLatticeFunc lam α (m : ℝ) + 1 / 4⌋₊ : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr
      (sum_ncard_paperBesselZero_sector_le_sum_floor (Real.pi_pos.trans_le hα) hlam.le)
  exact hle.trans_lt (sum_floor_sectorLatticeFunc_dirichlet_lt hα hlam)

end SectorDirichlet

/-! ### 3. Low-Frequency Neumann Bessel-Root and Sector Count Bounds -/

section SectorLowFreqNeumann

private lemma arccos_le_pi_div_two_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.arccos t ≤ Real.pi / 2 - t := by
  have hmem1 : Real.pi / 2 - t ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_pos]⟩
  have hmem2 : Real.arccos t ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg t, Real.arccos_le_pi t⟩
  by_contra! hlt
  have hcos := Real.strictAntiOn_cos hmem1 hmem2 hlt
  rw [Real.cos_pi_div_two_sub, Real.cos_arccos (by linarith) ht1] at hcos
  linarith [Real.sin_le ht0]

/-- First positive Bessel-derivative root bound $j'_{\nu, 1} < \sqrt{8\nu}$ across
$\nu \in [1 / 2, 3]$. -/
theorem paperBesselDerivZero_one_lt_sqrt_eight_mul {nu : ℝ}
    (hnu : nu ∈ Set.Icc (1 / 2 : ℝ) 3) :
    paperBesselDerivZero nu 1 < Real.sqrt (8 * nu) := by
  have hnu_pos : 0 < nu := by linarith [hnu.1]
  rw [paperBesselDerivZero_of_pos hnu_pos le_rfl]
  refine (Real.besselJDerivPosZero_lt_olverNeumannZero hnu_pos.le 0).trans_le ?_
  have hnu_le_sqrt : nu ≤ Real.sqrt (8 * nu) := Real.le_sqrt_of_sq_le (by nlinarith [hnu.1, hnu.2])
  rw [← (Real.strictMonoOn_realBesselPhase hnu_pos.le).le_iff_le
    (Real.le_olverNeumannZero hnu_pos.le 0) hnu_le_sqrt,
    Real.realBesselPhase_olverNeumannZero hnu_pos 0, Nat.cast_zero, zero_add,
    Real.realBesselPhase_of_ge hnu_pos.le hnu_le_sqrt, Real.sq_sqrt (by positivity)]
  have hquot : nu / Real.sqrt (8 * nu) = Real.sqrt (nu / 8) := by
    have hpos : 0 < Real.sqrt (8 * nu) := Real.sqrt_pos.mpr (by positivity)
    rw [div_eq_iff hpos.ne', ← Real.sqrt_mul (by positivity)]
    rw [show nu / 8 * (8 * nu) = nu ^ 2 by ring, Real.sqrt_sq hnu_pos.le]
  rw [hquot]
  have ht1 : Real.sqrt (nu / 8) ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [hnu.2])
  have harc := arccos_le_pi_div_two_sub (Real.sqrt_nonneg _) ht1
  have hsec : (7 * nu + 9) / 50 ≤ Real.sqrt (nu / 8) :=
    Real.le_sqrt_of_sq_le (by nlinarith [hnu.1, hnu.2])
  have hlin_ub : (1 / 4) * Real.pi + nu * Real.arccos (Real.sqrt (nu / 8)) ≤
      (167 / 200) * nu + 539 / 400 := by
    have hmul : nu * Real.arccos (Real.sqrt (nu / 8)) ≤ nu * (Real.pi / 2 - (7 * nu + 9) / 50) :=
      mul_le_mul_of_nonneg_left (by linarith) hnu_pos.le
    nlinarith [sq_nonneg (nu - 2), Real.pi_lt_d2]
  have hsqrt_lb : (167 / 200) * nu + 539 / 400 ≤ Real.sqrt (8 * nu - nu ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [hnu.1, hnu.2])
  linarith

private lemma one_le_ncard_paperBesselDerivZero_of_pos {nu lam : ℝ} (hnu : 0 < nu)
    (h1 : paperBesselDerivZero nu 1 ≤ lam) :
    1 ≤ {k : ℕ | 1 ≤ k ∧ paperBesselDerivZero nu k ≤ lam}.ncard := by
  rw [ncard_paperBesselDerivZero_pos_eq hnu lam]
  rw [paperBesselDerivZero_of_pos hnu le_rfl, Nat.sub_self] at h1
  obtain ⟨M, hM⟩ :=
    (tendsto_atTop_atTop.mp (Real.tendsto_besselJDerivPosZero_atTop hnu.le)) (lam + 1)
  have hfin : {k : ℕ | Real.besselJDerivPosZero nu k ≤ lam}.Finite :=
    (Finset.finite_toSet (Finset.range M)).subset fun k hk ↦
      Finset.mem_coe.mpr (Finset.mem_range.mpr (by
        rw [Set.mem_ofPred_eq] at hk; by_contra! hge; linarith [hk, hM k hge]))
  exact (Set.ncard_pos hfin).mpr ⟨0, h1⟩

/-- **Low-frequency Neumann sector Bessel-root count bound**: for $\alpha \in [\pi, 2\pi]$ and
$0 < \lambda \le 2 \sqrt{6\pi / \alpha}$,
$$\frac{\alpha \lambda^2}{8\pi} < \sum_{m = 0}^{\lfloor \alpha \lambda / \pi \rfloor}
  \#\{k \in \mathbb{N} : j'_{m\pi/\alpha, k} \le \lambda\}.$$ -/
theorem sum_ncard_paperBesselDerivZero_sector_gt_of_le_lowFreq {lam α : ℝ}
    (hα1 : Real.pi ≤ α) (hα2 : α ≤ 2 * Real.pi)
    (hlam0 : 0 < lam) (hlam : lam ≤ 2 * Real.sqrt (6 * Real.pi / α)) :
    α * lam ^ 2 / (8 * Real.pi) <
      ((∑ m ∈ Finset.Icc 0 ⌊α * lam / Real.pi⌋₊,
        {k : ℕ | 1 ≤ k ∧ paperBesselDerivZero ((m : ℝ) * Real.pi / α) k ≤ lam}.ncard : ℕ) : ℝ) := by
  have hα_pos : 0 < α := Real.pi_pos.trans_le hα1
  set s : ℝ := α * lam ^ 2 / (8 * Real.pi)
  have hs_nn : 0 ≤ s := by positivity
  have hlam_sq : lam ^ 2 ≤ 24 * Real.pi / α := by
    have hsq := mul_self_le_mul_self hlam0.le hlam
    have hrhs : (2 * Real.sqrt (6 * Real.pi / α)) ^ 2 = 24 * Real.pi / α := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    nlinarith
  have hs_le3 : s ≤ 3 := by
    dsimp only [s]; rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hlam_sq hα_pos.le
    have hrhs : α * (24 * Real.pi / α) = 24 * Real.pi := by field_simp [hα_pos.ne']
    linarith
  set N : ℕ := ⌊s⌋₊
  have hN_le_s : (N : ℝ) ≤ s := Nat.floor_le hs_nn
  have hN_le3 : N ≤ 3 := (Nat.floor_mono hs_le3).trans_eq (by norm_num)
  have hN_le_floor : N ≤ ⌊α * lam / Real.pi⌋₊ := by
    refine Nat.le_floor ?_
    rcases Nat.eq_zero_or_pos N with hN0 | hN_pos
    · rw [hN0, Nat.cast_zero]; positivity
    · have hNR1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
      have hNR3 : (N : ℝ) ≤ 3 := by exact_mod_cast hN_le3
      have h1_le_div : 1 ≤ α / Real.pi := (one_le_div Real.pi_pos).mpr hα1
      have hsq_b : (N : ℝ) ^ 2 ≤ (α * lam / Real.pi) ^ 2 := by
        rw [show (α * lam / Real.pi) ^ 2 = (α / Real.pi) * (8 * s) by
          dsimp only [s]; field_simp [Real.pi_pos.ne']]
        nlinarith
      nlinarith [div_pos (mul_pos hα_pos hlam0) Real.pi_pos]
  have hterm_ge1 : ∀ m ∈ Finset.Icc 0 N,
      1 ≤ {k : ℕ | 1 ≤ k ∧ paperBesselDerivZero ((m : ℝ) * Real.pi / α) k ≤ lam}.ncard := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [Nat.cast_zero, zero_mul, zero_div, ncard_paperBesselDerivZero_zero_eq hlam0.le]; omega
    · have hmR1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      have hm_le_N : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
      have hmR3 : (m : ℝ) ≤ 3 := hm_le_N.trans (by exact_mod_cast hN_le3)
      set nu : ℝ := (m : ℝ) * Real.pi / α
      have hnu_lb : (1 / 2 : ℝ) ≤ nu := (le_div_iff₀ hα_pos).mpr (by nlinarith [Real.pi_pos])
      have hnu_ub : nu ≤ 3 := (div_le_iff₀ hα_pos).mpr (by nlinarith [Real.pi_pos])
      have hroot_lt := paperBesselDerivZero_one_lt_sqrt_eight_mul ⟨hnu_lb, hnu_ub⟩
      have hsqrt_le : Real.sqrt (8 * nu) ≤ lam := by
        rw [← Real.sqrt_sq hlam0.le]
        refine Real.sqrt_le_sqrt ?_
        have h8nu : 8 * nu ≤ 8 * s * Real.pi / α := by
          rw [show 8 * nu = 8 * (m : ℝ) * Real.pi / α by dsimp only [nu]; ring]
          exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hα_pos.le
        have hid : 8 * s * Real.pi / α = lam ^ 2 := by
          dsimp only [s]; field_simp [hα_pos.ne', Real.pi_pos.ne']
        linarith
      exact one_le_ncard_paperBesselDerivZero_of_pos (by linarith) (hroot_lt.le.trans hsqrt_le)
  have hsum_ge : N + 1 ≤ ∑ m ∈ Finset.Icc 0 ⌊α * lam / Real.pi⌋₊,
      {k : ℕ | 1 ≤ k ∧ paperBesselDerivZero ((m : ℝ) * Real.pi / α) k ≤ lam}.ncard :=
    calc N + 1 = ∑ _ ∈ Finset.Icc 0 N, 1 := by simp
      _ ≤ ∑ m ∈ Finset.Icc 0 N,
            {k : ℕ | 1 ≤ k ∧ paperBesselDerivZero ((m : ℝ) * Real.pi / α) k ≤ lam}.ncard :=
          Finset.sum_le_sum hterm_ge1
      _ ≤ ∑ m ∈ Finset.Icc 0 ⌊α * lam / Real.pi⌋₊,
            {k : ℕ | 1 ≤ k ∧ paperBesselDerivZero ((m : ℝ) * Real.pi / α) k ≤ lam}.ncard :=
          Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hN_le_floor)
  have hs_lt : s < ((N + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one s
  exact hs_lt.trans_le (Nat.cast_le.mpr hsum_ge)

end SectorLowFreqNeumann

/-! ### 4. High-Frequency Neumann Floor-Sum and Sector Count Bounds -/

section SectorHighFreqNeumann

/-- Lower enclosure of the planar sector Neumann Bessel-derivative zero count by the `+ 3 / 4`
floor sum of `sectorLatticeFunc` for $\alpha > 0$ and $\lambda \ge 0$. -/
theorem sum_floor_sectorLatticeFunc_le_sum_ncard_paperBesselDerivZero_sector {lam α : ℝ}
    (hα : 0 < α) (hlam : 0 ≤ lam) :
    (∑ m ∈ Finset.Icc 0 ⌊α * lam / Real.pi⌋₊, ⌊sectorLatticeFunc lam α (m : ℝ) + 3 / 4⌋₊) ≤
      ∑ m ∈ Finset.Icc 0 ⌊α * lam / Real.pi⌋₊,
        {k : ℕ | 1 ≤ k ∧ paperBesselDerivZero ((m : ℝ) * Real.pi / α) k ≤ lam}.ncard := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · rw [mul_zero, zero_div, Nat.floor_zero, Finset.Icc_self, Finset.sum_singleton,
      Finset.sum_singleton, Nat.cast_zero, sectorLatticeFunc_zero le_rfl, zero_div, zero_add]
    rw [Nat.floor_eq_zero.mpr (by norm_num)]
    exact Nat.zero_le _
  · refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm_le : (m : ℝ) ≤ α * lam / Real.pi :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans (Nat.floor_le (by positivity))
    have hmem : (m : ℝ) * Real.pi / α ∈ Set.Icc 0 lam := by
      simpa only [mul_comm Real.pi (m : ℝ)] using
        mapsTo_pi_mul_div_Icc hα ⟨Nat.cast_nonneg m, hm_le⟩
    refine le_trans ?_ (floor_le_ncard_paperBesselDerivZero hmem.1)
    rw [neumannPhaseBound_eq, Real.realBesselPhase_of_ge hmem.1 hmem.2, sectorLatticeFunc_def,
      mul_comm Real.pi (m : ℝ), latticePhase_of_mem_Icc hlam_pos hmem]

/-- Inverse-floor evaluation
$M_{g_{\lambda, \alpha}, 0} = \lfloor (\alpha / \pi) G_\lambda^{-1}(1 / 4) \rfloor + 1$ for
$\alpha > 0$ and $\lambda \ge \pi / 4$. -/
theorem neumannTailIndex_sectorLatticeFunc_eq {lam α : ℝ} (hα : 0 < α)
    (hlam : Real.pi / 4 ≤ lam) :
    neumannTailIndex (α * lam / Real.pi) (sectorLatticeFunc lam α) =
      ⌊(α / Real.pi) * latticePhaseInv lam (1 / 4)⌋₊ + 1 := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  have hb_pos : 0 < α * lam / Real.pi := div_pos (mul_pos hα hlam_pos) Real.pi_pos
  have hg0 : (1 / 4 : ℝ) ≤ sectorLatticeFunc lam α 0 := by
    rw [sectorLatticeFunc_zero hlam_pos.le, div_le_div_iff₀ (by norm_num) Real.pi_pos]
    linarith
  refine neumannTailIndex_eq_floor_inv_add_one
    (gInv := fun y ↦ (α / Real.pi) * latticePhaseInv lam y)
    hb_pos (strictAntiOn_sectorLatticeFunc hα hlam_pos) hg0 fun y hy ↦ ?_
  rw [sectorLatticeFunc_zero hlam_pos.le] at hy
  have hz := latticePhaseInv_mem_Icc hlam_pos hy
  refine ⟨⟨mul_nonneg (by positivity) hz.1, ?_⟩, ?_⟩
  · calc (α / Real.pi) * latticePhaseInv lam y ≤ (α / Real.pi) * lam :=
          mul_le_mul_of_nonneg_left hz.2 (by positivity)
      _ = α * lam / Real.pi := by ring
  · rw [sectorLatticeFunc_def,
      show Real.pi * ((α / Real.pi) * latticePhaseInv lam y) / α = latticePhaseInv lam y by
        field_simp [hα.ne', Real.pi_pos.ne'],
      latticePhase_latticePhaseInv hlam_pos hy]

/-- Strict tail-index enclosure
$M_{g_{\lambda, \alpha}, 0} < \alpha \lambda / \pi$ for $\alpha \ge \pi$ and $\lambda \ge 2$. -/
theorem neumannTailIndex_sectorLatticeFunc_lt {lam α : ℝ} (hα : Real.pi ≤ α) (hlam : 2 ≤ lam) :
    (neumannTailIndex (α * lam / Real.pi) (sectorLatticeFunc lam α) : ℝ) <
      α * lam / Real.pi := by
  have hα_pos : 0 < α := Real.pi_pos.trans_le hα
  have hpi4 : Real.pi / 4 ≤ lam := by linarith [Real.pi_lt_four]
  have hlam_pos : 0 < lam := by linarith
  have hq_mem : (1 / 4 : ℝ) ∈ Set.Icc 0 (lam / Real.pi) :=
    ⟨by norm_num, (div_le_div_iff₀ (by norm_num) Real.pi_pos).mpr (by linarith)⟩
  have hinv_nn : 0 ≤ latticePhaseInv lam (1 / 4) := (latticePhaseInv_mem_Icc hlam_pos hq_mem).1
  rw [neumannTailIndex_sectorLatticeFunc_eq hα_pos hpi4, Nat.cast_add, Nat.cast_one]
  have hfl_le := Nat.floor_le (a := (α / Real.pi) * latticePhaseInv lam (1 / 4)) (by positivity)
  have hmul_lt : (α / Real.pi) * latticePhaseInv lam (1 / 4) < (α / Real.pi) * (lam - 1) :=
    mul_lt_mul_of_pos_left (latticePhaseInv_quarter_lt_sub_one hlam) (by positivity)
  have hdiv_ge1 : 1 ≤ α / Real.pi := (one_le_div Real.pi_pos).mpr hα
  linarith [show (α / Real.pi) * (lam - 1) = α * lam / Real.pi - α / Real.pi by ring]

/-- **Convex Neumann lower bound for sectors**: for $\alpha \ge \pi$ and $\lambda \ge \pi / 4$,
$$\frac{\alpha \lambda^2}{8\pi} -
  \frac{\alpha \lambda / \pi - 3 M_{g_{\lambda, \alpha}, 0}}{8} \le
  \sum_{m = 0}^{\lfloor \alpha \lambda / \pi \rfloor}
    \lfloor g_{\lambda, \alpha}(m) + 3 / 4 \rfloor.$$ -/
theorem sector_neumann_convex_bound_ge {lam α : ℝ} (hα : Real.pi ≤ α)
    (hlam : Real.pi / 4 ≤ lam) :
    α * lam ^ 2 / (8 * Real.pi) -
        (α * lam / Real.pi -
          3 * (neumannTailIndex (α * lam / Real.pi) (sectorLatticeFunc lam α) : ℝ)) / 8 ≤
      ((∑ m ∈ Finset.Icc 0 ⌊α * lam / Real.pi⌋₊,
        ⌊sectorLatticeFunc lam α (m : ℝ) + 3 / 4⌋₊ : ℕ) : ℝ) := by
  have hα_pos : 0 < α := Real.pi_pos.trans_le hα
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  set b : ℝ := α * lam / Real.pi
  have hb_pos : 0 < b := div_pos (mul_pos hα_pos hlam_pos) Real.pi_pos
  have hg0 : (1 / 4 : ℝ) ≤ sectorLatticeFunc lam α 0 := by
    rw [sectorLatticeFunc_zero hlam_pos.le, div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith
  by_cases hM0 : (neumannTailIndex b (sectorLatticeFunc lam α) : ℝ) ≤ b
  · have hge := neumann_convex_lattice_sum_ge hb_pos (fun t _ ↦ sectorLatticeFunc_nonneg lam α t)
      (antitoneOn_sectorLatticeFunc hα_pos) (convexOn_sectorLatticeFunc hα_pos) hg0
      (sectorLatticeFunc_end hα_pos) (fun _ hz _ hw ↦ abs_sectorLatticeFunc_sub_le hα hlam_pos.le
        hz hw) hM0
    rwa [integral_sectorLatticeFunc hα_pos hlam_pos.le] at hge
  · push Not at hM0
    have hlam_lt2 : lam < 2 := by
      by_contra! hge2; exact hM0.not_ge (neumannTailIndex_sectorLatticeFunc_lt hα hge2).le
    have hq_mem : (1 / 4 : ℝ) ∈ Set.Icc 0 (lam / Real.pi) :=
      ⟨by norm_num, (div_le_div_iff₀ (by norm_num) Real.pi_pos).mpr (by linarith)⟩
    have hinv_nn : 0 ≤ latticePhaseInv lam (1 / 4) := (latticePhaseInv_mem_Icc hlam_pos hq_mem).1
    have hhalf_lt : latticePhase lam (lam / 2) < 1 / 4 := by
      rw [latticePhase_of_mem_Icc hlam_pos ⟨by linarith, by linarith⟩]
      have hrad : Real.sqrt (lam ^ 2 - (lam / 2) ^ 2) = lam * Real.sqrt 3 / 2 := by
        rw [show lam ^ 2 - (lam / 2) ^ 2 = (lam / 2) ^ 2 * 3 by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]; ring
      have harc : Real.arccos ((lam / 2) / lam) = Real.pi / 3 := by
        rw [show (lam / 2) / lam = 1 / 2 by field_simp [hlam_pos.ne'], ← Real.cos_pi_div_three,
          Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
      rw [hrad, harc, div_lt_iff₀ Real.pi_pos]
      have hsq3 : Real.sqrt 3 < 7 / 4 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 4)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      nlinarith [Real.pi_gt_three]
    have hinv_lt_half : latticePhaseInv lam (1 / 4) < lam / 2 := by
      by_contra! hge_half
      exact hhalf_lt.not_ge
        ((le_latticePhaseInv_iff hlam_pos hq_mem ⟨by linarith, by linarith⟩).mp hge_half)
    have hM0_eq := neumannTailIndex_sectorLatticeFunc_eq hα_pos hlam
    have hfl_le := Nat.floor_le (a := (α / Real.pi) * latticePhaseInv lam (1 / 4)) (by positivity)
    have hmul_half : (α / Real.pi) * latticePhaseInv lam (1 / 4) < b / 2 :=
      calc (α / Real.pi) * latticePhaseInv lam (1 / 4) < (α / Real.pi) * (lam / 2) :=
            mul_lt_mul_of_pos_left hinv_lt_half (by positivity)
        _ = b / 2 := by dsimp only [b]; ring
    have hb_lt2 : b < 2 := by
      change b < (neumannTailIndex (α * lam / Real.pi) (sectorLatticeFunc lam α) : ℝ) at hM0
      rw [hM0_eq, Nat.cast_add, Nat.cast_one] at hM0; linarith
    have hM0_one : neumannTailIndex b (sectorLatticeFunc lam α) = 1 := by
      change neumannTailIndex (α * lam / Real.pi) (sectorLatticeFunc lam α) = 1
      rw [hM0_eq, Nat.floor_eq_zero.mpr (by linarith)]
    have hb_lt1 : b < 1 := by rwa [hM0_one, Nat.cast_one] at hM0
    have hlam_lt1 : lam < 1 := by
      have hdiv_ge1 : 1 ≤ α / Real.pi := (one_le_div Real.pi_pos).mpr hα
      nlinarith [show b = (α / Real.pi) * lam by dsimp only [b]; ring]
    have hlhs_lt1 : α * lam ^ 2 / (8 * Real.pi) -
        (b - 3 * (neumannTailIndex b (sectorLatticeFunc lam α) : ℝ)) / 8 < 1 := by
      rw [hM0_one, Nat.cast_one, show α * lam ^ 2 / (8 * Real.pi) = b * lam / 8 by
        dsimp only [b]; ring]
      nlinarith
    have h0_ge1 : 1 ≤ ⌊sectorLatticeFunc lam α ((0 : ℕ) : ℝ) + 3 / 4⌋₊ :=
      Nat.le_floor (by rw [Nat.cast_zero]; linarith)
    have hsum_ge1 : 1 ≤ ∑ m ∈ Finset.Icc 0 ⌊b⌋₊, ⌊sectorLatticeFunc lam α (m : ℝ) + 3 / 4⌋₊ :=
      h0_ge1.trans (Finset.single_le_sum
        (f := fun m : ℕ ↦ ⌊sectorLatticeFunc lam α (m : ℝ) + 3 / 4⌋₊)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le ⌊b⌋₊⟩))
    exact hlhs_lt1.le.trans (by exact_mod_cast hsum_ge1)

/-- Strict Neumann floor-sum Weyl inequality
$\alpha \lambda^2 / (8\pi) < \sum_{m = 0}^{\lfloor \alpha \lambda / \pi \rfloor}
\lfloor g_{\lambda, \alpha}(m) + 3 / 4 \rfloor$ for $\alpha \ge \pi$ and
$\lambda \ge 2\sqrt{3}$. -/
theorem sum_floor_sectorLatticeFunc_neumann_gt {lam α : ℝ} (hα : Real.pi ≤ α)
    (hlam : 2 * Real.sqrt 3 ≤ lam) :
    α * lam ^ 2 / (8 * Real.pi) <
      ((∑ m ∈ Finset.Icc 0 ⌊α * lam / Real.pi⌋₊,
        ⌊sectorLatticeFunc lam α (m : ℝ) + 3 / 4⌋₊ : ℕ) : ℝ) := by
  have hα_pos : 0 < α := Real.pi_pos.trans_le hα
  have h3_lt : (3 : ℝ) < lam := three_lt_two_mul_sqrt_three.trans_le hlam
  have hpi4 : Real.pi / 4 ≤ lam := by linarith [Real.pi_lt_four]
  have hconv := sector_neumann_convex_bound_ge hα hpi4
  have hM0_eq := neumannTailIndex_sectorLatticeFunc_eq hα_pos hpi4
  obtain ⟨hden_pos, hr1_lt⟩ := r1_pi_div_three_lt_two_mul_sqrt_three
  have hsigma : Real.pi / 3 ∈ Set.Ioc 0 (Real.pi / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hr1_eq : r1Threshold (Real.pi / 3) = (3 * Real.pi) / (6 * Real.sqrt 3 - 2 * Real.pi) := by
    rw [r1Threshold_def, Real.sin_pi_div_three, Real.cos_pi_div_three]
    have hne : 4 * (Real.sqrt 3 / 2 - Real.pi / 3 * (1 / 2)) ≠ 0 := by linarith
    rw [div_eq_div_iff hne hden_pos.ne']; ring
  have hinv_ge : lam * (1 / 2) ≤ latticePhaseInv lam (1 / 4) := by
    have h := mul_cos_le_latticePhaseInv_quarter hsigma (hr1_eq ▸ hr1_lt.le.trans hlam)
    rwa [Real.cos_pi_div_three] at h
  have hM0_gt : (α / Real.pi) * latticePhaseInv lam (1 / 4) <
      (neumannTailIndex (α * lam / Real.pi) (sectorLatticeFunc lam α) : ℝ) := by
    rw [hM0_eq, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
  have hmul : (α / Real.pi) * (lam / 2) ≤ (α / Real.pi) * latticePhaseInv lam (1 / 4) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hb_pos : 0 < α * lam / Real.pi := div_pos (mul_pos hα_pos (by linarith)) Real.pi_pos
  have hid : 3 * ((α / Real.pi) * (lam / 2)) = (3 / 2) * (α * lam / Real.pi) := by ring
  linarith

/-- **High-frequency Neumann Bessel-derivative count bound for sectors**: for $\alpha \ge \pi$ and
$\lambda \ge 2\sqrt{3}$,
$$\frac{\alpha \lambda^2}{8\pi} < \sum_{m = 0}^{\lfloor \alpha \lambda / \pi \rfloor}
  \#\{k \in \mathbb{N} : j'_{m\pi/\alpha, k} \le \lambda\}.$$ -/
theorem sum_ncard_paperBesselDerivZero_sector_gt_of_two_mul_sqrt_three_le {lam α : ℝ}
    (hα : Real.pi ≤ α) (hlam : 2 * Real.sqrt 3 ≤ lam) :
    α * lam ^ 2 / (8 * Real.pi) <
      ((∑ m ∈ Finset.Icc 0 ⌊α * lam / Real.pi⌋₊,
        {k : ℕ | 1 ≤ k ∧ paperBesselDerivZero ((m : ℝ) * Real.pi / α) k ≤ lam}.ncard : ℕ) : ℝ) :=
  (sum_floor_sectorLatticeFunc_neumann_gt hα hlam).trans_le
    (Nat.cast_le.mpr (sum_floor_sectorLatticeFunc_le_sum_ncard_paperBesselDerivZero_sector
      (Real.pi_pos.trans_le hα) (le_trans (by positivity) hlam)))

end SectorHighFreqNeumann

/-! ### 5. Combined Half-Disk-Containing Neumann Bound and Specialization Witnesses -/

section CombinedAndWitnesses

/-- **Neumann Bessel-derivative count bound across all positive frequencies for sectors containing
a half-disk**: for $\alpha \in [\pi, 2\pi]$ and $\lambda > 0$,
$$\frac{\alpha \lambda^2}{8\pi} < \sum_{m = 0}^{\lfloor \alpha \lambda / \pi \rfloor}
  \#\{k \in \mathbb{N} : j'_{m\pi/\alpha, k} \le \lambda\}.$$ -/
theorem sum_ncard_paperBesselDerivZero_sector_gt {lam α : ℝ} (hα1 : Real.pi ≤ α)
    (hα2 : α ≤ 2 * Real.pi) (hlam : 0 < lam) :
    α * lam ^ 2 / (8 * Real.pi) <
      ((∑ m ∈ Finset.Icc 0 ⌊α * lam / Real.pi⌋₊,
        {k : ℕ | 1 ≤ k ∧ paperBesselDerivZero ((m : ℝ) * Real.pi / α) k ≤ lam}.ncard : ℕ) : ℝ) := by
  by_cases hlow : lam ≤ 2 * Real.sqrt (6 * Real.pi / α)
  · exact sum_ncard_paperBesselDerivZero_sector_gt_of_le_lowFreq hα1 hα2 hlam hlow
  · push Not at hlow
    have h3_le : 3 ≤ 6 * Real.pi / α :=
      (le_div_iff₀ (Real.pi_pos.trans_le hα1)).mpr (by linarith)
    exact sum_ncard_paperBesselDerivZero_sector_gt_of_two_mul_sqrt_three_le hα1
      (by linarith [Real.sqrt_le_sqrt h3_le])

/-- Concrete half-disk ($\alpha = \pi$) Dirichlet specialization: for every $\lambda > 0$,
$\sum_{m = 1}^{\lfloor \lambda \rfloor} \#\{k \ge 1 : j_{m, k} \le \lambda\} < \lambda^2 / 8$. -/
theorem sum_ncard_paperBesselZero_halfDisk_lt {lam : ℝ} (hlam : 0 < lam) :
    ((∑ m ∈ Finset.Icc 1 ⌊lam⌋₊,
      {k : ℕ | 1 ≤ k ∧ paperBesselZero (m : ℝ) k ≤ lam}.ncard : ℕ) : ℝ) < lam ^ 2 / 8 := by
  have h := sum_ncard_paperBesselZero_sector_lt (le_rfl : Real.pi ≤ Real.pi) hlam
  have hb : Real.pi * lam / Real.pi = lam := mul_div_cancel_left₀ lam Real.pi_pos.ne'
  have hw : Real.pi * lam ^ 2 / (8 * Real.pi) = lam ^ 2 / 8 := by field_simp [Real.pi_pos.ne']
  have hsum : (∑ m ∈ Finset.Icc 1 ⌊lam⌋₊,
        {k : ℕ | 1 ≤ k ∧ paperBesselZero ((m : ℝ) * Real.pi / Real.pi) k ≤ lam}.ncard) =
      ∑ m ∈ Finset.Icc 1 ⌊lam⌋₊, {k : ℕ | 1 ≤ k ∧ paperBesselZero (m : ℝ) k ≤ lam}.ncard :=
    Finset.sum_congr rfl fun m _ ↦ by rw [mul_div_cancel_right₀ (m : ℝ) Real.pi_pos.ne']
  rwa [hb, hw, hsum] at h

/-- Concrete half-disk ($\alpha = \pi$) Neumann specialization: for every $\lambda > 0$,
$\lambda^2 / 8 < \sum_{m = 0}^{\lfloor \lambda \rfloor} \#\{k \ge 1 : j'_{m, k} \le \lambda\}$. -/
theorem sum_ncard_paperBesselDerivZero_halfDisk_gt {lam : ℝ} (hlam : 0 < lam) :
    lam ^ 2 / 8 <
      ((∑ m ∈ Finset.Icc 0 ⌊lam⌋₊,
        {k : ℕ | 1 ≤ k ∧ paperBesselDerivZero (m : ℝ) k ≤ lam}.ncard : ℕ) : ℝ) := by
  have h := sum_ncard_paperBesselDerivZero_sector_gt (le_rfl : Real.pi ≤ Real.pi)
    (by linarith [Real.pi_pos]) hlam
  have hb : Real.pi * lam / Real.pi = lam := mul_div_cancel_left₀ lam Real.pi_pos.ne'
  have hw : Real.pi * lam ^ 2 / (8 * Real.pi) = lam ^ 2 / 8 := by field_simp [Real.pi_pos.ne']
  have hsum : (∑ m ∈ Finset.Icc 0 ⌊lam⌋₊,
        {k : ℕ | 1 ≤ k ∧ paperBesselDerivZero ((m : ℝ) * Real.pi / Real.pi) k ≤ lam}.ncard) =
      ∑ m ∈ Finset.Icc 0 ⌊lam⌋₊, {k : ℕ | 1 ≤ k ∧ paperBesselDerivZero (m : ℝ) k ≤ lam}.ncard :=
    Finset.sum_congr rfl fun m _ ↦ by rw [mul_div_cancel_right₀ (m : ℝ) Real.pi_pos.ne']
  rwa [hb, hw, hsum] at h

/-- Sharpness witness for `neumannTailIndex_sectorLatticeFunc_lt`: at $\alpha = \pi$ and
$\lambda = \pi / 4$, $M_{g_{\pi / 4, \pi}, 0} = 1$ whereas $\alpha \lambda / \pi = \pi / 4 < 1$. -/
theorem not_neumannTailIndex_sectorLatticeFunc_lt_at_pi_div_four :
    ¬ ((neumannTailIndex (Real.pi * (Real.pi / 4) / Real.pi)
          (sectorLatticeFunc (Real.pi / 4) Real.pi) : ℝ) <
        Real.pi * (Real.pi / 4) / Real.pi) := by
  rw [neumannTailIndex_sectorLatticeFunc_eq Real.pi_pos le_rfl]
  have h1 : Real.pi * (Real.pi / 4) / Real.pi = Real.pi / 4 :=
    mul_div_cancel_left₀ _ Real.pi_pos.ne'
  have hinv : latticePhaseInv (Real.pi / 4) (1 / 4) = 0 := by
    have h := latticePhaseInv_div_pi (by positivity : 0 < Real.pi / 4)
    rwa [show Real.pi / 4 / Real.pi = 1 / 4 by field_simp [Real.pi_pos.ne']] at h
  rw [h1, hinv, mul_zero, Nat.floor_zero, zero_add, Nat.cast_one]
  linarith [Real.pi_lt_four]

end CombinedAndWitnesses

end Papers.arxiv_2203_07696

end
