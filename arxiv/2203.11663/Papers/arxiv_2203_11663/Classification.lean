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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Defs
public import Papers.arxiv_2203_11663.BoundaryRegularity
public import Papers.arxiv_2203_11663.ExplicitSolutions
public import Papers.arxiv_2203_11663.MultiFlapSolutions
public import Papers.arxiv_2203_11663.ODEAnalysis
public import Papers.arxiv_2203_11663.PolarDecomposition
public import Papers.arxiv_2203_11663.PolarLaplacian
public import Papers.arxiv_2203_11663.SpecialFunctions

import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Connected.Basic

/-!
# Classification of Planar Homogeneous Alt-Phillips Solutions

This module formalizes Section 8 and Theorems 1.1
and 1.2 of Serena Dipierro, Aram Karakhanyan, and
Enrico Valdinoci, *Classification of global solutions of a free boundary problem in the plane*
(`arXiv:2203.11663`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Literal-statement counterexamples (documented in `README.md` under
`## Formalization Notes`) are formalized in `Papers.arxiv_2203_11663.ClassificationErrata`.

## Main declarations and source correspondence

In `namespace Papers.arxiv_2203_11663`:
* Per-component classification (Section 8, ): `IsPuncturedPlaneBranch`,
  `classification_component_without_reg`, `classification_component`.
* Global classification theorems (Section 1):
  - `theorem_1_1_repaired` (Theorem 1.1,  with global PDE and repaired
    punctured-plane branch from Lemma 7.3) and `theorem_1_1_repaired_radial`.
  - `theorem_1_2_repaired` (Theorem 1.2,  with
    piecewise reflected integral formula `\Upsilon` and punctured-plane branch).
* Non-exclusivity remarks (Section 1): `non_exclusivity_one_half`,
  `non_exclusivity_gamma_mem_Ioo_zero_two`.

## Formalization notes

* Theorems 1.1 and 1.2:
  1. Requiring the PDE in *a single* connected component of `{u > 0}` permits arbitrary extensions
     on other components (disproved in `not_theorem_1_1_literal_single_component`).
  2. Even under global PDE on `{u > 0}` and arbitrary `\eqref{LA23ureg}` regularity, the
     punctured-plane case `{u > 0} = {0}ᶜ` admits non-radial `2π`-periodic solutions for `a > 1`
     (disproved in `not_theorem_1_1_literal_radial` and `not_theorem_1_2_literal_elliptic`).
  3. In Theorem 1.2, `y(θ) = Υ(a, m, θ)` on `(0, 2 t_*)` satisfies the reflected relation
     `2 t_* - θ = Ψ(y(θ))` on `[t_*, 2 t_*]` rather than `θ = Ψ(y(θ))` on the whole sector
     (disproved in `not_theorem_1_2_literal_unreflected`).
-/

public section

namespace Papers.arxiv_2203_11663

open Filter InnerProductSpace Laplacian Metric Set
open scoped ContDiff ENNReal NNReal Topology

/-! ### Private Geometry, Angular Pullback, and Component Helpers -/

private lemma polarCone_univ :
    polarCone (Set.univ : Set ℝ) = ({0} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ := by
  ext x
  simp only [mem_polarCone, mem_univ, true_and, mem_compl_iff, mem_singleton_iff]
  constructor
  · rintro ⟨r, hr, θ, rfl⟩ h0
    have hnorm := congrArg norm h0
    rw [norm_polarPoint hr.le, norm_zero] at hnorm
    linarith
  · intro hx
    obtain ⟨θ, hθ⟩ := exists_polarPoint x
    exact ⟨‖x‖, norm_pos_iff.mpr hx, θ, hθ.symm⟩

private lemma isCkHolderOn1D_const_mul_left (c : ℝ) {k : ℕ} {α : ℝ≥0} {f : ℝ → ℝ} {a b : ℝ}
    (hf : IsCkHolderOn1D k α f (Icc a b)) :
    IsCkHolderOn1D k α (fun t ↦ c * f t) (Icc a b) := by
  rcases isCkHolderOn1D_iff.mp hf with ⟨hcd, C, hC⟩
  refine isCkHolderOn1D_iff.mpr ⟨contDiffOn_const.mul hcd, ‖c‖₊ * C, fun x hx y hy ↦ ?_⟩
  rw [iteratedDerivWithin_const_mul_field, iteratedDerivWithin_const_mul_field, edist_dist,
    Real.dist_eq, ← mul_sub, abs_mul, ENNReal.ofReal_mul (abs_nonneg c),
    ENNReal.coe_mul, mul_assoc]
  have hc : ENNReal.ofReal |c| = (‖c‖₊ : ℝ≥0∞) := by
    rw [← Real.norm_eq_abs, ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
  rw [hc]
  gcongr
  simpa [edist_dist, Real.dist_eq] using hC x hx y hy

private lemma isCkHolderOn1D_congr_Icc {k : ℕ} {α : ℝ≥0} {f g : ℝ → ℝ} {a b : ℝ}
    (hfg : EqOn f g (Icc a b)) (hf : IsCkHolderOn1D k α f (Icc a b)) :
    IsCkHolderOn1D k α g (Icc a b) := by
  rcases isCkHolderOn1D_iff.mp hf with ⟨hcd, C, hC⟩
  refine isCkHolderOn1D_iff.mpr ⟨hcd.congr hfg.symm, C, fun x hx y hy ↦ ?_⟩
  rw [iteratedDerivWithin_congr hfg.symm hx, iteratedDerivWithin_congr hfg.symm hy]
  exact hC x hx y hy

private lemma not_upsilon_of_reg_assumption {a m θ₀ ξ : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (ha : 0 < a) (ha1 : a ≠ 1) (ha_half : a ≠ 1 / 2) (hm0 : m ≠ 0) (hm_adm : 1 < a → 0 ≤ m)
    (hC : connectedComponentIn {x | 0 < u x} (rot2D θ₀ (polarPoint 1 (tStar a m))) =
      rot2D θ₀ '' polarSector 0 (2 * tStar a m))
    (hreg_thresh : (if a < 1 then 3 - 2 * a else 1 / a) < ξ)
    (hreg : IsFracContDiffOn ξ (fun x ↦ u x ^ (1 / a))
      (closure (annulusComponent u (rot2D θ₀ (polarPoint 1 (tStar a m))))))
    (hu_eq : ∀ t ∈ Icc 0 (2 * tStar a m),
      u (rot2D θ₀ (polarPoint 1 t)) ^ (1 / a) = (Real.sqrt 2 / a) * upsilon a m t) :
    False := by
  let T : ℝ := 2 * tStar a m
  have hts : 0 < tStar a m := tStar_pos ha ha1 hm_adm
  have hT_pos : 0 < T := by dsimp [T]; linarith
  have hann := annulusComponent_eq_of_sector_component (u := u)
    (x₀ := rot2D θ₀ (polarPoint 1 (tStar a m))) (θ₀ := θ₀) (T := T) hT_pos hC
  have hy₀_eq : rot2D θ₀ (polarPoint 1 (T / 2)) = rot2D θ₀ (polarPoint 1 (tStar a m)) := by
    dsimp [T]; ring_nf
  rw [hy₀_eq] at hann
  have hthresh_pos : 0 < if a < 1 then 3 - 2 * a else 1 / a := by
    split_ifs with hlt
    · linarith
    · exact one_div_pos.mpr ha
  obtain ⟨k, α, _, hα1, htk, hcomp⟩ :=
    hreg.exists_isCkHolderOn1D_comp_of_mapsTo_interior hthresh_pos hreg_thresh
      hann.2.2.2.2 hann.2.2.1 hann.2.2.2.1
  have hcomp_eq : EqOn ((fun x ↦ u x ^ (1 / a)) ∘ fun t ↦ rot2D θ₀ (polarPoint 1 t))
      (fun t ↦ (Real.sqrt 2 / a) * upsilon a m t) (Icc 0 T) := fun t ht ↦ hu_eq t ht
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hu_hold : IsCkHolderOn1D k α (upsilon a m) (Icc 0 T) :=
    isCkHolderOn1D_congr_Icc
      (fun t _ ↦ by field_simp [ha.ne', hs2])
      (isCkHolderOn1D_const_mul_left (a / Real.sqrt 2) (isCkHolderOn1D_congr_Icc hcomp_eq hcomp))
  rcases lt_or_gt_of_ne ha1 with ha_lt1 | ha_gt1
  · simp only [ha_lt1, ite_true] at htk
    rcases lt_or_gt_of_ne ha_half with ha_lt_half | ha_gt_half
    · obtain ⟨α', hα'_gt, _, hhold'⟩ := hu_hold.lower_to_target (k₀ := 2) (β₀ := 1 - 2 * a)
        (by linarith) (by linarith) hα1 (by push_cast; linarith)
      exact not_isCkHolderOn_upsilon_of_lt_half ⟨ha, ha_lt_half⟩ hm0 hα'_gt α'.coe_nonneg
        (isCkHolderOn1D_iff_isCkHolderOn.mp hhold')
    · obtain ⟨α', hα'_gt, _, hhold'⟩ := hu_hold.lower_to_target (k₀ := 1) (β₀ := 2 * (1 - a))
        (by linarith) (by linarith) hα1 (by push_cast; linarith)
      exact not_isCkHolderOn_upsilon_of_half_lt_lt_one ⟨ha_gt_half, ha_lt1⟩ hm0 hα'_gt
        α'.coe_nonneg (isCkHolderOn1D_iff_isCkHolderOn.mp hhold')
  · have hnot : ¬a < 1 := not_lt_of_gt ha_gt1
    simp only [hnot, ite_false] at htk
    have hm_pos : 0 < m := lt_of_le_of_ne (hm_adm ha_gt1) (Ne.symm hm0)
    obtain ⟨α', hα'_gt, _, hhold'⟩ := hu_hold.lower_to_target (k₀ := 0) (β₀ := 1 / a)
      (by positivity) ((div_lt_one ha).mpr ha_gt1) hα1 (by push_cast; linarith)
    exact not_isCkHolderOn_upsilon_of_one_lt ha_gt1 hm_pos hα'_gt α'.coe_nonneg
      (isCkHolderOn1D_iff_isCkHolderOn.mp hhold')

private lemma g_eq_from_y {a g0 y0 : ℝ} (ha : 0 < a) (hg0 : 0 ≤ g0)
    (hy0 : y0 = (a / Real.sqrt 2) * g0 ^ (1 / a)) :
    g0 = ((2 : ℝ) ^ (a / 2) / a ^ a) * y0 ^ a := by
  have hy_nn : 0 ≤ y0 := by
    rw [hy0]; exact mul_nonneg (by positivity) (Real.rpow_nonneg hg0 _)
  have h1 : Real.sqrt 2 / a * y0 = g0 ^ (1 / a) := by
    rw [hy0]; field_simp [ha.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
  have h2 : g0 = (Real.sqrt 2 / a * y0) ^ a := by
    rw [h1, ← Real.rpow_mul hg0, one_div_mul_cancel ha.ne', Real.rpow_one]
  rw [h2, Real.mul_rpow (by positivity) hy_nn, Real.div_rpow (Real.sqrt_nonneg 2) ha.le,
    Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two, show (1 / 2 : ℝ) * a = a / 2 by ring]

private lemma solHalfPlane_eq_of_sin_profile {a θ₀ : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (ha : 0 < a) (hu_hom : ∀ r > 0, ∀ x, u (r • x) = r ^ a * u x)
    (hy_sin : ∀ θ ∈ Ioo 0 Real.pi,
      (a / Real.sqrt 2) * u (rot2D θ₀ (polarPoint 1 θ)) ^ (1 / a) = Real.sin θ)
    (hu_nn : ∀ x, 0 ≤ u x) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ rot2D θ₀ '' {z : EuclideanSpace ℝ (Fin 2) | 0 < z 1}) :
    u x = solHalfPlane a (rot2D (-θ₀) x) := by
  have hrot : rot2D (-θ₀) x ∈ {z : EuclideanSpace ℝ (Fin 2) | 0 < z 1} := by
    rcases hx with ⟨z, hz, rfl⟩
    rwa [rot2D_add, neg_add_cancel, rot2D_zero]
  rw [← rot2D_image_polarSector_zero_pi, mem_polarSector] at hrot
  obtain ⟨r, hr, θ, hθ, hpol⟩ := hrot
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hx_eq : x = rot2D θ₀ (polarPoint r θ) := by
    rw [← hpol, rot2D_add, add_neg_cancel, rot2D_zero]; rfl
  have hg_eq : u (rot2D θ₀ (polarPoint 1 θ)) =
      ((2 : ℝ) ^ (a / 2) / a ^ a) * Real.sin θ ^ a :=
    g_eq_from_y ha (hu_nn _) (hy_sin θ hθ).symm
  have hsmul : polarPoint r θ = r • polarPoint 1 θ := by
    refine vec2_ext ?_ ?_ <;> simp [polarPoint_apply_zero, polarPoint_apply_one]
  have hback : rot2D (-θ₀) (r • rot2D θ₀ (polarPoint 1 θ)) = polarPoint r θ := by
    rw [← map_smul (rot2D θ₀), rot2D_add, neg_add_cancel, rot2D_zero]
    exact hsmul.symm
  rw [hx_eq, hsmul, map_smul, hu_hom r hr, hg_eq, hback, solHalfPlane_apply, polarPoint_apply_one,
    max_eq_right (mul_pos hr hsin_pos).le, Real.mul_rpow hr.le hsin_pos.le]
  ring

private lemma cone_branch_of_one_half {θ₀ T c : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hc0 : c ≠ 0) (hT_pos : 0 < T) (hT_le : T ≤ 2 * tStar (1 / 2) (2 * c))
    (hu_nn : ∀ x, 0 ≤ u x)
    (hu_hom : ∀ r > 0, ∀ x, u (r • x) = r ^ (1 / 2 : ℝ) * u x)
    (hC_rot : connectedComponentIn {x | 0 < u x} x₀ = rot2D θ₀ '' polarSector 0 T)
    (hfront : ∀ x ∈ frontier (connectedComponentIn {x | 0 < u x} x₀), u x = 0)
    (hyT : (1 / 2 / Real.sqrt 2) * u (rot2D θ₀ (polarPoint 1 T)) ^ (1 / (1 / 2 : ℝ)) = 0)
    (hy_c : ∀ θ ∈ Icc 0 T,
      (1 / 2 / Real.sqrt 2) * u (rot2D θ₀ (polarPoint 1 θ)) ^ (1 / (1 / 2 : ℝ)) =
        Real.sin θ + c * (1 - Real.cos θ)) :
    connectedComponentIn {x | 0 < u x} x₀ = rot2D θ₀ '' coneC c ∧
      (∀ x ∈ frontier (coneC c), u (rot2D θ₀ x) = 0) ∧
      ∀ x ∈ coneC c, u (rot2D θ₀ x) = solCone c x := by
  have hT_eq : T = 2 * tStar (1 / 2) (2 * c) := by
    by_contra hne
    have hT_lt : T < 2 * tStar (1 / 2) (2 * c) := lt_of_le_of_ne hT_le hne
    have hy_eq_ups : upsilon (1 / 2) (2 * c) T = 0 := by
      rw [upsilon_one_half (2 * c) ⟨hT_pos.le, hT_le⟩, show 2 * c / 2 = c by ring,
        ← hy_c T ⟨hT_pos.le, le_rfl⟩, hyT]
    have hpos := upsilon_pos (a := 1 / 2) (m := 2 * c) (by norm_num) (by norm_num)
      (fun h ↦ absurd h (by norm_num)) ⟨hT_pos, hT_lt⟩
    linarith
  rw [two_mul_tStar_one_half_eq_coneOpening hc0] at hT_eq
  subst hT_eq
  have hC_cone : connectedComponentIn {x | 0 < u x} x₀ = rot2D θ₀ '' coneC c := by
    rwa [coneC_def]
  refine ⟨hC_cone, ?_, ?_⟩
  · intro x hx
    have hx_front : rot2D θ₀ x ∈ frontier (connectedComponentIn {x | 0 < u x} x₀) := by
      rw [hC_cone, show ⇑(rot2D θ₀) '' coneC c = ⇑(rot2D θ₀).toHomeomorph '' coneC c from rfl,
        ← (rot2D θ₀).toHomeomorph.image_frontier]
      exact ⟨x, hx, rfl⟩
    exact hfront _ hx_front
  · intro x hx
    rw [mem_coneC_iff_polarSector, mem_polarSector] at hx
    rcases hx with ⟨r, hr, θ, hθ, rfl⟩
    have hsmul : polarPoint r θ = r • polarPoint 1 θ := by
      refine vec2_ext ?_ ?_ <;> simp [polarPoint_apply_zero, polarPoint_apply_one]
    have hθ_cone : θ ∈ Ioo 0 (coneOpening c) := hθ
    have hups_eq : upsilon (1 / 2) (2 * c) θ =
        (1 / 2 / Real.sqrt 2) * u (rot2D θ₀ (polarPoint 1 θ)) ^ (1 / (1 / 2 : ℝ)) := by
      rw [upsilon_one_half (2 * c) ⟨hθ.1.le,
        (two_mul_tStar_one_half_eq_coneOpening hc0).symm ▸ hθ.2.le⟩,
        show 2 * c / 2 = c by ring]
      exact (hy_c θ (Ioo_subset_Icc_self hθ)).symm
    have hg_eq : u (rot2D θ₀ (polarPoint 1 θ)) =
        (2 : ℝ) ^ (3 / 4 : ℝ) * upsilon (1 / 2) (2 * c) θ ^ (1 / 2 : ℝ) := by
      have hg0 := g_eq_from_y (a := 1 / 2) (by norm_num) (hu_nn _) hups_eq
      have hconst : (2 : ℝ) ^ ((1 / 2 : ℝ) / 2) / (1 / 2 : ℝ) ^ (1 / 2 : ℝ) =
          (2 : ℝ) ^ (3 / 4 : ℝ) := by
        rw [one_div, Real.inv_rpow zero_le_two, div_inv_eq_mul, ← Real.rpow_add zero_lt_two]
        norm_num
      rwa [hconst] at hg0
    rw [hsmul, map_smul, hu_hom r hr, hg_eq, ← hsmul, solCone_polarPoint hc0 hr hθ_cone]
    ring

private lemma radial_of_periodic_eq_const {a : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (ha : 0 < a) (hu_nn : ∀ x, 0 ≤ u x) (hu_hom : ∀ r > 0, ∀ x, u (r • x) = r ^ a * u x)
    (hy_const : ∀ θ, (a / Real.sqrt 2) * u (polarPoint 1 θ) ^ (1 / a) = Real.sqrt ((a - 1) / a))
    (ha1 : 1 < a) : ∀ x, u x = solRadial a x := by
  intro x
  by_cases hx0 : x = 0
  · subst hx0
    rw [eq_zero_of_smul_homogeneous ha (fun r hr ↦ hu_hom r hr 0),
      solRadial_apply, norm_zero, Real.zero_rpow ha.ne', mul_zero]
  · obtain ⟨θ, hθ⟩ := exists_polarPoint x
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hsmul : x = ‖x‖ • polarPoint 1 θ := by
      rw [← hθ]; refine vec2_ext ?_ ?_ <;> simp [polarPoint_apply_zero, polarPoint_apply_one]
    have hg0 : u (polarPoint 1 θ) =
        ((2 : ℝ) ^ (a / 2) / a ^ a) * Real.sqrt ((a - 1) / a) ^ a :=
      g_eq_from_y ha (hu_nn _) (hy_const θ).symm
    have hconst_eq : ((2 : ℝ) ^ (a / 2) / a ^ a) * Real.sqrt ((a - 1) / a) ^ a =
        solRadialConst a := by
      have ha_pos : 0 < a := zero_lt_one.trans ha1
      have hsub_pos : 0 < a - 1 := sub_pos.mpr ha1
      rw [solRadialConst_def, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (div_nonneg hsub_pos.le ha_pos.le),
        Real.div_rpow hsub_pos.le ha_pos.le,
        Real.mul_rpow zero_le_two hsub_pos.le, show (1 / 2 : ℝ) * a = a / 2 by ring,
        div_mul_div_comm, ← Real.rpow_add ha_pos, show a + a / 2 = 3 * a / 2 by ring]
    rw [hsmul, hu_hom ‖x‖ hr, hg0, hconst_eq, solRadial_apply, norm_smul, Real.norm_of_nonneg hr.le,
      norm_polarPoint zero_le_one, mul_one, mul_comm]

/-! ### Section 8: Per-Component Classification -/

/-- Punctured-plane `2π`-periodic angular ODE branch (`γ ∈ (0, 2)`, `{u > 0} = {0}ᶜ`) arising
from the sharp form of Lemma 7.3, reducing to `solRadial a` when the first-integral constant `κ`
attains its maximal value `(1 / a) * ((a - 1) / a) ^ (a - 1)`. -/
def IsPuncturedPlaneBranch (a γ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  γ ∈ Ioo 0 2 ∧ {x | 0 < u x} = ({0} : Set _)ᶜ ∧
    let y : ℝ → ℝ := fun θ ↦ (a / Real.sqrt 2) * u (polarPoint 1 θ) ^ (1 / a)
    ContDiff ℝ 2 y ∧ (∀ θ, y (θ + 2 * Real.pi) = y θ) ∧ (∀ θ, 0 < y θ) ∧
    (∀ θ, y θ ^ 2 + y θ * deriv (deriv y) θ +
      (a - 1) * (y θ ^ 2 + deriv y θ ^ 2 - 1) = 0) ∧
    (∃ κ > 0, κ ≤ (1 / a) * ((a - 1) / a) ^ (a - 1) ∧
      ∀ θ, deriv y θ ^ 2 = 1 - y θ ^ 2 - κ * y θ ^ (2 * (1 - a))) ∧
    ((∀ θ, deriv y θ ^ 2 =
        1 - y θ ^ 2 - (1 / a) * ((a - 1) / a) ^ (a - 1) * y θ ^ (2 * (1 - a))) →
      ∀ x, u x = solRadial a x)

/-- Characterization of `IsPuncturedPlaneBranch`. -/
theorem isPuncturedPlaneBranch_iff {a γ : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsPuncturedPlaneBranch a γ u ↔
      γ ∈ Ioo 0 2 ∧ {x | 0 < u x} = ({0} : Set _)ᶜ ∧
        let y : ℝ → ℝ := fun θ ↦ (a / Real.sqrt 2) * u (polarPoint 1 θ) ^ (1 / a)
        ContDiff ℝ 2 y ∧ (∀ θ, y (θ + 2 * Real.pi) = y θ) ∧ (∀ θ, 0 < y θ) ∧
        (∀ θ, y θ ^ 2 + y θ * deriv (deriv y) θ +
          (a - 1) * (y θ ^ 2 + deriv y θ ^ 2 - 1) = 0) ∧
        (∃ κ > 0, κ ≤ (1 / a) * ((a - 1) / a) ^ (a - 1) ∧
          ∀ θ, deriv y θ ^ 2 = 1 - y θ ^ 2 - κ * y θ ^ (2 * (1 - a))) ∧
        ((∀ θ, deriv y θ ^ 2 =
            1 - y θ ^ 2 - (1 / a) * ((a - 1) / a) ^ (a - 1) * y θ ^ (2 * (1 - a))) →
          ∀ x, u x = solRadial a x) := by
  rfl

/-- **Repaired per-component classification without `(1.7)` regularity** (Section 8,
and Theorem 1.2 ): on a connected component `C` of
`{x | 0 < u x}` where `u` is `C^2` and satisfies `Δ u = γ u^{γ - 1}`, we have `γ < 2`,
`a = 2 / (2 - γ)`, and `C` falls into one of four cases: the punctured-plane `2π`-periodic ODE
branch (reducing to `solRadial a` at maximal `κ`), a half-plane (`solHalfPlane a`), a resonance
cone (`a = 1 / 2`, `solCone c`), or an implicit `Υ(a, m, ·)` sector (`m ≠ 0`, `a ≠ 1 / 2`). -/
theorem classification_component_without_reg {a γ : ℝ} (ha : 0 < a) (hγ : γ ≠ 0)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu_cont : Continuous u) (hu_nn : ∀ x, 0 ≤ u x)
    (hu_hom : ∀ r > 0, ∀ x, u (r • x) = r ^ a * u x) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : 0 < u x₀)
    (hC_cd : ContDiffOn ℝ 2 u (connectedComponentIn {x | 0 < u x} x₀))
    (hC_pde : ∀ x ∈ connectedComponentIn {x | 0 < u x} x₀, Δ u x = γ * u x ^ (γ - 1)) :
    let C := connectedComponentIn {x | 0 < u x} x₀
    γ < 2 ∧ a = 2 / (2 - γ) ∧
      ((C = ({0} : Set _)ᶜ ∧ IsPuncturedPlaneBranch a γ u) ∨
        (∃ θ₀ : ℝ, C = rot2D θ₀ '' {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} ∧
          (∀ x ∈ frontier C, u x = 0) ∧
          ∀ x ∈ C, u x = solHalfPlane a (rot2D (-θ₀) x)) ∨
        (a = 1 / 2 ∧ γ = -2 ∧ ∃ θ₀ : ℝ, ∃ c : ℝ, c ≠ 0 ∧
          C = rot2D θ₀ '' coneC c ∧
          (∀ x ∈ frontier (coneC c), u (rot2D θ₀ x) = 0) ∧
          ∀ x ∈ coneC c, u (rot2D θ₀ x) = solCone c x) ∨
        (a ≠ 1 / 2 ∧ ∃ θ₀ m : ℝ, m ≠ 0 ∧ (1 < a → 0 < m) ∧
          2 * tStar a m ≤ 2 * Real.pi ∧
          C = rot2D θ₀ '' polarSector 0 (2 * tStar a m) ∧
          (∀ x ∈ frontier C, u x = 0) ∧
          (∀ r > 0, ∀ θ ∈ Ioo 0 (2 * tStar a m),
            u (rot2D θ₀ (polarPoint r θ)) =
              ((2 : ℝ) ^ (a / 2) / a ^ a) * r ^ a * upsilon a m θ ^ a) ∧
          (∀ θ ∈ Icc 0 (2 * tStar a m),
            let yθ := (a / Real.sqrt 2) * u (rot2D θ₀ (polarPoint 1 θ)) ^ (1 / a)
            yθ = upsilon a m θ ∧
            if θ ≤ tStar a m then θ = bigPsi a m yθ
            else 2 * tStar a m - θ = bigPsi a m yθ))) := by
  intro C
  have hu0 : u 0 = 0 := eq_zero_of_smul_homogeneous ha fun r hr ↦ hu_hom r hr 0
  rcases connectedComponentIn_pos_set_dichotomy hu_cont hu_nn ha hu_hom hx₀ with
    hC_compl | ⟨θ₀, T, hT_mem, hC_rot, hu_left, hu_right⟩
  · have hpos_compl : {x : EuclideanSpace ℝ (Fin 2) | 0 < u x} = ({0} : Set _)ᶜ :=
      pos_set_eq_compl_zero_of_connectedComponentIn_eq hC_compl hu0
    let g : ℝ → ℝ := fun θ ↦ u (polarPoint 1 θ)
    let y : ℝ → ℝ := fun θ ↦ (a / Real.sqrt 2) * g θ ^ (1 / a)
    have hu_pol : ∀ r > 0, ∀ θ ∈ (Set.univ : Set ℝ), u (polarPoint r θ) = r ^ a * g θ :=
      fun r hr θ _ ↦ by
        have hsmul : polarPoint r θ = r • polarPoint 1 θ := by
          refine vec2_ext ?_ ?_ <;> simp [polarPoint_apply_zero, polarPoint_apply_one]
        rw [hsmul, hu_hom r hr]
    have hg_pos : ∀ θ ∈ (Set.univ : Set ℝ), 0 < g θ := fun θ _ ↦ by
      have hne : polarPoint 1 θ ∈ ({0} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ := by
        intro h0
        have hn := congrArg norm h0
        rw [norm_polarPoint zero_le_one, norm_zero] at hn
        norm_num at hn
      rw [← hpos_compl] at hne
      exact hne
    have hcd_pol : ContDiffOn ℝ 2 u (polarCone Set.univ) := by
      rw [polarCone_univ, ← hC_compl]; exact hC_cd
    have hg_cd : ContDiffOn ℝ 2 g Set.univ :=
      (contDiffOn_polarCone_iff_of_homogeneous isOpen_univ hu_pol).mp hcd_pol
    have hy_cd : ContDiff ℝ 2 y := contDiffOn_univ.mp <|
      (contDiffOn_angular_iff ha isOpen_univ hg_pos (fun _ _ ↦ rfl)).mp hg_cd
    have hpde_pol : ∀ x ∈ polarCone Set.univ, Δ u x = γ * u x ^ (γ - 1) := by
      rw [polarCone_univ, ← hC_compl]; exact hC_pde
    obtain ⟨hγ2, ha_eq, hode⟩ := lemma_3_1_forward ha hγ isOpen_univ ⟨0, trivial⟩
      hu_pol hg_pos (fun _ _ ↦ rfl) hg_cd hpde_pol
    have hy_per : ∀ θ, y (θ + 2 * Real.pi) = y θ := fun θ ↦ by
      dsimp [y, g]; rw [polarPoint_add_two_pi]
    have hy_pos : ∀ θ, 0 < y θ := fun θ ↦
      mul_pos (by positivity) (Real.rpow_pos_of_pos (hg_pos θ trivial) _)
    have hP : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
    obtain ⟨θmin, _, hθmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hP.le⟩
      hy_cd.continuous.continuousOn
    have hc₀ : ∃ c₀ > 0, ∀ θ, c₀ ≤ y θ := by
      refine ⟨y θmin, hy_pos θmin, fun θ ↦ ?_⟩
      let k : ℤ := Int.floor (θ / (2 * Real.pi))
      have hk : θ - k * (2 * Real.pi) ∈ Icc 0 (2 * Real.pi) :=
        ⟨by nlinarith [(le_div_iff₀ hP).mp (Int.floor_le (θ / (2 * Real.pi)))],
         by nlinarith [(div_lt_iff₀ hP).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))]⟩
      have hp := Function.Periodic.int_mul hy_per k (θ - k * (2 * Real.pi))
      rw [sub_add_cancel] at hp
      exact hp ▸ hθmin hk
    obtain ⟨ha1, _, ⟨κ, hκ_pos, hκ_le, hκ_eq⟩, _⟩ :=
      lemma_7_3_repaired ha hP hy_cd hy_per hc₀ fun θ ↦ hode θ trivial
    have hγ_pos : 0 < γ := by
      have : a * (2 - γ) = 2 := (eq_div_iff (sub_pos.mpr hγ2).ne').mp ha_eq
      have : γ = 2 * (a - 1) / a := (eq_div_iff ha.ne').mpr (by linarith)
      rw [this]; exact div_pos (by linarith) ha
    refine ⟨hγ2, ha_eq, Or.inl ⟨hC_compl, ⟨hγ_pos, hγ2⟩, hpos_compl,
      hy_cd, hy_per, hy_pos, fun θ ↦ hode θ trivial, ⟨κ, hκ_pos, hκ_le, hκ_eq⟩, fun hmax ↦ ?_⟩⟩
    exact radial_of_periodic_eq_const ha hu_nn hu_hom
      (lemma_7_3_eq_const_of_kappa_eq ha hP hy_cd hy_per hc₀ (fun θ ↦ hode θ trivial) hmax) ha1
  · let v : EuclideanSpace ℝ (Fin 2) → ℝ := u ∘ rot2D θ₀
    have hv_hom : ∀ r > 0, ∀ x, v (r • x) = r ^ a * v x := fun r hr x ↦ by
      dsimp [v]; rw [map_smul, hu_hom r hr]
    let g : ℝ → ℝ := fun θ ↦ v (polarPoint 1 θ)
    let y : ℝ → ℝ := fun θ ↦ (a / Real.sqrt 2) * g θ ^ (1 / a)
    have hv_pol : ∀ r > 0, ∀ θ ∈ Ioo 0 T, v (polarPoint r θ) = r ^ a * g θ :=
      fun r hr θ _ ↦ by
        have hsmul : polarPoint r θ = r • polarPoint 1 θ := by
          refine vec2_ext ?_ ?_ <;> simp [polarPoint_apply_zero, polarPoint_apply_one]
        rw [hsmul, hv_hom r hr]
    have hrot_mem : ∀ x ∈ polarSector 0 T, rot2D θ₀ x ∈ C := fun x hx ↦ by
      dsimp [C]; rw [hC_rot]; exact ⟨x, hx, rfl⟩
    have hg_pos : ∀ θ ∈ Ioo 0 T, 0 < g θ := fun θ hθ ↦ by
      have hm := hrot_mem (polarPoint 1 θ) (mem_polarSector.mpr ⟨1, zero_lt_one, θ, hθ, rfl⟩)
      exact connectedComponentIn_subset _ _ hm
    have hv_cd : ContDiffOn ℝ 2 v (polarCone (Ioo 0 T)) := by
      rw [← polarSector_def]
      refine hC_cd.comp (rot2D θ₀).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffOn
        hrot_mem
    have hg_cd : ContDiffOn ℝ 2 g (Ioo 0 T) :=
      (contDiffOn_polarCone_iff_of_homogeneous isOpen_Ioo hv_pol).mp hv_cd
    have hpde_pol : ∀ x ∈ polarCone (Ioo 0 T), Δ v x = γ * v x ^ (γ - 1) := by
      intro x hx
      rw [← polarSector_def] at hx
      dsimp [v]
      rw [congrFun (laplacian_comp_rot2D θ₀ u) x]
      exact hC_pde (rot2D θ₀ x) (hrot_mem x hx)
    obtain ⟨hγ2, ha_eq, hode⟩ := lemma_3_1_forward ha hγ isOpen_Ioo ⟨T / 2, by linarith [hT_mem.1],
      by linarith [hT_mem.1]⟩ hv_pol hg_pos (fun _ _ ↦ rfl) hg_cd hpde_pol
    have ha_ne1 : a ≠ 1 := by
      intro h1; rw [h1] at ha_eq
      have : 2 - γ = 2 := by
        have := (eq_div_iff (sub_pos.mpr hγ2).ne').mp ha_eq; linarith
      exact hγ (by linarith)
    have hy_cont : ContinuousOn y (Icc 0 T) := by
      have hg_cont : Continuous g :=
        hu_cont.comp ((rot2D θ₀).continuous.comp
          (continuous_polarPoint.comp (continuous_const.prodMk continuous_id)))
      exact (continuousOn_const.mul
        (hg_cont.continuousOn.rpow_const fun _ _ ↦ Or.inr (by positivity)))
    have hy0 : y 0 = 0 := by
      dsimp [y, g, v]; rw [hu_left, Real.zero_rpow (one_div_ne_zero ha.ne'), mul_zero]
    have hyT : y T = 0 := by
      dsimp [y, g, v]; rw [hu_right, Real.zero_rpow (one_div_ne_zero ha.ne'), mul_zero]
    have hy_pos : ∀ θ ∈ Ioo 0 T, 0 < y θ := fun θ hθ ↦
      mul_pos (by positivity) (Real.rpow_pos_of_pos (hg_pos θ hθ) _)
    have hfront : ∀ x ∈ frontier C, u x = 0 := fun x hx ↦
      eq_zero_on_frontier_connectedComponentIn hu_cont hx
    rcases lemma_7_1_repaired ha ha_ne1 hT_mem.1 hy_cont
        ((contDiffOn_angular_iff ha isOpen_Ioo hg_pos (fun _ _ ↦ rfl)).mp hg_cd)
        hy0 hy_pos hode with
      ⟨_, hT_pi, hy_sin⟩ | ⟨rfl, c, hT_le, hy_c⟩ |
        ⟨m, hm0, hm_pos, hT_le, hy_ups, hpsi_rel⟩
    · have hT_eq_pi : T = Real.pi := by
        by_contra hne
        have hT_lt : T < Real.pi := lt_of_le_of_ne hT_pi hne
        have h0 := hy_sin T ⟨hT_mem.1.le, le_rfl⟩
        rw [hyT] at h0
        exact (Real.sin_pos_of_pos_of_lt_pi hT_mem.1 hT_lt).ne h0
      subst hT_eq_pi
      have hC_half : C = rot2D θ₀ '' {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} := by
        rwa [← rot2D_image_polarSector_zero_pi]
      refine ⟨hγ2, ha_eq, Or.inr (Or.inl ⟨θ₀, hC_half, hfront, fun x hx ↦ ?_⟩)⟩
      exact solHalfPlane_eq_of_sin_profile ha hu_hom
        (fun θ hθ ↦ hy_sin θ (Ioo_subset_Icc_self hθ)) hu_nn (hC_half ▸ hx)
    · have hγ_eq : γ = -2 := by
        have := (eq_div_iff (sub_pos.mpr hγ2).ne').mp ha_eq; linarith
      by_cases hc0 : c = 0
      · subst hc0
        rw [mul_zero, tStar_zero (a := 1 / 2) (by norm_num) (by norm_num)] at hT_le
        have hT_pi : T ≤ Real.pi := by linarith
        have hT_eq_pi : T = Real.pi := by
          by_contra hne
          have hT_lt : T < Real.pi := lt_of_le_of_ne hT_pi hne
          have h0 := hy_c T ⟨hT_mem.1.le, le_rfl⟩
          rw [hyT, zero_mul, add_zero] at h0
          exact (Real.sin_pos_of_pos_of_lt_pi hT_mem.1 hT_lt).ne h0
        subst hT_eq_pi
        have hC_half : C = rot2D θ₀ '' {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} := by
          rwa [← rot2D_image_polarSector_zero_pi]
        refine ⟨hγ2, ha_eq, Or.inr (Or.inl ⟨θ₀, hC_half, hfront, fun x hx ↦ ?_⟩)⟩
        exact solHalfPlane_eq_of_sin_profile (by norm_num) hu_hom
          (fun θ hθ ↦ by
            have h := hy_c θ (Ioo_subset_Icc_self hθ)
            dsimp [y, g, v] at h
            simpa using h)
          hu_nn (hC_half ▸ hx)
      · obtain ⟨hC_cone, hfr_cone, hval_cone⟩ :=
          cone_branch_of_one_half hc0 hT_mem.1 hT_le hu_nn hu_hom hC_rot hfront hyT hy_c
        exact ⟨hγ2, ha_eq, Or.inr (Or.inr (Or.inl ⟨rfl, hγ_eq, θ₀, c, hc0, hC_cone, hfr_cone,
          hval_cone⟩))⟩
    · have hm_adm : 1 < a → 0 ≤ m := fun ha_gt ↦ (hm_pos ha_gt).le
      have hT_eq : T = 2 * tStar a m := by
        by_contra hne
        have hT_lt : T < 2 * tStar a m := lt_of_le_of_ne hT_le hne
        have hpos := upsilon_pos ha ha_ne1 hm_adm ⟨hT_mem.1, hT_lt⟩
        rw [← hy_ups T ⟨hT_mem.1.le, le_rfl⟩, hyT] at hpos
        exact lt_irrefl 0 hpos
      subst hT_eq
      by_cases ha_half : a = 1 / 2
      · subst ha_half
        have hγ_eq : γ = -2 := by
          have := (eq_div_iff (sub_pos.mpr hγ2).ne').mp ha_eq; linarith
        have hc0 : m / 2 ≠ 0 := div_ne_zero hm0 two_ne_zero
        have hy_c : ∀ θ ∈ Icc 0 (2 * tStar (1 / 2) m),
            (1 / 2 / Real.sqrt 2) * u (rot2D θ₀ (polarPoint 1 θ)) ^ (1 / (1 / 2 : ℝ)) =
              Real.sin θ + (m / 2) * (1 - Real.cos θ) := fun θ hθ ↦ by
          have := (hy_ups θ hθ).trans (upsilon_one_half m hθ)
          simpa [y, g, v] using this
        obtain ⟨hC_cone, hfr_cone, hval_cone⟩ := cone_branch_of_one_half hc0 hT_mem.1
          (by rw [show 2 * (m / 2) = m by ring]) hu_nn hu_hom hC_rot hfront hyT hy_c
        exact ⟨hγ2, ha_eq, Or.inr (Or.inr (Or.inl ⟨rfl, hγ_eq, θ₀, m / 2, hc0, hC_cone, hfr_cone,
          hval_cone⟩))⟩
      · refine ⟨hγ2, ha_eq, Or.inr (Or.inr (Or.inr
          ⟨ha_half, θ₀, m, hm0, hm_pos, hT_mem.2, hC_rot, hfront, ?_, fun θ hθ ↦ ?_⟩))⟩
        · intro r hr θ hθ
          have hg_eq : g θ = ((2 : ℝ) ^ (a / 2) / a ^ a) * upsilon a m θ ^ a :=
            g_eq_from_y ha (hu_nn _) (hy_ups θ (Ioo_subset_Icc_self hθ)).symm
          rw [show u (rot2D θ₀ (polarPoint r θ)) = v (polarPoint r θ) from rfl,
            hv_pol r hr θ hθ, hg_eq]
          ring
        · exact ⟨hy_ups θ hθ, hpsi_rel θ hθ⟩

/-- **Repaired per-component Theorem 1.1** (Section 8,  and ):
under the boundary Hölder regularity assumption `\eqref{LA23ureg}` for `a ≠ 1 / 2` on annulus
components inside `C`, the implicit `m ≠ 0` `Υ`-sector branch is ruled out. -/
theorem classification_component {a γ : ℝ} (ha : 0 < a) (hγ : γ ≠ 0)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu_cont : Continuous u) (hu_nn : ∀ x, 0 ≤ u x)
    (hu_hom : ∀ r > 0, ∀ x, u (r • x) = r ^ a * u x) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : 0 < u x₀)
    (hC_cd : ContDiffOn ℝ 2 u (connectedComponentIn {x | 0 < u x} x₀))
    (hC_pde : ∀ x ∈ connectedComponentIn {x | 0 < u x} x₀, Δ u x = γ * u x ^ (γ - 1))
    (hreg : a ≠ 1 / 2 →
      ∀ y₀ ∈ (Metric.ball 0 2 \ Metric.ball 0 (1 / 2)) ∩ connectedComponentIn {x | 0 < u x} x₀,
        ∃ ξ > (if a < 1 then 3 - 2 * a else 1 / a),
          IsFracContDiffOn ξ (fun x ↦ u x ^ (1 / a)) (closure (annulusComponent u y₀))) :
    let C := connectedComponentIn {x | 0 < u x} x₀
    γ < 2 ∧ a = 2 / (2 - γ) ∧
      ((C = ({0} : Set _)ᶜ ∧ IsPuncturedPlaneBranch a γ u) ∨
        (∃ θ₀ : ℝ, C = rot2D θ₀ '' {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} ∧
          (∀ x ∈ frontier C, u x = 0) ∧
          ∀ x ∈ C, u x = solHalfPlane a (rot2D (-θ₀) x)) ∨
        (a = 1 / 2 ∧ γ = -2 ∧ ∃ θ₀ : ℝ, ∃ c : ℝ, c ≠ 0 ∧
          C = rot2D θ₀ '' coneC c ∧
          (∀ x ∈ frontier (coneC c), u (rot2D θ₀ x) = 0) ∧
          ∀ x ∈ coneC c, u (rot2D θ₀ x) = solCone c x)) := by
  intro C
  obtain ⟨hγ2, ha_eq, hcases⟩ :=
    classification_component_without_reg ha hγ hu_cont hu_nn hu_hom hx₀ hC_cd hC_pde
  refine ⟨hγ2, ha_eq, ?_⟩
  rcases hcases with h1 | h2 | h3 | ⟨ha_half, θ₀, m, hm0, hm_pos, _, hC_eq, _, _, hy_ups⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)
  · exfalso
    have ha_ne1 : a ≠ 1 := by
      intro h1; rw [h1] at ha_eq
      have : 2 - γ = 2 := by
        have := (eq_div_iff (sub_pos.mpr hγ2).ne').mp ha_eq; linarith
      exact hγ (by linarith)
    have hm_adm : 1 < a → 0 ≤ m := fun h ↦ (hm_pos h).le
    have hts := tStar_pos ha ha_ne1 hm_adm
    let y₀ := rot2D θ₀ (polarPoint 1 (tStar a m))
    have hy₀_C : y₀ ∈ C := by
      dsimp [C]; rw [hC_eq]
      exact ⟨polarPoint 1 (tStar a m), mem_polarSector.mpr
        ⟨1, zero_lt_one, tStar a m, ⟨hts, by linarith⟩, rfl⟩, rfl⟩
    have hy₀_norm : ‖y₀‖ = 1 := by
      dsimp [y₀]; rw [(rot2D θ₀).norm_map, norm_polarPoint zero_le_one]
    have hy₀_mem : y₀ ∈ (Metric.ball 0 2 \ Metric.ball 0 (1 / 2)) ∩ C :=
      ⟨⟨by simp [Metric.mem_ball, dist_zero_right, hy₀_norm],
        by simp [Metric.mem_ball, dist_zero_right, hy₀_norm]; norm_num⟩, hy₀_C⟩
    obtain ⟨ξ, hξ_gt, hξ_reg⟩ := hreg ha_half y₀ hy₀_mem
    have hCy₀ : connectedComponentIn {x | 0 < u x} y₀ =
        rot2D θ₀ '' polarSector 0 (2 * tStar a m) := by
      rw [← hC_eq]; exact (connectedComponentIn_eq hy₀_C).symm
    have hu_eq_Icc : ∀ t ∈ Icc 0 (2 * tStar a m),
        u (rot2D θ₀ (polarPoint 1 t)) ^ (1 / a) = (Real.sqrt 2 / a) * upsilon a m t := by
      intro t ht
      have h1 : (a / Real.sqrt 2) * u (rot2D θ₀ (polarPoint 1 t)) ^ (1 / a) = upsilon a m t :=
        (hy_ups t ht).1
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      field_simp [ha.ne', hs2] at h1 ⊢
      linarith
    exact not_upsilon_of_reg_assumption ha ha_ne1 ha_half hm0 hm_adm hCy₀ hξ_gt hξ_reg hu_eq_Icc

/-! ### Global Classification Theorems (Theorems 1.1 and 1.2) -/

private lemma global_of_component_cases {a γ : ℝ} (ha : 0 < a)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu_nontriv : ∃ x, u x ≠ 0) (hu_nn : ∀ x, 0 ≤ u x)
    (hcomp : ∀ x ∈ {y | 0 < u y},
      (connectedComponentIn {y | 0 < u y} x = ({0} : Set _)ᶜ ∧ IsPuncturedPlaneBranch a γ u) ∨
        (∃ θ₀ : ℝ, connectedComponentIn {y | 0 < u y} x =
            rot2D θ₀ '' {z : EuclideanSpace ℝ (Fin 2) | 0 < z 1} ∧
          (∀ z ∈ frontier (connectedComponentIn {y | 0 < u y} x), u z = 0) ∧
          ∀ z ∈ connectedComponentIn {y | 0 < u y} x, u z = solHalfPlane a (rot2D (-θ₀) z)) ∨
        (a = 1 / 2 ∧ γ = -2 ∧ ∃ θ₀ : ℝ, ∃ c : ℝ, c ≠ 0 ∧
          connectedComponentIn {y | 0 < u y} x = rot2D θ₀ '' coneC c ∧
          (∀ z ∈ frontier (coneC c), u (rot2D θ₀ z) = 0) ∧
          ∀ z ∈ coneC c, u (rot2D θ₀ z) = solCone c z)) :
    IsPuncturedPlaneBranch a γ u ∨
      (∃ θ₀ : ℝ, ∀ x, u (rot2D θ₀ x) = solHalfPlane a x) ∨
      (∃ θ₀ : ℝ, ∀ x, u (rot2D θ₀ x) = solTwoHalfPlane a x) ∨
      (a = 1 / 2 ∧ γ = -2 ∧ ∃ θ₀ : ℝ, ∃ c : ℝ, c ≠ 0 ∧
        (rot2D θ₀ '' coneC c ⊆ {x | 0 < u x}) ∧
        (∀ x ∈ frontier (coneC c), u (rot2D θ₀ x) = 0) ∧
        ∀ x ∈ coneC c, u (rot2D θ₀ x) = solCone c x) := by
  by_cases hex_punct : ∃ x ∈ {y | 0 < u y},
      connectedComponentIn {y | 0 < u y} x = ({0} : Set _)ᶜ ∧ IsPuncturedPlaneBranch a γ u
  · rcases hex_punct with ⟨_, _, _, hbranch⟩
    exact Or.inl hbranch
  · by_cases hex_cone : ∃ x ∈ {y | 0 < u y},
        a = 1 / 2 ∧ γ = -2 ∧ ∃ θ₀ : ℝ, ∃ c : ℝ, c ≠ 0 ∧
          connectedComponentIn {y | 0 < u y} x = rot2D θ₀ '' coneC c ∧
          (∀ z ∈ frontier (coneC c), u (rot2D θ₀ z) = 0) ∧
          ∀ z ∈ coneC c, u (rot2D θ₀ z) = solCone c z
    · rcases hex_cone with ⟨x, _, ha_h, hγ_h, θ₀, c, hc0, hC_eq, hfr, hval⟩
      exact Or.inr (Or.inr (Or.inr ⟨ha_h, hγ_h, θ₀, c, hc0,
        hC_eq ▸ connectedComponentIn_subset _ x, hfr, hval⟩))
    · have hhalf : ∀ x ∈ {y | 0 < u y},
          ∃ θ₀ : ℝ, connectedComponentIn {y | 0 < u y} x =
              rot2D θ₀ '' {z : EuclideanSpace ℝ (Fin 2) | 0 < z 1} ∧
            (∀ z ∈ frontier (connectedComponentIn {y | 0 < u y} x), u z = 0) ∧
            ∀ z ∈ connectedComponentIn {y | 0 < u y} x, u z = solHalfPlane a (rot2D (-θ₀) z) := by
        intro x hx
        rcases hcomp x hx with h1 | h2 | h3
        · exact absurd ⟨x, hx, h1⟩ hex_punct
        · exact h2
        · exact absurd ⟨x, hx, h3⟩ hex_cone
      obtain ⟨x_nt, hx_nt⟩ := hu_nontriv
      have hx_pos : x_nt ∈ {y | 0 < u y} := lt_of_le_of_ne (hu_nn x_nt) (Ne.symm hx_nt)
      obtain ⟨θ₀, hC₀_eq, hC₀_fr, hC₀_val⟩ := hhalf x_nt hx_pos
      let C₀ := connectedComponentIn {y | 0 < u y} x_nt
      by_cases hsub : {y | 0 < u y} ⊆ C₀
      · refine Or.inr (Or.inl ⟨θ₀, fun z ↦ ?_⟩)
        rcases lt_or_ge 0 (z 1) with hz1 | hz1
        · have hz_mem : rot2D θ₀ z ∈ C₀ := by dsimp only [C₀]; rw [hC₀_eq]; exact ⟨z, hz1, rfl⟩
          simpa [rot2D_add] using hC₀_val (rot2D θ₀ z) hz_mem
        · have hz_not : rot2D θ₀ z ∉ C₀ := by
            dsimp only [C₀]; rw [hC₀_eq]; rintro ⟨w, hw, hweq⟩
            have hrot := congrArg (rot2D (-θ₀)) hweq
            rw [rot2D_add, neg_add_cancel, rot2D_zero, rot2D_add, neg_add_cancel, rot2D_zero]
              at hrot
            change w = z at hrot
            have hrot1 : w 1 = z 1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hrot
            linarith [show 0 < w 1 from hw, hrot1]
          have hu_zero : u (rot2D θ₀ z) = 0 := by
            by_contra hne
            exact hz_not (hsub (lt_of_le_of_ne (hu_nn _) (Ne.symm hne)))
          rw [hu_zero, solHalfPlane_apply, max_eq_left hz1, Real.zero_rpow ha.ne', mul_zero]
      · rw [not_subset] at hsub
        obtain ⟨y₀, hy₀_pos, hy₀_not⟩ := hsub
        obtain ⟨θ₁, hC₁_eq, _, hC₁_val⟩ := hhalf y₀ hy₀_pos
        let C₁ := connectedComponentIn {y | 0 < u y} y₀
        have hdisj : Disjoint C₀ C₁ := by
          rw [Set.disjoint_left]
          intro z hz0 hz1
          have heq : C₀ = C₁ :=
            (connectedComponentIn_eq hz0).trans (connectedComponentIn_eq hz1).symm
          exact hy₀_not (heq ▸ mem_connectedComponentIn hy₀_pos)
        have hrot_sub : rot2D (θ₁ - θ₀) '' {z : EuclideanSpace ℝ (Fin 2) | 0 < z 1} ⊆
            ({z : EuclideanSpace ℝ (Fin 2) | 0 < z 1})ᶜ := by
          rintro _ ⟨w, hw, rfl⟩ hbad
          have hw_C1 : rot2D θ₁ w ∈ C₁ := by dsimp only [C₁]; rw [hC₁_eq]; exact ⟨w, hw, rfl⟩
          have hw_C0 : rot2D θ₁ w ∈ C₀ := by
            dsimp only [C₀]; rw [hC₀_eq]
            refine ⟨rot2D (θ₁ - θ₀) w, hbad, ?_⟩
            rw [rot2D_add]; ring_nf
          exact Set.disjoint_left.mp hdisj hw_C0 hw_C1
        obtain ⟨himg_neg, hcos, hsin⟩ := halfPlane_eq_neg_of_subset_compl hrot_sub
        refine Or.inr (Or.inr (Or.inl ⟨θ₀, fun z ↦ ?_⟩))
        rcases lt_trichotomy (z 1) 0 with hz_neg | hz_zero | hz_pos
        · have hz_rot_neg : z ∈ rot2D (θ₁ - θ₀) '' {w : EuclideanSpace ℝ (Fin 2) | 0 < w 1} := by
            rw [himg_neg]; exact hz_neg
          obtain ⟨w, hw, hw_eq⟩ := hz_rot_neg
          have hmem_C1 : rot2D θ₀ z ∈ C₁ := by
            dsimp only [C₁]; rw [hC₁_eq]; refine ⟨w, hw, ?_⟩
            rw [← hw_eq, rot2D_add]; ring_nf
          have hval := hC₁_val (rot2D θ₀ z) hmem_C1
          have hcoord : (rot2D (-θ₁) (rot2D θ₀ z)) 1 = -z 1 := by
            rw [rot2D_add, rot2D_apply_one, show -θ₁ + θ₀ = -(θ₁ - θ₀) by ring,
              Real.sin_neg, Real.cos_neg, hsin, hcos]; ring
          rw [hval, solHalfPlane_apply, solTwoHalfPlane_apply, hcoord,
            max_eq_right (neg_pos.mpr hz_neg).le, abs_of_neg hz_neg]
        · have hz_front : z ∈ frontier {w : EuclideanSpace ℝ (Fin 2) | 0 < w 1} := by
            refine ⟨?_, ?_⟩
            · rw [Metric.mem_closure_iff]
              intro ε hε
              refine ⟨vec2 (z 0) (ε / 2), by simp [half_pos hε], ?_⟩
              rw [dist_comm, dist_eq_norm, show vec2 (z 0) (ε / 2) - z = (ε / 2) • vec2 0 1 by
                refine vec2_ext ?_ ?_ <;> simp [hz_zero],
                norm_smul, Real.norm_of_nonneg (half_pos hε).le]
              have hn1 : ‖vec2 0 1‖ = 1 := by
                have := norm_vec2_sq 0 1; nlinarith [norm_nonneg (vec2 0 1)]
              rw [hn1, mul_one]; exact half_lt_self hε
            · have hopen_half : IsOpen {w : EuclideanSpace ℝ (Fin 2) | 0 < w 1} :=
                isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
              rw [hopen_half.interior_eq]
              simp [hz_zero]
          have hrot_front : rot2D θ₀ z ∈ frontier C₀ := by
            dsimp only [C₀]
            rw [hC₀_eq,
              show ⇑(rot2D θ₀) '' {z : EuclideanSpace ℝ (Fin 2) | 0 < z 1} =
                ⇑(rot2D θ₀).toHomeomorph '' {z : EuclideanSpace ℝ (Fin 2) | 0 < z 1} from rfl,
              ← (rot2D θ₀).toHomeomorph.image_frontier]
            exact ⟨z, hz_front, rfl⟩
          rw [hC₀_fr _ hrot_front, solTwoHalfPlane_apply, hz_zero, abs_zero,
            Real.zero_rpow ha.ne', mul_zero]
        · have hz_C0 : rot2D θ₀ z ∈ C₀ := by dsimp only [C₀]; rw [hC₀_eq]; exact ⟨z, hz_pos, rfl⟩
          have hval := hC₀_val (rot2D θ₀ z) hz_C0
          rw [rot2D_add, neg_add_cancel, rot2D_zero] at hval
          change u (rot2D θ₀ z) = solHalfPlane a z at hval
          rw [hval, solHalfPlane_apply, solTwoHalfPlane_apply, max_eq_right hz_pos.le,
            abs_of_pos hz_pos]

/-- **Repaired Global Theorem 1.1**:
if `a > 0`, `γ ≠ 0`, and `u ∈ C(ℝ²)` is nontrivial, nonnegative, positively homogeneous of
degree `a`, `C^2` on `{u > 0}`, satisfies `Δ u = γ u^{γ - 1}` on *every* point of `{u > 0}`,
and (when `a ≠ 1 / 2`) satisfies `\eqref{LA23ureg}` on every connected component `S` of
`(B₂ \ B_{1/2}) ∩ {u > 0}`, then `γ < 2`, `a = 2 / (2 - γ)`, and `u` falls into one of:
`[i]` the punctured-plane `2π`-periodic ODE class (reducing to `solRadial a` when `κ` is
maximal), `[ii]` a rotated `solHalfPlane a`, `[iii]` a rotated `solTwoHalfPlane a`, or
`[iv]` `a = 1 / 2` containing a rotated resonance cone `solCone c` (`c ≠ 0`). -/
theorem theorem_1_1_repaired {a γ : ℝ} (ha : 0 < a) (hγ : γ ≠ 0)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu_cont : Continuous u) (hu_nontriv : ∃ x, u x ≠ 0)
    (hu_nn : ∀ x, 0 ≤ u x) (hu_hom : ∀ r > 0, ∀ x, u (r • x) = r ^ a * u x)
    (hu_cd : ContDiffOn ℝ 2 u {x | 0 < u x})
    (hu_pde : ∀ x ∈ {x | 0 < u x}, Δ u x = γ * u x ^ (γ - 1))
    (hreg : a ≠ 1 / 2 →
      ∀ y₀ ∈ (Metric.ball 0 2 \ Metric.ball 0 (1 / 2)) ∩ {x | 0 < u x},
        ∃ ξ > (if a < 1 then 3 - 2 * a else 1 / a),
          IsFracContDiffOn ξ (fun x ↦ u x ^ (1 / a)) (closure (annulusComponent u y₀))) :
    γ < 2 ∧ a = 2 / (2 - γ) ∧
      (IsPuncturedPlaneBranch a γ u ∨
        (∃ θ₀ : ℝ, ∀ x, u (rot2D θ₀ x) = solHalfPlane a x) ∨
        (∃ θ₀ : ℝ, ∀ x, u (rot2D θ₀ x) = solTwoHalfPlane a x) ∨
        (a = 1 / 2 ∧ γ = -2 ∧ ∃ θ₀ : ℝ, ∃ c : ℝ, c ≠ 0 ∧
          (rot2D θ₀ '' coneC c ⊆ {x | 0 < u x}) ∧
          (∀ x ∈ frontier (coneC c), u (rot2D θ₀ x) = 0) ∧
          ∀ x ∈ coneC c, u (rot2D θ₀ x) = solCone c x)) := by
  obtain ⟨x_nt, hx_nt⟩ := hu_nontriv
  have hx_pos : 0 < u x_nt := lt_of_le_of_ne (hu_nn x_nt) (Ne.symm hx_nt)
  have hcomp_one (x : EuclideanSpace ℝ (Fin 2)) (hx : 0 < u x) :=
    classification_component ha hγ hu_cont hu_nn hu_hom hx
      (hu_cd.mono (connectedComponentIn_subset _ _))
      (fun z hz ↦ hu_pde z (connectedComponentIn_subset _ _ hz))
      (fun ha_h y₀ hy₀ ↦ hreg ha_h y₀ ⟨hy₀.1, connectedComponentIn_subset _ _ hy₀.2⟩)
  obtain ⟨hγ2, ha_eq, _⟩ := hcomp_one x_nt hx_pos
  exact ⟨hγ2, ha_eq, global_of_component_cases ha ⟨x_nt, hx_nt⟩ hu_nn
    fun x hx ↦ (hcomp_one x hx).2.2⟩

/-- Radial specialization of `theorem_1_1_repaired`: if `u` is additionally radially invariant
(`‖x‖ = ‖y‖ → u x = u y`), then the punctured-plane branch equals `solRadial a` identically. -/
theorem theorem_1_1_repaired_radial {a γ : ℝ} (ha : 0 < a) (hγ : γ ≠ 0)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu_cont : Continuous u) (hu_nontriv : ∃ x, u x ≠ 0)
    (hu_nn : ∀ x, 0 ≤ u x) (hu_hom : ∀ r > 0, ∀ x, u (r • x) = r ^ a * u x)
    (hu_rad : ∀ x y, ‖x‖ = ‖y‖ → u x = u y)
    (hu_cd : ContDiffOn ℝ 2 u {x | 0 < u x})
    (hu_pde : ∀ x ∈ {x | 0 < u x}, Δ u x = γ * u x ^ (γ - 1))
    (hreg : a ≠ 1 / 2 →
      ∀ y₀ ∈ (Metric.ball 0 2 \ Metric.ball 0 (1 / 2)) ∩ {x | 0 < u x},
        ∃ ξ > (if a < 1 then 3 - 2 * a else 1 / a),
          IsFracContDiffOn ξ (fun x ↦ u x ^ (1 / a)) (closure (annulusComponent u y₀))) :
    γ < 2 ∧ a = 2 / (2 - γ) ∧
      ((γ ∈ Ioo 0 2 ∧ ∀ x, u x = solRadial a x) ∨
        (∃ θ₀ : ℝ, ∀ x, u (rot2D θ₀ x) = solHalfPlane a x) ∨
        (∃ θ₀ : ℝ, ∀ x, u (rot2D θ₀ x) = solTwoHalfPlane a x) ∨
        (a = 1 / 2 ∧ γ = -2 ∧ ∃ θ₀ : ℝ, ∃ c : ℝ, c ≠ 0 ∧
          (rot2D θ₀ '' coneC c ⊆ {x | 0 < u x}) ∧
          (∀ x ∈ frontier (coneC c), u (rot2D θ₀ x) = 0) ∧
          ∀ x ∈ coneC c, u (rot2D θ₀ x) = solCone c x)) := by
  obtain ⟨hγ2, ha_eq, hcases⟩ :=
    theorem_1_1_repaired ha hγ hu_cont hu_nontriv hu_nn hu_hom hu_cd hu_pde hreg
  refine ⟨hγ2, ha_eq, ?_⟩
  rcases hcases with h1 | h2 | h3 | h4
  · left
    rcases isPuncturedPlaneBranch_iff.mp h1 with ⟨hγ_mem, _, _, _, _, hode, _, _⟩
    let y : ℝ → ℝ := fun θ ↦ (a / Real.sqrt 2) * u (polarPoint 1 θ) ^ (1 / a)
    have hy_const : ∀ θ, y θ = y 0 := fun θ ↦ by
      dsimp [y]
      rw [hu_rad (polarPoint 1 θ) (polarPoint 1 0)
        (by rw [norm_polarPoint zero_le_one, norm_polarPoint zero_le_one])]
    have ha1 : 1 < a := by
      have : a * (2 - γ) = 2 := (eq_div_iff (sub_pos.mpr hγ2).ne').mp ha_eq
      have hγ_expr : γ = 2 * (a - 1) / a := (eq_div_iff ha.ne').mpr (by linarith)
      have hmul : 0 < a * γ := mul_pos ha hγ_mem.1
      rw [hγ_expr, mul_div_cancel₀ _ ha.ne'] at hmul
      linarith
    have hy_fun : (fun θ ↦ (a / Real.sqrt 2) * u (polarPoint 1 θ) ^ (1 / a)) = fun _ ↦ y 0 :=
      funext hy_const
    have hy0_pos : 0 < y 0 := by
      have h0 := hode 0
      rw [hy_fun] at h0
      simp only [deriv_const', zero_pow two_ne_zero, mul_zero, add_zero] at h0
      have hsq : y 0 ^ 2 = (a - 1) / a := by
        have hmul : a * y 0 ^ 2 = a - 1 := by linarith
        exact (eq_div_iff ha.ne').mpr (by linarith)
      by_contra! hle
      have hsq_pos : 0 < y 0 ^ 2 := by rw [hsq]; exact div_pos (by linarith) ha
      rcases eq_or_lt_of_le hle with h0' | hneg
      · rw [h0'] at hsq_pos; norm_num at hsq_pos
      · have hnn : 0 ≤ y 0 := mul_nonneg (by positivity) (Real.rpow_nonneg (hu_nn _) _)
        linarith
    have hy0_eq : y 0 = Real.sqrt ((a - 1) / a) := by
      have h0 := hode 0
      rw [hy_fun] at h0
      simp only [deriv_const', zero_pow two_ne_zero, mul_zero, add_zero] at h0
      have hsq : y 0 ^ 2 = (a - 1) / a := by
        have hmul : a * y 0 ^ 2 = a - 1 := by linarith
        exact (eq_div_iff ha.ne').mpr (by linarith)
      rw [← Real.sqrt_sq hy0_pos.le, hsq]
    exact ⟨hγ_mem, radial_of_periodic_eq_const ha hu_nn hu_hom (fun θ ↦ (hy_const θ).trans hy0_eq)
      ha1⟩
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr h4))

/-- **Repaired Global Theorem 1.2**:
removing the boundary regularity condition `\eqref{LA23ureg}`, any continuous, nontrivial,
nonnegative, positively `a`-homogeneous classical solution `u` of `Δ u = γ u^{γ - 1}` on `{u > 0}`
satisfies `γ < 2`, `a = 2 / (2 - γ)`, and either belongs to the classification of
`theorem_1_1_repaired` or (`a ≠ 1 / 2`) possesses a connected component `rot2D θ₀ '' polarSector 0
(2 * tStar a m)` (`m ≠ 0`, `m > 0` if `a > 1`) given by `Υ(a, m, ·)` with piecewise reflected
integral relation `bigPsi`. -/
theorem theorem_1_2_repaired {a γ : ℝ} (ha : 0 < a) (hγ : γ ≠ 0)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu_cont : Continuous u) (hu_nontriv : ∃ x, u x ≠ 0)
    (hu_nn : ∀ x, 0 ≤ u x) (hu_hom : ∀ r > 0, ∀ x, u (r • x) = r ^ a * u x)
    (hu_cd : ContDiffOn ℝ 2 u {x | 0 < u x})
    (hu_pde : ∀ x ∈ {x | 0 < u x}, Δ u x = γ * u x ^ (γ - 1)) :
    γ < 2 ∧ a = 2 / (2 - γ) ∧
      (IsPuncturedPlaneBranch a γ u ∨
        (∃ θ₀ : ℝ, ∀ x, u (rot2D θ₀ x) = solHalfPlane a x) ∨
        (∃ θ₀ : ℝ, ∀ x, u (rot2D θ₀ x) = solTwoHalfPlane a x) ∨
        (a = 1 / 2 ∧ γ = -2 ∧ ∃ θ₀ : ℝ, ∃ c : ℝ, c ≠ 0 ∧
          (rot2D θ₀ '' coneC c ⊆ {x | 0 < u x}) ∧
          (∀ x ∈ frontier (coneC c), u (rot2D θ₀ x) = 0) ∧
          ∀ x ∈ coneC c, u (rot2D θ₀ x) = solCone c x) ∨
        (a ≠ 1 / 2 ∧ ∃ θ₀ m : ℝ, m ≠ 0 ∧ (1 < a → 0 < m) ∧
          2 * tStar a m ≤ 2 * Real.pi ∧
          (rot2D θ₀ '' polarSector 0 (2 * tStar a m) ⊆ {x | 0 < u x}) ∧
          (∀ x ∈ frontier (polarSector 0 (2 * tStar a m)), u (rot2D θ₀ x) = 0) ∧
          (∀ r > 0, ∀ θ ∈ Ioo 0 (2 * tStar a m),
            u (rot2D θ₀ (polarPoint r θ)) =
              ((2 : ℝ) ^ (a / 2) / a ^ a) * r ^ a * upsilon a m θ ^ a) ∧
          (∀ θ ∈ Icc 0 (2 * tStar a m),
            let yθ := (a / Real.sqrt 2) * u (rot2D θ₀ (polarPoint 1 θ)) ^ (1 / a)
            yθ = upsilon a m θ ∧
            if θ ≤ tStar a m then θ = bigPsi a m yθ
            else 2 * tStar a m - θ = bigPsi a m yθ))) := by
  obtain ⟨x_nt, hx_nt⟩ := hu_nontriv
  have hx_pos : 0 < u x_nt := lt_of_le_of_ne (hu_nn x_nt) (Ne.symm hx_nt)
  have hcomp_one (x : EuclideanSpace ℝ (Fin 2)) (hx : 0 < u x) :=
    classification_component_without_reg ha hγ hu_cont hu_nn hu_hom hx
      (hu_cd.mono (connectedComponentIn_subset _ _))
      (fun z hz ↦ hu_pde z (connectedComponentIn_subset _ _ hz))
  obtain ⟨hγ2, ha_eq, _⟩ := hcomp_one x_nt hx_pos
  refine ⟨hγ2, ha_eq, ?_⟩
  by_cases hex_imp : ∃ x ∈ {y | 0 < u y},
      a ≠ 1 / 2 ∧ ∃ θ₀ m : ℝ, m ≠ 0 ∧ (1 < a → 0 < m) ∧
        2 * tStar a m ≤ 2 * Real.pi ∧
        connectedComponentIn {y | 0 < u y} x = rot2D θ₀ '' polarSector 0 (2 * tStar a m) ∧
        (∀ z ∈ frontier (connectedComponentIn {y | 0 < u y} x), u z = 0) ∧
        (∀ r > 0, ∀ θ ∈ Ioo 0 (2 * tStar a m),
          u (rot2D θ₀ (polarPoint r θ)) =
            ((2 : ℝ) ^ (a / 2) / a ^ a) * r ^ a * upsilon a m θ ^ a) ∧
        (∀ θ ∈ Icc 0 (2 * tStar a m),
          let yθ := (a / Real.sqrt 2) * u (rot2D θ₀ (polarPoint 1 θ)) ^ (1 / a)
          yθ = upsilon a m θ ∧
          if θ ≤ tStar a m then θ = bigPsi a m yθ
          else 2 * tStar a m - θ = bigPsi a m yθ)
  · rcases hex_imp with ⟨x, _, ha_h, θ₀, m, hm0, hm_pos, hT2, hC_eq, hfr, hu_pol, hy_ups⟩
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨ha_h, θ₀, m, hm0, hm_pos, hT2,
      hC_eq ▸ connectedComponentIn_subset _ x, fun z hz ↦ ?_, hu_pol, hy_ups⟩)))
    apply hfr
    rw [hC_eq,
      show ⇑(rot2D θ₀) '' polarSector 0 (2 * tStar a m) =
        ⇑(rot2D θ₀).toHomeomorph '' polarSector 0 (2 * tStar a m) from rfl,
      ← (rot2D θ₀).toHomeomorph.image_frontier]
    exact ⟨z, hz, rfl⟩
  · have hno : ∀ x ∈ {y | 0 < u y},
        (connectedComponentIn {y | 0 < u y} x = ({0} : Set _)ᶜ ∧ IsPuncturedPlaneBranch a γ u) ∨
          (∃ θ₀ : ℝ, connectedComponentIn {y | 0 < u y} x =
              rot2D θ₀ '' {z : EuclideanSpace ℝ (Fin 2) | 0 < z 1} ∧
            (∀ z ∈ frontier (connectedComponentIn {y | 0 < u y} x), u z = 0) ∧
            ∀ z ∈ connectedComponentIn {y | 0 < u y} x, u z = solHalfPlane a (rot2D (-θ₀) z)) ∨
          (a = 1 / 2 ∧ γ = -2 ∧ ∃ θ₀ : ℝ, ∃ c : ℝ, c ≠ 0 ∧
            connectedComponentIn {y | 0 < u y} x = rot2D θ₀ '' coneC c ∧
            (∀ z ∈ frontier (coneC c), u (rot2D θ₀ z) = 0) ∧
            ∀ z ∈ coneC c, u (rot2D θ₀ z) = solCone c z) := by
      intro x hx
      rcases (hcomp_one x hx).2.2 with h1 | h2 | h3 | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
      · exact absurd ⟨x, hx, h4⟩ hex_imp
    rcases global_of_component_cases ha ⟨x_nt, hx_nt⟩ hu_nn hno with
      h1 | h2 | h3 | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))

/-! ### Non-Exclusivity of Theorem 1.1 Scenarios -/

/-- Non-exclusivity at `a = 1 / 2` (`γ = -2`): `solHalfPlane (1/2)`, `solTwoHalfPlane (1/2)`,
`solCone c` (`c ≠ 0`), `solTwoFlap`, and `solCountableFlap` all satisfy `Δ u = (-2) u^{-3}` on
`{u > 0}`, whereas `solRadial` cannot exist for `γ = -2 ∉ (0, 2)`. -/
theorem non_exclusivity_one_half {c : ℝ} (hc : c ≠ 0) :
    (∀ x ∈ {y | 0 < solHalfPlane (1 / 2) y},
      Δ (solHalfPlane (1 / 2)) x = (-2 : ℝ) * solHalfPlane (1 / 2) x ^ (-3 : ℝ)) ∧
    (∀ x ∈ {y | 0 < solTwoHalfPlane (1 / 2) y},
      Δ (solTwoHalfPlane (1 / 2)) x = (-2 : ℝ) * solTwoHalfPlane (1 / 2) x ^ (-3 : ℝ)) ∧
    (∀ x ∈ {y | 0 < solCone c y}, Δ (solCone c) x = (-2 : ℝ) * solCone c x ^ (-3 : ℝ)) ∧
    (∀ x ∈ {y | 0 < solTwoFlap y}, Δ solTwoFlap x = (-2 : ℝ) * solTwoFlap x ^ (-3 : ℝ)) ∧
    (∀ x ∈ {y | 0 < solCountableFlap y},
      Δ solCountableFlap x = (-2 : ℝ) * solCountableFlap x ^ (-3 : ℝ)) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ laplacian_solTwoFlap hx, fun x hx ↦ laplacian_solCountableFlap hx⟩
  · rw [pos_set_solHalfPlane (by norm_num)] at hx
    have h := laplacian_solHalfPlane (a := 1 / 2) (by norm_num) hx
    dsimp only at h
    rw [show 2 * ((1 / 2 : ℝ) - 1) / (1 / 2) = (-2 : ℝ) by norm_num,
      show (-2 : ℝ) - 1 = (-3 : ℝ) by norm_num] at h
    exact h
  · rw [pos_set_solTwoHalfPlane (by norm_num)] at hx
    have h := laplacian_solTwoHalfPlane (a := 1 / 2) (by norm_num) hx
    dsimp only at h
    rw [show 2 * ((1 / 2 : ℝ) - 1) / (1 / 2) = (-2 : ℝ) by norm_num,
      show (-2 : ℝ) - 1 = (-3 : ℝ) by norm_num] at h
    exact h
  · rw [pos_set_solCone hc] at hx
    exact laplacian_solCone hc hx

/-- Non-exclusivity for `γ ∈ (0, 2)` (`a = 2 / (2 - γ) > 1`): `solRadial a`, `solHalfPlane a`,
and `solTwoHalfPlane a` all solve `Δ u = γ u^{γ - 1}` on `{u > 0}` and satisfy `\eqref{LA23ureg}`
for every `ξ > 0`. -/
theorem non_exclusivity_gamma_mem_Ioo_zero_two {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    let a := 2 / (2 - γ)
    1 < a ∧
      (∀ x ∈ {y | 0 < solRadial a y}, Δ (solRadial a) x = γ * solRadial a x ^ (γ - 1)) ∧
      (∀ x ∈ {y | 0 < solHalfPlane a y},
        Δ (solHalfPlane a) x = γ * solHalfPlane a x ^ (γ - 1)) ∧
      (∀ x ∈ {y | 0 < solTwoHalfPlane a y},
        Δ (solTwoHalfPlane a) x = γ * solTwoHalfPlane a x ^ (γ - 1)) ∧
      (∀ ξ > 0, ∀ y₀ ∈ (Metric.ball 0 2 \ Metric.ball 0 (1 / 2)) ∩ {y | 0 < solRadial a y},
        IsFracContDiffOn ξ (fun y ↦ solRadial a y ^ (1 / a))
          (closure (annulusComponent (solRadial a) y₀))) := by
  intro a
  have h2γ : 0 < 2 - γ := sub_pos.mpr hγ.2
  have ha : 1 < a := (one_lt_div h2γ).mpr (by linarith [hγ.1])
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hγ_eq : 2 * (a - 1) / a = γ := by dsimp [a]; field_simp [h2γ.ne']; ring
  refine ⟨ha, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun ξ hξ y₀ hy₀ ↦ ?_⟩
  · rw [pos_set_solRadial ha] at hx
    simpa [hγ_eq] using (laplacian_solRadial ha hx).2
  · rw [pos_set_solHalfPlane ha0] at hx
    simpa [hγ_eq] using laplacian_solHalfPlane ha0 hx
  · rw [pos_set_solTwoHalfPlane ha0] at hx
    simpa [hγ_eq] using laplacian_solTwoHalfPlane ha0 hx
  · simpa [annulusComponent_apply] using isFracContDiffOn_solRadial ha hy₀ hξ

end Papers.arxiv_2203_11663
