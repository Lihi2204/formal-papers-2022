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
public import Papers.arxiv_2203_11663.PolarDecomposition
public import Papers.arxiv_2203_11663.PolarLaplacian
public import Papers.arxiv_2203_11663.SpecialFunctions

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Connected.Basic
import TauCeti.Analysis.Holder.JetBounds
import TauCeti.Topology.MetricSpace.Holder

/-!
# Literal-Statement Disproofs for Theorems 1.1 and 1.2

This module provides compiling genuine-carrier counterexamples (documented in `README.md` under
`## Formalization Notes`) refuting the literal formulations of Theorems 1.1
and 1.2 in Serena Dipierro, Aram Karakhanyan, and
Enrico Valdinoci, *Classification of global solutions of a free boundary problem in the plane*
(`arXiv:2203.11663`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

In `namespace Papers.arxiv_2203_11663`:
* `NotExplicitClassificationCase`, `notExplicitClassificationCase_iff`: negation of literal
  Theorem 1.1 scenarios `[i]`–`[iv]`.
* `not_theorem_1_1_literal_radial`: `solEllipticExample` (`a = 2, γ = 1`) satisfies the global PDE
  and `\eqref{LA23ureg}` for every `ξ > 1 / a`, yet is non-radial and not in `[ii]`–`[iv]`.
* `not_theorem_1_1_literal_single_component`: `solAsymmetricHalfPlanes 2` (`a = 2, γ = 1`)
  satisfies the PDE on a single connected component `{x | 0 < x 1}` and `\eqref{LA23ureg}` for
  every `ξ > 1 / a`, yet is not in `[i]`–`[iv]`.
* `not_theorem_1_2_literal_elliptic`: `solEllipticExample` satisfies all Theorem 1.2 hypotheses on
  `{0}ᶜ` while failing `[i]`–`[iv]` and admitting no zero-boundary implicit sector.
* `not_theorem_1_2_literal_unreflected`: `solExample111Sector` satisfies all Theorem 1.2
  hypotheses on `polarSector 0 (2 * tStar 2 1)` and violates the unreflected implicit integral on
  `(tStar 2 1, 2 * tStar 2 1)` (as well as under any rotated vanishing-boundary sector).
-/

public section

namespace Papers.arxiv_2203_11663

open Filter InnerProductSpace Laplacian Metric Set
open scoped ContDiff NNReal Topology

/-! ### Private Annulus Geometry and Smooth-on-Compact-Closure Helpers -/

private lemma contDiff_coord_local (i : Fin 2) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff

private lemma uniqueDiffOn_of_convex_witness_cls
    {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hw : ∀ x ∈ K, ∃ C : Set (EuclideanSpace ℝ (Fin 2)),
      Convex ℝ C ∧ x ∈ C ∧ C ⊆ K ∧ (interior C).Nonempty) :
    UniqueDiffOn ℝ K := by
  intro x hx
  obtain ⟨C, hC_conv, hxC, hCK, hC_int⟩ := hw x hx
  exact ((uniqueDiffOn_convex hC_conv hC_int) x hxC).mono hCK

private lemma isFracContDiffOn_of_eqOn_contDiffOn_infty_cls
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {K U : Set (EuclideanSpace ℝ (Fin 2))}
    (hKU : K ⊆ U) (hK_cpt : IsCompact K) (hK_ud : UniqueDiffOn ℝ K) (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) (hfg : EqOn f g K) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    IsFracContDiffOn ξ f K := by
  by_cases hex : ∃ n : ℕ, (n : ℝ) = ξ
  · obtain ⟨n, rfl⟩ := hex
    exact isFracContDiffOn_natCast.mpr (((contDiffOn_infty.mp hg n).mono hKU).congr hfg)
  · rw [isFracContDiffOn_of_not_nat hξ hex]
    let k : ℕ := Nat.floor ξ
    let α : ℝ≥0 := Real.toNNReal (ξ - k)
    have hα1 : α ≤ 1 := by
      rw [← NNReal.coe_le_coe, NNReal.coe_one,
        Real.coe_toNNReal _ (sub_nonneg.mpr (Nat.floor_le hξ))]
      linarith [Nat.lt_floor_add_one ξ]
    have hfk : ContDiffOn ℝ k f K := (((contDiffOn_infty.mp hg k).mono hKU).congr hfg)
    have hloc : ∀ x ∈ K, ∃ r > 0, ∃ L : ℝ≥0,
        HolderOnWith L α (iteratedFDeriv ℝ k g) (Metric.ball x r) := by
      intro x hx
      obtain ⟨r, hr0, hrU⟩ := Metric.isOpen_iff.mp hU x (hKU hx)
      have hcb_sub : Metric.closedBall x (r / 2) ⊆ U :=
        (Metric.closedBall_subset_ball (half_lt_self hr0)).trans hrU
      have hball_sub : Metric.ball x (r / 2) ⊆ U :=
        Metric.ball_subset_closedBall.trans hcb_sub
      have hgk1 : ContDiffOn ℝ (k + 1 : ℕ) g U := contDiffOn_infty.mp hg (k + 1)
      have hc0 : ContinuousOn (fun y ↦ ‖iteratedFDeriv ℝ k g y‖)
          (Metric.closedBall x (r / 2)) := by
        have hcont := (hgk1.continuousOn_iteratedFDerivWithin
          (by exact_mod_cast Nat.le_succ k) hU.uniqueDiffOn).mono hcb_sub
        refine (hcont.congr fun y hy ↦ ?_).norm
        exact (iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
          ((hgk1.contDiffAt (hU.mem_nhds (hcb_sub hy))).of_le
            (by exact_mod_cast Nat.le_succ k))
          (hcb_sub hy)).symm
      have hc1 : ContinuousOn (fun y ↦ ‖iteratedFDeriv ℝ (k + 1) g y‖)
          (Metric.closedBall x (r / 2)) := by
        have hcont := (hgk1.continuousOn_iteratedFDerivWithin le_rfl hU.uniqueDiffOn).mono hcb_sub
        refine (hcont.congr fun y hy ↦ ?_).norm
        exact (iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
          (hgk1.contDiffAt (hU.mem_nhds (hcb_sub hy))) (hcb_sub hy)).symm
      obtain ⟨M0, hM0⟩ := (isCompact_closedBall x (r / 2)).bddAbove_image hc0
      obtain ⟨M1, hM1⟩ := (isCompact_closedBall x (r / 2)).bddAbove_image hc1
      refine ⟨r / 2, half_pos hr0, _, (hgk1.mono hball_sub).holderOnWith_iteratedFDeriv_of_lt
        (M := M0.toNNReal) (L := M1.toNNReal) isOpen_ball (convex_ball _ _) (Nat.lt_succ_self k)
        hα1 (fun y hy ↦ (hM0 (mem_image_of_mem _ (Metric.ball_subset_closedBall hy))).trans
          (Real.le_coe_toNNReal _))
        (fun y hy ↦ (hM1 (mem_image_of_mem _ (Metric.ball_subset_closedBall hy))).trans
          (Real.le_coe_toNNReal _))⟩
    obtain ⟨δ, hδ0, L, _, hL_hol, _⟩ :=
      hK_cpt.exists_holderOnWith_thickening_and_norm_le hloc
    rw [isCkHolderOn_iff]
    refine ⟨hfk, L, fun x hx y hy ↦ ?_⟩
    have heq (z) (hz : z ∈ K) :
        iteratedFDerivWithin ℝ k f K z = iteratedFDeriv ℝ k g z := by
      rw [iteratedFDerivWithin_congr hfg hz k,
        iteratedFDerivWithin_eq_iteratedFDeriv hK_ud
          ((contDiffOn_infty.mp hg k).contDiffAt (hU.mem_nhds (hKU hz))) hz]
    rw [heq x hx, heq y hy]
    exact hL_hol x (Metric.self_subset_thickening hδ0 K hx) y
      (Metric.self_subset_thickening hδ0 K hy)

private lemma exists_radial_unit_of_annulus_cls {x : EuclideanSpace ℝ (Fin 2)}
    (hx2 : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2)
    (hx1 : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) :
    1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 ∧
      let u : EuclideanSpace ℝ (Fin 2) := (1 / ‖x‖) • x
      ‖u‖ = 1 ∧ ⟪x, u⟫_ℝ = ‖x‖ := by
  rw [Metric.mem_closedBall, dist_zero_right] at hx2
  rw [Metric.mem_ball, dist_zero_right, not_lt] at hx1
  have hx0 : 0 < ‖x‖ := by linarith
  refine ⟨hx1, hx2, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_cancel₀ hx0.ne']
  · rw [inner_smul_right, real_inner_self_eq_norm_sq, one_div, inv_mul_eq_div, sq,
      mul_div_cancel_right₀ _ hx0.ne']

private lemma isCompact_closedAnnulus2_cls :
    IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.ball 0 (1 / 2)) :=
  (isCompact_closedBall 0 2).of_isClosed_subset (isClosed_closedBall.sdiff isOpen_ball) sdiff_subset

private lemma uniqueDiffOn_closedAnnulus2_cls :
    UniqueDiffOn ℝ
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.ball 0 (1 / 2)) := by
  refine uniqueDiffOn_of_convex_witness_cls fun x ⟨hx2, hx1⟩ ↦ ?_
  obtain ⟨_, _, hu_norm, hxu⟩ := exists_radial_unit_of_annulus_cls hx2 hx1
  let u : EuclideanSpace ℝ (Fin 2) := (1 / ‖x‖) • x
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ u
  have hL₁ (y : EuclideanSpace ℝ (Fin 2)) : L₁ y = ⟪y, u⟫_ℝ := by
    change ⟪u, y⟫_ℝ = ⟪y, u⟫_ℝ; exact real_inner_comm y u
  let H : Set (EuclideanSpace ℝ (Fin 2)) := {y | 1 / 2 ≤ L₁ y}
  refine ⟨H ∩ Metric.closedBall 0 2,
    (convex_halfSpace_ge L₁.isLinear (1 / 2)).inter (convex_closedBall 0 2),
    ⟨by simp only [H, mem_ofPred_eq, hL₁]; linarith [hxu], hx2⟩,
    fun y ⟨hyH, hy2⟩ ↦ ⟨hy2, ?_⟩, ⟨(3 / 2 : ℝ) • u, ?_⟩⟩
  · simp only [Metric.mem_ball, dist_zero_right, not_lt]
    have hcs := real_inner_le_norm y u
    rw [hu_norm, mul_one] at hcs
    have hyH' : 1 / 2 ≤ ⟪y, u⟫_ℝ := by simpa [H, hL₁] using hyH
    exact le_trans hyH' hcs
  · have hopen : IsOpen ({y : EuclideanSpace ℝ (Fin 2) | 1 / 2 < ⟪y, u⟫_ℝ} ∩ Metric.ball 0 2) :=
      (isOpen_lt continuous_const (continuous_id.inner continuous_const)).inter isOpen_ball
    have hsub : {y : EuclideanSpace ℝ (Fin 2) | 1 / 2 < ⟪y, u⟫_ℝ} ∩ Metric.ball 0 2 ⊆
        H ∩ Metric.closedBall 0 2 := fun y hy ↦
      ⟨by simp only [H, mem_ofPred_eq, hL₁]; exact (mem_ofPred_eq.mp hy.1).le,
       Metric.ball_subset_closedBall hy.2⟩
    refine interior_maximal hsub hopen ⟨?_, ?_⟩
    · dsimp; rw [inner_smul_left, real_inner_self_eq_norm_sq, hu_norm]; norm_num
    · simp only [Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      rw [hu_norm]; norm_num

private lemma halfAnnulus_point_witness {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.ball 0 (1 / 2)) ∩
      {y | 0 ≤ sgn * y 1}) :
    let u : EuclideanSpace ℝ (Fin 2) := (1 / ‖x‖) • x
    let z : EuclideanSpace ℝ (Fin 2) := (3 / 2 : ℝ) • u + (sgn / 4 : ℝ) • vec2 0 1
    ‖u‖ = 1 ∧ ⟪x, u⟫_ℝ = ‖x‖ ∧ 1 / 2 ≤ ‖x‖ ∧ ⟪u, u⟫_ℝ = 1 ∧
      3 / 2 ≤ ⟪z, u⟫_ℝ ∧ ‖z‖ ≤ 7 / 4 ∧ 0 < sgn * z 1 := by
  obtain ⟨hx1', _, hu_norm, hxu⟩ := exists_radial_unit_of_annulus_cls hx.1.1 hx.1.2
  let u : EuclideanSpace ℝ (Fin 2) := (1 / ‖x‖) • x
  let z : EuclideanSpace ℝ (Fin 2) := (3 / 2 : ℝ) • u + (sgn / 4 : ℝ) • vec2 0 1
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  have hn1 : ‖vec2 0 1‖ = 1 := by
    have := norm_vec2_sq 0 1; nlinarith [norm_nonneg (vec2 0 1)]
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsgn2 : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsgn_u : 0 ≤ sgn * u 1 := by
    have hu1 : u 1 = (1 / ‖x‖) * x 1 := rfl
    rw [hu1, show sgn * ((1 / ‖x‖) * x 1) = (1 / ‖x‖) * (sgn * x 1) by ring]
    exact mul_nonneg (by positivity) hx.2
  have hz_inner : 3 / 2 ≤ ⟪z, u⟫_ℝ := by
    have hinner : ⟪vec2 0 1, u⟫_ℝ = u 1 := by
      conv_lhs => rw [← vec2_eta u, inner_vec2]
      ring
    have hz1a : ⟪(3 / 2 : ℝ) • u, u⟫_ℝ = 3 / 2 * ⟪u, u⟫_ℝ := real_inner_smul_left u u (3 / 2)
    have hz1b : ⟪(sgn / 4 : ℝ) • vec2 0 1, u⟫_ℝ = sgn / 4 * ⟪vec2 0 1, u⟫_ℝ :=
      real_inner_smul_left (vec2 0 1) u (sgn / 4)
    have hz_eq : ⟪z, u⟫_ℝ = (3 / 2 : ℝ) * ⟪u, u⟫_ℝ + (sgn / 4 : ℝ) * ⟪vec2 0 1, u⟫_ℝ := by
      change ⟪(3 / 2 : ℝ) • u + (sgn / 4 : ℝ) • vec2 0 1, u⟫_ℝ = _
      rw [inner_add_left, hz1a, hz1b]
    rw [hz_eq, huu, hinner]; linarith [hsgn_u]
  have hz_norm : ‖z‖ ≤ 7 / 4 := by
    calc ‖z‖ ≤ ‖(3 / 2 : ℝ) • u‖ + ‖(sgn / 4 : ℝ) • vec2 0 1‖ := norm_add_le _ _
      _ = (3 / 2 : ℝ) * ‖u‖ + |sgn / 4| * ‖vec2 0 1‖ := by
          rw [norm_smul (3 / 2 : ℝ) u, norm_smul (sgn / 4 : ℝ) (vec2 0 1),
            Real.norm_of_nonneg (by norm_num), Real.norm_eq_abs]
      _ = 7 / 4 := by
          rw [hu_norm, hn1, abs_div, hsgn_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; norm_num
  have hz_sgn : 0 < sgn * z 1 := by
    have hterm1 : 0 ≤ sgn * (3 / 2 * (1 / ‖x‖ * x 1)) := by
      rw [show sgn * (3 / 2 * (1 / ‖x‖ * x 1)) = (3 / 2 * (1 / ‖x‖)) * (sgn * x 1) by ring]
      exact mul_nonneg (by positivity) hx.2
    have hterm2 : sgn * (sgn / 4) = 1 / 4 := by linear_combination (1 / 4 : ℝ) * hsgn2
    have hz1 : z 1 = 3 / 2 * (1 / ‖x‖ * x 1) + sgn / 4 * 1 := by
      change ((3 / 2 : ℝ) • ((1 / ‖x‖) • x) + (sgn / 4 : ℝ) • vec2 0 1) 1 = _
      simp [vec2_apply_one]
    rw [hz1]; linarith
  exact ⟨hu_norm, hxu, hx1', huu, hz_inner, hz_norm, hz_sgn⟩

private lemma isPreconnected_halfAnnulus_cls (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    IsPreconnected ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.ball 0 (1 / 2)) ∩
      {x | 0 < sgn * x 1}) := by
  have himg : (fun p : ℝ × ℝ ↦ polarPoint p.1 p.2) ''
      (Ico (1 / 2) 2 ×ˢ (if sgn = 1 then Ioo 0 Real.pi else Ioo (-Real.pi) 0)) =
      (Metric.ball 0 2 \ Metric.ball 0 (1 / 2)) ∩ {x | 0 < sgn * x 1} := by
    rcases hsgn with rfl | rfl <;> simp only [ite_true, one_mul, show (-1 : ℝ) ≠ 1 by norm_num,
      ite_false, neg_one_mul, neg_pos] <;> ext x <;> constructor
    · rintro ⟨⟨r, θ⟩, ⟨⟨hr1, hr2⟩, hθ⟩, rfl⟩
      refine ⟨⟨by simpa [Metric.mem_ball, dist_zero_right, norm_polarPoint (by linarith : 0 ≤ r)]
        using hr2,
        by simpa [Metric.mem_ball, dist_zero_right, norm_polarPoint (by linarith : 0 ≤ r)]
          using hr1⟩, ?_⟩
      simp only [mem_ofPred_eq, polarPoint_apply_one]
      exact mul_pos (by linarith) (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
    · rintro ⟨⟨hx2, hx1⟩, hxpos⟩
      simp only [Metric.mem_ball, dist_zero_right, not_lt] at hx1 hx2
      have hpol_mem : x ∈ polarSector 0 Real.pi := by
        rw [rot2D_image_polarSector_zero_pi]; exact hxpos
      obtain ⟨r, hr, θ, hθ, rfl⟩ := mem_polarSector.mp hpol_mem
      simp only [norm_polarPoint hr.le] at hx1 hx2
      exact ⟨⟨r, θ⟩, ⟨⟨hx1, hx2⟩, hθ⟩, rfl⟩
    · rintro ⟨⟨r, θ⟩, ⟨⟨hr1, hr2⟩, hθ⟩, rfl⟩
      refine ⟨⟨by simpa [Metric.mem_ball, dist_zero_right, norm_polarPoint (by linarith : 0 ≤ r)]
        using hr2,
        by simpa [Metric.mem_ball, dist_zero_right, norm_polarPoint (by linarith : 0 ≤ r)]
          using hr1⟩, ?_⟩
      simp only [mem_ofPred_eq, polarPoint_apply_one]
      have hsin_neg : Real.sin θ < 0 := by
        have hpos := Real.sin_pos_of_pos_of_lt_pi (x := -θ)
          (by linarith [hθ.2]) (by linarith [hθ.1])
        rw [Real.sin_neg] at hpos; linarith
      nlinarith
    · rintro ⟨⟨hx2, hx1⟩, hxneg⟩
      simp only [Metric.mem_ball, dist_zero_right, not_lt] at hx1 hx2
      have hrx : refl2D x ∈ polarSector 0 Real.pi := by
        rw [rot2D_image_polarSector_zero_pi]
        simpa [refl2D_apply_one, neg_pos] using mem_ofPred_eq.mp hxneg
      obtain ⟨r, hr, φ, hφ, hpol⟩ := mem_polarSector.mp hrx
      have hnorm : r = ‖x‖ := by
        have := congrArg norm hpol
        simpa [refl2D.norm_map, norm_polarPoint hr.le] using this.symm
      subst hnorm
      have hx_eq : polarPoint ‖x‖ (-φ) = x := by
        have h1 := congrArg refl2D hpol
        simp only [refl2D_refl2D] at h1
        rw [h1]
        refine vec2_ext ?_ ?_ <;>
          simp [polarPoint_apply_zero, polarPoint_apply_one]
      exact ⟨⟨‖x‖, -φ⟩, ⟨⟨hx1, hx2⟩, by linarith [hφ.2], by linarith [hφ.1]⟩, hx_eq⟩
  rw [← himg]
  have h2 : IsPreconnected (if sgn = 1 then Ioo 0 Real.pi else Ioo (-Real.pi) 0) := by
    split_ifs <;> exact (convex_Ioo _ _).isPreconnected
  exact ((convex_Ico (1 / 2 : ℝ) 2).isPreconnected.prod h2).image _
    continuous_polarPoint.continuousOn

private lemma closure_halfAnnulus_cls (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    closure ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.ball 0 (1 / 2)) ∩
        {x | 0 < sgn * x 1}) =
      (Metric.closedBall 0 2 \ Metric.ball 0 (1 / 2)) ∩ {x | 0 ≤ sgn * x 1} := by
  have hcl : IsClosed ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.ball 0 (1 / 2))
      ∩ {x | 0 ≤ sgn * x 1}) :=
    (isClosed_closedBall.sdiff isOpen_ball).inter
      (isClosed_Ici.preimage ((EuclideanSpace.proj (1 : Fin 2)).continuous.const_mul sgn))
  refine Subset.antisymm (closure_minimal (fun x ⟨⟨hx2, hx1⟩, hxpos⟩ ↦
    ⟨⟨Metric.ball_subset_closedBall hx2, hx1⟩,
      show x ∈ {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ sgn * y 1} from
        (mem_ofPred_eq.mp hxpos).le⟩) hcl) fun x hx ↦ ?_
  obtain ⟨hu_norm, hxu, _, _, hz_inner, hz_norm, hz_sgn⟩ := halfAnnulus_point_witness hsgn hx
  let u : EuclideanSpace ℝ (Fin 2) := (1 / ‖x‖) • x
  let z : EuclideanSpace ℝ (Fin 2) := (3 / 2 : ℝ) • u + (sgn / 4 : ℝ) • vec2 0 1
  rw [Metric.mem_closure_iff]
  intro ε hε
  let d : ℝ := ‖z - x‖ + 1
  let t : ℝ := min (1 / 2 : ℝ) (ε / (2 * d))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht_lt : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let y : EuclideanSpace ℝ (Fin 2) := (1 - t) • x + t • z
  refine ⟨y, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simp only [Metric.mem_ball, dist_zero_right]
    calc ‖y‖ ≤ ‖(1 - t) • x‖ + ‖t • z‖ := norm_add_le _ _
      _ = (1 - t) * ‖x‖ + t * ‖z‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg ht_pos.le]
      _ ≤ (1 - t) * 2 + t * (7 / 4) := by
          have := Metric.mem_closedBall.mp hx.1.1; rw [dist_zero_right] at this; gcongr
      _ = 2 - t / 4 := by ring
      _ < 2 := by linarith
  · simp only [Metric.mem_ball, dist_zero_right, not_lt]
    have hcs := real_inner_le_norm y u
    rw [hu_norm, mul_one] at hcs
    have hyu : ⟪y, u⟫_ℝ = (1 - t) * ‖x‖ + t * ⟪z, u⟫_ℝ := by
      dsimp [y]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hxu]
    have := Metric.mem_ball.not.mp hx.1.2; rw [dist_zero_right, not_lt] at this
    nlinarith
  · change 0 < sgn * (((1 - t) • x + t • z) 1)
    have hy1 : ((1 - t) • x + t • z) 1 = (1 - t) * x 1 + t * z 1 := by simp
    rw [hy1, show sgn * ((1 - t) * x 1 + t * z 1) =
      (1 - t) * (sgn * x 1) + t * (sgn * z 1) by ring]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hx.2) (mul_pos ht_pos hz_sgn)
  · rw [dist_comm, dist_eq_norm]
    have hyx : y - x = t • (z - x) := by dsimp [y]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [hyx, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have htd : t * ‖z - x‖ ≤ (ε / (2 * d)) * ‖z - x‖ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
    have hdz : ‖z - x‖ / d < 1 := (div_lt_one (by positivity : 0 < d)).mpr (by dsimp [d]; linarith)
    calc t * ‖z - x‖ ≤ (ε / (2 * d)) * ‖z - x‖ := htd
      _ = (ε / 2) * (‖z - x‖ / d) := by simp only [div_eq_mul_inv, mul_inv]; ring
      _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left hdz (half_pos hε)
      _ = ε / 2 := mul_one _
      _ < ε := half_lt_self hε

private lemma isCompact_closedHalfAnnulus_cls (sgn : ℝ) :
    IsCompact ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.ball 0 (1 / 2)) ∩
      {x | 0 ≤ sgn * x 1}) :=
  isCompact_closedAnnulus2_cls.inter_right
    (isClosed_Ici.preimage ((EuclideanSpace.proj (1 : Fin 2)).continuous.const_mul sgn))

private lemma uniqueDiffOn_closedHalfAnnulus_cls (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    UniqueDiffOn ℝ ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.ball 0 (1 / 2)) ∩
      {x | 0 ≤ sgn * x 1}) := by
  refine uniqueDiffOn_of_convex_witness_cls fun x hx ↦ ?_
  obtain ⟨hu_norm, hxu, _, _, hz_inner, hz_norm, hz_sgn⟩ := halfAnnulus_point_witness hsgn hx
  let u : EuclideanSpace ℝ (Fin 2) := (1 / ‖x‖) • x
  let z : EuclideanSpace ℝ (Fin 2) := (3 / 2 : ℝ) • u + (sgn / 4 : ℝ) • vec2 0 1
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ u
  have hL₁ (y : EuclideanSpace ℝ (Fin 2)) : L₁ y = ⟪y, u⟫_ℝ := by
    change ⟪u, y⟫_ℝ = ⟪y, u⟫_ℝ; exact real_inner_comm y u
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := sgn • EuclideanSpace.proj (1 : Fin 2)
  have hL (y) : L y = sgn * y 1 := by simp [L]
  let H : Set (EuclideanSpace ℝ (Fin 2)) := {y | 1 / 2 ≤ L₁ y}
  let H₂ : Set (EuclideanSpace ℝ (Fin 2)) := {y | 0 ≤ L y}
  refine ⟨(H ∩ Metric.closedBall 0 2) ∩ H₂,
    ((convex_halfSpace_ge L₁.isLinear (1 / 2)).inter (convex_closedBall 0 2)).inter
      (convex_halfSpace_ge L.isLinear 0),
    ⟨⟨by simp only [H, mem_ofPred_eq, hL₁]; linarith [hxu], hx.1.1⟩,
      by dsimp [H₂]; rw [hL]; exact hx.2⟩,
    fun y ⟨⟨hyH, hy2⟩, hyH₂⟩ ↦ ⟨⟨hy2, ?_⟩, ?_⟩, ⟨z, ?_⟩⟩
  · simp only [Metric.mem_ball, dist_zero_right, not_lt]
    have hcs := real_inner_le_norm y u
    rw [hu_norm, mul_one] at hcs
    have hyH' : 1 / 2 ≤ ⟪y, u⟫_ℝ := by simpa [H, hL₁] using hyH
    exact le_trans hyH' hcs
  · dsimp [H₂] at hyH₂; rwa [hL] at hyH₂
  · have hopen : IsOpen (({y : EuclideanSpace ℝ (Fin 2) | 1 / 2 < ⟪y, u⟫_ℝ} ∩ Metric.ball 0 2)
        ∩ {y | 0 < L y}) :=
      ((isOpen_lt continuous_const (continuous_id.inner continuous_const)).inter isOpen_ball).inter
        (isOpen_lt continuous_const L.continuous)
    have hsub : ({y : EuclideanSpace ℝ (Fin 2) | 1 / 2 < ⟪y, u⟫_ℝ} ∩ Metric.ball 0 2) ∩
          {y | 0 < L y} ⊆ (H ∩ Metric.closedBall 0 2) ∩ H₂ := fun y hy ↦
      ⟨⟨by simp only [H, mem_ofPred_eq, hL₁]; exact (mem_ofPred_eq.mp hy.1.1).le,
         Metric.ball_subset_closedBall hy.1.2⟩, (mem_ofPred_eq.mp hy.2).le⟩
    have hlt2 : ‖z‖ < 2 := lt_of_le_of_lt hz_norm (by norm_num)
    exact interior_maximal hsub hopen
      ⟨⟨by dsimp [z, u]; linarith, by simpa [Metric.mem_ball, dist_zero_right] using hlt2⟩,
       by simpa [mem_ofPred_eq, hL, z, u] using hz_sgn⟩

private lemma not_radial_half_or_twoHalf_of_example111Sector_like {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h01_pos : 0 < u (vec2 0 1)) (h10_0 : u (vec2 1 0) = 0)
    (hm10_0 : u (vec2 (-1) 0) = 0) (hm21_0 : u (vec2 (-2) 1) = 0) :
    (∀ T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
        ¬ ∀ x, u x = solHalfPlane 2 (T x)) ∧
      (∀ T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
        ¬ ∀ x, u x = solTwoHalfPlane 2 (T x)) := by
  have hT_coord (T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
      (h10 : (T (vec2 1 0)) 1 = 0) :
      (T (vec2 (-2) 1)) 1 = (T (vec2 0 1)) 1 := by
    have hlin : vec2 (-2 : ℝ) 1 = (-2 : ℝ) • vec2 1 0 + vec2 0 1 := by
      refine vec2_ext ?_ ?_ <;> simp
    rw [hlin, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h10,
      mul_zero, zero_add]
  refine ⟨fun T hhalf ↦ ?_, fun T htwo ↦ ?_⟩
  · have h1 := hhalf (vec2 1 0); rw [h10_0, solHalfPlane_apply] at h1
    have h2 := hhalf (vec2 (-1) 0); rw [hm10_0, solHalfPlane_apply] at h2
    have h10_le : (T (vec2 1 0)) 1 ≤ 0 := by
      by_contra! hp
      rw [max_eq_right hp.le] at h1
      have hpos : 0 < ((2 : ℝ) ^ (2 / 2 : ℝ) / (2 : ℝ) ^ (2 : ℝ)) * (T (vec2 1 0)) 1 ^ (2 : ℝ) :=
        mul_pos (by norm_num) (Real.rpow_pos_of_pos hp _)
      linarith
    have hm10_le : -(T (vec2 1 0)) 1 ≤ 0 := by
      have hm_eq : vec2 (-1 : ℝ) 0 = -vec2 1 0 := by refine vec2_ext ?_ ?_ <;> simp
      rw [hm_eq, map_neg, PiLp.neg_apply] at h2
      by_contra! hp
      rw [max_eq_right hp.le] at h2
      have hpos : 0 < ((2 : ℝ) ^ (2 / 2 : ℝ) / (2 : ℝ) ^ (2 : ℝ)) *
          (-(T (vec2 1 0)) 1) ^ (2 : ℝ) := mul_pos (by norm_num) (Real.rpow_pos_of_pos hp _)
      linarith
    have h10_eq : (T (vec2 1 0)) 1 = 0 := le_antisymm h10_le (by linarith)
    have h01 := hhalf (vec2 0 1); rw [solHalfPlane_apply] at h01
    have h01_pos' : 0 < (T (vec2 0 1)) 1 := by
      by_contra! hle
      rw [max_eq_left hle, Real.zero_rpow (by norm_num), mul_zero] at h01
      linarith
    have hm21 := hhalf (vec2 (-2) 1)
    rw [hm21_0, solHalfPlane_apply, hT_coord T h10_eq, max_eq_right h01_pos'.le] at hm21
    have hpos : 0 < ((2 : ℝ) ^ (2 / 2 : ℝ) / (2 : ℝ) ^ (2 : ℝ)) * (T (vec2 0 1)) 1 ^ (2 : ℝ) :=
      mul_pos (by norm_num) (Real.rpow_pos_of_pos h01_pos' _)
    linarith
  · have h1 := htwo (vec2 1 0); rw [h10_0, solTwoHalfPlane_apply] at h1
    have h10_eq : (T (vec2 1 0)) 1 = 0 := by
      by_contra hne
      have hpos : 0 < ((2 : ℝ) ^ (2 / 2 : ℝ) / (2 : ℝ) ^ (2 : ℝ)) *
          |(T (vec2 1 0)) 1| ^ (2 : ℝ) :=
        mul_pos (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr hne) _)
      linarith
    have h01 := htwo (vec2 0 1); rw [solTwoHalfPlane_apply] at h01
    have h01_ne : (T (vec2 0 1)) 1 ≠ 0 := by
      intro h0; rw [h0, abs_zero, Real.zero_rpow (by norm_num), mul_zero] at h01; linarith
    have hm21 := htwo (vec2 (-2) 1)
    rw [hm21_0, solTwoHalfPlane_apply, hT_coord T h10_eq] at hm21
    have hpos : 0 < ((2 : ℝ) ^ (2 / 2 : ℝ) / (2 : ℝ) ^ (2 : ℝ)) *
        |(T (vec2 0 1)) 1| ^ (2 : ℝ) :=
      mul_pos (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr h01_ne) _)
    linarith

/-! ### Counterexamples to Literal Theorems 1.1 and 1.2 -/

/-- Predicate asserting that `u` fails every explicit branch `[i]`–`[iv]` of Theorem 1.1
(`solRadial a`, any linear-isometry transform of `solHalfPlane a` or `solTwoHalfPlane a`, and
`a = 1 / 2`). -/
def NotExplicitClassificationCase (a : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  (¬ ∀ x, u x = solRadial a x) ∧
    (∀ T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      ¬ ∀ x, u x = solHalfPlane a (T x)) ∧
    (∀ T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      ¬ ∀ x, u x = solTwoHalfPlane a (T x)) ∧
    a ≠ 1 / 2

/-- Characterization of `NotExplicitClassificationCase`. -/
theorem notExplicitClassificationCase_iff {a : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ} :
    NotExplicitClassificationCase a u ↔
      (¬ ∀ x, u x = solRadial a x) ∧
        (∀ T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
          ¬ ∀ x, u x = solHalfPlane a (T x)) ∧
        (∀ T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
          ¬ ∀ x, u x = solTwoHalfPlane a (T x)) ∧
        a ≠ 1 / 2 := by
  rfl

/-- Disproof of the literal radiality conclusion in Theorem 1.1:
`solEllipticExample` (`a = 2, γ = 1`) satisfies all standing hypotheses, the global PDE on all of
`{u > 0}`, and `\eqref{LA23ureg}` for every `ξ > 1 / 2` on every annulus component closure, yet
is neither `solRadial 2`, any linear-isometry image of `solHalfPlane 2` or `solTwoHalfPlane 2`,
nor `[iv]` (`a = 1 / 2`). -/
theorem not_theorem_1_1_literal_radial :
    let a : ℝ := 2
    let γ : ℝ := 1
    let u := solEllipticExample
    0 < a ∧ γ ≠ 0 ∧ Continuous u ∧ (∃ x, u x ≠ 0) ∧ (∀ x, 0 ≤ u x) ∧
      (∀ r > 0, ∀ x, u (r • x) = r ^ a * u x) ∧
      ContDiffOn ℝ 2 u {x | 0 < u x} ∧
      (∀ x ∈ {x | 0 < u x}, Δ u x = γ * u x ^ (γ - 1)) ∧
      (∀ ξ > 1 / a,
        ∀ y₀ ∈ (Metric.ball 0 2 \ Metric.ball 0 (1 / 2)) ∩ {x | 0 < u x},
          IsFracContDiffOn ξ (fun x ↦ u x ^ (1 / a)) (closure (annulusComponent u y₀))) ∧
      NotExplicitClassificationCase a u := by
  intro a γ u
  refine ⟨by norm_num, one_ne_zero, continuous_solEllipticExample,
    ⟨vec2 1 0, by simp [u, solEllipticExample_apply]⟩,
    solEllipticExample_nonneg, fun r _ x ↦ solEllipticExample_smul r x,
    (contDiff_solEllipticExample.of_le (by simp)).contDiffOn,
    fun x hx ↦ laplacian_solEllipticExample (pos_set_solEllipticExample ▸ hx),
    fun ξ hξ y₀ hy₀ ↦ ?_, ⟨?_, ?_, ?_, by norm_num⟩⟩
  · let A : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 2 \ Metric.ball 0 (1 / 2)
    have hA_eq : A ∩ {x | 0 < u x} = A := by
      rw [show {x | 0 < u x} = ({0} : Set _)ᶜ from pos_set_solEllipticExample]
      exact inter_eq_left.mpr fun x ⟨_, hx1⟩ h0 ↦ by subst h0; simp [Metric.mem_ball] at hx1
    have hA_img : (fun p : ℝ × ℝ ↦ polarPoint p.1 p.2) '' (Ico (1 / 2) 2 ×ˢ Set.univ) = A := by
      ext x; constructor
      · rintro ⟨⟨r, θ⟩, ⟨⟨hr1, hr2⟩, _⟩, rfl⟩
        exact ⟨by simpa [Metric.mem_ball, dist_zero_right, norm_polarPoint (by linarith : 0 ≤ r)]
            using hr2,
          by simpa [Metric.mem_ball, dist_zero_right, norm_polarPoint (by linarith : 0 ≤ r)]
            using hr1⟩
      · rintro ⟨hx2, hx1⟩; simp only [Metric.mem_ball, dist_zero_right, not_lt] at hx1 hx2
        obtain ⟨θ, hθ⟩ := exists_polarPoint x; exact ⟨⟨‖x‖, θ⟩, ⟨⟨hx1, hx2⟩, trivial⟩, hθ⟩
    have hA_pre : IsPreconnected A := by
      rw [← hA_img]
      exact ((convex_Ico (1 / 2 : ℝ) 2).isPreconnected.prod convex_univ.isPreconnected).image _
        continuous_polarPoint.continuousOn
    have hcc : annulusComponent u y₀ = A := by
      rw [annulusComponent_apply, hA_eq]
      exact hA_pre.connectedComponentIn hy₀.1
    have hcl : closure A = Metric.closedBall 0 2 \ Metric.ball 0 (1 / 2) := by
      refine Subset.antisymm
        (closure_minimal (fun x hx ↦ ⟨Metric.ball_subset_closedBall hx.1, hx.2⟩)
          (isClosed_closedBall.sdiff isOpen_ball)) fun x ⟨hx2, hx1⟩ ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right] at hx2
      rw [Metric.mem_ball, dist_zero_right, not_lt] at hx1
      by_cases hlt : ‖x‖ < 2
      · exact subset_closure ⟨by simpa [Metric.mem_ball, dist_zero_right] using hlt,
          by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hx1⟩
      · have hnorm : ‖x‖ = 2 := le_antisymm hx2 (not_lt.mp hlt)
        rw [Metric.mem_closure_iff]; intro ε hε
        let t : ℝ := max (1 / 2 : ℝ) (1 - ε / 4)
        have ht_lt : t < 1 := max_lt (by norm_num) (by linarith)
        have ht_pos : 1 / 2 ≤ t := le_max_left _ _
        refine ⟨t • x, ⟨by simp [Metric.mem_ball, dist_zero_right, norm_smul,
          abs_of_nonneg (by linarith : 0 ≤ t), hnorm]; linarith,
          by simp [Metric.mem_ball, dist_zero_right, norm_smul,
          abs_of_nonneg (by linarith : 0 ≤ t), hnorm]; linarith⟩, ?_⟩
        have hdx : x - t • x = (1 - t) • x := by rw [sub_smul, one_smul]
        rw [dist_eq_norm, hdx, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), hnorm]
        have : 1 - t ≤ ε / 4 := by linarith [le_max_right (1 / 2 : ℝ) (1 - ε / 4)]
        linarith
    have hsub : closure A ⊆ ({0} : Set _)ᶜ := by
      rw [hcl]
      exact fun x ⟨_, hx1⟩ h0 ↦ by subst h0; simp [Metric.mem_ball] at hx1
    have hg_cd : ContDiffOn ℝ ∞ (fun x ↦ u x ^ (1 / a)) ({0} : Set _)ᶜ := by
      simpa [u, a] using contDiff_solEllipticExample.contDiffOn.rpow_const_of_ne
        fun x hx ↦ ((Set.ext_iff.mp pos_set_solEllipticExample x).mpr hx).ne'
    rw [hcc, hcl]
    exact isFracContDiffOn_of_eqOn_contDiffOn_infty_cls (hcl ▸ hsub)
      isCompact_closedAnnulus2_cls uniqueDiffOn_closedAnnulus2_cls isOpen_compl_singleton hg_cd
      (fun _ _ ↦ rfl) (by linarith [show (1 / (2 : ℝ)) < ξ from hξ])
  · intro hrad
    have h1 := hrad (vec2 1 0); have h2 := hrad (vec2 0 1)
    have hn1 : ‖vec2 1 0‖ = 1 := by
      have := norm_vec2_sq 1 0; nlinarith [norm_nonneg (vec2 1 0)]
    have hn2 : ‖vec2 0 1‖ = 1 := by
      have := norm_vec2_sq 0 1; nlinarith [norm_nonneg (vec2 0 1)]
    rw [solRadial_apply, hn1] at h1; rw [solRadial_apply, hn2] at h2
    exact not_radial_solEllipticExample (h1.trans h2.symm)
  · intro T hhalf
    have hpt := hhalf (T.symm (vec2 0 (-1)))
    rw [LinearIsometryEquiv.apply_symm_apply, solHalfPlane_apply, vec2_apply_one,
      max_eq_left (by norm_num : (-1 : ℝ) ≤ 0), Real.zero_rpow (by norm_num), mul_zero] at hpt
    have hne0 : T.symm (vec2 0 (-1)) ≠ 0 := by
      intro h0
      have := congrArg T h0; rw [LinearIsometryEquiv.apply_symm_apply, map_zero] at this
      have := congrArg (fun v ↦ v 1) this; simp at this
    have hpos : 0 < u (T.symm (vec2 0 (-1))) :=
      (Set.ext_iff.mp pos_set_solEllipticExample _).mpr hne0
    linarith
  · intro T htwo
    have hpt := htwo (T.symm (vec2 1 0))
    rw [LinearIsometryEquiv.apply_symm_apply, solTwoHalfPlane_apply, vec2_apply_one, abs_zero,
      Real.zero_rpow (by norm_num), mul_zero] at hpt
    have hne0 : T.symm (vec2 1 0) ≠ 0 := by
      intro h0
      have := congrArg T h0; rw [LinearIsometryEquiv.apply_symm_apply, map_zero] at this
      have := congrArg (fun v ↦ v 0) this; simp at this
    have hpos : 0 < u (T.symm (vec2 1 0)) :=
      (Set.ext_iff.mp pos_set_solEllipticExample _).mpr hne0
    linarith

/-- Disproof of the literal single-component PDE hypothesis in Theorem 1.1:
`solAsymmetricHalfPlanes 2` (`a = 2, γ = 1`) satisfies all standing hypotheses, is `C^2` on all of
`{u > 0}`, satisfies `Δ u = γ u^{γ - 1}` on the connected component `{x | 0 < x 1}` of `{u > 0}`,
and satisfies `\eqref{LA23ureg}` for every `ξ > 1 / a` on every annulus component closure, yet
is neither `solRadial 2`, any linear-isometry image of `solHalfPlane 2` or `solTwoHalfPlane 2`,
nor `[iv]` (`a = 1 / 2`). -/
theorem not_theorem_1_1_literal_single_component :
    let a : ℝ := 2
    let γ : ℝ := 1
    let u := solAsymmetricHalfPlanes a
    let C := connectedComponentIn {x | 0 < u x} (vec2 0 1)
    0 < a ∧ γ ≠ 0 ∧ Continuous u ∧ (∃ x, u x ≠ 0) ∧ (∀ x, 0 ≤ u x) ∧
      (∀ r > 0, ∀ x, u (r • x) = r ^ a * u x) ∧
      0 < u (vec2 0 1) ∧ ContDiffOn ℝ 2 u {x | 0 < u x} ∧
      (∀ x ∈ C, Δ u x = γ * u x ^ (γ - 1)) ∧
      (∀ ξ > 1 / a,
        ∀ y₀ ∈ (Metric.ball 0 2 \ Metric.ball 0 (1 / 2)) ∩ {x | 0 < u x},
          IsFracContDiffOn ξ (fun x ↦ u x ^ (1 / a)) (closure (annulusComponent u y₀))) ∧
      NotExplicitClassificationCase a u := by
  intro a γ u C
  have hpos01 : 0 < u (vec2 0 1) := by
    simp [u, a, solAsymmetricHalfPlanes_apply, solHalfPlane_apply, refl2D_apply_one]
  have hU_open : IsOpen {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hV_open : IsOpen {x : EuclideanSpace ℝ (Fin 2) | x 1 < 0} :=
    isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const
  have hdisj : Disjoint {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} {x | x 1 < 0} :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ lt_asymm (mem_ofPred_eq.mp h1) (mem_ofPred_eq.mp h2)
  have hpos_set : {x : EuclideanSpace ℝ (Fin 2) | 0 < u x} = {x | x 1 ≠ 0} :=
    pos_set_solAsymmetricHalfPlanes (by norm_num)
  have hC_eq : C = {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} := by
    refine Subset.antisymm ?_ ?_
    · refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hU_open hV_open hdisj
        (fun x hx ↦ ?_) ⟨vec2 0 1, mem_connectedComponentIn hpos01, by simp⟩
      have hx_ne : x 1 ≠ 0 := by
        have := connectedComponentIn_subset _ _ hx
        rwa [hpos_set] at this
      exact (lt_or_gt_of_ne hx_ne).symm
    · have hsub : {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} ⊆ {x | 0 < u x} := by
        rw [hpos_set]; exact fun x hx ↦ ne_of_gt hx
      have hpre : IsPreconnected {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} :=
        (convex_halfSpace_gt (EuclideanSpace.proj (1 : Fin 2)).isLinear 0).isPreconnected
      exact hpre.subset_connectedComponentIn (by simp) hsub
  have hu_cd : ContDiffOn ℝ 2 u {x | 0 < u x} := by
    intro x hx
    have hx_ne : x 1 ≠ 0 := by rwa [hpos_set] at hx
    rcases lt_or_gt_of_ne hx_ne with hx_neg | hx_pos
    · have hev : u =ᶠ[𝓝 x] fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * z 1 ^ 2 := by
        filter_upwards [hV_open.mem_nhds hx_neg] with z hz
        have hz1 : z 1 < 0 := mem_ofPred_eq.mp hz
        rw [show u z = solAsymmetricHalfPlanes 2 z from rfl, solAsymmetricHalfPlanes_apply,
          solHalfPlane_apply, solHalfPlane_apply, refl2D_apply_one, max_eq_left hz1.le,
          max_eq_right (neg_nonneg.mpr hz1.le), Real.zero_rpow (by norm_num), mul_zero, zero_add]
        simp only [Real.rpow_two, show (2 : ℝ) ^ ((2 : ℝ) / 2) = 2 by norm_num]
        ring
      exact ((contDiff_const.mul ((contDiff_coord_local 1).pow 2)).contDiffAt.of_le
        (by simp)).congr_of_eventuallyEq hev |>.contDiffWithinAt
    · have hev : u =ᶠ[𝓝 x] fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * z 1 ^ 2 := by
        filter_upwards [hU_open.mem_nhds hx_pos] with z hz
        have hz1 : 0 < z 1 := mem_ofPred_eq.mp hz
        rw [show u z = solAsymmetricHalfPlanes 2 z from rfl, solAsymmetricHalfPlanes_apply,
          solHalfPlane_apply, solHalfPlane_apply, refl2D_apply_one, max_eq_right hz1.le,
          max_eq_left (neg_nonpos.mpr hz1.le), Real.zero_rpow (by norm_num), mul_zero, mul_zero,
          add_zero]
        simp only [Real.rpow_two, show (2 : ℝ) ^ ((2 : ℝ) / 2) = 2 by norm_num]
        ring
      exact ((contDiff_const.mul ((contDiff_coord_local 1).pow 2)).contDiffAt.of_le
        (by simp)).congr_of_eventuallyEq hev |>.contDiffWithinAt
  refine ⟨by norm_num, one_ne_zero, continuous_solAsymmetricHalfPlanes (by norm_num),
    solAsymmetricHalfPlanes_nontrivial (by norm_num), solAsymmetricHalfPlanes_nonneg (by norm_num),
    fun r hr x ↦ solAsymmetricHalfPlanes_smul 2 hr.le x, hpos01, hu_cd, fun x hx ↦ ?_,
    fun ξ hξ y₀ hy₀ ↦ ?_, ⟨fun hrad ↦ ?_, fun T hhalf ↦ ?_, fun T htwo ↦ ?_, by norm_num⟩⟩
  · rw [hC_eq] at hx
    have hlap := laplacian_solAsymmetricHalfPlanes_upper (by norm_num : (0 : ℝ) < 2) hx
    simpa [u, a, γ, show (2 * ((2 : ℝ) - 1) / 2 : ℝ) = 1 by norm_num] using hlap
  · let F := (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.ball 0 (1 / 2)) ∩
      {x | 0 < u x}
    have hy₀_ne : y₀ 1 ≠ 0 := (Set.ext_iff.mp hpos_set y₀).mp hy₀.2
    have hcomp (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) (hysgn : 0 < sgn * y₀ 1) :
        annulusComponent u y₀ =
          (Metric.ball 0 2 \ Metric.ball 0 (1 / 2)) ∩ {x | 0 < sgn * x 1} := by
      have hsgn_ne : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
      have hsub1 : (Metric.ball 0 2 \ Metric.ball 0 (1 / 2)) ∩ {x | 0 < sgn * x 1} ⊆ F :=
        fun x ⟨hxA, hxp⟩ ↦ ⟨hxA, by rw [hpos_set]; intro h0; simp [h0] at hxp⟩
      have hsub_cc := (isPreconnected_halfAnnulus_cls sgn hsgn).subset_connectedComponentIn
        ⟨hy₀.1, hysgn⟩ hsub1
      have hUs_open : IsOpen {x : EuclideanSpace ℝ (Fin 2) | 0 < sgn * x 1} :=
        isOpen_lt continuous_const ((EuclideanSpace.proj (1 : Fin 2)).continuous.const_mul sgn)
      have hVs_open : IsOpen {x : EuclideanSpace ℝ (Fin 2) | sgn * x 1 < 0} :=
        isOpen_lt ((EuclideanSpace.proj (1 : Fin 2)).continuous.const_mul sgn) continuous_const
      have hsdisj : Disjoint {x : EuclideanSpace ℝ (Fin 2) | 0 < sgn * x 1} {x | sgn * x 1 < 0} :=
        Set.disjoint_left.mpr fun x h1 h2 ↦ lt_asymm (mem_ofPred_eq.mp h1) (mem_ofPred_eq.mp h2)
      have hcov : connectedComponentIn F y₀ ⊆
          {x : EuclideanSpace ℝ (Fin 2) | 0 < sgn * x 1} ∪ {x | sgn * x 1 < 0} := by
        intro x hx
        have hx2 := (Set.ext_iff.mp hpos_set x).mp (connectedComponentIn_subset F y₀ hx).2
        rcases lt_or_gt_of_ne (mul_ne_zero hsgn_ne hx2) with h | h
        · exact Or.inr h
        · exact Or.inl h
      have hsub_left := isPreconnected_connectedComponentIn.subset_left_of_subset_union
        hUs_open hVs_open hsdisj hcov ⟨y₀, mem_connectedComponentIn hy₀, hysgn⟩
      rw [annulusComponent_apply]
      exact Subset.antisymm (fun x hx ↦ ⟨(connectedComponentIn_subset F y₀ hx).1, hsub_left hx⟩)
        hsub_cc
    have hξ0 : 0 ≤ ξ := by linarith [show (1 / (2 : ℝ)) < ξ from hξ]
    rcases lt_or_gt_of_ne hy₀_ne with hy_neg | hy_pos
    · rw [hcomp (-1) (Or.inr rfl) (by linarith), closure_halfAnnulus_cls (-1) (Or.inr rfl)]
      let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -Real.sqrt 2 * x 1
      have hg_cd : ContDiffOn ℝ ∞ g Set.univ :=
        (contDiff_const.mul (contDiff_coord_local 1)).contDiffOn
      refine isFracContDiffOn_of_eqOn_contDiffOn_infty_cls (subset_univ _)
        (isCompact_closedHalfAnnulus_cls (-1))
        (uniqueDiffOn_closedHalfAnnulus_cls (-1) (Or.inr rfl)) isOpen_univ hg_cd
        (fun x hx ↦ ?_) hξ0
      have hx1 : x 1 ≤ 0 := by simpa using hx.2
      have hsq : u x = (Real.sqrt 2 * (-x 1)) ^ 2 := by
        rw [show u x = solAsymmetricHalfPlanes 2 x from rfl, solAsymmetricHalfPlanes_apply,
          solHalfPlane_apply, solHalfPlane_apply, refl2D_apply_one, max_eq_left hx1,
          max_eq_right (neg_nonneg.mpr hx1), Real.zero_rpow (by norm_num), mul_zero, zero_add]
        simp only [Real.rpow_two, show (2 : ℝ) ^ ((2 : ℝ) / 2) = 2 by norm_num, mul_pow,
          Real.sq_sqrt zero_le_two]
        ring
      dsimp only [g]
      rw [hsq, show (1 / a : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
        Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) (neg_nonneg.mpr hx1))]
      ring
    · rw [hcomp 1 (Or.inl rfl) (by linarith), closure_halfAnnulus_cls 1 (Or.inl rfl)]
      let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (Real.sqrt 2 / 2) * x 1
      have hg_cd : ContDiffOn ℝ ∞ g Set.univ :=
        (contDiff_const.mul (contDiff_coord_local 1)).contDiffOn
      refine isFracContDiffOn_of_eqOn_contDiffOn_infty_cls (subset_univ _)
        (isCompact_closedHalfAnnulus_cls 1) (uniqueDiffOn_closedHalfAnnulus_cls 1 (Or.inl rfl))
        isOpen_univ hg_cd (fun x hx ↦ ?_) hξ0
      have hx1 : 0 ≤ x 1 := by simpa using hx.2
      have hsq : u x = ((Real.sqrt 2 / 2) * x 1) ^ 2 := by
        rw [show u x = solAsymmetricHalfPlanes 2 x from rfl, solAsymmetricHalfPlanes_apply,
          solHalfPlane_apply, solHalfPlane_apply, refl2D_apply_one, max_eq_right hx1,
          max_eq_left (neg_nonpos.mpr hx1), Real.zero_rpow (by norm_num), mul_zero, mul_zero,
          add_zero]
        simp only [Real.rpow_two, show (2 : ℝ) ^ ((2 : ℝ) / 2) = 2 by norm_num, mul_pow,
          div_pow, Real.sq_sqrt zero_le_two]
      dsimp only [g]
      rw [hsq, show (1 / a : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
        Real.sqrt_sq (mul_nonneg (by positivity) hx1)]
  · have h1 := hrad (vec2 1 0)
    have hn : ‖vec2 1 0‖ = 1 := by
      have := norm_vec2_sq 1 0; nlinarith [norm_nonneg (vec2 1 0)]
    have hu0 : u (vec2 1 0) = 0 := by
      simp [u, a, solAsymmetricHalfPlanes_apply, solHalfPlane_apply, refl2D_apply_one]
    rw [hu0, solRadial_apply, hn, Real.one_rpow, mul_one] at h1
    linarith [solRadialConst_pos (by norm_num : (1 : ℝ) < 2)]
  · have h01 := hhalf (vec2 0 1)
    rw [solHalfPlane_apply] at h01
    have h01_pos' : 0 < (T (vec2 0 1)) 1 := by
      by_contra! hle
      rw [max_eq_left hle, Real.zero_rpow (by norm_num), mul_zero] at h01
      linarith
    have hm_eq : vec2 0 (-1 : ℝ) = -vec2 0 1 := by refine vec2_ext ?_ ?_ <;> simp
    have hu_m1 : u (vec2 0 (-1)) = 2 := by
      rw [show u (vec2 0 (-1)) = solAsymmetricHalfPlanes 2 (vec2 0 (-1)) from rfl,
        solAsymmetricHalfPlanes_apply, solHalfPlane_apply, solHalfPlane_apply, refl2D_apply_one,
        vec2_apply_one, max_eq_left (by norm_num : (-1 : ℝ) ≤ 0),
        max_eq_right (by norm_num : (0 : ℝ) ≤ -(-1)), Real.zero_rpow (by norm_num)]
      norm_num
    have hm1 := hhalf (vec2 0 (-1))
    rw [hu_m1, hm_eq, map_neg, solHalfPlane_apply, PiLp.neg_apply,
      max_eq_left (by linarith), Real.zero_rpow (by norm_num), mul_zero] at hm1
    norm_num at hm1
  · have h1 := htwo (vec2 1 0)
    have hu10 : u (vec2 1 0) = 0 := by
      simp [u, a, solAsymmetricHalfPlanes_apply, solHalfPlane_apply, refl2D_apply_one]
    rw [hu10, solTwoHalfPlane_apply] at h1
    have h10_eq : (T (vec2 1 0)) 1 = 0 := by
      by_contra hne
      have hpos : 0 < ((2 : ℝ) ^ (2 / 2 : ℝ) / (2 : ℝ) ^ (2 : ℝ)) *
          |(T (vec2 1 0)) 1| ^ (2 : ℝ) :=
        mul_pos (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr hne) _)
      linarith
    have hn10 : ‖T (vec2 1 0)‖ = 1 := by
      rw [T.norm_map]; have := norm_vec2_sq 1 0; nlinarith [norm_nonneg (vec2 1 0)]
    have hn01 : ‖T (vec2 0 1)‖ = 1 := by
      rw [T.norm_map]; have := norm_vec2_sq 0 1; nlinarith [norm_nonneg (vec2 0 1)]
    have hin : ⟪T (vec2 1 0), T (vec2 0 1)⟫_ℝ = 0 := by
      rw [T.inner_map_map, inner_vec2]; ring
    have h10_0_sq : (T (vec2 1 0)) 0 ^ 2 = 1 := by
      have hsq := congrArg (· ^ 2) hn10
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, h10_eq] at hsq
      linarith
    have h10_0_ne : (T (vec2 1 0)) 0 ≠ 0 := fun h ↦ by rw [h] at h10_0_sq; norm_num at h10_0_sq
    have h01_0 : (T (vec2 0 1)) 0 = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two, h10_eq] at hin
      simp only [RCLike.inner_apply, conj_trivial, mul_zero, add_zero] at hin
      exact (mul_eq_zero.mp hin).resolve_right h10_0_ne
    have h01_1_abs : |(T (vec2 0 1)) 1| = 1 := by
      have hsq := congrArg (· ^ 2) hn01
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, h01_0] at hsq
      have hsq1 : |(T (vec2 0 1)) 1| ^ 2 = 1 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg ((T (vec2 0 1)) 1)]
    have hm1 := htwo (vec2 0 (-1))
    have hm_eq : vec2 0 (-1 : ℝ) = -vec2 0 1 := by refine vec2_ext ?_ ?_ <;> simp
    have hu_m1 : u (vec2 0 (-1)) = 2 := by
      rw [show u (vec2 0 (-1)) = solAsymmetricHalfPlanes 2 (vec2 0 (-1)) from rfl,
        solAsymmetricHalfPlanes_apply, solHalfPlane_apply, solHalfPlane_apply, refl2D_apply_one,
        vec2_apply_one, max_eq_left (by norm_num : (-1 : ℝ) ≤ 0),
        max_eq_right (by norm_num : (0 : ℝ) ≤ -(-1)), Real.zero_rpow (by norm_num)]
      norm_num
    rw [hu_m1, hm_eq, map_neg, solTwoHalfPlane_apply, PiLp.neg_apply,
      abs_neg, h01_1_abs, Real.one_rpow, mul_one] at hm1
    norm_num at hm1

/-- Disproof of the literal Theorem 1.2:
`solEllipticExample` (`a = 2, γ = 1`) satisfies all standing hypotheses and the global PDE on
`{u > 0} = {0}ᶜ`, fails every scenario `[i]`–`[iv]` of Theorem 1.1, and cannot satisfy the
implicit zero-boundary integral branch under any rotation `θ₀` and admissible `m ≥ 0` because
`u > 0` everywhere on `{0}ᶜ`. -/
theorem not_theorem_1_2_literal_elliptic :
    let a : ℝ := 2
    let γ : ℝ := 1
    let u := solEllipticExample
    0 < a ∧ γ ≠ 0 ∧ Continuous u ∧ (∃ x, u x ≠ 0) ∧ (∀ x, 0 ≤ u x) ∧
      (∀ r > 0, ∀ x, u (r • x) = r ^ a * u x) ∧
      ContDiffOn ℝ 2 u {x | 0 < u x} ∧
      (∀ x ∈ {x | 0 < u x}, Δ u x = γ * u x ^ (γ - 1)) ∧
      NotExplicitClassificationCase a u ∧
      (∀ θ₀ : ℝ, 0 < u (rot2D θ₀ (polarPoint 1 0))) ∧
      (∀ θ₀ m : ℝ, 0 ≤ m →
        let y₀ : ℝ := (a / Real.sqrt 2) * u (rot2D θ₀ (polarPoint 1 0)) ^ (1 / a)
        y₀ ≤ yStar a m →
          (0 : ℝ) ≠ ∫ Y in (0 : ℝ)..y₀, 1 / Real.sqrt (psi a m Y)) := by
  intro a γ u
  rcases not_theorem_1_1_literal_radial with
    ⟨ha, hγ, hcont, hnt, hnn, hhom, hcd, hpde, _, hnotexp⟩
  have hrot_pos : ∀ θ₀ : ℝ, 0 < u (rot2D θ₀ (polarPoint 1 0)) := fun θ₀ ↦ by
    have hne0 : rot2D θ₀ (polarPoint 1 0) ≠ 0 := by
      intro h0
      have hn := congrArg norm h0
      rw [(rot2D θ₀).norm_map, norm_polarPoint zero_le_one, norm_zero] at hn
      norm_num at hn
    exact (Set.ext_iff.mp pos_set_solEllipticExample _).mpr hne0
  refine ⟨ha, hγ, hcont, hnt, hnn, hhom, hcd, hpde, hnotexp, hrot_pos,
    fun θ₀ m hm hy_le ↦ ?_⟩
  let y₀ : ℝ := (a / Real.sqrt 2) * u (rot2D θ₀ (polarPoint 1 0)) ^ (1 / a)
  have hy₀_pos : 0 < y₀ := by
    dsimp only [y₀]
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos (hrot_pos θ₀) _)
  have hhm : (1 : ℝ) < 2 → 0 ≤ m := fun _ ↦ hm
  have hmono := strictMonoOn_bigPsi (a := 2) (m := m) (by norm_num) (by norm_num) hhm
    ⟨le_rfl, (yStar_pos (by norm_num) (by norm_num) hhm).le⟩ ⟨hy₀_pos.le, hy_le⟩ hy₀_pos
  rw [bigPsi_zero, bigPsi_def] at hmono
  exact hmono.ne

/-- Disproof of the unreflected implicit integral formula across a full positivity sector in
literal Theorem 1.2: `solExample111Sector`
(`a = 2, γ = 1`) satisfies all standing hypotheses and the global PDE on
`{u > 0} = polarSector 0 (2 * tStar 2 1)`, fails every scenario `[i]`–`[iv]` of Theorem 1.1,
equals `(2^{a/2} / a^a) r^a Υ(2, 1, θ)^a` on its positivity sector, and violates the unreflected
integral relation on `(tStar 2 1, 2 * tStar 2 1)` (as well as under any rotated vanishing-boundary
sector parameterization `(θ₀, m, T)` with `T > 0` and `m ≥ 0`). -/
theorem not_theorem_1_2_literal_unreflected :
    let a : ℝ := 2
    let γ : ℝ := 1
    let u := solExample111Sector
    0 < a ∧ γ ≠ 0 ∧ Continuous u ∧ (∃ x, u x ≠ 0) ∧ (∀ x, 0 ≤ u x) ∧
      (∀ r > 0, ∀ x, u (r • x) = r ^ a * u x) ∧
      ContDiffOn ℝ 2 u {x | 0 < u x} ∧
      (∀ x ∈ {x | 0 < u x}, Δ u x = γ * u x ^ (γ - 1)) ∧
      NotExplicitClassificationCase a u ∧
      (∀ θ ∈ Ioo (tStar 2 1) (2 * tStar 2 1),
        let yθ : ℝ := (a / Real.sqrt 2) * u (polarPoint 1 θ) ^ (1 / a)
        yθ = upsilon 2 1 θ ∧
          θ ≠ ∫ Y in (0 : ℝ)..yθ, 1 / Real.sqrt (psi 2 1 Y)) ∧
      (∀ θ₀ m T : ℝ, 0 ≤ m → 0 < T → u (rot2D θ₀ (polarPoint 1 T)) = 0 →
        ¬ ∀ θ ∈ Ioo 0 T,
          let yθ : ℝ := (a / Real.sqrt 2) * u (rot2D θ₀ (polarPoint 1 θ)) ^ (1 / a)
          yθ ∈ Icc 0 (yStar a m) ∧ θ = ∫ Y in (0 : ℝ)..yθ, 1 / Real.sqrt (psi a m Y)) := by
  intro a γ u
  have hnt : ∃ x, u x ≠ 0 := ⟨vec2 0 1, by simp [u, solExample111Sector_apply]⟩
  have hpde : ∀ x ∈ {x | 0 < u x}, Δ u x = γ * u x ^ (γ - 1) := fun x hx ↦ by
    have hx' : x ∈ polarSector 0 (2 * tStar 2 1) := pos_set_solExample111Sector ▸ hx
    rw [show γ = 1 from rfl, sub_self, Real.rpow_zero, mul_one]
    exact laplacian_solExample111Sector hx'
  have hu10 : u (vec2 1 0) = 0 := by simp [u, solExample111Sector_apply]
  have hum10 : u (vec2 (-1) 0) = 0 := by simp [u, solExample111Sector_apply]
  have hu01 : 0 < u (vec2 0 1) := by simp [u, solExample111Sector_apply]
  have hum21 : u (vec2 (-2) 1) = 0 := by simp [u, solExample111Sector_apply]; norm_num
  have hfail := not_radial_half_or_twoHalf_of_example111Sector_like hu01 hu10 hum10 hum21
  refine ⟨by norm_num, one_ne_zero, continuous_solExample111Sector, hnt, solExample111Sector_nonneg,
    fun r hr x ↦ solExample111Sector_smul hr.le x,
    pos_set_solExample111Sector ▸ contDiffOn_solExample111Sector, hpde,
    ⟨fun hrad ↦ ?_, hfail.1, hfail.2, by norm_num⟩, fun θ hθ ↦ ?_,
    fun θ₀ m T hm hT hT0 hall ↦ ?_⟩
  · have h1 := hrad (vec2 1 0)
    have hn : ‖vec2 1 0‖ = 1 := by
      have := norm_vec2_sq 1 0; nlinarith [norm_nonneg (vec2 1 0)]
    rw [hu10, solRadial_apply, hn, Real.one_rpow, mul_one] at h1
    linarith [solRadialConst_pos (by norm_num : (1 : ℝ) < 2)]
  · have hts : 0 < tStar 2 1 := tStar_pos (by norm_num) (by norm_num) (fun _ ↦ by norm_num)
    have hθ_full : θ ∈ Ioo 0 (2 * tStar 2 1) := ⟨hts.trans hθ.1, hθ.2⟩
    have hpol := solExample111Sector_polarPoint (r := 1) zero_lt_one hθ_full
    have hups_nn := upsilon_nonneg (by norm_num) (by norm_num) (fun _ ↦ by norm_num)
      (Ioo_subset_Icc_self hθ_full)
    have hyθ : (a / Real.sqrt 2) * u (polarPoint 1 θ) ^ (1 / a) = upsilon 2 1 θ := by
      dsimp [u, a]
      rw [hpol, one_pow, mul_one,
        show (2 : ℝ) ^ ((2 : ℝ) / 2) / (2 : ℝ) ^ (2 : ℝ) = 1 / 2 by norm_num,
        Real.mul_rpow (by norm_num) (pow_nonneg hups_nn 2),
        ← Real.rpow_natCast (upsilon 2 1 θ) 2, ← Real.rpow_mul hups_nn,
        show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
        ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one]
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
      rw [Real.sq_sqrt zero_le_two]
    refine ⟨hyθ, fun heq ↦ ?_⟩
    have href := bigPsi_upsilon_of_ge_tStar (a := 2) (m := 1) (by norm_num) (by norm_num)
      (fun _ ↦ by norm_num) ⟨hθ.1.le, hθ.2.le⟩
    rw [bigPsi_def, ← hyθ, ← heq] at href
    linarith [hθ.1]
  · let y : ℝ → ℝ := fun θ ↦ (a / Real.sqrt 2) * u (rot2D θ₀ (polarPoint 1 θ)) ^ (1 / a)
    have hy_cont : Continuous y :=
      continuous_const.mul ((continuous_solExample111Sector.comp
        ((rot2D θ₀).continuous.comp (continuous_polarPoint.comp
          (continuous_const.prodMk continuous_id)))).rpow_const fun _ ↦ Or.inr (by norm_num))
    have hyT : y T = 0 := by dsimp [y]; rw [hT0, Real.zero_rpow (by norm_num), mul_zero]
    have hbig_lim : Tendsto (fun θ ↦ bigPsi a m (y θ)) (𝓝[<] T) (𝓝 0) := by
      have hhm : (1 : ℝ) < a → 0 ≤ m := fun _ ↦ hm
      have hcb : ContinuousWithinAt (bigPsi a m) (Icc 0 (yStar a m)) (y T) :=
        continuousOn_bigPsi (by norm_num) (by norm_num) hhm (y T)
          ⟨by rw [hyT], by rw [hyT]; exact (yStar_pos (by norm_num) (by norm_num) hhm).le⟩
      have hcomp := hcb.tendsto.comp <| tendsto_nhdsWithin_iff.mpr
        ⟨hy_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, by
          filter_upwards [Ioo_mem_nhdsLT hT] with θ hθ using (hall θ hθ).1⟩
      simpa [Function.comp_def, hyT, bigPsi_zero] using hcomp
    have hid_lim : Tendsto (fun θ : ℝ ↦ θ) (𝓝[<] T) (𝓝 T) :=
      continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
    have hev : (fun θ ↦ bigPsi a m (y θ)) =ᶠ[𝓝[<] T] fun θ ↦ θ := by
      filter_upwards [Ioo_mem_nhdsLT hT] with θ hθ
      rw [bigPsi_def]
      exact (hall θ hθ).2.symm
    have hT0_eq : (0 : ℝ) = T := tendsto_nhds_unique (hbig_lim.congr' hev) hid_lim
    linarith

end Papers.arxiv_2203_11663
