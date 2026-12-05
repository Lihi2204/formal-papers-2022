module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Harold Alcantara, Ching-pei Lee,
   "Global convergence and acceleration of projection methods for feasibility problems involving
   union convex sets", arXiv:2202.10052, https://arxiv.org/abs/2202.10052. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import Papers.arxiv_2202_10052.PdmcGlobal

import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Data.EReal.Operations

/-!
# Criticality and Fixed-Point Optimality Conditions for PDMC

Formalizes Section 5.4 (Theorem , criticality definition and
Theorem , Remark 5.12, Proposition
, and Example ) of Jan
Harold Alcantara and Ching-pei Lee, *Global convergence and acceleration of projection methods for
feasibility problems involving union convex sets* (`arXiv:2202.10052v1`,
`pm-lcp.tex`, lines 3205–3616), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_10052.IsCriticalPoint`,
  `Papers.arxiv_2202_10052.isCriticalPoint_iff_exists_grad`.
- `Papers.arxiv_2202_10052.isLocalMin_piece_of_isLocalMin`,
  `Papers.arxiv_2202_10052.exists_eps_mem_fixedPoints_pdmcOp_of_isLocalMin`,
  `Papers.arxiv_2202_10052.eq_singleton_and_mem_fixedPoints_pdmcOp_of_isMinOn`.
- `Papers.arxiv_2202_10052.isCriticalPoint_of_mem_fixedPoints_pdmcOp`,
  `Papers.arxiv_2202_10052.isCriticalPoint_of_mem_fixedPoints_pdmcOp_of_subsingleton`,
  `Papers.arxiv_2202_10052.isCriticalPoint_of_mapClusterPt_pdmcOp`,
  `Papers.arxiv_2202_10052.isCriticalPoint_of_mapClusterPt_pdmcOp_of_subsingleton`,
  `Papers.arxiv_2202_10052.tendsto_isCriticalPoint_of_pdmcOp`.
- `Papers.arxiv_2202_10052.exists_eps_mem_fixedPoints_psOp`.
- `Papers.arxiv_2202_10052.ex513S1`, `Papers.arxiv_2202_10052.ex513R`,
  `Papers.arxiv_2202_10052.ex513S2`, `Papers.arxiv_2202_10052.ex513f`,
  `Papers.arxiv_2202_10052.ex513gradf`, `Papers.arxiv_2202_10052.ex513_half_infDist_sq_eq`,
  `Papers.arxiv_2202_10052.ex513S1_inter_ex513S2`, `Papers.arxiv_2202_10052.ex513_localMin_eq`,
  `Papers.arxiv_2202_10052.ex513_fixedPoints_psOp_eq`,
  `Papers.arxiv_2202_10052.ex513_localMin_subset_criticalPoints`,
  `Papers.arxiv_2202_10052.ex513_inter_ssubset_fixedPoints`,
  `Papers.arxiv_2202_10052.ex513_fixedPoints_ssubset_criticalPoints`,
  `Papers.arxiv_2202_10052.ex513_fixedPoints_antitone`,
  `Papers.arxiv_2202_10052.ex513_psOp_eq_singleton_of_lt`.

## Source correspondence

- Criticality (`pm-lcp.tex` lines 3433–3444): `IsCriticalPoint`,
  `isCriticalPoint_iff_exists_grad`.
-  (lines 3214–3390): `isLocalMin_piece_of_isLocalMin`,
  `exists_eps_mem_fixedPoints_pdmcOp_of_isLocalMin`,
  `eq_singleton_and_mem_fixedPoints_pdmcOp_of_isMinOn`.
-  and Remark 5.12 (lines 3446–3496):
  `isCriticalPoint_of_mem_fixedPoints_pdmcOp`,
  `isCriticalPoint_of_mem_fixedPoints_pdmcOp_of_subsingleton`,
  `isCriticalPoint_of_mapClusterPt_pdmcOp`,
  `isCriticalPoint_of_mapClusterPt_pdmcOp_of_subsingleton`,
  `tendsto_isCriticalPoint_of_pdmcOp`.
-  (lines 3545–3582):
  `exists_eps_mem_fixedPoints_psOp`.
-  (lines 3587–3614): `ex513S1`, `ex513R`, `ex513S2`, `ex513f`,
  `ex513gradf`, `ex513_half_infDist_sq_eq`, `ex513S1_inter_ex513S2`, `ex513_localMin_eq`,
  `ex513_fixedPoints_psOp_eq`, `ex513_localMin_subset_criticalPoints`,
  `ex513_inter_ssubset_fixedPoints`, `ex513_fixedPoints_ssubset_criticalPoints`,
  `ex513_fixedPoints_antitone`, `ex513_psOp_eq_singleton_of_lt`.

## Source notes

None (the proof of Theorem  (b) is completed directly from piece lower
semicontinuity without invoking unqualified closedness of $D_j(g)$ noted in `PdmcDefs.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2202_10052

open Filter Set Topology Optimization SetValuedMap
open scoped ENNReal NNReal RealInnerProductSpace

section Criticality

/-- A point `w` is a *critical point* of `f + g - h` if `0 ∈ ∂f(w) + ∂g(w) - ∂h(w)` with respect to
the Mordukhovich limiting subdifferential `VariationalAnalysis.limitingSubdiff`. -/
def IsCriticalPoint {E ιI ιJ ιM : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (fᵢ : ιI → E → ℝ) (gⱼ : ιJ → E → EReal) (hₘ : ιM → E → ℝ) (w : E) : Prop :=
  ∃ ξf ∈ VariationalAnalysis.limitingSubdiff (fun z ↦ ((⨅ i, fᵢ i z : ℝ) : EReal)) w,
    ∃ ξg ∈ VariationalAnalysis.limitingSubdiff (fun z ↦ ⨅ j, gⱼ j z) w,
      ∃ ξh ∈ VariationalAnalysis.limitingSubdiff (fun z ↦ ((⨆ m, hₘ m z : ℝ) : EReal)) w,
        ξf + ξg - ξh = 0

/-- Definitional unfolding of `IsCriticalPoint`. -/
theorem isCriticalPoint_def {E ιI ιJ ιM : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (fᵢ : ιI → E → ℝ) (gⱼ : ιJ → E → EReal) (hₘ : ιM → E → ℝ) (w : E) :
    IsCriticalPoint fᵢ gⱼ hₘ w ↔
      ∃ ξf ∈ VariationalAnalysis.limitingSubdiff (fun z ↦ ((⨅ i, fᵢ i z : ℝ) : EReal)) w,
        ∃ ξg ∈ VariationalAnalysis.limitingSubdiff (fun z ↦ ⨅ j, gⱼ j z) w,
          ∃ ξh ∈ VariationalAnalysis.limitingSubdiff (fun z ↦ ((⨆ m, hₘ m z : ℝ) : EReal)) w,
            ξf + ξg - ξh = 0 := by rfl

/-- Membership characterization of `IsCriticalPoint`. -/
@[simp, grind =]
theorem isCriticalPoint_iff {E ιI ιJ ιM : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {fᵢ : ιI → E → ℝ} {gⱼ : ιJ → E → EReal} {hₘ : ιM → E → ℝ} {w : E} :
    IsCriticalPoint fᵢ gⱼ hₘ w ↔
      ∃ ξf ∈ VariationalAnalysis.limitingSubdiff (fun z ↦ ((⨅ i, fᵢ i z : ℝ) : EReal)) w,
        ∃ ξg ∈ VariationalAnalysis.limitingSubdiff (fun z ↦ ⨅ j, gⱼ j z) w,
          ∃ ξh ∈ VariationalAnalysis.limitingSubdiff (fun z ↦ ((⨆ m, hₘ m z : ℝ) : EReal)) w,
            ξf + ξg - ξh = 0 := by rfl

/-- Hilbert-space gradient characterization of `IsCriticalPoint` via Riesz representation. -/
theorem isCriticalPoint_iff_exists_grad {E ιI ιJ ιM : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {fᵢ : ιI → E → ℝ} {gⱼ : ιJ → E → EReal}
    {hₘ : ιM → E → ℝ} {w : E} :
    IsCriticalPoint fᵢ gⱼ hₘ w ↔
      ∃ vf vg vh : E,
        innerSL ℝ vf ∈ VariationalAnalysis.limitingSubdiff
          (fun z ↦ ((⨅ i, fᵢ i z : ℝ) : EReal)) w ∧
        innerSL ℝ vg ∈ VariationalAnalysis.limitingSubdiff (fun z ↦ ⨅ j, gⱼ j z) w ∧
        innerSL ℝ vh ∈ VariationalAnalysis.limitingSubdiff
          (fun z ↦ ((⨆ m, hₘ m z : ℝ) : EReal)) w ∧
        vf + vg - vh = 0 := by
  rw [isCriticalPoint_iff]
  constructor
  · rintro ⟨ξf, hξf, ξg, hξg, ξh, hξh, hsum⟩
    obtain ⟨vf, rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective ξf
    obtain ⟨vg, rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective ξg
    obtain ⟨vh, rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective ξh
    refine ⟨vf, vg, vh, hξf, hξg, hξh, (InnerProductSpace.toDual ℝ E).injective ?_⟩
    simpa only [map_sub, map_add, map_zero] using hsum
  · rintro ⟨vf, vg, vh, hf, hg, hh, hsum⟩
    refine ⟨innerSL ℝ vf, hf, innerSL ℝ vg, hg, innerSL ℝ vh, hh, ?_⟩
    rw [← map_add (innerSL ℝ), ← map_sub (innerSL ℝ), hsum, map_zero]

end Criticality

section LocalAndGlobalOptimality

/-- **Theorem 5.10 (a)**: if `w` is a local minimum of
`minConvexObj fᵢ gⱼ hₘ` and `(i, j, m)` is active at `w`, then `w` is a local minimum of the single
component `fᵢ i + gⱼ j - hₘ m`. -/
theorem isLocalMin_piece_of_isLocalMin {E ιI ιJ ιM : Type*} [TopologicalSpace E] [Finite ιI]
    [Finite ιM] {fᵢ : ιI → E → ℝ} {gⱼ : ιJ → E → EReal} {hₘ : ιM → E → ℝ} {w : E}
    (hw_min : IsLocalMin (minConvexObj fᵢ gⱼ hₘ) w) {i : ιI} {j : ιJ} {m : ιM}
    (hi : w ∈ activeMinLocus fᵢ i) (hj : (⨅ k, gⱼ k w) = gⱼ j w) (hm : w ∈ activeMaxLocus hₘ m) :
    IsLocalMin (fun z ↦ ((fᵢ i z - hₘ m z : ℝ) : EReal) + gⱼ j z) w := by
  refine hw_min.mono fun z hz ↦ ?_
  have hw_eq : ((fᵢ i w - hₘ m w : ℝ) : EReal) + gⱼ j w = minConvexObj fᵢ gⱼ hₘ w := by
    rw [minConvexObj_def, mem_activeMinLocus_iff.1 hi, mem_activeMaxLocus_iff.1 hm, hj]
  have hz_le : minConvexObj fᵢ gⱼ hₘ z ≤ ((fᵢ i z - hₘ m z : ℝ) : EReal) + gⱼ j z := by
    rw [minConvexObj_def]
    refine add_le_add (EReal.coe_le_coe_iff.2 (sub_le_sub ?_ ?_)) (iInf_le (fun k ↦ gⱼ k z) j)
    · exact ciInf_le (Set.Finite.bddBelow (Set.finite_range fun k ↦ fᵢ k z)) i
    · exact le_ciSup (Set.Finite.bddAbove (Set.finite_range fun k ↦ hₘ k z)) m
  exact hw_eq.le.trans (hz.trans hz_le)

private lemma proximal_penalty_diff_eq' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {lam : ℝ≥0} (hlam_pos : 0 < lam) (w z y v : E) :
    dist (w - (lam : ℝ) • y + (lam : ℝ) • v) z ^ 2 / (2 * (lam : ℝ)) -
        dist (w - (lam : ℝ) • y + (lam : ℝ) • v) w ^ 2 / (2 * (lam : ℝ)) =
      ‖z - w‖ ^ 2 / (2 * (lam : ℝ)) + ⟪y, z - w⟫ - ⟪v, z - w⟫ := by
  have hlam' : (0 : ℝ) < lam := NNReal.coe_pos.2 hlam_pos
  have hz1 : (w - (lam : ℝ) • y + (lam : ℝ) • v) - z = -((z - w) + (lam : ℝ) • (y - v)) := by
    rw [smul_sub]; module
  have hz0 : (w - (lam : ℝ) • y + (lam : ℝ) • v) - w = -((lam : ℝ) • (y - v)) := by
    rw [smul_sub]; module
  rw [dist_eq_norm, dist_eq_norm, hz1, hz0, norm_neg, norm_neg, norm_add_sq_real, norm_smul,
    Real.norm_of_nonneg hlam'.le, mul_pow, real_inner_smul_right, inner_sub_right,
    real_inner_comm (z - w) y, real_inner_comm (z - w) v]
  field_simp [hlam'.ne']; ring

private lemma norm_sq_convex_combo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) (t : ℝ) :
    ‖(1 - t) • a + t • b‖ ^ 2 = (1 - t) * ‖a‖ ^ 2 + t * ‖b‖ ^ 2 - t * (1 - t) * ‖b - a‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    real_inner_comm b a]
  ring

private lemma mem_moreauYosidaResolvent_piece_of_isLocalMin {E ιI ιJ ιM : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nonempty ιI] [Finite ιI] [Finite ιM]
    {fᵢ : ιI → E → ℝ} {gradfᵢ : ιI → E → E} {Lᵢ : ιI → ℝ} {gⱼ : ιJ → E → EReal} {ρ : ℝ}
    {hₘ : ιM → E → ℝ} {gradhₘ : ιM → E → E}
    (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ) {w : E}
    (hw_min : IsLocalMin (minConvexObj fᵢ gⱼ hₘ) w) (hw_top : minConvexObj fᵢ gⱼ hₘ w ≠ ⊤)
    {i : ιI} {j : ιJ} {m : ιM} (hi : w ∈ activeMinLocus fᵢ i) (hj : (⨅ k, gⱼ k w) = gⱼ j w)
    (hm : w ∈ activeMaxLocus hₘ m) {lam : ℝ≥0} (hlam_pos : 0 < lam)
    (hlam_L : (lam : ℝ) ≤ (pdmcLipMax Lᵢ)⁻¹) (hρlam : 0 < 1 + ρ * (lam : ℝ)) :
    w ∈ TauCeti.moreauYosidaResolvent (gⱼ j) lam
      (w - (lam : ℝ) • gradfᵢ i w + (lam : ℝ) • gradhₘ m w) := by
  set u : E := w - (lam : ℝ) • gradfᵢ i w + (lam : ℝ) • gradhₘ m w
  have hlam' : (0 : ℝ) < lam := NNReal.coe_pos.2 hlam_pos
  have hL_pos : 0 < pdmcLipMax Lᵢ := pdmcLipMax_pos h.lip_pos
  have hgw_top : gⱼ j w ≠ ⊤ := hj ▸ (minConvexObj_eq_top_iff.not.1 hw_top)
  have hgw_bot : gⱼ j w ≠ ⊥ := (h.isRhoConvex j).ne_bot w
  have hpiece_min := isLocalMin_piece_of_isLocalMin hw_min hi hj hm
  obtain ⟨δ, hδ_pos, hδ_min⟩ := Metric.eventually_nhds_iff.1 hpiece_min
  have hQ_local : ∀ z ∈ Metric.ball w δ,
      gⱼ j w + ((dist u w ^ 2 / (2 * (lam : ℝ)) : ℝ) : EReal) ≤
        gⱼ j z + ((dist u z ^ 2 / (2 * (lam : ℝ)) : ℝ) : EReal) := by
    intro z hz
    rcases eq_or_ne (gⱼ j z) ⊤ with htop | htop
    · rw [htop, EReal.top_add_coe]; exact le_top
    have hz_bot : gⱼ j z ≠ ⊥ := (h.isRhoConvex j).ne_bot z
    have hFz : ((fᵢ i w - hₘ m w : ℝ) : EReal) + gⱼ j w ≤
        ((fᵢ i z - hₘ m z : ℝ) : EReal) + gⱼ j z := hδ_min (Metric.mem_ball.1 hz)
    have hpen := proximal_penalty_diff_eq' hlam_pos w z (gradfᵢ i w) (gradhₘ m w)
    have hf_desc := (h.hasLipschitzGrad i).apply_le_add_inner_add_div_norm_sq w z
    have hh_conv := (h.convexOn_h m).add_inner_le_of_hasFDerivAt (h.hasFDerivAt_h m w) z
    have hLi_le : Lᵢ i ≤ (lam : ℝ)⁻¹ :=
      (le_pdmcLipMax Lᵢ i).trans ((le_inv_comm₀ hL_pos hlam').2 hlam_L)
    have hquad_le : (Lᵢ i / 2) * ‖z - w‖ ^ 2 ≤ ‖z - w‖ ^ 2 / (2 * (lam : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hLi_le
        (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg ‖z - w‖)
      exact h1.trans_eq (by field_simp [hlam'.ne'])
    rw [← EReal.coe_toReal hgw_top hgw_bot, ← EReal.coe_toReal htop hz_bot,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hFz ⊢
    linarith
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn]
  intro z _
  simp only [Set.mem_ofPred_eq, TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hlam_pos]
  rcases eq_or_ne (gⱼ j z) ⊤ with htop | htop
  · rw [htop, EReal.top_add_coe]; exact le_top
  have hz_bot : gⱼ j z ≠ ⊥ := (h.isRhoConvex j).ne_bot z
  by_contra hlt
  rw [not_le] at hlt
  let t : ℝ := min (1 / 2) (δ / (2 * (‖z - w‖ + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
  have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have ht_ball : (1 - t) • w + t • z ∈ Metric.ball w δ := by
    rw [Metric.mem_ball, dist_eq_norm,
      show (1 - t) • w + t • z - w = t • (z - w) by rw [sub_smul, one_smul, smul_sub]; abel,
      norm_smul, Real.norm_of_nonneg ht_pos.le]
    have ht_le : t ≤ δ / (2 * (‖z - w‖ + 1)) := min_le_right _ _
    have h1 : t * ‖z - w‖ ≤ δ / (2 * (‖z - w‖ + 1)) * ‖z - w‖ :=
      mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
    have h2 : δ / (2 * (‖z - w‖ + 1)) * ‖z - w‖ < δ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (‖z - w‖ + 1))]
      nlinarith [norm_nonneg (z - w)]
    exact h1.trans_lt h2
  set zt : E := (1 - t) • w + t • z
  have hpw : (w, (gⱼ j w).toReal - (ρ / 2) * ‖w‖ ^ 2) ∈
      {p : E × ℝ | gⱼ j p.1 - (((ρ / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ (p.2 : EReal)} := by
    change gⱼ j w - (((ρ / 2) * ‖w‖ ^ 2 : ℝ) : EReal) ≤
      (((gⱼ j w).toReal - (ρ / 2) * ‖w‖ ^ 2 : ℝ) : EReal)
    rw [EReal.coe_sub, EReal.coe_toReal hgw_top hgw_bot]
  have hpz : (z, (gⱼ j z).toReal - (ρ / 2) * ‖z‖ ^ 2) ∈
      {p : E × ℝ | gⱼ j p.1 - (((ρ / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ (p.2 : EReal)} := by
    change gⱼ j z - (((ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) ≤
      (((gⱼ j z).toReal - (ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)
    rw [EReal.coe_sub, EReal.coe_toReal htop hz_bot]
  have hpzt := (h.isRhoConvex j).convex_epigraph_sub hpw hpz (sub_nonneg.2 ht_lt1.le) ht_pos.le
    (sub_add_cancel 1 t)
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hpzt
  have hzt_top : gⱼ j zt ≠ ⊤ := fun htop_zt ↦ by
    change gⱼ j zt - (((ρ / 2) * ‖zt‖ ^ 2 : ℝ) : EReal) ≤ _ at hpzt
    rw [htop_zt, EReal.top_sub_coe] at hpzt
    exact (EReal.coe_lt_top _).not_ge hpzt
  have hzt_bot : gⱼ j zt ≠ ⊥ := (h.isRhoConvex j).ne_bot zt
  have hzt_real : (gⱼ j zt).toReal - (ρ / 2) * ‖zt‖ ^ 2 ≤
      (1 - t) * ((gⱼ j w).toReal - (ρ / 2) * ‖w‖ ^ 2) +
        t * ((gⱼ j z).toReal - (ρ / 2) * ‖z‖ ^ 2) := by
    change gⱼ j zt - (((ρ / 2) * ‖zt‖ ^ 2 : ℝ) : EReal) ≤ _ at hpzt
    rwa [← EReal.coe_toReal hzt_top hzt_bot, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hpzt
  have hQ_zt := hQ_local zt ht_ball
  rw [← EReal.coe_toReal hgw_top hgw_bot, ← EReal.coe_toReal hzt_top hzt_bot,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hQ_zt
  rw [← EReal.coe_toReal hgw_top hgw_bot, ← EReal.coe_toReal htop hz_bot,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hlt
  have hnorm_zt : ‖zt‖ ^ 2 = (1 - t) * ‖w‖ ^ 2 + t * ‖z‖ ^ 2 - t * (1 - t) * ‖z - w‖ ^ 2 :=
    norm_sq_convex_combo w z t
  have hdist_zt : dist u zt ^ 2 =
      (1 - t) * dist u w ^ 2 + t * dist u z ^ 2 - t * (1 - t) * ‖z - w‖ ^ 2 := by
    rw [dist_comm u zt, dist_comm u w, dist_comm u z, dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have hsub : zt - u = (1 - t) • (w - u) + t • (z - u) := by
      simp only [zt, smul_sub, sub_smul, one_smul]; abel
    rw [hsub, norm_sq_convex_combo (w - u) (z - u) t, sub_sub_sub_cancel_right]
  have hstrong : 0 ≤ ((1 + ρ * (lam : ℝ)) / (2 * (lam : ℝ))) * (t * (1 - t) * ‖z - w‖ ^ 2) :=
    mul_nonneg (div_nonneg hρlam.le (by positivity))
      (mul_nonneg (mul_nonneg ht_pos.le (sub_nonneg.2 ht_lt1.le)) (sq_nonneg _))
  have hcomb : (gⱼ j zt).toReal + dist u zt ^ 2 / (2 * (lam : ℝ)) ≤
      (1 - t) * ((gⱼ j w).toReal + dist u w ^ 2 / (2 * (lam : ℝ))) +
        t * ((gⱼ j z).toReal + dist u z ^ 2 / (2 * (lam : ℝ))) -
        ((1 + ρ * (lam : ℝ)) / (2 * (lam : ℝ))) * (t * (1 - t) * ‖z - w‖ ^ 2) := by
    have hρnorm : (ρ / 2) * ‖zt‖ ^ 2 =
        (1 - t) * ((ρ / 2) * ‖w‖ ^ 2) + t * ((ρ / 2) * ‖z‖ ^ 2) -
          (ρ / 2) * (t * (1 - t) * ‖z - w‖ ^ 2) := by
      rw [hnorm_zt]; ring
    have hdiv : dist u zt ^ 2 / (2 * (lam : ℝ)) =
        (1 - t) * (dist u w ^ 2 / (2 * (lam : ℝ))) + t * (dist u z ^ 2 / (2 * (lam : ℝ))) -
          (1 / (2 * (lam : ℝ))) * (t * (1 - t) * ‖z - w‖ ^ 2) := by
      rw [hdist_zt]; field_simp [hlam'.ne']
    have hcoeff : (ρ / 2) * (t * (1 - t) * ‖z - w‖ ^ 2) +
        (1 / (2 * (lam : ℝ))) * (t * (1 - t) * ‖z - w‖ ^ 2) =
        ((1 + ρ * (lam : ℝ)) / (2 * (lam : ℝ))) * (t * (1 - t) * ‖z - w‖ ^ 2) := by
      field_simp [hlam'.ne']; ring
    linarith
  nlinarith

/-- **Theorem 5.10 (b)**: under `IsMinConvexAssump`, every
finite-value local minimum `w` of `minConvexObj fᵢ gⱼ hₘ` belongs to
`fixedPoints (pdmcOp ... lam)` for all sufficiently small step sizes
`lam ∈ (0, min bar_lam ε]` with `ε ∈ (0, L⁻¹)`. -/
theorem exists_eps_mem_fixedPoints_pdmcOp_of_isLocalMin {E ιI ιJ ιM : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nonempty ιI] [Finite ιI] [Nonempty ιJ] [Finite ιJ] [Nonempty ιM] [Finite ιM]
    {fᵢ : ιI → E → ℝ} {gradfᵢ : ιI → E → E} {Lᵢ : ιI → ℝ} {gⱼ : ιJ → E → EReal} {ρ : ℝ}
    {hₘ : ιM → E → ℝ} {gradhₘ : ιM → E → E}
    (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ) {w : E}
    (hw_min : IsLocalMin (minConvexObj fᵢ gⱼ hₘ) w) (hw_top : minConvexObj fᵢ gⱼ hₘ w ≠ ⊤) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) (pdmcLipMax Lᵢ)⁻¹,
      ∀ lam : ℝ≥0, 0 < lam →
        ((lam : ℝ) : EReal) ≤ min (rhoStepThreshold ρ) (ε : EReal) →
          w ∈ SetValuedMap.fixedPoints (pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam) := by
  classical
  cases nonempty_fintype ιJ
  set g : E → EReal := fun x ↦ ⨅ k, gⱼ k x
  set L : ℝ := pdmcLipMax Lᵢ
  have hL_pos : 0 < L := pdmcLipMax_pos h.lip_pos
  have hgw_top : g w ≠ ⊤ := minConvexObj_eq_top_iff.not.1 hw_top
  have hgw_bot : g w ≠ ⊥ := h.isMinRhoConvex.isProper.ne_bot w
  set gw : ℝ := (g w).toReal
  have hgw_coe : (gw : EReal) = g w := EReal.coe_toReal hgw_top hgw_bot
  obtain ⟨i, hi⟩ := exists_mem_activeMinLocus fᵢ w
  obtain ⟨m, hm⟩ := exists_mem_activeMaxLocus hₘ w
  obtain ⟨c₀, hc₀⟩ := h.bddBelow_minConvexObj
  set Vw : ℝ := (minConvexObj fᵢ gⱼ hₘ w).toReal
  have hVw_coe : (Vw : EReal) = minConvexObj fᵢ gⱼ hₘ w :=
    EReal.coe_toReal hw_top (h.minConvexObj_ne_bot w)
  set M₀ : ℝ := max 0 (Vw - c₀)
  have hM₀_nonneg : 0 ≤ M₀ := le_max_left _ _
  have hsep : ∀ k : ιJ, ∃ γk ηk : ℝ, gw < γk ∧ 0 < ηk ∧
      (g w < gⱼ k w → ∀ z ∈ Metric.ball w ηk, (γk : EReal) < gⱼ k z) := fun k ↦ by
    by_cases hlt : g w < gⱼ k w
    · obtain ⟨γk, hgw_γk, hγk_lt⟩ : ∃ γk : ℝ, gw < γk ∧ (γk : EReal) < gⱼ k w := by
        rcases eq_or_ne (gⱼ k w) ⊤ with htop | htop
        · exact ⟨gw + 1, lt_add_one gw, htop ▸ EReal.coe_lt_top _⟩
        · have hbot := (h.isRhoConvex k).ne_bot w
          have hreal : gw < (gⱼ k w).toReal := by
            rwa [← hgw_coe, ← EReal.coe_toReal htop hbot, EReal.coe_lt_coe_iff] at hlt
          refine ⟨(gw + (gⱼ k w).toReal) / 2, by linarith, ?_⟩
          calc (((gw + (gⱼ k w).toReal) / 2 : ℝ) : EReal)
              < ((gⱼ k w).toReal : EReal) := EReal.coe_lt_coe_iff.2 (by linarith)
            _ = gⱼ k w := EReal.coe_toReal htop hbot
      obtain ⟨ηk, hηk_pos, hηk⟩ := Metric.eventually_nhds_iff.1
        (h.lowerSemicontinuous_piece k w (γk : EReal) hγk_lt)
      exact ⟨γk, ηk, hgw_γk, hηk_pos, fun _ z hz ↦ hηk (Metric.mem_ball.1 hz)⟩
    · exact ⟨gw + 1, 1, lt_add_one gw, zero_lt_one, fun h' ↦ (hlt h').elim⟩
  choose γk ηk hγk_gt hηk_pos hsep_k using hsep
  let γ : ℝ := Finset.univ.inf' Finset.univ_nonempty γk
  let η : ℝ := Finset.univ.inf' Finset.univ_nonempty ηk
  have hγ_gt : gw < γ := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun k _ ↦ hγk_gt k
  have hη_pos : 0 < η := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun k _ ↦ hηk_pos k
  let rRho : ℝ := if ρ < 0 then (-1 / ρ) / 2 else 1
  have hrRho_pos : 0 < rRho := by
    dsimp only [rRho]; split_ifs with hρ
    · exact div_pos (div_pos_of_neg_of_neg (by norm_num) hρ) (by norm_num)
    · exact zero_lt_one
  let ε : ℝ := min (min ((2 * L)⁻¹) rRho)
    (min (η ^ 2 / (4 * (M₀ + 1))) ((γ - gw) / (‖gradhₘ m w - gradfᵢ i w‖ ^ 2 + 1)))
  have hε_pos : 0 < ε := by
    refine lt_min (lt_min (inv_pos.2 (by positivity)) hrRho_pos) (lt_min ?_ ?_)
    · exact div_pos (sq_pos_of_pos hη_pos) (by positivity)
    · exact div_pos (sub_pos.2 hγ_gt) (by positivity)
  have hε_halfL : ε ≤ (2 * L)⁻¹ := (min_le_left _ _).trans (min_le_left _ _)
  have hε_ltL : ε < L⁻¹ := hε_halfL.trans_lt (inv_strictAnti₀ hL_pos (by linarith))
  refine ⟨ε, ⟨hε_pos, hε_ltL⟩, fun lam hlam_pos hlam_le ↦ ?_⟩
  have hlam' : (0 : ℝ) < lam := NNReal.coe_pos.2 hlam_pos
  have hlam_ε : (lam : ℝ) ≤ ε := EReal.coe_le_coe_iff.1 (hlam_le.trans (min_le_right _ _))
  have hlam_rho : ((lam : ℝ) : EReal) < rhoStepThreshold ρ := by
    by_cases hρ : ρ < 0
    · rw [rhoStepThreshold_of_neg hρ, EReal.coe_lt_coe_iff]
      have hr : (lam : ℝ) ≤ (-1 / ρ) / 2 := by
        simpa only [rRho, hρ, ↓reduceIte] using
          hlam_ε.trans ((min_le_left _ _).trans (min_le_right _ _))
      have hpos : 0 < -1 / ρ := div_pos_of_neg_of_neg (by norm_num) hρ
      linarith
    · rw [rhoStepThreshold_of_nonneg (not_lt.1 hρ)]; exact EReal.coe_lt_top _
  have hρlam : 0 < 1 + ρ * (lam : ℝ) := coe_lt_rhoStepThreshold_iff.1 hlam_rho
  set u : E := w - (lam : ℝ) • gradfᵢ i w + (lam : ℝ) • gradhₘ m w
  obtain ⟨z, hz_res⟩ := nonempty_moreauYosidaResolvent_of_isMinRhoConvex h.isMinRhoConvex
    hlam_pos hρlam u
  have hz_pdmc : z ∈ pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam w :=
    mem_pdmcOp_iff_exists_index.2 ⟨i, m, hi, hm, hz_res⟩
  have hz_ball : z ∈ Metric.ball w η := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdesc := minConvexObj_step_descent h hlam_pos hz_pdmc
    have hz_top : minConvexObj fᵢ gⱼ hₘ z ≠ ⊤ := apply_ne_top_of_mem_pdmcOp h hlam_pos hz_pdmc
    have hz_bot : minConvexObj fᵢ gⱼ hₘ z ≠ ⊥ := h.minConvexObj_ne_bot z
    have hdesc_r : (minConvexObj fᵢ gⱼ hₘ z).toReal +
        (1 - (lam : ℝ) * L) / (2 * (lam : ℝ)) * ‖z - w‖ ^ 2 ≤ Vw := by
      rwa [← EReal.coe_toReal hz_top hz_bot, ← hVw_coe, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hdesc
    have hc₀_z : c₀ ≤ (minConvexObj fᵢ gⱼ hₘ z).toReal := by
      have h1 := hc₀ z
      rwa [← EReal.coe_toReal hz_top hz_bot, EReal.coe_le_coe_iff] at h1
    have hlamL_half : (lam : ℝ) * L ≤ 1 / 2 := by
      have h1 := mul_le_mul_of_nonneg_right (hlam_ε.trans hε_halfL) hL_pos.le
      exact h1.trans_eq (by field_simp [hL_pos.ne'])
    have hsq_le : ‖z - w‖ ^ 2 ≤ 4 * (lam : ℝ) * M₀ := by
      have hcoeff : 1 / (4 * (lam : ℝ)) ≤ (1 - (lam : ℝ) * L) / (2 * (lam : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have h1 : 1 / (4 * (lam : ℝ)) * ‖z - w‖ ^ 2 ≤ M₀ := by
        nlinarith [mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖z - w‖), le_max_right 0 (Vw - c₀)]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * (lam : ℝ))
      rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at h2
    have hε_eta : ε ≤ η ^ 2 / (4 * (M₀ + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have hsq_lt : ‖z - w‖ ^ 2 < η ^ 2 := by
      have h1 : 4 * (lam : ℝ) * M₀ ≤ 4 * ε * M₀ := by nlinarith
      have h2 : 4 * ε * M₀ ≤ 4 * (η ^ 2 / (4 * (M₀ + 1))) * M₀ := by nlinarith
      have h3 : 4 * (η ^ 2 / (4 * (M₀ + 1))) * M₀ < η ^ 2 := by
        have hpos : 0 < M₀ + 1 := by linarith
        rw [show 4 * (η ^ 2 / (4 * (M₀ + 1))) * M₀ = η ^ 2 * M₀ / (M₀ + 1) by field_simp,
          div_lt_iff₀ hpos]
        nlinarith [sq_pos_of_pos hη_pos]
      linarith
    exact (sq_lt_sq₀ (norm_nonneg _) hη_pos.le).1 hsq_lt
  have hmy_lt : TauCeti.moreauYosida g lam u < (γ : EReal) := by
    have hle := TauCeti.moreauYosida_le g lam (edist_ne_top u w)
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hlam_pos, ← hgw_coe, ← EReal.coe_add] at hle
    have hdist_u : dist u w ^ 2 / (2 * (lam : ℝ)) =
        ((lam : ℝ) / 2) * ‖gradhₘ m w - gradfᵢ i w‖ ^ 2 := by
      rw [dist_eq_norm, show u - w = (lam : ℝ) • (gradhₘ m w - gradfᵢ i w) by
        simp only [u, smul_sub]; abel, norm_smul, Real.norm_of_nonneg hlam'.le, mul_pow]
      field_simp [hlam'.ne']
    have hε_γ : ε ≤ (γ - gw) / (‖gradhₘ m w - gradfᵢ i w‖ ^ 2 + 1) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hpen_lt : dist u w ^ 2 / (2 * (lam : ℝ)) < γ - gw := by
      rw [hdist_u]
      have h1 : ((lam : ℝ) / 2) * ‖gradhₘ m w - gradfᵢ i w‖ ^ 2 ≤
          ε * ‖gradhₘ m w - gradfᵢ i w‖ ^ 2 := by nlinarith [sq_nonneg ‖gradhₘ m w - gradfᵢ i w‖]
      have h2 : ε * ‖gradhₘ m w - gradfᵢ i w‖ ^ 2 ≤
          ((γ - gw) / (‖gradhₘ m w - gradfᵢ i w‖ ^ 2 + 1)) * ‖gradhₘ m w - gradfᵢ i w‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hε_γ (sq_nonneg _)
      have h3 : ((γ - gw) / (‖gradhₘ m w - gradfᵢ i w‖ ^ 2 + 1)) * ‖gradhₘ m w - gradfᵢ i w‖ ^ 2 <
          γ - gw := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [sub_pos.2 hγ_gt]
      linarith
    exact hle.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))
  have hz_union := moreauYosidaResolvent_iInf gⱼ lam u ▸ hz_res
  obtain ⟨j, hj_my, hz_j⟩ := Set.mem_iUnion₂.1 hz_union
  have hgj_eq : g w = gⱼ j w := by
    refine le_antisymm (iInf_le (fun k ↦ gⱼ k w) j) (le_of_not_gt fun hlt ↦ ?_)
    have hγ_lt_gz : (γ : EReal) < gⱼ j z :=
      (EReal.coe_le_coe_iff.2 (Finset.inf'_le γk (Finset.mem_univ j))).trans_lt
        (hsep_k j hlt z (Metric.ball_subset_ball (Finset.inf'_le ηk (Finset.mem_univ j)) hz_ball))
    have hmy_eq := (TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida.1 hz_j).2
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hlam_pos] at hmy_eq
    have hnonneg : (0 : EReal) ≤ ((dist u z ^ 2 / (2 * (lam : ℝ)) : ℝ) : EReal) :=
      EReal.coe_nonneg.2 (by positivity)
    have hlt_my : (γ : EReal) < TauCeti.moreauYosida g lam u :=
      hγ_lt_gz.trans_le ((le_add_of_nonneg_right hnonneg).trans (hmy_eq.trans hj_my.symm).le)
    exact lt_irrefl _ (hlt_my.trans hmy_lt)
  have hw_res_j := mem_moreauYosidaResolvent_piece_of_isLocalMin h hw_min hw_top hi hgj_eq hm
    hlam_pos (hlam_ε.trans hε_ltL.le) hρlam
  rw [mem_fixedPoints_iff, mem_pdmcOp_iff_exists_index]
  refine ⟨i, m, hi, hm, ?_⟩
  rw [moreauYosidaResolvent_iInf]
  exact Set.mem_iUnion₂.2 ⟨j, hj_my, hw_res_j⟩

/-- **Theorem 5.10 (c)**: under `IsMinConvexAssump`, at any global
minimum `w` of `minConvexObj fᵢ gⱼ hₘ` and any `0 < lam < min (rhoStepThreshold ρ) L⁻¹`, the
operator `pdmcOp ... lam` is single-valued at `w` with `pdmcOp ... lam w = {w}` and
`w ∈ fixedPoints (pdmcOp ... lam)`. -/
theorem eq_singleton_and_mem_fixedPoints_pdmcOp_of_isMinOn {E ιI ιJ ιM : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nonempty ιI] [Finite ιI] [Nonempty ιJ] [Finite ιJ] [Nonempty ιM] [Finite ιM]
    {fᵢ : ιI → E → ℝ} {gradfᵢ : ιI → E → E} {Lᵢ : ιI → ℝ} {gⱼ : ιJ → E → EReal} {ρ : ℝ}
    {hₘ : ιM → E → ℝ} {gradhₘ : ιM → E → E}
    (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ) {w : E}
    (hw_min : IsMinOn (minConvexObj fᵢ gⱼ hₘ) Set.univ w) {lam : ℝ≥0} (hlam_pos : 0 < lam)
    (hlam_lt : ((lam : ℝ) : EReal) < min (rhoStepThreshold ρ) (((pdmcLipMax Lᵢ)⁻¹ : ℝ) : EReal)) :
    pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam w = {w} ∧
      w ∈ SetValuedMap.fixedPoints (pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam) := by
  have hlam_L : (lam : ℝ) < (pdmcLipMax Lᵢ)⁻¹ := EReal.coe_lt_coe_iff.1 (lt_min_iff.1 hlam_lt).2
  have hL_pos : 0 < pdmcLipMax Lᵢ := pdmcLipMax_pos h.lip_pos
  have hlam' : (0 : ℝ) < lam := NNReal.coe_pos.2 hlam_pos
  have hcoeff_pos : 0 < (1 - (lam : ℝ) * pdmcLipMax Lᵢ) / (2 * (lam : ℝ)) :=
    div_pos (sub_pos.2 (by simpa [inv_mul_cancel₀ hL_pos.ne'] using
      mul_lt_mul_of_pos_right hlam_L hL_pos)) (by positivity)
  have hw_top : minConvexObj fᵢ gⱼ hₘ w ≠ ⊤ := by
    obtain ⟨x₀, hx₀⟩ := h.isMinRhoConvex.isProper.exists_ne_top
    exact ne_top_of_le_ne_top (minConvexObj_eq_top_iff.not.2 hx₀) (hw_min (Set.mem_univ x₀))
  have hne : (pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam w).Nonempty :=
    (pdmcOp_isUnionUsc h hlam_pos (lt_min_iff.1 hlam_lt).1).nonempty_apply w
  have heq_w : ∀ wPlus ∈ pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam w, wPlus = w := by
    intro wPlus hwPlus
    have hdesc := minConvexObj_step_descent h hlam_pos hwPlus
    have hle : minConvexObj fᵢ gⱼ hₘ w ≤ minConvexObj fᵢ gⱼ hₘ wPlus :=
      hw_min (Set.mem_univ wPlus)
    have hwPlus_top := apply_ne_top_of_mem_pdmcOp h hlam_pos hwPlus
    rw [← EReal.coe_toReal hwPlus_top (h.minConvexObj_ne_bot wPlus),
      ← EReal.coe_toReal hw_top (h.minConvexObj_ne_bot w), ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hdesc
    rw [← EReal.coe_toReal hwPlus_top (h.minConvexObj_ne_bot wPlus),
      ← EReal.coe_toReal hw_top (h.minConvexObj_ne_bot w), EReal.coe_le_coe_iff] at hle
    have hsq_nonpos : ‖wPlus - w‖ ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (by
      nlinarith [norm_nonneg (wPlus - w), sq_nonneg ‖wPlus - w‖]))
  obtain ⟨w₀, hw₀⟩ := hne
  have hw_mem : w ∈ pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam w := heq_w w₀ hw₀ ▸ hw₀
  exact ⟨Set.eq_singleton_iff_unique_mem.2 ⟨hw_mem, heq_w⟩, mem_fixedPoints_iff.2 hw_mem⟩

end LocalAndGlobalOptimality

section FixedPointCriticality

private lemma hasFDerivAt_mem_frechetSubdiff {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} {φ' : E →L[ℝ] ℝ} {x : E} (hφ : HasFDerivAt φ φ' x) :
    φ' ∈ VariationalAnalysis.frechetSubdiff (fun z ↦ (φ z : EReal)) x := by
  have h0 : (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.frechetSubdiff (fun _ : E ↦ (0 : EReal)) x :=
    VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin (by simp) (by simp)
      (Eventually.of_forall fun _ ↦ le_rfl)
  have h1 := (VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt
    (f := fun _ : E ↦ (0 : EReal)) hφ (ξ := φ')).2 (by simpa using h0)
  simpa only [zero_add] using h1

/-- **Theorem 5.11**: under `IsMinConvexAssump`, if every active
piece set `activeMinLocus fᵢ i` is regular closed (`D_i(f) = closure (interior (D_i(f)))`), then
every fixed point of `pdmcOp ... lam` (`0 < lam`) is a critical point of `f + g - h`. -/
theorem isCriticalPoint_of_mem_fixedPoints_pdmcOp {E ιI ιJ ιM : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nonempty ιJ] [Finite ιJ] [Finite ιM]
    {fᵢ : ιI → E → ℝ} {gradfᵢ : ιI → E → E} {Lᵢ : ιI → ℝ} {gⱼ : ιJ → E → EReal} {ρ : ℝ}
    {hₘ : ιM → E → ℝ} {gradhₘ : ιM → E → E}
    (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ) {lam : ℝ≥0} (hlam_pos : 0 < lam)
    (hreg : ∀ i, activeMinLocus fᵢ i = closure (interior (activeMinLocus fᵢ i))) {w : E}
    (hw : w ∈ SetValuedMap.fixedPoints (pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam)) :
    IsCriticalPoint fᵢ gⱼ hₘ w := by
  have hlam' : (0 : ℝ) < lam := NNReal.coe_pos.2 hlam_pos
  obtain ⟨i, m, hi, hm, hres⟩ := mem_pdmcOp_iff_exists_index.1 (mem_fixedPoints_iff.1 hw)
  set u : E := w - (lam : ℝ) • gradfᵢ i w + (lam : ℝ) • gradhₘ m w
  have hξh : innerSL ℝ (gradhₘ m w) ∈
      VariationalAnalysis.limitingSubdiff (fun z ↦ ((⨆ k, hₘ k z : ℝ) : EReal)) w :=
    Optimization.mem_limitingSubdiff_iSup_of_mem_activeMaxLocus
      h.convexOn_h (h.hasFDerivAt_h m w) hm
  have hξf : innerSL ℝ (gradfᵢ i w) ∈
      VariationalAnalysis.limitingSubdiff (fun z ↦ ((⨅ k, fᵢ k z : ℝ) : EReal)) w := by
    have hw_cl : w ∈ closure (interior (activeMinLocus fᵢ i)) := hreg i ▸ hi
    obtain ⟨v, hv_int, hv_lim⟩ := mem_closure_iff_seq_limit.1 hw_cl
    rw [VariationalAnalysis.mem_limitingSubdiff_iff]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, v, fun n ↦ innerSL ℝ (gradfᵢ i (v n)),
      fun n ↦ ?_, hv_lim, ?_, ?_⟩
    · have hev : (fun z ↦ ⨅ k, fᵢ k z) =ᶠ[𝓝 (v n)] fᵢ i :=
        Filter.mem_of_superset (isOpen_interior.mem_nhds (hv_int n))
          fun z hz ↦ mem_activeMinLocus_iff.1 (interior_subset hz)
      exact hasFDerivAt_mem_frechetSubdiff
        (((h.hasLipschitzGrad i).hasFDerivAt (v n)).congr_of_eventuallyEq hev)
    · simp only [EReal.toReal_coe]
      have hval_eq : (fun n ↦ ⨅ k, fᵢ k (v n)) = fun n ↦ fᵢ i (v n) :=
        funext fun n ↦ mem_activeMinLocus_iff.1 (interior_subset (hv_int n))
      rw [hval_eq, mem_activeMinLocus_iff.1 hi]
      exact ((h.continuous_f i).tendsto w).comp hv_lim
    · exact ((innerSL ℝ).continuous.tendsto _).comp
        (((h.hasLipschitzGrad i).continuous_grad.tendsto w).comp hv_lim)
  have hξg : innerSL ℝ (-gradfᵢ i w + gradhₘ m w) ∈
      VariationalAnalysis.limitingSubdiff (fun z ↦ ⨅ j, gⱼ j z) w := by
    let q : E → ℝ := fun z ↦ ‖z - u‖ ^ 2 / (2 * (lam : ℝ))
    have hq_deriv : ∀ z : E, HasFDerivAt q ((lam : ℝ)⁻¹ • innerSL ℝ (z - u)) z := fun z ↦ by
      have hd := (TauCeti.hasFDerivAt_norm_sq_sub u z).const_smul ((2 * (lam : ℝ))⁻¹)
      have hq_eq : ((2 * (lam : ℝ))⁻¹ • fun y : E ↦ ‖y - u‖ ^ 2) = q :=
        funext fun y ↦ by simp only [q, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
      rw [hq_eq] at hd
      refine hd.congr_fderiv (ContinuousLinearMap.ext fun y ↦ ?_)
      simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      field_simp [hlam'.ne']
    have hgw_bot : (⨅ j, gⱼ j w) ≠ ⊥ := h.isMinRhoConvex.isProper.ne_bot w
    have hgw_top : (⨅ j, gⱼ j w) ≠ ⊤ :=
      TauCeti.apply_ne_top_of_mem_moreauYosidaResolvent (φ := fun x ↦ ⨅ j, gⱼ j x) hres
        (moreauYosida_ne_top_of_isMinRhoConvex h.isMinRhoConvex hlam_pos u)
    have hmin_q : IsMinOn (fun z ↦ (⨅ j, gⱼ j z) + (q z : EReal)) Set.univ w := fun z _ ↦ by
      have hle := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hlam_pos hres z
      simpa only [Set.mem_ofPred_eq, q, dist_comm u, dist_eq_norm] using hle
    have h0_mem : (0 : E →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff (fun z ↦ (⨅ j, gⱼ j z) + (q z : EReal)) w :=
      VariationalAnalysis.zero_mem_limitingSubdiff_of_isMinOn
        (EReal.add_ne_bot_iff.2 ⟨hgw_bot, EReal.coe_ne_bot _⟩)
        (EReal.add_ne_top hgw_top (EReal.coe_ne_top _)) Filter.univ_mem hmin_q
    have hq_fderiv_eq : fderiv ℝ q = fun z ↦ (lam : ℝ)⁻¹ • innerSL ℝ (z - u) :=
      funext fun z ↦ (hq_deriv z).fderiv
    have hq_cont : ContinuousAt (fderiv ℝ q) w := by
      rw [hq_fderiv_eq]
      fun_prop
    have hmem := (VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_hasFDerivAt
      (hq_deriv w) (Eventually.of_forall fun z ↦ (hq_deriv z).differentiableAt) hq_cont).1 h0_mem
    have hvec : 0 - (lam : ℝ)⁻¹ • innerSL ℝ (w - u) = innerSL ℝ (-gradfᵢ i w + gradhₘ m w) := by
      have hwu : w - u = (lam : ℝ) • (gradfᵢ i w - gradhₘ m w) := by
        simp only [u, smul_sub]; abel
      rw [zero_sub, hwu, map_smul, ← mul_smul, inv_mul_cancel₀ hlam'.ne', one_smul, ← map_neg]
      congr 1; abel
    rwa [hvec] at hmem
  refine isCriticalPoint_iff.2 ⟨innerSL ℝ (gradfᵢ i w), hξf,
    innerSL ℝ (-gradfᵢ i w + gradhₘ m w), hξg, innerSL ℝ (gradhₘ m w), hξh, ?_⟩
  rw [← map_add (innerSL ℝ), ← map_sub (innerSL ℝ)]
  have h0 : gradfᵢ i w + (-gradfᵢ i w + gradhₘ m w) - gradhₘ m w = 0 := by abel
  rw [h0, map_zero]

/-- **Remark 5.12 (a)**: when `ιI` is a subsingleton (`|I| = 1`), the regular-closedness condition
on `D_i(f)` holds automatically, so every fixed point of `pdmcOp ... lam` (`0 < lam`) is a critical
point. -/
theorem isCriticalPoint_of_mem_fixedPoints_pdmcOp_of_subsingleton {E ιI ιJ ιM : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Subsingleton ιI] [Nonempty ιJ] [Finite ιJ]
    [Finite ιM] {fᵢ : ιI → E → ℝ} {gradfᵢ : ιI → E → E} {Lᵢ : ιI → ℝ} {gⱼ : ιJ → E → EReal}
    {ρ : ℝ} {hₘ : ιM → E → ℝ} {gradhₘ : ιM → E → E}
    (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ) {lam : ℝ≥0} (hlam_pos : 0 < lam) {w : E}
    (hw : w ∈ SetValuedMap.fixedPoints (pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam)) :
    IsCriticalPoint fᵢ gⱼ hₘ w := by
  refine isCriticalPoint_of_mem_fixedPoints_pdmcOp h hlam_pos (fun i ↦ ?_) hw
  have huniv : activeMinLocus fᵢ i = Set.univ := by
    ext z
    simp only [mem_activeMinLocus_iff, Set.mem_univ, iff_true]
    have : Nonempty ιI := ⟨i⟩
    rw [show (fun k ↦ fᵢ k z) = fun _ ↦ fᵢ i z from funext fun k ↦ by rw [Subsingleton.elim k i],
      ciInf_const]
  rw [huniv, interior_univ, closure_univ]

/-- Subsequential criticality of PDMC iterates under regular closedness of `activeMinLocus fᵢ i`. -/
theorem isCriticalPoint_of_mapClusterPt_pdmcOp {E ιI ιJ ιM : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nonempty ιI] [Finite ιI] [Nonempty ιJ]
    [Finite ιJ] [Nonempty ιM] [Finite ιM] {fᵢ : ιI → E → ℝ} {gradfᵢ : ιI → E → E} {Lᵢ : ιI → ℝ}
    {gⱼ : ιJ → E → EReal} {ρ : ℝ} {hₘ : ιM → E → ℝ} {gradhₘ : ιM → E → E}
    (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ) {lam : ℝ≥0} (hlam_pos : 0 < lam)
    (hlam_lt : ((lam : ℝ) : EReal) < min (rhoStepThreshold ρ) (((pdmcLipMax Lᵢ)⁻¹ : ℝ) : EReal))
    (hreg : ∀ i, activeMinLocus fᵢ i = closure (interior (activeMinLocus fᵢ i)))
    {w : ℕ → E} (hw : SetValuedMap.IsFixedPtSeq (pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam) w)
    {wStar : E} (hwStar : MapClusterPt wStar atTop w) :
    IsCriticalPoint fᵢ gⱼ hₘ wStar :=
  isCriticalPoint_of_mem_fixedPoints_pdmcOp h hlam_pos hreg
    ((bounded_and_cluster_mem_fixedPoints_of_pdmcOp h hlam_pos hlam_lt hw).2 wStar hwStar)

/-- Subsequential criticality of PDMC iterates when `|I| = 1` (Remark 5.12 (a)). -/
theorem isCriticalPoint_of_mapClusterPt_pdmcOp_of_subsingleton {E ιI ιJ ιM : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nonempty ιI] [Subsingleton ιI] [Nonempty ιJ] [Finite ιJ] [Nonempty ιM] [Finite ιM]
    {fᵢ : ιI → E → ℝ} {gradfᵢ : ιI → E → E} {Lᵢ : ιI → ℝ} {gⱼ : ιJ → E → EReal} {ρ : ℝ}
    {hₘ : ιM → E → ℝ} {gradhₘ : ιM → E → E}
    (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ) {lam : ℝ≥0} (hlam_pos : 0 < lam)
    (hlam_lt : ((lam : ℝ) : EReal) < min (rhoStepThreshold ρ) (((pdmcLipMax Lᵢ)⁻¹ : ℝ) : EReal))
    {w : ℕ → E} (hw : SetValuedMap.IsFixedPtSeq (pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam) w)
    {wStar : E} (hwStar : MapClusterPt wStar atTop w) :
    IsCriticalPoint fᵢ gⱼ hₘ wStar :=
  isCriticalPoint_of_mem_fixedPoints_pdmcOp_of_subsingleton h hlam_pos
    ((bounded_and_cluster_mem_fixedPoints_of_pdmcOp h hlam_pos hlam_lt hw).2 wStar hwStar)

/-- **Remark 5.12 (a) (full-sequence convergence to a critical point)**: combining Theorem 5.7
(`tendsto_of_pdmcOp`) and Theorem 5.11 (`isCriticalPoint_of_mem_fixedPoints_pdmcOp`). -/
theorem tendsto_isCriticalPoint_of_pdmcOp {E ιI ιJ ιM : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nonempty ιI] [Finite ιI] [Nonempty ιJ]
    [Finite ιJ] [Nonempty ιM] [Finite ιM] {fᵢ : ιI → E → ℝ} {gradfᵢ : ιI → E → E} {Lᵢ : ιI → ℝ}
    {gⱼ : ιJ → E → EReal} {ρ : ℝ} {hₘ : ιM → E → ℝ} {gradhₘ : ιM → E → E}
    (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ) {lam : ℝ≥0} (hlam_pos : 0 < lam)
    (hlam_lt : (lam : ℝ) < (pdmcLipMax Lᵢ)⁻¹)
    (hf_nonexp : ∀ i, LipschitzWith 1 (fun x ↦ x - (lam : ℝ) • gradfᵢ i x))
    (hreg : ∀ i, activeMinLocus fᵢ i = closure (interior (activeMinLocus fᵢ i)))
    {w : ℕ → E} (hw : SetValuedMap.IsFixedPtSeq (pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam) w)
    {wStar : E} (hwStar : MapClusterPt wStar atTop w)
    (hsingle : (pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam wStar).Subsingleton)
    (hcase : ((∀ m, LipschitzWith 1 (gradhₘ m)) ∧ 1 ≤ ρ) ∨
      ((∀ x, (⨆ m, hₘ m x) = 0) ∧ 0 ≤ ρ)) :
    Tendsto w atTop (𝓝 wStar) ∧ IsCriticalPoint fᵢ gⱼ hₘ wStar := by
  have hρ0 : 0 ≤ ρ := hcase.elim (fun h1 ↦ by linarith [h1.2]) (fun h2 ↦ h2.2)
  have hlam_rho : ((lam : ℝ) : EReal) < rhoStepThreshold ρ := by
    rw [rhoStepThreshold_of_nonneg hρ0]; exact EReal.coe_lt_top _
  exact ⟨(tendsto_of_pdmcOp h hlam_pos hlam_lt hf_nonexp hw hwStar hsingle hcase).1,
    isCriticalPoint_of_mapClusterPt_pdmcOp h hlam_pos
      (lt_min hlam_rho (EReal.coe_lt_coe_iff.2 hlam_lt)) hreg hw hwStar⟩

end FixedPointCriticality

section SmallStepsizePS

/-- **Proposition 5.13**: if `w` is a fixed point of
`psOp fᵢ gradfᵢ R lam` for some `0 < lam`, then there exists `ε > 0` such that `w` remains a fixed
point of `psOp fᵢ gradfᵢ R lam'` for all `lam' ∈ (0, ε]`; moreover, if `|I| = 1`, then
`psOp fᵢ gradfᵢ R lam' w = {w}` for all `lam' ∈ (0, ε]`. -/
theorem exists_eps_mem_fixedPoints_psOp {E ιI ιJ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nonempty ιJ] [Finite ιJ]
    {fᵢ : ιI → E → ℝ} {gradfᵢ : ιI → E → E} {Lᵢ : ιI → ℝ} {R : ιJ → Set E}
    (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ (fun j ↦ VariationalAnalysis.charIndicator (R j)) 0
      (0 : Fin 1 → E → ℝ) (0 : Fin 1 → E → E))
    {lam : ℝ≥0} (hlam_pos : 0 < lam) {w : E}
    (hw : w ∈ SetValuedMap.fixedPoints (psOp fᵢ gradfᵢ R lam)) :
    ∃ ε > (0 : ℝ),
      (∀ lam' : ℝ≥0, 0 < lam' → (lam' : ℝ) ≤ ε →
        w ∈ SetValuedMap.fixedPoints (psOp fᵢ gradfᵢ R lam')) ∧
      (Subsingleton ιI → ∀ lam' : ℝ≥0, 0 < lam' → (lam' : ℝ) ≤ ε →
        psOp fᵢ gradfᵢ R lam' w = {w}) := by
  have hlam' : (0 : ℝ) < lam := NNReal.coe_pos.2 hlam_pos
  have hR_closed : ∀ j, IsClosed (R j) := fun j ↦ by
    simpa only [VariationalAnalysis.setOf_charIndicator_ne_top] using h.isClosed_dom j
  have hR_conv : ∀ j, Convex ℝ (R j) := fun j ↦
    VariationalAnalysis.convex_epigraph_charIndicator_iff.1
      ((isRhoConvex_zero_iff_convex_epigraph.1 (h.isRhoConvex j)).2)
  have hR_ne_j : ∀ j, (R j).Nonempty := fun j ↦ by
    obtain ⟨x₀, hx₀⟩ := (h.isRhoConvex j).exists_ne_top
    rw [ne_eq, VariationalAnalysis.charIndicator_eq_top_iff, not_not] at hx₀; exact ⟨x₀, hx₀⟩
  set S : Set E := ⋃ j, R j
  have hS_ne : S.Nonempty :=
    let ⟨x₀, hx₀⟩ := hR_ne_j (Classical.arbitrary ιJ)
    ⟨x₀, Set.mem_iUnion.2 ⟨Classical.arbitrary ιJ, hx₀⟩⟩
  have hw_ps : w ∈ psOp fᵢ gradfᵢ R lam w := mem_fixedPoints_iff.1 hw
  rw [psOp_eq_metricProjSet hS_ne hlam_pos w] at hw_ps
  obtain ⟨y, hy, hw_proj⟩ := Set.mem_iUnion₂.1 hw_ps
  obtain ⟨i, hi, rfl⟩ := mem_activeMinGrad_iff.1 hy
  have hw_S : w ∈ S := Metric.metricProjSet_subset S _ hw_proj
  let D : ιJ → Set E := fun j ↦ {z : E | Metric.infDist z S = Metric.infDist z (R j)}
  have hD_closed : ∀ j, IsClosed (D j) := fun j ↦
    isClosed_eq (Metric.continuous_infDist_pt S) (Metric.continuous_infDist_pt (R j))
  have hact_w : ∀ j, j ∈ SetValuedMap.activeIndices D w ↔ w ∈ R j := fun j ↦ by
    simp only [mem_activeIndices_iff, D, Set.mem_ofPred_eq, Metric.infDist_zero_of_mem hw_S,
      eq_comm]
    exact ((hR_closed j).mem_iff_infDist_zero (hR_ne_j j)).symm
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := SetValuedMap.exists_ball_activeIndices_subset hD_closed w
  have hnorm_cone : ∀ j, w ∈ R j → ∀ q ∈ R j, ⟪-gradfᵢ i w, q - w⟫ ≤ 0 := fun j hwj ↦ by
    have hw_proj_j : w ∈ Metric.metricProjSet (R j) (w - (lam : ℝ) • gradfᵢ i w) := by
      rw [Metric.mem_metricProjSet_iff] at hw_proj ⊢
      exact ⟨hwj, fun q hq ↦ hw_proj.2 q (Set.mem_iUnion.2 ⟨j, hq⟩)⟩
    intro q hq
    have hinner := ((Metric.mem_metricProjSet_iff_inner_le_zero (hR_conv j)).1 hw_proj_j).2 q hq
    rw [sub_sub_cancel_left, ← smul_neg, real_inner_smul_left] at hinner
    exact nonpos_of_mul_nonpos_right hinner hlam'
  have hproj_j : ∀ j, w ∈ R j → ∀ lam' : ℝ≥0, 0 < lam' →
      Metric.metricProjSet (R j) (w - (lam' : ℝ) • gradfᵢ i w) = {w} :=
    fun j hwj lam' hlam'_pos ↦ by
      have hmem : w ∈ Metric.metricProjSet (R j) (w - (lam' : ℝ) • gradfᵢ i w) := by
        rw [Metric.mem_metricProjSet_iff_inner_le_zero (hR_conv j)]
        refine ⟨hwj, fun q hq ↦ ?_⟩
        rw [sub_sub_cancel_left, ← smul_neg, real_inner_smul_left]
        exact mul_nonpos_of_nonneg_of_nonpos lam'.coe_nonneg (hnorm_cone j hwj q hq)
      exact (Metric.subsingleton_metricProjSet_of_convex (hR_conv j) _).eq_singleton_of_mem hmem
  let ε : ℝ := δ / (2 * ‖gradfᵢ i w‖ + 1)
  have hε_pos : 0 < ε := div_pos hδ_pos (by positivity)
  have hproj_S : ∀ lam' : ℝ≥0, 0 < lam' → (lam' : ℝ) ≤ ε →
      Metric.metricProjSet S (w - (lam' : ℝ) • gradfᵢ i w) = {w} := fun lam' hlam'_pos hle ↦ by
    set u' : E := w - (lam' : ℝ) • gradfᵢ i w
    have hu'_ball : u' ∈ Metric.ball w δ := by
      rw [Metric.mem_ball, dist_eq_norm, show u' - w = -((lam' : ℝ) • gradfᵢ i w) by
        simp only [u']; abel, norm_neg, norm_smul, Real.norm_of_nonneg lam'.coe_nonneg]
      have h1 : (lam' : ℝ) * ‖gradfᵢ i w‖ ≤ ε * ‖gradfᵢ i w‖ :=
        mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      have h2 : ε * ‖gradfᵢ i w‖ < δ := by
        rw [show ε = δ / (2 * ‖gradfᵢ i w‖ + 1) from rfl, div_mul_eq_mul_div,
          div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg (gradfᵢ i w)]
      exact h1.trans_lt h2
    have hsub_u' := hδ_sub u' hu'_ball
    have hw_mem_S : w ∈ Metric.metricProjSet S u' := by
      have hiInf_e : Metric.infEDist u' S = ⨅ j, Metric.infEDist u' (R j) :=
        Metric.infEDist_iUnion R u'
      obtain ⟨j₀, hj₀⟩ := exists_eq_ciInf_of_finite (f := fun j ↦ Metric.infEDist u' (R j))
      have hj₀_dist : Metric.infDist u' S = Metric.infDist u' (R j₀) := by
        simp only [Metric.infDist, hiInf_e, hj₀]
      have hw_j₀ : w ∈ R j₀ := (hact_w j₀).1 (hsub_u' (mem_activeIndices_iff.2 hj₀_dist))
      have hw_proj_j₀ : w ∈ Metric.metricProjSet (R j₀) u' := by
        rw [hproj_j j₀ hw_j₀ lam' hlam'_pos]; exact Set.mem_singleton w
      rw [Metric.mem_metricProjSet_iff_dist_eq_infDist] at hw_proj_j₀ ⊢
      exact ⟨hw_S, hw_proj_j₀.2.trans hj₀_dist.symm⟩
    refine Set.eq_singleton_iff_unique_mem.2 ⟨hw_mem_S, fun p hp ↦ ?_⟩
    obtain ⟨hpS, hp_dist⟩ := Metric.mem_metricProjSet_iff_dist_eq_infDist.1 hp
    obtain ⟨j, hpj⟩ := Set.mem_iUnion.1 hpS
    have hj_dist : Metric.infDist u' S = Metric.infDist u' (R j) :=
      le_antisymm (Metric.infDist_le_infDist_of_subset (Set.subset_iUnion R j) (hR_ne_j j))
        ((Metric.infDist_le_dist_of_mem hpj).trans_eq hp_dist)
    have hwj : w ∈ R j := (hact_w j).1 (hsub_u' (mem_activeIndices_iff.2 hj_dist))
    have hp_proj_j : p ∈ Metric.metricProjSet (R j) u' :=
      Metric.mem_metricProjSet_iff_dist_eq_infDist.2 ⟨hpj, hp_dist.trans hj_dist⟩
    rwa [hproj_j j hwj lam' hlam'_pos, Set.mem_singleton_iff] at hp_proj_j
  refine ⟨ε, hε_pos, fun lam' hlam'_pos hle ↦ ?_, fun hsub lam' hlam'_pos hle ↦ ?_⟩
  · rw [mem_fixedPoints_iff, psOp_eq_metricProjSet hS_ne hlam'_pos w]
    exact Set.mem_biUnion (mem_activeMinGrad_iff.2 ⟨i, hi, rfl⟩)
      (by rw [hproj_S lam' hlam'_pos hle]; exact Set.mem_singleton w)
  · rw [psOp_eq_metricProjSet hS_ne hlam'_pos w]
    have hgrad_eq : activeMinGrad fᵢ gradfᵢ w = {gradfᵢ i w} := by
      ext v; simp only [mem_activeMinGrad_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨i', _, hv⟩ ↦ by rw [hv, Subsingleton.elim i' i], fun hv ↦ ⟨i, hi, hv⟩⟩
    rw [hgrad_eq, Set.biUnion_singleton]
    exact hproj_S lam' hlam'_pos hle

end SmallStepsizePS

section Example513

/-- Constraint set $S_1 = \{(a, 1) \mid a \in \mathbb{R}\}$ in Example 5.14. -/
def ex513S1 : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 = 1}

theorem ex513S1_def : ex513S1 = {p : EuclideanSpace ℝ (Fin 2) | p 1 = 1} := by rfl

@[simp, grind =]
theorem mem_ex513S1_iff {p : EuclideanSpace ℝ (Fin 2)} : p ∈ ex513S1 ↔ p 1 = 1 := by rfl

/-- Convex components $R_0 = \mathbb{R}_{\ge 0} \times \{0\}$ and
$R_1 = \{0\} \times \mathbb{R}_{\ge 0}$ of $S_2$ in Example 5.14. -/
def ex513R : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
  fun j ↦ if j.1 = 0 then {p | 0 ≤ p 0 ∧ p 1 = 0} else {p | p 0 = 0 ∧ 0 ≤ p 1}

theorem ex513R_def (j : Fin 2) :
    ex513R j = if j.1 = 0 then {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ p 1 = 0}
      else {p : EuclideanSpace ℝ (Fin 2) | p 0 = 0 ∧ 0 ≤ p 1} := by rfl

@[simp]
theorem ex513R_zero : ex513R 0 = {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ p 1 = 0} := by
  simp [ex513R_def]

@[simp]
theorem ex513R_one : ex513R 1 = {p : EuclideanSpace ℝ (Fin 2) | p 0 = 0 ∧ 0 ≤ p 1} := by
  simp [ex513R_def]

/-- Union-convex constraint set $S_2 = R_0 \cup R_1 = \{(a, b) \mid a, b \ge 0,\; ab = 0\}$ in
Example 5.14. -/
def ex513S2 : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ j, ex513R j

theorem ex513S2_def : ex513S2 = ⋃ j, ex513R j := by rfl

@[simp, grind =]
theorem mem_ex513S2_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ ex513S2 ↔ 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 * p 1 = 0 := by
  simp only [ex513S2_def, Set.mem_iUnion, Fin.exists_fin_two, ex513R_zero, ex513R_one,
    Set.mem_ofPred_eq]
  constructor
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · exact ⟨h0, by linarith, by rw [h1, mul_zero]⟩
    · exact ⟨by linarith, h1, by rw [h0, zero_mul]⟩
  · rintro ⟨h0, h1, hmul⟩
    rcases mul_eq_zero.1 hmul with h0' | h1'
    · exact Or.inr ⟨h0', h1⟩
    · exact Or.inl ⟨h0, h1'⟩

/-- Smooth objective $f(p) = \frac{1}{2} (p_1 - 1)^2 = \frac{1}{2} \mathrm{dist}(p, S_1)^2$ in
Example 5.14. -/
def ex513f : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun _ p ↦ (1 / 2 : ℝ) * (p 1 - 1) ^ 2

theorem ex513f_def : ex513f = fun _ (p : EuclideanSpace ℝ (Fin 2)) ↦ (1 / 2 : ℝ) * (p 1 - 1) ^ 2 :=
  by rfl

@[simp]
theorem ex513f_apply (i : Fin 1) (p : EuclideanSpace ℝ (Fin 2)) :
    ex513f i p = (1 / 2 : ℝ) * (p 1 - 1) ^ 2 := by rfl

/-- Gradient $\nabla f(p) = (0, p_1 - 1)$ in Example 5.14. -/
def ex513gradf : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ p ↦ WithLp.toLp 2 ![0, p 1 - 1]

theorem ex513gradf_def :
    ex513gradf = fun _ (p : EuclideanSpace ℝ (Fin 2)) ↦ WithLp.toLp 2 ![0, p 1 - 1] := by rfl

@[simp]
theorem ex513gradf_apply (i : Fin 1) (p : EuclideanSpace ℝ (Fin 2)) :
    ex513gradf i p = WithLp.toLp 2 ![0, p 1 - 1] := by rfl

private lemma euclid2_norm_sq (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma euclid2_dist_sq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, euclid2_norm_sq]; rfl

private lemma euclid2_ext {p q : EuclideanSpace ℝ (Fin 2)} (h0 : p 0 = q 0) (h1 : p 1 = q 1) :
    p = q := by
  ext i; fin_cases i <;> assumption

private lemma ex513_hasFDerivAt (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (ex513f 0) (innerSL ℝ (ex513gradf 0 p)) p := by
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 - 1)
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.sub_const 1
  have h2 := ((h1.mul h1).const_mul (1 / 2 : ℝ))
  have h2' : HasFDerivAt (ex513f 0)
      ((1 / 2 : ℝ) • ((p 1 - 1) • (EuclideanSpace.proj (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (p 1 - 1) • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))) p :=
    h2.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      simp only [Pi.mul_apply, ex513f_apply, sq])
  refine h2'.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [smul_apply, add_apply, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two, ex513gradf_apply, star_trivial, smul_eq_mul]
  change (1 / 2) * ((p 1 - 1) * v 1 + (p 1 - 1) * v 1) = v 0 * 0 + v 1 * (p 1 - 1)
  ring

/-- **Example 5.14 (squared distance)**: `(1/2) * infDist p ex513S1 ^ 2 = ex513f 0 p`. -/
theorem ex513_half_infDist_sq_eq (p : EuclideanSpace ℝ (Fin 2)) :
    (1 / 2 : ℝ) * Metric.infDist p ex513S1 ^ 2 = ex513f 0 p := by
  have hdist : Metric.infDist p ex513S1 = |p 1 - 1| := by
    refine le_antisymm ?_ ?_
    · let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![p 0, 1]
      have hq : q ∈ ex513S1 := by simp [q]
      refine (Metric.infDist_le_dist_of_mem hq).trans_eq ?_
      have hsq : dist p q ^ 2 = |p 1 - 1| ^ 2 := by
        rw [euclid2_dist_sq, sq_abs]; simp [q]
      exact (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).1 hsq
    · refine (Metric.le_infDist ⟨WithLp.toLp 2 ![0, 1], by simp⟩).2 fun q hq ↦ ?_
      rw [mem_ex513S1_iff] at hq
      have h1 : |p 1 - 1| = ‖(p - q) 1‖ := by
        simp only [PiLp.sub_apply, hq, Real.norm_eq_abs]
      rw [h1, dist_eq_norm]
      exact PiLp.norm_apply_le (p - q) 1
  rw [hdist, sq_abs, ex513f_apply]

/-- **Example 5.14 (feasibility intersection)**: `ex513S1 ∩ ex513S2 = {(0, 1)}`. -/
theorem ex513S1_inter_ex513S2 : ex513S1 ∩ ex513S2 = {WithLp.toLp 2 ![0, 1]} := by
  ext p
  simp only [Set.mem_inter_iff, mem_ex513S1_iff, mem_ex513S2_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, _, _, hmul⟩
    rw [h1, mul_one] at hmul
    exact euclid2_ext hmul h1
  · rintro rfl; simp

/-- **Example 5.14 (local minima)**: the set of finite-value local minima of `f + δ_{S_2}` equals
`{(0, 1)} ∪ {(t, 0) | t > 0}`. -/
theorem ex513_localMin_eq :
    {w : EuclideanSpace ℝ (Fin 2) |
      minConvexObj ex513f (fun j ↦ VariationalAnalysis.charIndicator (ex513R j))
        (0 : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ) w ≠ ⊤ ∧
      IsLocalMin (minConvexObj ex513f (fun j ↦ VariationalAnalysis.charIndicator (ex513R j))
        (0 : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ)) w} =
      {WithLp.toLp 2 ![0, 1]} ∪ {w | ∃ t : ℝ, 0 < t ∧ w = WithLp.toLp 2 ![t, 0]} := by
  set V := minConvexObj ex513f (fun j ↦ VariationalAnalysis.charIndicator (ex513R j))
    (0 : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ)
  have hV_eq : ∀ p,
      V p = ((ex513f 0 p : ℝ) : EReal) + VariationalAnalysis.charIndicator ex513S2 p := fun p ↦ by
    simp only [V, minConvexObj_zero_h, iInf_charIndicator_eq, ex513S2_def, ciInf_unique,
      ex513f_apply]
  have hV_top : ∀ p, V p ≠ ⊤ ↔ p ∈ ex513S2 := fun p ↦ by
    rw [hV_eq p]; by_cases hp : p ∈ ex513S2
    · rw [VariationalAnalysis.charIndicator_of_mem hp, add_zero]
      exact iff_of_true (EReal.coe_ne_top _) hp
    · rw [VariationalAnalysis.charIndicator_of_notMem hp, EReal.coe_add_top]
      exact iff_of_false (not_not.2 rfl) hp
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hw_top, hw_min⟩
    have hw_S2 : w ∈ ex513S2 := (hV_top w).1 hw_top
    obtain ⟨hw0, hw1, hmul⟩ := mem_ex513S2_iff.1 hw_S2
    by_cases h01 : w = WithLp.toLp 2 ![0, 1]
    · exact Or.inl h01
    by_cases hpos : 0 < w 0
    · refine Or.inr ⟨w 0, hpos, ?_⟩
      have hw1_zero : w 1 = 0 := (mul_eq_zero.1 hmul).resolve_left hpos.ne'
      exact euclid2_ext rfl hw1_zero
    · exfalso
      have hw0_zero : w 0 = 0 := le_antisymm (not_lt.1 hpos) hw0
      have hw1_ne1 : w 1 ≠ 1 := fun h1 ↦ h01 (euclid2_ext hw0_zero h1)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 hw_min
      rcases lt_or_gt_of_ne hw1_ne1 with hlt | hgt
      · let s : ℝ := min (δ / 2) (1 - w 1)
        have hs_pos : 0 < s := lt_min (by positivity) (sub_pos.2 hlt)
        let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, w 1 + s]
        have hz_S2 : z ∈ ex513S2 :=
          mem_ex513S2_iff.2 ⟨le_rfl, by simp [z]; linarith, by simp [z]⟩
        have hz_dist : dist z w < δ := by
          have hsq : dist z w ^ 2 = s ^ 2 := by
            rw [euclid2_dist_sq, hw0_zero]; simp [z]
          have hd : dist z w = s := (sq_eq_sq₀ dist_nonneg hs_pos.le).1 hsq
          rw [hd]; exact (min_le_left _ _).trans_lt (by linarith)
        have hle := hδ hz_dist
        rw [hV_eq, hV_eq, VariationalAnalysis.charIndicator_of_mem hw_S2,
          VariationalAnalysis.charIndicator_of_mem hz_S2, add_zero, add_zero,
          EReal.coe_le_coe_iff, ex513f_apply, ex513f_apply] at hle
        have hz1 : z 1 = w 1 + s := by simp [z]
        rw [hz1] at hle
        have hs_le : s ≤ 1 - w 1 := min_le_right _ _
        nlinarith
      · let s : ℝ := min (δ / 2) (w 1 - 1)
        have hs_pos : 0 < s := lt_min (by positivity) (sub_pos.2 hgt)
        let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, w 1 - s]
        have hs_le : s ≤ w 1 - 1 := min_le_right _ _
        have hz_S2 : z ∈ ex513S2 :=
          mem_ex513S2_iff.2 ⟨le_rfl, by simp [z]; linarith, by simp [z]⟩
        have hz_dist : dist z w < δ := by
          have hsq : dist z w ^ 2 = s ^ 2 := by
            rw [euclid2_dist_sq, hw0_zero]; simp [z]
          have hd : dist z w = s := (sq_eq_sq₀ dist_nonneg hs_pos.le).1 hsq
          rw [hd]; exact (min_le_left _ _).trans_lt (by linarith)
        have hle := hδ hz_dist
        rw [hV_eq, hV_eq, VariationalAnalysis.charIndicator_of_mem hw_S2,
          VariationalAnalysis.charIndicator_of_mem hz_S2, add_zero, add_zero,
          EReal.coe_le_coe_iff, ex513f_apply, ex513f_apply] at hle
        have hz1 : z 1 = w 1 - s := by simp [z]
        rw [hz1] at hle
        nlinarith
  · rintro (rfl | ⟨t, ht_pos, rfl⟩)
    · refine ⟨(hV_top _).2 (mem_ex513S2_iff.2 (by simp)), Eventually.of_forall fun z ↦ ?_⟩
      rw [hV_eq, hV_eq, VariationalAnalysis.charIndicator_of_mem (mem_ex513S2_iff.2 (by simp)),
        add_zero, ex513f_apply]
      have h0 : ((1 / 2 * ((WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) 1 - 1) ^ 2 : ℝ) :
          EReal) = 0 := by simp
      rw [h0]
      exact add_nonneg (EReal.coe_nonneg.2 (by simp only [ex513f_apply]; positivity))
        (VariationalAnalysis.charIndicator_nonneg _ _)
    · have hw_S2 : WithLp.toLp 2 ![t, 0] ∈ ex513S2 := mem_ex513S2_iff.2 (by simp [ht_pos.le])
      refine ⟨(hV_top _).2 hw_S2, Metric.eventually_nhds_iff.2 ⟨t, ht_pos, fun z hz ↦ ?_⟩⟩
      rw [hV_eq, hV_eq, VariationalAnalysis.charIndicator_of_mem hw_S2, add_zero]
      by_cases hz_S2 : z ∈ ex513S2
      · rw [VariationalAnalysis.charIndicator_of_mem hz_S2, add_zero, EReal.coe_le_coe_iff,
          ex513f_apply, ex513f_apply]
        have hcoord : |z 0 - t| < t := by
          have h1 : |z 0 - t| = ‖(z - WithLp.toLp 2 ![t, 0]) 0‖ := by simp [Real.norm_eq_abs]
          rw [h1]
          exact (PiLp.norm_apply_le (z - WithLp.toLp 2 ![t, 0]) 0).trans_lt
            (by simpa [dist_eq_norm] using hz)
        have hz0_pos : 0 < z 0 := by linarith [(abs_lt.1 hcoord).1]
        have hz1_zero : z 1 = 0 := (mul_eq_zero.1 (mem_ex513S2_iff.1 hz_S2).2.2).resolve_left
          hz0_pos.ne'
        simp [hz1_zero]
      · rw [VariationalAnalysis.charIndicator_of_notMem hz_S2, EReal.coe_add_top]; exact le_top

private lemma ex513_psOp_eq_metricProjSet {lam : ℝ≥0} (hlam_pos : 0 < lam)
    (w : EuclideanSpace ℝ (Fin 2)) :
    psOp ex513f ex513gradf ex513R lam w =
      Metric.metricProjSet ex513S2 (w - (lam : ℝ) • ex513gradf 0 w) := by
  have hS2_ne : (⋃ j, ex513R j).Nonempty :=
    ⟨WithLp.toLp 2 ![0, 0], mem_ex513S2_iff.2 (by simp)⟩
  rw [psOp_eq_metricProjSet hS2_ne hlam_pos w, ← ex513S2_def]
  have hgrad : activeMinGrad ex513f ex513gradf w = {ex513gradf 0 w} := by
    ext v; simp only [mem_activeMinGrad_iff, Set.mem_singleton_iff, mem_activeMinLocus_iff]
    exact ⟨fun ⟨i, _, hv⟩ ↦ by rw [hv, Subsingleton.elim i 0],
      fun hv ↦ ⟨0, by simp, hv⟩⟩
  rw [hgrad, Set.biUnion_singleton]

/-- **Example 5.14 (fixed-point set)**: for `0 < lam ≤ 1`,
`fixedPoints (psOp ex513f ex513gradf ex513R lam) = {(0, 1)} ∪ {(t, 0) | lam ≤ t}`. -/
theorem ex513_fixedPoints_psOp_eq {lam : ℝ≥0} (hlam_pos : 0 < lam) (hlam_le : (lam : ℝ) ≤ 1) :
    SetValuedMap.fixedPoints (psOp ex513f ex513gradf ex513R lam) =
      {WithLp.toLp 2 ![0, 1]} ∪ {w | ∃ t : ℝ, (lam : ℝ) ≤ t ∧ w = WithLp.toLp 2 ![t, 0]} := by
  have hlam' : (0 : ℝ) < lam := NNReal.coe_pos.2 hlam_pos
  ext w
  simp only [mem_fixedPoints_iff, ex513_psOp_eq_metricProjSet hlam_pos, Set.mem_union,
    Set.mem_singleton_iff, Set.mem_ofPred_eq]
  set u : EuclideanSpace ℝ (Fin 2) := w - (lam : ℝ) • ex513gradf 0 w
  have hu0 : u 0 = w 0 := by simp [u]
  have hu1 : u 1 = w 1 - (lam : ℝ) * (w 1 - 1) := by simp [u]
  constructor
  · intro hw
    rw [Metric.mem_metricProjSet_iff] at hw
    obtain ⟨hw0, hw1, hmul⟩ := mem_ex513S2_iff.1 hw.1
    rcases mul_eq_zero.1 hmul with hw0' | hw1'
    · have hu_S2 : u ∈ ex513S2 := mem_ex513S2_iff.2
        ⟨by rw [hu0, hw0'], by rw [hu1]; nlinarith, by rw [hu0, hw0', zero_mul]⟩
      have hdist0 : dist u w = 0 :=
        le_antisymm ((hw.2 u hu_S2).trans_eq (dist_self u)) dist_nonneg
      have huw : u = w := dist_eq_zero.1 hdist0
      have h1 : w 1 - (lam : ℝ) * (w 1 - 1) = w 1 := by rw [← hu1, huw]
      have hw1_one : w 1 = 1 := by nlinarith
      exact Or.inl (euclid2_ext hw0' hw1_one)
    · refine Or.inr ⟨w 0, ?_, euclid2_ext rfl hw1'⟩
      let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, (lam : ℝ)]
      have hq_S2 : q ∈ ex513S2 := mem_ex513S2_iff.2 (by simp [q, lam.coe_nonneg])
      have hle := hw.2 q hq_S2
      have hsq : dist u w ^ 2 ≤ dist u q ^ 2 := by nlinarith [dist_nonneg (x := u) (y := w)]
      rw [euclid2_dist_sq, euclid2_dist_sq, hu0, hu1, hw1'] at hsq
      have hq0 : q 0 = 0 := by simp [q]
      have hq1 : q 1 = (lam : ℝ) := by simp [q]
      rw [hq0, hq1] at hsq
      have hsq' : (lam : ℝ) ^ 2 ≤ w 0 ^ 2 := by linarith
      exact (sq_le_sq₀ lam.coe_nonneg hw0).1 hsq'
  · rintro (rfl | ⟨t, ht_ge, rfl⟩)
    · have hu_eq : u = WithLp.toLp 2 ![0, 1] := euclid2_ext (by simp [hu0]) (by simp [hu1])
      rw [hu_eq]
      exact Metric.self_mem_metricProjSet (mem_ex513S2_iff.2 (by simp))
    · rw [Metric.mem_metricProjSet_iff]
      refine ⟨mem_ex513S2_iff.2 (by simp [hlam'.le.trans ht_ge]), fun q hq ↦ ?_⟩
      obtain ⟨hq0, hq1, hqmul⟩ := mem_ex513S2_iff.1 hq
      have hsq : dist u (WithLp.toLp 2 ![t, 0]) ^ 2 ≤ dist u q ^ 2 := by
        rw [euclid2_dist_sq, euclid2_dist_sq, hu0, hu1]
        change (t - t) ^ 2 + (0 - (lam : ℝ) * (0 - 1) - 0) ^ 2 ≤
          (t - q 0) ^ 2 + (0 - (lam : ℝ) * (0 - 1) - q 1) ^ 2
        rcases mul_eq_zero.1 hqmul with hq0' | hq1'
        · rw [hq0']; nlinarith [sq_nonneg ((lam : ℝ) - q 1)]
        · rw [hq1']; nlinarith [sq_nonneg (t - q 0)]
      exact (sq_le_sq₀ dist_nonneg dist_nonneg).1 hsq

private lemma ex513_isCriticalPoint_on_axis {t : ℝ} (ht : 0 ≤ t) :
    IsCriticalPoint ex513f (fun j ↦ VariationalAnalysis.charIndicator (ex513R j))
      (0 : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ) (WithLp.toLp 2 ![t, 0]) := by
  set w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, 0]
  have hf_eq : (fun z ↦ ((⨅ i, ex513f i z : ℝ) : EReal)) = fun z ↦ (ex513f 0 z : EReal) :=
    funext fun z ↦ by simp
  have hg_eq : (fun z ↦ ⨅ j, VariationalAnalysis.charIndicator (ex513R j) z) =
      VariationalAnalysis.charIndicator ex513S2 :=
    funext fun z ↦ by rw [iInf_charIndicator_eq, ex513S2_def]
  have hh_eq : (fun z ↦ ((⨆ m : Fin 1, (0 : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ) m z : ℝ) : EReal))
      = fun _ ↦ (0 : EReal) := funext fun _ ↦ by simp
  have hξf : innerSL ℝ (WithLp.toLp 2 ![0, -1]) ∈
      VariationalAnalysis.limitingSubdiff (fun z ↦ ((⨅ i, ex513f i z : ℝ) : EReal)) w := by
    rw [hf_eq]
    have hd := ex513_hasFDerivAt w
    have hgw : ex513gradf 0 w = WithLp.toLp 2 ![0, -1] := euclid2_ext (by simp) (by simp [w])
    rw [hgw] at hd
    exact VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff _ w
      (hasFDerivAt_mem_frechetSubdiff hd)
  have hξh : (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ∈
      VariationalAnalysis.limitingSubdiff
        (fun z ↦
          ((⨆ m : Fin 1, (0 : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ) m z : ℝ) : EReal)) w := by
    rw [hh_eq]
    exact VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin (by simp) (by simp)
      (Eventually.of_forall fun _ ↦ le_rfl)
  have hξg : innerSL ℝ (WithLp.toLp 2 ![0, 1]) ∈
      VariationalAnalysis.limitingSubdiff
        (fun z ↦ ⨅ j, VariationalAnalysis.charIndicator (ex513R j) z) w := by
    rw [hg_eq, VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone
      (mem_ex513S2_iff.2 (by simp [w, ht])), VariationalAnalysis.mem_limitingNormalCone_iff]
    let u : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ WithLp.toLp 2 ![t + 1 / ((n : ℝ) + 1), 0]
    refine ⟨u, fun _ ↦ innerSL ℝ (WithLp.toLp 2 ![0, 1]), fun n ↦ ?_, ?_, tendsto_const_nhds⟩
    · rw [VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos]
      have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      refine ⟨mem_ex513S2_iff.2
          ⟨by simp only [u, Matrix.cons_val_zero]; positivity,
            by simp [u], by simp [u]⟩,
        fun ε hε ↦ ⟨1 / ((n : ℝ) + 1), hn_pos, fun y hy hdist ↦ ?_⟩⟩
      have hcoord : |y 0 - (t + 1 / ((n : ℝ) + 1))| < 1 / ((n : ℝ) + 1) := by
        have h1 : |y 0 - (t + 1 / ((n : ℝ) + 1))| = ‖(y - u n) 0‖ := by
          simp [u, Real.norm_eq_abs]
        rw [h1]
        exact (PiLp.norm_apply_le (y - u n) 0).trans_lt hdist
      have hy0_pos : 0 < y 0 := by linarith [(abs_lt.1 hcoord).1]
      have hy1_zero : y 1 = 0 := (mul_eq_zero.1 (mem_ex513S2_iff.1 hy).2.2).resolve_left
        hy0_pos.ne'
      have hinner : innerSL ℝ (WithLp.toLp 2 ![0, 1]) (y - u n) = 0 := by
        simp only [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_two, star_trivial, PiLp.sub_apply]
        change (y 0 - u n 0) * 0 + (y 1 - u n 1) * 1 = 0
        have hu1 : u n 1 = 0 := by simp [u]
        rw [hy1_zero, hu1]; ring
      rw [hinner]
      exact mul_nonneg hε.le (norm_nonneg _)
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hsq : dist (u n) w ^ 2 = (1 / ((n : ℝ) + 1)) ^ 2 := by
        rw [euclid2_dist_sq]; simp [u, w]
      have hd : dist (u n) w = 1 / ((n : ℝ) + 1) :=
        (sq_eq_sq₀ dist_nonneg (by positivity)).1 hsq
      rw [hd, div_lt_iff₀ (by positivity)]
      have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
      have h1 : 1 < ε * (N : ℝ) := (div_lt_iff₀ hε).1 hN |>.trans_eq (mul_comm _ _)
      nlinarith
  refine isCriticalPoint_iff.2 ⟨_, hξf, _, hξg, _, hξh, ?_⟩
  rw [sub_zero, ← map_add (innerSL ℝ)]
  have hsum : (WithLp.toLp 2 ![0, -1] : EuclideanSpace ℝ (Fin 2)) + WithLp.toLp 2 ![0, 1] = 0 :=
    euclid2_ext (by simp) (by simp)
  rw [hsum, map_zero]

private lemma ex513_isCriticalPoint_zero_one :
    IsCriticalPoint ex513f (fun j ↦ VariationalAnalysis.charIndicator (ex513R j))
      (0 : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ) (WithLp.toLp 2 ![0, 1]) := by
  set w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hf_eq : (fun z ↦ ((⨅ i, ex513f i z : ℝ) : EReal)) = fun z ↦ (ex513f 0 z : EReal) :=
    funext fun z ↦ by simp
  have hg_eq : (fun z ↦ ⨅ j, VariationalAnalysis.charIndicator (ex513R j) z) =
      VariationalAnalysis.charIndicator ex513S2 :=
    funext fun z ↦ by rw [iInf_charIndicator_eq, ex513S2_def]
  have hh_eq : (fun z ↦ ((⨆ m : Fin 1, (0 : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ) m z : ℝ) : EReal))
      = fun _ ↦ (0 : EReal) := funext fun _ ↦ by simp
  have hξf : (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ∈
      VariationalAnalysis.limitingSubdiff (fun z ↦ ((⨅ i, ex513f i z : ℝ) : EReal)) w := by
    rw [hf_eq]
    have hd := ex513_hasFDerivAt w
    have hgw : ex513gradf 0 w = 0 := euclid2_ext (by simp) (by simp [w])
    rw [hgw, map_zero] at hd
    exact VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff _ w
      (hasFDerivAt_mem_frechetSubdiff hd)
  have hξg : (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ∈
      VariationalAnalysis.limitingSubdiff
        (fun z ↦ ⨅ j, VariationalAnalysis.charIndicator (ex513R j) z) w := by
    rw [hg_eq, VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone
      (mem_ex513S2_iff.2 (by simp [w]))]
    exact VariationalAnalysis.frechetNormalCone_subset_limitingNormalCone _ _
      (VariationalAnalysis.zero_mem_frechetNormalCone_iff.2 (mem_ex513S2_iff.2 (by simp [w])))
  have hξh : (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ∈
      VariationalAnalysis.limitingSubdiff
        (fun z ↦
          ((⨆ m : Fin 1, (0 : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ) m z : ℝ) : EReal)) w := by
    rw [hh_eq]
    exact VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin (by simp) (by simp)
      (Eventually.of_forall fun _ ↦ le_rfl)
  exact isCriticalPoint_iff.2 ⟨0, hξf, 0, hξg, 0, hξh, by simp⟩

/-- **Example 5.14 (local minima ⊆ critical points)**: `S^* ⊆ C^*`. -/
theorem ex513_localMin_subset_criticalPoints :
    {w : EuclideanSpace ℝ (Fin 2) |
      minConvexObj ex513f (fun j ↦ VariationalAnalysis.charIndicator (ex513R j))
        (0 : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ) w ≠ ⊤ ∧
      IsLocalMin (minConvexObj ex513f (fun j ↦ VariationalAnalysis.charIndicator (ex513R j))
        (0 : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ)) w} ⊆
      {w | IsCriticalPoint ex513f (fun j ↦ VariationalAnalysis.charIndicator (ex513R j))
        (0 : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ) w} := by
  rw [ex513_localMin_eq]
  rintro w (rfl | ⟨t, ht, rfl⟩)
  · exact ex513_isCriticalPoint_zero_one
  · exact ex513_isCriticalPoint_on_axis ht.le

/-- **Example 5.14 (strict inclusion `S_1 ∩ S_2 ⊂ Fix(T_PS^λ)`)**: for `0 < lam ≤ 1`,
`ex513S1 ∩ ex513S2 ⊂ fixedPoints (psOp ex513f ex513gradf ex513R lam)`. -/
theorem ex513_inter_ssubset_fixedPoints {lam : ℝ≥0} (hlam_pos : 0 < lam) (hlam_le : (lam : ℝ) ≤ 1) :
    ex513S1 ∩ ex513S2 ⊂ SetValuedMap.fixedPoints (psOp ex513f ex513gradf ex513R lam) := by
  rw [ex513S1_inter_ex513S2, ex513_fixedPoints_psOp_eq hlam_pos hlam_le, Set.ssubset_iff_subset_ne]
  refine ⟨Set.subset_union_left, fun heq ↦ ?_⟩
  have hmem : (WithLp.toLp 2 ![(lam : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈
      ({WithLp.toLp 2 ![0, 1]} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [heq]; exact Or.inr ⟨lam, le_rfl, rfl⟩
  rw [Set.mem_singleton_iff] at hmem
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hmem
  norm_num at h1

/-- **Example 5.14 (strict inclusion `Fix(T_PS^λ) ⊂ C^*`)**: for `0 < lam ≤ 1`,
`fixedPoints (psOp ex513f ex513gradf ex513R lam)` is strictly contained in the critical-point set,
witnessed by `(0, 0) ∈ C^* \ Fix(T_PS^λ)`. -/
theorem ex513_fixedPoints_ssubset_criticalPoints {lam : ℝ≥0} (hlam_pos : 0 < lam)
    (hlam_le : (lam : ℝ) ≤ 1) :
    SetValuedMap.fixedPoints (psOp ex513f ex513gradf ex513R lam) ⊂
      {w | IsCriticalPoint ex513f (fun j ↦ VariationalAnalysis.charIndicator (ex513R j))
        (0 : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ) w} := by
  have hlam' : (0 : ℝ) < lam := NNReal.coe_pos.2 hlam_pos
  rw [ex513_fixedPoints_psOp_eq hlam_pos hlam_le, Set.ssubset_iff_subset_ne]
  refine ⟨?_, fun heq ↦ ?_⟩
  · rintro w (rfl | ⟨t, ht, rfl⟩)
    · exact ex513_isCriticalPoint_zero_one
    · exact ex513_isCriticalPoint_on_axis (hlam'.le.trans ht)
  · have h0_crit : WithLp.toLp 2 ![0, 0] ∈
        {w | IsCriticalPoint ex513f (fun j ↦ VariationalAnalysis.charIndicator (ex513R j))
          (0 : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ) w} := ex513_isCriticalPoint_on_axis le_rfl
    rw [← heq] at h0_crit
    rcases h0_crit with h01 | ⟨t, ht, h0t⟩
    · have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h01; norm_num at h1
    · have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h0t
      simp only [Matrix.cons_val_zero] at h0; linarith

/-- **Example 5.14 (step-size monotonicity)**: for `0 < lam' ≤ lam ≤ 1`,
`fixedPoints (psOp ... lam) ⊆ fixedPoints (psOp ... lam')`. -/
theorem ex513_fixedPoints_antitone {lam lam' : ℝ≥0} (hlam'_pos : 0 < lam')
    (hle : (lam' : ℝ) ≤ (lam : ℝ)) (hlam_le : (lam : ℝ) ≤ 1) :
    SetValuedMap.fixedPoints (psOp ex513f ex513gradf ex513R lam) ⊆
      SetValuedMap.fixedPoints (psOp ex513f ex513gradf ex513R lam') := by
  have hlam_pos : 0 < lam := NNReal.coe_pos.1 ((NNReal.coe_pos.2 hlam'_pos).trans_le hle)
  rw [ex513_fixedPoints_psOp_eq hlam_pos hlam_le,
    ex513_fixedPoints_psOp_eq hlam'_pos (hle.trans hlam_le)]
  rintro w (rfl | ⟨t, ht, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨t, hle.trans ht, rfl⟩

/-- **Example 5.14 (strict-step single-valuedness)**: for `0 < lam' < lam ≤ 1`, every fixed point
`w ∈ fixedPoints (psOp ... lam)` satisfies `psOp ex513f ex513gradf ex513R lam' w = {w}`. -/
theorem ex513_psOp_eq_singleton_of_lt {lam lam' : ℝ≥0} (hlam'_pos : 0 < lam')
    (hlt : (lam' : ℝ) < (lam : ℝ)) (hlam_le : (lam : ℝ) ≤ 1) {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ SetValuedMap.fixedPoints (psOp ex513f ex513gradf ex513R lam)) :
    psOp ex513f ex513gradf ex513R lam' w = {w} := by
  have hlam_pos : 0 < lam := NNReal.coe_pos.1 ((NNReal.coe_pos.2 hlam'_pos).trans hlt)
  rw [ex513_fixedPoints_psOp_eq hlam_pos hlam_le] at hw
  rw [ex513_psOp_eq_metricProjSet hlam'_pos]
  rcases hw with rfl | ⟨t, ht, rfl⟩
  · have hu : WithLp.toLp 2 ![0, 1] - (lam' : ℝ) • ex513gradf 0 (WithLp.toLp 2 ![0, 1]) =
        WithLp.toLp 2 ![0, 1] := euclid2_ext (by simp) (by simp)
    rw [hu]
    exact Metric.metricProjSet_eq_singleton_of_mem (mem_ex513S2_iff.2 (by simp))
  · set u' : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![t, 0] - (lam' : ℝ) • ex513gradf 0 (WithLp.toLp 2 ![t, 0])
    have hu'0 : u' 0 = t := by simp [u']
    have hu'1 : u' 1 = (lam' : ℝ) := by simp [u']
    have hw_mem : WithLp.toLp 2 ![t, 0] ∈ Metric.metricProjSet ex513S2 u' := by
      have hmem_lam : WithLp.toLp 2 ![t, 0] ∈
          SetValuedMap.fixedPoints (psOp ex513f ex513gradf ex513R lam) := by
        rw [ex513_fixedPoints_psOp_eq hlam_pos hlam_le]
        exact Or.inr ⟨t, ht, rfl⟩
      have hfix := ex513_fixedPoints_antitone hlam'_pos hlt.le hlam_le hmem_lam
      simpa only [mem_fixedPoints_iff, ex513_psOp_eq_metricProjSet hlam'_pos] using hfix
    refine Set.eq_singleton_iff_unique_mem.2 ⟨hw_mem, fun q hq ↦ ?_⟩
    obtain ⟨hq_S2, hq_le⟩ := Metric.mem_metricProjSet_iff.1 hq
    obtain ⟨hq0, hq1, hqmul⟩ := mem_ex513S2_iff.1 hq_S2
    have hle := hq_le (WithLp.toLp 2 ![t, 0]) (mem_ex513S2_iff.2 (by simp [(NNReal.coe_pos.2
      hlam_pos).le.trans ht]))
    have hsq : dist u' q ^ 2 ≤ dist u' (WithLp.toLp 2 ![t, 0]) ^ 2 := by
      nlinarith [dist_nonneg (x := u') (y := q)]
    rw [euclid2_dist_sq, euclid2_dist_sq, hu'0, hu'1] at hsq
    change (t - q 0) ^ 2 + ((lam' : ℝ) - q 1) ^ 2 ≤ (t - t) ^ 2 + ((lam' : ℝ) - 0) ^ 2 at hsq
    rcases mul_eq_zero.1 hqmul with hq0' | hq1'
    · rw [hq0'] at hsq
      exfalso; nlinarith [sq_nonneg ((lam' : ℝ) - q 1), NNReal.coe_pos.2 hlam'_pos]
    · rw [hq1'] at hsq
      have hqt : q 0 = t := by nlinarith [sq_nonneg (t - q 0)]
      exact euclid2_ext hqt hq1'

end Example513

end Papers.arxiv_2202_10052

end
