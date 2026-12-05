/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matúš Benko, Helmut Gfrerer, Jane J. Ye,
   Jin Zhang, Jinchuan Zhou, "Second-Order Optimality Conditions for General Nonconvex
   Optimization Problems and Variational Analysis of Disjunctive Systems", arXiv:2203.10015,
   https://arxiv.org/abs/2203.10015, DOI: https://doi.org/10.1137/22m1484742. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10015.DisjunctiveSystems

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Disjunctive Nondegeneracy, Weak Duality, and Convex/Generalized Formulas

Formalizes Remark 5.2, the weak duality identity, Corollary 5.3, Proposition 5.4, Corollary 5.5,
Remark 5.6, the inline inclusion at l. 1512, and Corollary 5.7 of Section 5 of
`main.tex` (`arXiv:2203.10015`, continuing
`Papers.arxiv_2203_10015.DisjunctiveSystems`):

1. **Remark 5.2 and Weak duality**: polyhedral `dirProximalNormalCone D z w =`
   `innerFrechetNormalCone (posTangentConeAt D z) w`, support-function characterization of
   `secondOrderTangentSet D z w`, and weak duality between `secondSubderiv` and `disjSMultipliers`.
2. **Corollary 5.3**: exact second subderivative formula and multiplier
   attainment for convex polyhedral `D` under `HasMSCQ`, in both `HasDirMSCQWith` and
   `dirSubregModulus` forms.
3. **Proposition 5.4 and Corollary 5.5**: under generalized
   directional nondegeneracy Eq. (56), multiplier-pair constancy
   Eq. (57), existence of `p₀` with `DG p₀ + D2G u u ∈ L(K_D)` Eq. (58), translated-cone
   representation `T²_Γ(xBar; u) = p₀ + K_{xBar; u}` Eq. (59), and exact evaluation Eqs.
   (60)–(61) (–).
4. **Remark 5.6, inline inclusion l. 1512, and Corollary 5.7**:
   coincidence `d² δ_Γ = -σ = -σ̂` on `dom σ ⊆ dom σ̂`, domain inclusion
   `N_{K_{xBar; u}}(0) ⊆ {xStar | (disjMMultipliers G D xBar u xStar).Nonempty}`, full
   singleton-multiplier characterization under directional nondegeneracy Eq. (37), and concrete
   `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

All declarations below are in `namespace Papers.arxiv_2203_10015`:

- `dirProximalNormalCone_of_isPolyhedralSet_eq_innerFrechet_posTangentConeAt`,
  `supportFun_secondOrderTangentSet_of_isPolyhedralSet`,
  `secondSubderiv_charIndicator_disjunctive_weak_duality`,
  `secondSubderiv_charIndicator_disjunctive_convex_eq_of_hasDirMSCQWith`,
  `secondSubderiv_charIndicator_disjunctive_convex_eq_dirSubregModulus`.
- `disjunctive_secondOrder_eq_of_genDirectionalNondegeneracy`,
  `disjunctive_secondSubderiv_and_lowerGenSupportFun_of_genNondegen`,
  `secondSubderiv_eq_neg_lowerGenSupportFun_of_genDirectionalNondegeneracy`,
  `innerLimitingNormalCone_kerTangent_subset_nonempty_disjMMultipliers`,
  `disjunctive_secondOrder_of_directionalNondegeneracy`.
- `disjunctive_coordAxesSet_quad_witness`, `disjunctive_nonunique_multiplier_witness`.

## Source correspondence

Anchored to `main.tex` (Section 5, lines 1325–1569):
Remark 5.2, Weak duality (lines 1338–1371), Corollary 5.3,
Proposition 5.4,
Corollary 5.5, Remark 5.6, inline inclusion l. 1512, and
Corollary 5.7.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology Pointwise InnerProductSpace

namespace Papers.arxiv_2203_10015
open VariationalAnalysis

private lemma inv_nat_pos' (k : ℕ) : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity

private lemma tendsto_inv_nat' : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-! ### Remark 5.2, Weak Duality, and Corollary 5.3 -/

section RemarkWeakDualityConvex

/-- Polyhedral directional proximal normal cone equality: for a polyhedral set `D` in finite
dimension and `z ∈ D`, `dirProximalNormalCone D z w = innerFrechetNormalCone (posTangentConeAt D
z) w` for all `w`. -/
theorem dirProximalNormalCone_of_isPolyhedralSet_eq_innerFrechet_posTangentConeAt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {D : Set H} (hD : IsPolyhedralSet D) {z : H} (hz : z ∈ D) (w : H) :
    dirProximalNormalCone D z w = innerFrechetNormalCone (posTangentConeAt D z) w := by
  by_cases hw : w ∈ posTangentConeAt D z
  · have hsub : HasDirMSCQ (id : H → H) D z w :=
      ⟨1, zero_lt_one, hz, 1, zero_lt_one, 1, zero_lt_one, fun x _ ↦ by simp⟩
    have hid : ContDiffAt ℝ 2 (id : H → H) z := contDiff_id.contDiffAt
    have hlin : w ∈ disjLinCone (id : H → H) D z := by
      rw [mem_disjLinCone_iff, fderiv_id]; exact hw
    simpa using (setOf_supportFun_secondOrderTangentSet_disjunctive_ne_bot_ne_top
      hD hlin hsub hid).2
  · rw [dirProximalNormalCone_of_notMem_posTangentConeAt hw,
      Set.eq_empty_of_forall_notMem fun _ h ↦ hw (mem_innerFrechetNormalCone_iff.mp h).1]

/-- Support-function evaluation of `secondOrderTangentSet D z w` for polyhedral `D`, `z ∈ D`,
and `w ∈ posTangentConeAt D z`. -/
theorem supportFun_secondOrderTangentSet_of_isPolyhedralSet {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {D : Set H} (hD : IsPolyhedralSet D) {z w : H} (hz : z ∈ D)
    (hw : w ∈ posTangentConeAt D z) (yStar : H) :
    supportFun (innerₗ H) (secondOrderTangentSet D z w) yStar =
      by classical exact if yStar ∈ innerFrechetNormalCone (posTangentConeAt D z) w then
        (0 : EReal) else ⊤ := by
  classical
  rw [secondOrderTangentSet_of_isPolyhedralSet hD hz w]
  split_ifs with hy_mem
  · have hy : ∀ v ∈ posTangentConeAt (posTangentConeAt D z) w, ⟪yStar, v⟫_ℝ ≤ 0 := by
      rw [innerFrechetNormalCone_eq_polarCone_posTangentConeAt hw, Metric.mem_polarCone_iff]
        at hy_mem
      exact hy_mem
    refine le_antisymm ((supportFun_le_iff _).mpr fun v hv ↦ ?_) ?_
    · rw [innerₗ_apply_apply, real_inner_comm, EReal.coe_nonpos]; exact hy v hv
    · simpa using le_supportFun (innerₗ H) (zero_mem_posTangentConeAt_of_mem hw) yStar
  · rw [innerFrechetNormalCone_eq_polarCone_posTangentConeAt hw, Metric.mem_polarCone_iff] at hy_mem
    push Not at hy_mem; obtain ⟨v, hv_mem, hv_pos⟩ := hy_mem
    rw [eq_top_iff, ← EReal.ge_of_forall_gt_iff_ge]; intro r _
    let c : ℝ := max 1 ((r + 1) / ⟪yStar, v⟫_ℝ)
    have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hle := le_supportFun (innerₗ H) (smul_mem_posTangentConeAt hv_mem hc_pos.le) yStar
    have hmul : r + 1 ≤ c * ⟪yStar, v⟫_ℝ := (div_le_iff₀ hv_pos).mp (le_max_right _ _)
    rw [innerₗ_apply_apply, real_inner_comm, real_inner_smul_right] at hle
    exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans hle

/-- Disjunctive indicator second-subderivative weak duality identity: under `HasDirMSCQ G D xBar u`,
`ContDiffAt ℝ 2 G xBar`, and `⟪xStar, u⟫_ℝ = 0`, expresses
`secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u` as a primal minimization problem, equates
the dual problem to `⨆ yStar ∈ disjSMultipliers G D xBar u xStar, (⟪yStar, D2G u u⟫_ℝ : EReal)`,
and proves weak duality `dual ≤ primal`. -/
theorem secondSubderiv_charIndicator_disjunctive_weak_duality {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {G : H₁ → H₂} {D : Set H₂} (hD : IsPolyhedralSet D) {xBar u xStar : H₁}
    (hu : u ∈ disjLinCone G D xBar) (hsub : HasDirMSCQ G D xBar u) (hg : ContDiffAt ℝ 2 G xBar)
    (hxStar : ⟪xStar, u⟫_ℝ = 0) :
    let DG := fderiv ℝ G xBar
    let D2G := fderiv ℝ (fderiv ℝ G) xBar
    secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u =
        ⨅ p : H₁, (⟪p, -xStar⟫_ℝ : EReal) +
          charIndicator (secondOrderTangentSet D (G xBar) (DG u)) (DG p + D2G u u) ∧
      (⨆ yStar : H₂,
        (⨅ p : H₁, ((⟪p, -xStar⟫_ℝ + ⟪yStar, DG p + D2G u u⟫_ℝ : ℝ) : EReal)) -
          supportFun (innerₗ H₂) (secondOrderTangentSet D (G xBar) (DG u)) yStar) =
        ⨆ yStar ∈ disjSMultipliers G D xBar u xStar, (⟪yStar, D2G u u⟫_ℝ : EReal) ∧
      ⨆ yStar ∈ disjSMultipliers G D xBar u xStar, (⟪yStar, D2G u u⟫_ℝ : EReal) ≤
        secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u := by
  intro DG D2G
  have hprimal : secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u =
      ⨅ p : H₁, (⟪p, -xStar⟫_ℝ : EReal) +
        charIndicator (secondOrderTangentSet D (G xBar) (DG u)) (DG p + D2G u u) := by
    rw [secondSubderiv_charIndicator_disjunctive_eq_neg_supportFun hD hu hsub hg hxStar,
      supportFun_apply, secondOrderTangentSet_preimage_eq_of_contDiffAt_two hsub hg]
    refine le_antisymm (le_iInf fun p ↦ ?_) ?_
    · by_cases hp : DG p + D2G u u ∈ secondOrderTangentSet D (G xBar) (DG u)
      · rw [charIndicator_of_mem hp, add_zero, EReal.neg_le, inner_neg_right, EReal.coe_neg,
          neg_neg]
        exact le_biSup (fun q ↦ (innerₗ H₁ q xStar : EReal)) hp
      · rw [charIndicator_of_notMem hp, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
    · rw [EReal.le_neg]; refine iSup₂_le fun p hp ↦ ?_; rw [EReal.le_neg]
      have hp' : DG p + D2G u u ∈ secondOrderTangentSet D (G xBar) (DG u) := hp
      refine (iInf_le _ p).trans_eq ?_
      rw [charIndicator_of_mem hp', add_zero, innerₗ_apply_apply, inner_neg_right, EReal.coe_neg]
  have hdual_eq : (⨆ yStar : H₂,
      (⨅ p : H₁, ((⟪p, -xStar⟫_ℝ + ⟪yStar, DG p + D2G u u⟫_ℝ : ℝ) : EReal)) -
        supportFun (innerₗ H₂) (secondOrderTangentSet D (G xBar) (DG u)) yStar) =
      ⨆ yStar ∈ disjSMultipliers G D xBar u xStar, (⟪yStar, D2G u u⟫_ℝ : EReal) := by
    classical
    refine le_antisymm (iSup_le fun yStar ↦ ?_) (iSup₂_le fun yStar hyStar ↦ ?_)
    · by_cases hy_fr : yStar ∈ innerFrechetNormalCone (posTangentConeAt D (G xBar)) (DG u)
      · have hsup0 :
            supportFun (innerₗ H₂) (secondOrderTangentSet D (G xBar) (DG u)) yStar = 0 := by
          have h1 := supportFun_secondOrderTangentSet_of_isPolyhedralSet hD hsub.mem_preimage
            ((mem_disjLinCone_iff).mp hu) yStar
          rw [h1]; split_ifs with h
          · rfl
          · exact absurd hy_fr h
        rw [hsup0, sub_zero]
        by_cases hadj : xStar = DG.adjoint yStar
        · refine le_trans ?_ (le_biSup (fun y ↦ (⟪y, D2G u u⟫_ℝ : EReal))
            (mem_disjSMultipliers_iff.mpr ⟨hy_fr, hadj⟩))
          exact (iInf_le _ (0 : H₁)).trans_eq (by simp)
        · let v : H₁ := DG.adjoint yStar - xStar
          have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hadj))
          have hbot :
              (⨅ p : H₁, ((⟪p, -xStar⟫_ℝ + ⟪yStar, DG p + D2G u u⟫_ℝ : ℝ) : EReal)) = ⊥ := by
            refine (EReal.eq_bot_iff_forall_lt _).mpr fun M ↦ ?_
            let c : ℝ := (⟪yStar, D2G u u⟫_ℝ - (M - 1)) / ‖v‖ ^ 2
            refine (iInf_le _ ((-c) • v)).trans_lt (EReal.coe_lt_coe_iff.mpr ?_)
            have hv_sq : ⟪v, DG.adjoint yStar⟫_ℝ - ⟪v, xStar⟫_ℝ = ‖v‖ ^ 2 := by
              rw [← inner_sub_right, ← real_inner_self_eq_norm_sq]
            have h_adj_comm : ⟪DG.adjoint yStar, v⟫_ℝ = ⟪v, DG.adjoint yStar⟫_ℝ :=
              real_inner_comm _ _
            have hlin : ⟪(-c) • v, -xStar⟫_ℝ + ⟪yStar, DG ((-c) • v) + D2G u u⟫_ℝ =
                (-c) * ‖v‖ ^ 2 + ⟪yStar, D2G u u⟫_ℝ := by
              rw [inner_add_right, inner_neg_right, map_smul, real_inner_smul_left,
                real_inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left, h_adj_comm]
              calc -(-c * ⟪v, xStar⟫_ℝ) + (-c * ⟪v, DG.adjoint yStar⟫_ℝ + ⟪yStar, D2G u u⟫_ℝ)
                  = -c * (⟪v, DG.adjoint yStar⟫_ℝ - ⟪v, xStar⟫_ℝ) + ⟪yStar, D2G u u⟫_ℝ := by ring
                _ = -c * ‖v‖ ^ 2 + ⟪yStar, D2G u u⟫_ℝ := by rw [hv_sq]
                _ = (-c) * ‖v‖ ^ 2 + ⟪yStar, D2G u u⟫_ℝ := by ring
            have hdiv : c * ‖v‖ ^ 2 = ⟪yStar, D2G u u⟫_ℝ - (M - 1) := by
              dsimp [c]; field_simp [hv0]
            linarith
          rw [hbot]; exact bot_le
      · have hsup_top :
            supportFun (innerₗ H₂) (secondOrderTangentSet D (G xBar) (DG u)) yStar = ⊤ := by
          have h1 := supportFun_secondOrderTangentSet_of_isPolyhedralSet hD hsub.mem_preimage
            ((mem_disjLinCone_iff).mp hu) yStar
          rw [h1]; split_ifs with h
          · exact absurd h hy_fr
          · rfl
        rw [hsup_top, EReal.sub_top]; exact bot_le
    · obtain ⟨hy_fr, hadj⟩ := mem_disjSMultipliers_iff.mp hyStar
      refine le_trans ?_ (le_iSup _ yStar)
      have hsup0 : supportFun (innerₗ H₂) (secondOrderTangentSet D (G xBar) (DG u)) yStar = 0 := by
        have h1 := supportFun_secondOrderTangentSet_of_isPolyhedralSet hD hsub.mem_preimage
          ((mem_disjLinCone_iff).mp hu) yStar
        rw [h1]; split_ifs; rfl
      rw [hsup0, sub_zero]
      refine le_iInf fun p ↦ ?_
      have heq : ⟪p, -xStar⟫_ℝ + ⟪yStar, DG p + D2G u u⟫_ℝ = ⟪yStar, D2G u u⟫_ℝ := by
        rw [inner_add_right, inner_neg_right, ← ContinuousLinearMap.adjoint_inner_left, ← hadj,
          real_inner_comm p xStar]; ring
      rw [heq]
  have hweak : ⨆ yStar ∈ disjSMultipliers G D xBar u xStar, (⟪yStar, D2G u u⟫_ℝ : EReal) ≤
      secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u := by
    rw [hprimal]
    refine iSup₂_le fun yStar hyStar ↦ le_iInf fun p ↦ ?_
    obtain ⟨hy_fr, hadj⟩ := mem_disjSMultipliers_iff.mp hyStar
    by_cases hp : DG p + D2G u u ∈ secondOrderTangentSet D (G xBar) (DG u)
    · rw [charIndicator_of_mem hp, add_zero]
      rw [secondOrderTangentSet_of_isPolyhedralSet hD hsub.mem_preimage (DG u)] at hp
      have hy_pol : yStar ∈ Metric.polarCone
          (posTangentConeAt (posTangentConeAt D (G xBar)) (DG u)) := by
        rwa [← innerFrechetNormalCone_eq_polarCone_posTangentConeAt ((mem_disjLinCone_iff).mp hu)]
      have hle0 := Metric.mem_polarCone_iff.mp hy_pol _ hp
      rw [inner_add_right, ← ContinuousLinearMap.adjoint_inner_left, ← hadj,
        real_inner_comm p xStar] at hle0
      rw [inner_neg_right, EReal.coe_le_coe_iff]; linarith
    · rw [charIndicator_of_notMem hp, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
  exact ⟨hprimal, hdual_eq, hweak⟩

private lemma convex_polyhedral_normal_and_K {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {G : H₁ → H₂} {D : Set H₂} (hD : TauCeti.IsConvexPolyhedron D) {xBar xStar : H₁}
    (hsub : HasMSCQ G D xBar) (hg : ContDiffAt ℝ 2 G xBar)
    (hxStar : xStar ∈ innerLimitingNormalCone (G ⁻¹' D) xBar) :
    let DG := fderiv ℝ G xBar
    let Y := {yStar ∈ innerLimitingNormalCone D (G xBar) | xStar = DG.adjoint yStar}
    (∀ u ∈ {u : H₁ | ⟪xStar, u⟫_ℝ = 0 ∧ DG u ∈ posTangentConeAt D (G xBar)},
        disjSMultipliers G D xBar u xStar = Y ∧ disjMMultipliers G D xBar u xStar = Y) ∧
      xStar ∈ innerProximalNormalCone (G ⁻¹' D) xBar ∧
      xStar ∈ innerFrechetNormalCone (G ⁻¹' D) xBar := by
  intro DG Y
  have hD_poly : IsPolyhedralSet D := isPolyhedralSet_of_isConvexPolyhedron hD
  have hx : xBar ∈ G ⁻¹' D := hsub.mem_preimage
  have hg1 : ContDiffAt ℝ 1 G xBar := hg.of_le one_le_two
  have hg_fd : HasFDerivAt G DG xBar := (hg.differentiableAt (by norm_num)).hasFDerivAt
  obtain ⟨κ, hsub_with⟩ := hsub
  have hlim_sub : innerLimitingNormalCone (G ⁻¹' D) xBar ⊆
      DG.adjoint '' innerLimitingNormalCone D (G xBar) := by
    rw [← dirLimitingNormalCone_disjunctive_zero_eq_innerLimitingNormalCone hD.isClosed hg1]
    have h1 := hsub_with.dirLimitingNormalCone_preimage_subset hD.isClosed hg1
    rwa [map_zero, dirLimitingNormalCone_zero_eq_innerLimitingNormalCone hD.isClosed] at h1
  have hfr_sub : DG.adjoint '' innerLimitingNormalCone D (G xBar) ⊆
      innerFrechetNormalCone (G ⁻¹' D) xBar := by
    rintro _ ⟨yStar, hyStar, rfl⟩
    rw [mem_innerLimitingNormalCone_iff,
      limitingNormalCone_eq_frechetNormalCone_of_convex hD.convex hx,
      ← mem_innerFrechetNormalCone_iff] at hyStar
    exact adjoint_mem_innerFrechetNormalCone_preimage hg_fd hyStar
  have hxStar_fr : xStar ∈ innerFrechetNormalCone (G ⁻¹' D) xBar := hfr_sub (hlim_sub hxStar)
  have hxStar_prox : xStar ∈ innerProximalNormalCone (G ⁻¹' D) xBar := by
    have h0_lin : (0 : H₁) ∈ disjLinCone G D xBar := by
      rw [mem_disjLinCone_iff, map_zero]; exact zero_mem_posTangentConeAt_of_mem hx
    have hprox_eq : innerProximalNormalCone (G ⁻¹' D) xBar =
        innerFrechetNormalCone (posTangentConeAt (G ⁻¹' D) xBar) 0 := by
      rw [← dirProximalNormalCone_zero]
      exact (setOf_supportFun_secondOrderTangentSet_disjunctive_ne_bot_ne_top hD_poly
        h0_lin ⟨κ, hsub_with⟩ hg).2
    rw [hprox_eq, innerFrechetNormalCone_posTangentConeAt_zero hx]; exact hxStar_fr
  refine ⟨fun u ⟨hxu, hDu⟩ ↦ ?_, hxStar_prox, hxStar_fr⟩
  have hmk : ∀ A : Set H₂, A = innerLimitingNormalCone D (G xBar) ∩ {yStar | ⟪yStar, DG u⟫_ℝ = 0} →
      {yStar ∈ A | xStar = DG.adjoint yStar} = Y := fun A hA ↦ by
    rw [hA]; ext yStar; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Y]
    refine ⟨fun ⟨⟨hy, _⟩, hadj⟩ ↦ ⟨hy, hadj⟩, fun ⟨hy, hadj⟩ ↦ ⟨⟨hy, ?_⟩, hadj⟩⟩
    rw [← ContinuousLinearMap.adjoint_inner_left, ← hadj, hxu]
  exact ⟨by
      rw [disjSMultipliers_def]
      exact hmk (innerFrechetNormalCone (posTangentConeAt D (G xBar)) (DG u))
        (innerFrechetNormalCone_posTangentConeAt_eq_of_convex hD.convex hx hDu), by
      rw [disjMMultipliers_def]
      exact hmk (innerLimitingNormalCone (posTangentConeAt D (G xBar)) (DG u))
        (innerLimitingNormalCone_posTangentConeAt_eq_of_convex hD.convex hx hDu)⟩

private lemma convex_polyhedral_outside_K {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {G : H₁ → H₂} {D : Set H₂} {xBar xStar u : H₁}
    (hsub : HasMSCQ G D xBar) (hg : ContDiffAt ℝ 2 G xBar)
    (hxStar_fr : xStar ∈ innerFrechetNormalCone (G ⁻¹' D) xBar)
    (hu_not : u ∉ {u : H₁ | ⟪xStar, u⟫_ℝ = 0 ∧ fderiv ℝ G xBar u ∈ posTangentConeAt D (G xBar)}) :
    secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u = ⊤ := by
  have hg_fd : HasFDerivAt G (fderiv ℝ G xBar) xBar :=
    (hg.differentiableAt (by norm_num)).hasFDerivAt
  refine secondSubderiv_charIndicator_eq_top_of_notMem hsub.mem_preimage ?_
  by_cases hu_tan : u ∈ posTangentConeAt (G ⁻¹' D) xBar
  · right
    have hDu := ((hsub.hasDirMSCQ u).mem_posTangentConeAt_preimage_iff hg_fd).mp hu_tan
    have hne0 : ⟪xStar, u⟫_ℝ ≠ 0 := fun h0 ↦ hu_not ⟨h0, hDu⟩
    have hle0 := Metric.mem_polarCone_iff.mp
      (innerFrechetNormalCone_subset_polarCone_posTangentConeAt _ _ hxStar_fr) u hu_tan
    exact lt_of_le_of_ne hle0 hne0
  · exact Or.inl hu_tan

private lemma convex_polyhedral_iSup_eq_of_attained {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {G : H₁ → H₂} {D : Set H₂} {xBar xStar : H₁} {κ : ℝ}
    (hsub : HasMSCQ G D xBar) (hg : ContDiffAt ℝ 2 G xBar)
    (hxStar_fr : xStar ∈ innerFrechetNormalCone (G ⁻¹' D) xBar)
    (hY_ne : ({yStar ∈ innerLimitingNormalCone D (G xBar) |
      xStar = (fderiv ℝ G xBar).adjoint yStar} ∩ Metric.closedBall 0 (κ * ‖xStar‖)).Nonempty)
    (hK_att : ∀ u ∈ {u : H₁ | ⟪xStar, u⟫_ℝ = 0 ∧ fderiv ℝ G xBar u ∈ posTangentConeAt D (G xBar)},
      ∃ yStar ∈ {yStar ∈ innerLimitingNormalCone D (G xBar) |
        xStar = (fderiv ℝ G xBar).adjoint yStar}, ‖yStar‖ ≤ κ * ‖xStar‖ ∧
        IsMaxOn (fun y ↦ ⟪y, fderiv ℝ (fderiv ℝ G) xBar u u⟫_ℝ)
          {yStar ∈ innerLimitingNormalCone D (G xBar) | xStar = (fderiv ℝ G xBar).adjoint yStar}
          yStar ∧
        secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u =
          (⟪yStar, fderiv ℝ (fderiv ℝ G) xBar u u⟫_ℝ : EReal)) :
    let DG := fderiv ℝ G xBar
    let D2G := fderiv ℝ (fderiv ℝ G) xBar
    let K := {u : H₁ | ⟪xStar, u⟫_ℝ = 0 ∧ DG u ∈ posTangentConeAt D (G xBar)}
    let Y := {yStar ∈ innerLimitingNormalCone D (G xBar) | xStar = DG.adjoint yStar}
    (∀ u : H₁, secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u =
        charIndicator K u + ⨆ yStar ∈ Y, (⟪yStar, D2G u u⟫_ℝ : EReal)) ∧
      (∀ u : H₁, secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u =
        charIndicator K u +
          ⨆ yStar ∈ Y ∩ Metric.closedBall 0 (κ * ‖xStar‖), (⟪yStar, D2G u u⟫_ℝ : EReal)) := by
  intro DG D2G K Y
  refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
  · by_cases huK : u ∈ K
    · obtain ⟨yStar, hyStar_Y, _, hmax, hval⟩ := hK_att u huK
      have hsup : (⨆ y ∈ Y, (⟪y, D2G u u⟫_ℝ : EReal)) = (⟪yStar, D2G u u⟫_ℝ : EReal) :=
        le_antisymm (iSup₂_le fun y hy ↦ EReal.coe_le_coe_iff.mpr (hmax hy))
          (le_biSup (fun y ↦ (⟪y, D2G u u⟫_ℝ : EReal)) hyStar_Y)
      rw [charIndicator_of_mem huK, zero_add, hsup, hval]
    · obtain ⟨y₀, hy₀⟩ := hY_ne
      have hne_bot : (⨆ yStar ∈ Y, (⟪yStar, D2G u u⟫_ℝ : EReal)) ≠ ⊥ := fun hbot ↦
        EReal.coe_ne_bot _
          (le_bot_iff.mp (hbot ▸ le_biSup (fun y ↦ (⟪y, D2G u u⟫_ℝ : EReal)) hy₀.1))
      rw [convex_polyhedral_outside_K hsub hg hxStar_fr huK,
        charIndicator_of_notMem huK, EReal.top_add_of_ne_bot hne_bot]
  · by_cases huK : u ∈ K
    · obtain ⟨yStar, hyStar_Y, hyStar_norm, hmax, hval⟩ := hK_att u huK
      have hyStar_K : yStar ∈ Y ∩ Metric.closedBall 0 (κ * ‖xStar‖) :=
        ⟨hyStar_Y, by simpa [Metric.mem_closedBall, dist_zero_right]⟩
      have hsup : (⨆ y ∈ Y ∩ Metric.closedBall 0 (κ * ‖xStar‖), (⟪y, D2G u u⟫_ℝ : EReal)) =
          (⟪yStar, D2G u u⟫_ℝ : EReal) :=
        le_antisymm (iSup₂_le fun y hy ↦ EReal.coe_le_coe_iff.mpr (hmax hy.1))
          (le_biSup (fun y ↦ (⟪y, D2G u u⟫_ℝ : EReal)) hyStar_K)
      rw [charIndicator_of_mem huK, zero_add, hsup, hval]
    · obtain ⟨y₀, hy₀⟩ := hY_ne
      have hne_bot : (⨆ yStar ∈ Y ∩ Metric.closedBall 0 (κ * ‖xStar‖),
          (⟪yStar, D2G u u⟫_ℝ : EReal)) ≠ ⊥ := fun hbot ↦
        EReal.coe_ne_bot _ (le_bot_iff.mp (hbot ▸ le_biSup (fun y ↦ (⟪y, D2G u u⟫_ℝ : EReal)) hy₀))
      rw [convex_polyhedral_outside_K hsub hg hxStar_fr huK,
        charIndicator_of_notMem huK, EReal.top_add_of_ne_bot hne_bot]

/-- Convex polyhedral disjunctive second subderivative formula (`HasDirMSCQWith` form): when `D`
is convex polyhedral, `HasDirMSCQWith G D xBar 0 κ`, `ContDiffAt ℝ 2 G xBar`, and `xStar ∈
innerLimitingNormalCone (G ⁻¹' D) xBar`, the multiplier set `Y(xBar; xStar)` has nonempty compact
intersection with `Metric.closedBall 0 (κ * ‖xStar‖)` and exact multiplier bounds and attainment
hold on `K(xBar; xStar)`. -/
theorem secondSubderiv_charIndicator_disjunctive_convex_eq_of_hasDirMSCQWith {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {G : H₁ → H₂} {D : Set H₂} (hD : TauCeti.IsConvexPolyhedron D) {xBar xStar : H₁} {κ : ℝ}
    (hsub : HasDirMSCQWith G D xBar 0 κ) (hg : ContDiffAt ℝ 2 G xBar)
    (hxStar : xStar ∈ innerLimitingNormalCone (G ⁻¹' D) xBar) :
    let DG := fderiv ℝ G xBar
    let D2G := fderiv ℝ (fderiv ℝ G) xBar
    let K := {u : H₁ | ⟪xStar, u⟫_ℝ = 0 ∧ DG u ∈ posTangentConeAt D (G xBar)}
    let Y := {yStar ∈ innerLimitingNormalCone D (G xBar) | xStar = DG.adjoint yStar}
    (Y ∩ Metric.closedBall 0 (κ * ‖xStar‖)).Nonempty ∧
      IsCompact (Y ∩ Metric.closedBall 0 (κ * ‖xStar‖)) ∧
      (∀ u : H₁, secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u =
        charIndicator K u + ⨆ yStar ∈ Y, (⟪yStar, D2G u u⟫_ℝ : EReal)) ∧
      (∀ u : H₁, secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u =
        charIndicator K u +
          ⨆ yStar ∈ Y ∩ Metric.closedBall 0 (κ * ‖xStar‖), (⟪yStar, D2G u u⟫_ℝ : EReal)) ∧
      (∀ u ∈ K, ∃ yStar ∈ Y, ‖yStar‖ ≤ κ * ‖xStar‖ ∧
        IsMaxOn (fun y ↦ ⟪y, D2G u u⟫_ℝ) Y yStar ∧
        secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u = (⟪yStar, D2G u u⟫_ℝ : EReal)) := by
  intro DG D2G K Y
  have hD_poly : IsPolyhedralSet D := isPolyhedralSet_of_isConvexPolyhedron hD
  have hx : G xBar ∈ D := hsub.mem_preimage
  have hg1 : ContDiffAt ℝ 1 G xBar := hg.of_le one_le_two
  obtain ⟨hmult, hxStar_prox, hxStar_fr⟩ := convex_polyhedral_normal_and_K hD ⟨κ, hsub⟩ hg hxStar
  have hY_cpct : IsCompact (Y ∩ Metric.closedBall 0 (κ * ‖xStar‖)) :=
    (isCompact_closedBall 0 (κ * ‖xStar‖)).inter_left
      ((isClosed_innerLimitingNormalCone _ _).inter
        (isClosed_eq continuous_const DG.adjoint.continuous))
  have hK_att : ∀ u ∈ K, ∃ yStar ∈ Y, ‖yStar‖ ≤ κ * ‖xStar‖ ∧
      IsMaxOn (fun y ↦ ⟪y, D2G u u⟫_ℝ) Y yStar ∧
      secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u = (⟪yStar, D2G u u⟫_ℝ : EReal) := by
    intro u huK
    have hu_lin : u ∈ disjLinCone G D xBar := mem_disjLinCone_iff.mpr huK.2
    have hsub_u : HasDirMSCQWith G D xBar u κ := hsub.of_zero u
    have hu_tan : u ∈ posTangentConeAt (G ⁻¹' D) xBar :=
      HasDirMSCQ.mem_posTangentConeAt_of_mem_disjLinCone ⟨κ, hsub_u⟩ hg1 hu_lin
    have hxStar_dom :
        supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊥ ∧
          supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊤ := by
      rw [← Set.mem_ofPred_eq (p := fun z ↦
        supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) z ≠ ⊥ ∧
        supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) z ≠ ⊤),
        (setOf_supportFun_secondOrderTangentSet_disjunctive_ne_bot_ne_top
          hD_poly hu_lin ⟨κ, hsub_u⟩ hg).1]
      exact innerProximalNormalCone_inter_orthogonal_subset_dirProximalNormalCone hu_tan
        ⟨hxStar_prox, huK.1⟩
    have hb := secondSubderiv_charIndicator_disjunctive_bounds_of_hasDirMSCQWith
      hD_poly hu_lin hsub_u hg hxStar_dom
    obtain ⟨yStar, hyStar_M, hyStar_norm, hval⟩ := hb.2.2.2.2.2.2.2.2
    have hyStar_Y : yStar ∈ Y := by dsimp only [Y]; rwa [← (hmult u huK).2]
    have hmax : IsMaxOn (fun y ↦ ⟪y, D2G u u⟫_ℝ) Y yStar := fun y hy ↦ by
      have hy_S : y ∈ disjSMultipliers G D xBar u xStar := by
        dsimp only [Y] at hy; rwa [(hmult u huK).1]
      have hle := (le_biSup (fun z ↦ (⟪z, D2G u u⟫_ℝ : EReal)) hy_S).trans hb.2.2.2.2.2.2.2.1
      rw [hval, EReal.coe_le_coe_iff] at hle; exact hle
    exact ⟨yStar, hyStar_Y, hyStar_norm, hmax, hval⟩
  have hY_ne : (Y ∩ Metric.closedBall 0 (κ * ‖xStar‖)).Nonempty := by
    have h0_mem : (0 : H₁) ∈ K := ⟨inner_zero_right _, by
      rw [map_zero]; exact zero_mem_posTangentConeAt_of_mem hx⟩
    obtain ⟨y₀, hy₀_Y, hy₀_norm, _, _⟩ := hK_att 0 h0_mem
    exact ⟨y₀, hy₀_Y, by simpa [Metric.mem_closedBall, dist_zero_right]⟩
  obtain ⟨heq_Y, heq_YK⟩ :=
    convex_polyhedral_iSup_eq_of_attained ⟨κ, hsub⟩ hg hxStar_fr hY_ne hK_att
  exact ⟨hY_ne, hY_cpct, heq_Y, heq_YK, hK_att⟩

/-- Convex polyhedral disjunctive second subderivative formula (`dirSubregModulus` form):
same exact convex polyhedral second subderivative formula and multiplier attainment with
`κ := dirSubregModulus G D xBar 0`. -/
theorem secondSubderiv_charIndicator_disjunctive_convex_eq_dirSubregModulus {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {G : H₁ → H₂} {D : Set H₂} (hD : TauCeti.IsConvexPolyhedron D) {xBar xStar : H₁}
    (hsub : HasMSCQ G D xBar) (hg : ContDiffAt ℝ 2 G xBar)
    (hxStar : xStar ∈ innerLimitingNormalCone (G ⁻¹' D) xBar) :
    let κ := dirSubregModulus G D xBar 0
    let DG := fderiv ℝ G xBar
    let D2G := fderiv ℝ (fderiv ℝ G) xBar
    let K := {u : H₁ | ⟪xStar, u⟫_ℝ = 0 ∧ DG u ∈ posTangentConeAt D (G xBar)}
    let Y := {yStar ∈ innerLimitingNormalCone D (G xBar) | xStar = DG.adjoint yStar}
    (Y ∩ Metric.closedBall 0 (κ * ‖xStar‖)).Nonempty ∧
      IsCompact (Y ∩ Metric.closedBall 0 (κ * ‖xStar‖)) ∧
      (∀ u : H₁, secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u =
        charIndicator K u + ⨆ yStar ∈ Y, (⟪yStar, D2G u u⟫_ℝ : EReal)) ∧
      (∀ u : H₁, secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u =
        charIndicator K u +
          ⨆ yStar ∈ Y ∩ Metric.closedBall 0 (κ * ‖xStar‖), (⟪yStar, D2G u u⟫_ℝ : EReal)) ∧
      (∀ u ∈ K, ∃ yStar ∈ Y, ‖yStar‖ ≤ κ * ‖xStar‖ ∧
        IsMaxOn (fun y ↦ ⟪y, D2G u u⟫_ℝ) Y yStar ∧
        secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u = (⟪yStar, D2G u u⟫_ℝ : EReal)) := by
  intro κ DG D2G K Y
  have hx : G xBar ∈ D := hsub.mem_preimage
  have hsub_n : ∀ n : ℕ, HasDirMSCQWith G D xBar 0 (κ + 1 / ((n : ℝ) + 1)) := fun n ↦
    hasDirMSCQWith_of_dirSubregModulus_lt hsub (lt_add_of_pos_right _ (inv_nat_pos' n))
  have hY_cl : IsClosed Y :=
    (isClosed_innerLimitingNormalCone _ _).inter
      (isClosed_eq continuous_const DG.adjoint.continuous)
  have hY_cpct : IsCompact (Y ∩ Metric.closedBall 0 (κ * ‖xStar‖)) :=
    (isCompact_closedBall 0 (κ * ‖xStar‖)).inter_left hY_cl
  obtain ⟨_, _, hxStar_fr⟩ := convex_polyhedral_normal_and_K hD hsub hg hxStar
  have hK_att : ∀ u ∈ K, ∃ yStar ∈ Y, ‖yStar‖ ≤ κ * ‖xStar‖ ∧
      IsMaxOn (fun y ↦ ⟪y, D2G u u⟫_ℝ) Y yStar ∧
      secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u = (⟪yStar, D2G u u⟫_ℝ : EReal) := by
    intro u huK
    have hex_n : ∀ n : ℕ, ∃ yStar ∈ Y, ‖yStar‖ ≤ (κ + 1 / ((n : ℝ) + 1)) * ‖xStar‖ ∧
        IsMaxOn (fun y ↦ ⟪y, D2G u u⟫_ℝ) Y yStar ∧
        secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u = (⟪yStar, D2G u u⟫_ℝ : EReal) :=
      fun n ↦ (secondSubderiv_charIndicator_disjunctive_convex_eq_of_hasDirMSCQWith
        hD (hsub_n n) hg hxStar).2.2.2.2 u huK
    choose ySeq hy_Y hy_norm hy_max hval using hex_n
    let R : ℝ := (κ + 1) * ‖xStar‖
    have hball : ∀ n, ySeq n ∈ Metric.closedBall (0 : H₂) R := fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      exact (hy_norm n).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    obtain ⟨yStar, _, φ, hφ_mono, hy_lim⟩ :=
      (isCompact_closedBall (0 : H₂) R).tendsto_subseq hball
    have hyStar_Y : yStar ∈ Y :=
      hY_cl.mem_of_tendsto hy_lim (Eventually.of_forall fun k ↦ hy_Y (φ k))
    have hyStar_norm : ‖yStar‖ ≤ κ * ‖xStar‖ := by
      have hlim_r : Tendsto (fun k ↦ (κ + 1 / ((φ k : ℝ) + 1)) * ‖xStar‖) atTop
          (𝓝 (κ * ‖xStar‖)) := by
        simpa using ((tendsto_const_nhds.add
          (tendsto_inv_nat'.comp hφ_mono.tendsto_atTop)).mul_const ‖xStar‖)
      exact le_of_tendsto_of_tendsto hy_lim.norm hlim_r (Eventually.of_forall fun k ↦ hy_norm (φ k))
    have hval_lim : Tendsto (fun k ↦ (⟪ySeq (φ k), D2G u u⟫_ℝ : EReal)) atTop
        (𝓝 (⟪yStar, D2G u u⟫_ℝ : EReal)) :=
      EReal.tendsto_coe.mpr
        (((Continuous.inner (𝕜 := ℝ) continuous_id
          (continuous_const : Continuous fun _ : H₂ ↦ D2G u u)).tendsto yStar).comp hy_lim)
    have hval_eq : secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u =
        (⟪yStar, D2G u u⟫_ℝ : EReal) :=
      tendsto_nhds_unique tendsto_const_nhds (hval_lim.congr fun k ↦ (hval (φ k)).symm)
    have hmax : IsMaxOn (fun y ↦ ⟪y, D2G u u⟫_ℝ) Y yStar := fun y hy ↦ by
      have hle : ⟪y, D2G u u⟫_ℝ ≤ ⟪ySeq 0, D2G u u⟫_ℝ := hy_max 0 hy
      have h0 : (⟪ySeq 0, D2G u u⟫_ℝ : EReal) = (⟪yStar, D2G u u⟫_ℝ : EReal) := by
        rw [← hval 0, hval_eq]
      rw [EReal.coe_eq_coe_iff] at h0; exact hle.trans_eq h0
    exact ⟨yStar, hyStar_Y, hyStar_norm, hmax, hval_eq⟩
  have hY_ne : (Y ∩ Metric.closedBall 0 (κ * ‖xStar‖)).Nonempty := by
    have h0_mem : (0 : H₁) ∈ K := ⟨inner_zero_right _, by
      rw [map_zero]; exact zero_mem_posTangentConeAt_of_mem hx⟩
    obtain ⟨y₀, hy₀_Y, hy₀_norm, _, _⟩ := hK_att 0 h0_mem
    exact ⟨y₀, hy₀_Y, by simpa [Metric.mem_closedBall, dist_zero_right]⟩
  obtain ⟨heq_Y, heq_YK⟩ := convex_polyhedral_iSup_eq_of_attained hsub hg hxStar_fr hY_ne hK_att
  exact ⟨hY_ne, hY_cpct, heq_Y, heq_YK, hK_att⟩

end RemarkWeakDualityConvex

/-! ### Proposition 5.4, Corollary 5.5, Remark 5.6, and Corollary 5.7 -/

section GenAndDirectionalNondegeneracy

/-- Disjunctive second-order tangent structure under generalized directional nondegeneracy:
assuming `u ∈ disjLinCone G D xBar`, `HasDirMSCQ G D xBar u`, and `ContDiffAt ℝ 2 G xBar`:
1. `⟪y₁, D2G u u⟫_ℝ = ⟪y₂, D2G u u⟫_ℝ` for all `y₁, y₂ ∈ disjMMultipliers G D xBar u xStar` so
   `sSup = sInf` whenever `disjMMultipliers` is nonempty.
2. There exists `p₀` with `DG p₀ + D2G u u ∈ Convex.linealitySpace K_D`.
3. For every such `p₀`, `secondOrderTangentSet (G ⁻¹' D) xBar u = (p₀ + ·) '' {p | DG p ∈ K_D}`.
4. `K := {p | DG p ∈ K_D}` is a closed cone containing `0`. -/
theorem disjunctive_secondOrder_eq_of_genDirectionalNondegeneracy {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {G : H₁ → H₂} {D : Set H₂} (hD : IsPolyhedralSet D) {xBar u : H₁}
    (hu : u ∈ disjLinCone G D xBar) (hsub : HasDirMSCQ G D xBar u) (hg : ContDiffAt ℝ 2 G xBar)
    (hcrcq : ∀ yStar ∈ Submodule.span ℝ (dirLimitingNormalCone D (G xBar) (fderiv ℝ G xBar u)),
      (fderiv ℝ G xBar).adjoint yStar = 0 → ⟪yStar, fderiv ℝ (fderiv ℝ G) xBar u u⟫_ℝ = 0) :
    let DG := fderiv ℝ G xBar
    let D2G := fderiv ℝ (fderiv ℝ G) xBar
    let K_D := posTangentConeAt (posTangentConeAt D (G xBar)) (DG u)
    let K := {p : H₁ | DG p ∈ K_D}
    (∀ xStar : H₁, ∀ y₁ ∈ disjMMultipliers G D xBar u xStar,
        ∀ y₂ ∈ disjMMultipliers G D xBar u xStar, ⟪y₁, D2G u u⟫_ℝ = ⟪y₂, D2G u u⟫_ℝ) ∧
      (∀ xStar : H₁, (disjMMultipliers G D xBar u xStar).Nonempty →
        sSup ((fun yStar ↦ ⟪yStar, D2G u u⟫_ℝ) '' disjMMultipliers G D xBar u xStar) =
          sInf ((fun yStar ↦ ⟪yStar, D2G u u⟫_ℝ) '' disjMMultipliers G D xBar u xStar)) ∧
      (∃ p₀ : H₁, DG p₀ + D2G u u ∈ (Convex.linealitySpace K_D : Set H₂)) ∧
      (∀ p₀ : H₁, DG p₀ + D2G u u ∈ (Convex.linealitySpace K_D : Set H₂) →
        secondOrderTangentSet (G ⁻¹' D) xBar u = (p₀ + ·) '' K) ∧
      ((0 : H₁) ∈ K ∧ IsClosed K ∧ (∀ c : ℝ, 0 ≤ c → ∀ p ∈ K, c • p ∈ K)) := by
  intro DG D2G K_D K
  have hx : xBar ∈ G ⁻¹' D := hsub.mem_preimage
  have hconst : ∀ xStar : H₁, ∀ y₁ ∈ disjMMultipliers G D xBar u xStar,
      ∀ y₂ ∈ disjMMultipliers G D xBar u xStar, ⟪y₁, D2G u u⟫_ℝ = ⟪y₂, D2G u u⟫_ℝ := by
    intro xStar y₁ hy₁ y₂ hy₂
    obtain ⟨hy₁_in, hadj₁⟩ := mem_disjMMultipliers_iff.mp hy₁
    obtain ⟨hy₂_in, hadj₂⟩ := mem_disjMMultipliers_iff.mp hy₂
    rw [← dirLimitingNormalCone_eq_innerLimiting_posTangentConeAt_of_isPolyhedralSet hD hx]
      at hy₁_in hy₂_in
    have hdiff_span : y₁ - y₂ ∈ Submodule.span ℝ (dirLimitingNormalCone D (G xBar) (DG u)) :=
      Submodule.sub_mem _ (Submodule.subset_span hy₁_in) (Submodule.subset_span hy₂_in)
    have hdiff_adj : DG.adjoint (y₁ - y₂) = 0 := by rw [map_sub, ← hadj₁, ← hadj₂, sub_self]
    have h0 := hcrcq (y₁ - y₂) hdiff_span hdiff_adj
    rw [inner_sub_left] at h0
    exact sub_eq_zero.mp h0
  have hsup_inf : ∀ xStar : H₁, (disjMMultipliers G D xBar u xStar).Nonempty →
      sSup ((fun yStar ↦ ⟪yStar, D2G u u⟫_ℝ) '' disjMMultipliers G D xBar u xStar) =
        sInf ((fun yStar ↦ ⟪yStar, D2G u u⟫_ℝ) '' disjMMultipliers G D xBar u xStar) := by
    rintro xStar ⟨y₀, hy₀⟩
    have him : (fun yStar ↦ ⟪yStar, D2G u u⟫_ℝ) '' disjMMultipliers G D xBar u xStar =
        {⟪y₀, D2G u u⟫_ℝ} := by
      ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨y, hy, hr⟩ ↦ hr ▸ hconst xStar y hy y₀ hy₀, fun hr ↦ ⟨y₀, hy₀, hr.symm⟩⟩
    rw [him, csSup_singleton, csInf_singleton]
  have hp₀_ex : ∃ p₀ : H₁, DG p₀ + D2G u u ∈ (Convex.linealitySpace K_D : Set H₂) := by
    let L : Submodule ℝ H₂ := Convex.linealitySpace (dirClarkeTangentCone D (G xBar) (DG u))
    have hL_le : L ≤ Convex.linealitySpace K_D :=
      linealitySpace_dirClarkeTangentCone_le_posTangentConeAt hD.isClosed hx (DG u)
    let M : Submodule ℝ H₂ := LinearMap.range DG.toLinearMap ⊔ L
    have hM_orth : D2G u u ∈ Mᗮᗮ := by
      rw [Submodule.mem_orthogonal]
      intro yStar hyStar
      rw [Submodule.mem_orthogonal] at hyStar
      have hadj0 : DG.adjoint yStar = 0 := by
        refine ext_inner_right ℝ fun x ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left, real_inner_comm]
        exact hyStar (DG x) (Submodule.mem_sup_left ⟨x, rfl⟩)
      have hy_Lorth : yStar ∈ Lᗮ := by
        rw [Submodule.mem_orthogonal]; intro l hl; exact hyStar l (Submodule.mem_sup_right hl)
      have hL_eq : L = (Submodule.span ℝ (dirLimitingNormalCone D (G xBar) (DG u)))ᗮ := by
        have h1 := polarCone_span_dirLimitingNormalCone_eq_linealitySpace_dirClarkeTangentCone
          hD.isClosed hx (DG u)
        rw [Metric.polarCone_submodule] at h1
        exact SetLike.coe_injective h1.symm
      have hy_span : yStar ∈ Submodule.span ℝ (dirLimitingNormalCone D (G xBar) (DG u)) := by
        rwa [hL_eq, Submodule.orthogonal_orthogonal] at hy_Lorth
      exact hcrcq yStar hy_span hadj0
    rw [Submodule.orthogonal_orthogonal] at hM_orth
    obtain ⟨_, ⟨x₀, rfl⟩, l, hl, heq⟩ := Submodule.mem_sup.mp hM_orth
    refine ⟨-x₀, hL_le ?_⟩
    simpa [← heq] using hl
  have hT2_eq : ∀ p₀ : H₁, DG p₀ + D2G u u ∈ (Convex.linealitySpace K_D : Set H₂) →
      secondOrderTangentSet (G ⁻¹' D) xBar u = (p₀ + ·) '' K := by
    intro p₀ hp₀
    rw [secondOrderTangentSet_disjunctive_eq hD hsub hg]
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image, K]
    constructor
    · intro hp
      refine ⟨p - p₀, ?_, add_sub_cancel p₀ p⟩
      have heq : DG (p - p₀) = (DG p + D2G u u) + -(DG p₀ + D2G u u) := by
        rw [map_sub]; abel
      rw [heq]
      exact (mem_add_iff_of_mem_linealitySpace ((Convex.linealitySpace K_D).neg_mem hp₀)
        (DG p + D2G u u)).mpr hp
    · rintro ⟨q, hq, rfl⟩
      have heq : DG (p₀ + q) + D2G u u = DG q + (DG p₀ + D2G u u) := by
        rw [map_add]; abel
      rw [heq]
      exact (mem_add_iff_of_mem_linealitySpace hp₀ (DG q)).mpr hq
  have hK_props : (0 : H₁) ∈ K ∧ IsClosed K ∧ (∀ c : ℝ, 0 ≤ c → ∀ p ∈ K, c • p ∈ K) :=
    ⟨by change DG 0 ∈ K_D; rw [map_zero]
        exact zero_mem_posTangentConeAt_of_mem (mem_disjLinCone_iff.mp hu),
      (isClosed_posTangentConeAt _ _).preimage DG.continuous,
      fun c hc p hp ↦ by
        change DG (c • p) ∈ K_D; rw [map_smul]; exact smul_mem_posTangentConeAt hp hc⟩
  exact ⟨hconst, hsup_inf, hp₀_ex, hT2_eq, hK_props⟩

/-- Exact disjunctive second subderivative and lower generalized support formulas under
generalized directional nondegeneracy: assuming `u ∈ disjLinCone G D xBar`, `HasDirMSCQ G D xBar
u`, and `ContDiffAt ℝ 2 G xBar`:
1. On `dom σ_{T²_Γ(xBar; u)} = dirProximalNormalCone (G ⁻¹' D) xBar u`, `disjMMultipliers` is
   nonempty and every `yStar ∈ disjMMultipliers G D xBar u xStar` satisfies `d² δ_Γ(xBar;
   xStar)(u) = -σ_{T²_Γ(xBar; u)}(xStar) = ⟪yStar, D2G u u⟫_ℝ`.
2. `dom σ̂_{T²_Γ(xBar; u)} = innerLimitingNormalCone {p | DG p ∈ K_D} 0`, and on that domain
   `disjMMultipliers` is nonempty and every `yStar ∈ disjMMultipliers G D xBar u xStar` and every
   `p₀` satisfying `DG p₀ + D2G u u ∈ Convex.linealitySpace K_D` satisfy `-σ̂_{T²_Γ(xBar;
   u)}(xStar) = ⟪yStar, D2G u u⟫_ℝ = -⟪xStar, p₀⟫_ℝ`. -/
theorem disjunctive_secondSubderiv_and_lowerGenSupportFun_of_genNondegen
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {G : H₁ → H₂} {D : Set H₂} (hD : IsPolyhedralSet D) {xBar u : H₁}
    (hu : u ∈ disjLinCone G D xBar) (hsub : HasDirMSCQ G D xBar u) (hg : ContDiffAt ℝ 2 G xBar)
    (hcrcq : ∀ yStar ∈ Submodule.span ℝ (dirLimitingNormalCone D (G xBar) (fderiv ℝ G xBar u)),
      (fderiv ℝ G xBar).adjoint yStar = 0 → ⟪yStar, fderiv ℝ (fderiv ℝ G) xBar u u⟫_ℝ = 0) :
    let DG := fderiv ℝ G xBar
    let D2G := fderiv ℝ (fderiv ℝ G) xBar
    let K_D := posTangentConeAt (posTangentConeAt D (G xBar)) (DG u)
    let K := {p : H₁ | DG p ∈ K_D}
    ({xStar | supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊥ ∧
        supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊤} =
        dirProximalNormalCone (G ⁻¹' D) xBar u ∧
      ∀ xStar ∈ dirProximalNormalCone (G ⁻¹' D) xBar u,
        (disjMMultipliers G D xBar u xStar).Nonempty ∧
        ∀ yStar ∈ disjMMultipliers G D xBar u xStar,
          secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u =
            -supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ∧
          -supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar =
            (⟪yStar, D2G u u⟫_ℝ : EReal)) ∧
      ({xStar | lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊥ ∧
        lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊤} =
        innerLimitingNormalCone K 0 ∧
      ∀ xStar ∈ innerLimitingNormalCone K 0,
        (disjMMultipliers G D xBar u xStar).Nonempty ∧
        (∀ yStar ∈ disjMMultipliers G D xBar u xStar,
          -lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar =
            (⟪yStar, D2G u u⟫_ℝ : EReal)) ∧
        (∀ p₀ : H₁, DG p₀ + D2G u u ∈ (Convex.linealitySpace K_D : Set H₂) →
          -lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar =
            -(⟪xStar, p₀⟫_ℝ : EReal))) := by
  intro DG D2G K_D K
  obtain ⟨hconst, _, ⟨p₀, hp₀⟩, hT2_eq, ⟨h0K, _, hK_cone⟩⟩ :=
    disjunctive_secondOrder_eq_of_genDirectionalNondegeneracy hD hu hsub hg hcrcq
  have hK_pos_cone : ∀ c : ℝ, 0 < c → ∀ p ∈ K, c • p ∈ K := fun c hc p hp ↦ hK_cone c hc.le p hp
  have hdom_sig :=
    (setOf_supportFun_secondOrderTangentSet_disjunctive_ne_bot_ne_top hD hu hsub hg).1
  have hpart1 : ∀ xStar ∈ dirProximalNormalCone (G ⁻¹' D) xBar u,
      (disjMMultipliers G D xBar u xStar).Nonempty ∧
      ∀ yStar ∈ disjMMultipliers G D xBar u xStar,
        secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u =
          -supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ∧
        -supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar =
          (⟪yStar, D2G u u⟫_ℝ : EReal) := by
    intro xStar hxStar
    have hxStar_dom :
        supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊥ ∧
          supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊤ := by
      change xStar ∈ {z | supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) z ≠ ⊥ ∧
        supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) z ≠ ⊤}
      rw [hdom_sig]; exact hxStar
    obtain ⟨κ, hsub_with⟩ := hsub
    have hb := secondSubderiv_charIndicator_disjunctive_bounds_of_hasDirMSCQWith
      hD hu hsub_with hg hxStar_dom
    obtain ⟨y₀, hy₀_M, _, hval₀⟩ := hb.2.2.2.2.2.2.2.2
    refine ⟨⟨y₀, hy₀_M⟩, fun yStar hyStar ↦ ?_⟩
    refine ⟨hb.2.2.1, ?_⟩
    rw [← hb.2.2.1, hval₀, EReal.coe_eq_coe_iff]
    exact hconst xStar y₀ hy₀_M yStar hyStar
  have hT2_p₀ : secondOrderTangentSet (G ⁻¹' D) xBar u = (p₀ + ·) '' K := hT2_eq p₀ hp₀
  have hdom_hat : {xStar | lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊥ ∧
      lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊤} =
      innerLimitingNormalCone K 0 := by
    rw [hT2_p₀]
    exact setOf_ne_bot_ne_top_lowerGenSupportFun_translate_cone ⟨0, h0K⟩ hK_pos_cone p₀
  have hpart2 : ∀ xStar ∈ innerLimitingNormalCone K 0,
      (disjMMultipliers G D xBar u xStar).Nonempty ∧
      (∀ yStar ∈ disjMMultipliers G D xBar u xStar,
        -lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar =
          (⟪yStar, D2G u u⟫_ℝ : EReal)) ∧
      (∀ p₀' : H₁, DG p₀' + D2G u u ∈ (Convex.linealitySpace K_D : Set H₂) →
        -lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar =
          -(⟪xStar, p₀'⟫_ℝ : EReal)) := by
    intro xStar hxStar
    have hxStar_dom :
        lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊥ ∧
          lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊤ := by
      change xStar ∈ {z | lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) z ≠ ⊥ ∧
        lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) z ≠ ⊤}
      rw [hdom_hat]; exact hxStar
    obtain ⟨κ, hsub_with⟩ := hsub
    have hb := neg_lowerGenSupportFun_disjunctive_bounds_of_hasDirMSCQWith hD hu hsub_with hg
      hxStar_dom
    obtain ⟨y₀, hy₀_M, _, hval₀⟩ := hb.2.2.2.2.2.2
    refine ⟨⟨y₀, hy₀_M⟩, fun yStar hyStar ↦ ?_, fun p₀' hp₀' ↦ ?_⟩
    · rw [hval₀, EReal.coe_eq_coe_iff]; exact hconst xStar y₀ hy₀_M yStar hyStar
    · rw [hT2_eq p₀' hp₀']
      have h1 := lowerGenSupportFun_translate_cone ⟨0, h0K⟩ hK_pos_cone p₀' xStar
      rw [h1]
      classical split_ifs with h
      · rfl
      · exact absurd hxStar h
  exact ⟨⟨hdom_sig, hpart1⟩, ⟨hdom_hat, hpart2⟩⟩

/-- Coincidence of `secondSubderiv` and `-lowerGenSupportFun` under generalized directional
nondegeneracy: `dom σ_{T²_Γ(xBar; u)} ⊆ dom σ̂_{T²_Γ(xBar; u)}`, on `dom σ_{T²_Γ(xBar; u)}` we
have `d² δ_Γ = -σ = -σ̂`, and whenever `d² δ_Γ(xBar; xStar)(u) ≠ -σ̂_{T²_Γ(xBar; u)}(xStar)`
there holds `σ_{T²_Γ(xBar; u)}(xStar) = ⊤`. -/
theorem secondSubderiv_eq_neg_lowerGenSupportFun_of_genDirectionalNondegeneracy
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {G : H₁ → H₂} {D : Set H₂} (hD : IsPolyhedralSet D) {xBar u : H₁}
    (hu : u ∈ disjLinCone G D xBar) (hsub : HasDirMSCQ G D xBar u) (hg : ContDiffAt ℝ 2 G xBar)
    (hcrcq : ∀ yStar ∈ Submodule.span ℝ (dirLimitingNormalCone D (G xBar) (fderiv ℝ G xBar u)),
      (fderiv ℝ G xBar).adjoint yStar = 0 → ⟪yStar, fderiv ℝ (fderiv ℝ G) xBar u u⟫_ℝ = 0) :
    {xStar | supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊥ ∧
        supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊤} ⊆
      {xStar | lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊥ ∧
        lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊤} ∧
      (∀ xStar ∈ {xStar |
          supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊥ ∧
          supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊤},
        secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u =
          -supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ∧
        -supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar =
          -lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar) ∧
      (∀ xStar : H₁,
        secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u ≠
          -lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar →
        supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar = ⊤) := by
  have hcor := disjunctive_secondSubderiv_and_lowerGenSupportFun_of_genNondegen
    hD hu hsub hg hcrcq
  have hT2_ne := nonempty_secondOrderTangentSet_disjunctive hD hu hsub hg
  have hsub_dom :
      {xStar | supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊥ ∧
        supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊤} ⊆
      {xStar | lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊥ ∧
        lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊤} := by
    intro xStar hxStar
    have hle : lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≤
        supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar :=
      lowerGenSupportFun_le_supportFun (isClosed_secondOrderTangentSet _ _ _) xStar
    have hlt_top : lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar < ⊤ :=
      hle.trans_lt (lt_top_iff_ne_top.mpr hxStar.2)
    have hne_bot : lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊥ := by
      obtain ⟨yStar, hyStar⟩ := (hcor.1.2 xStar (hcor.1.1 ▸ hxStar)).1
      obtain ⟨κ, hsub_with⟩ := hsub
      have hle_sup := neg_lowerGenSupportFun_disjunctive_le_iSup_of_hasDirMSCQWith
        hD hu hsub_with hg xStar
      have hsup_lt : (⨆ yStar ∈ disjMMultipliers G D xBar u xStar ∩
          Metric.closedBall 0 (κ * ‖xStar‖),
          (⟪yStar, fderiv ℝ (fderiv ℝ G) xBar u u⟫_ℝ : EReal)) ≤
          ((κ * ‖xStar‖ * ‖fderiv ℝ (fderiv ℝ G) xBar u u‖ : ℝ) : EReal) :=
        iSup₂_le fun yStar hyStar ↦ EReal.coe_le_coe_iff.mpr <|
          (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
            (by simpa [Metric.mem_closedBall, dist_zero_right] using hyStar.2) (norm_nonneg _))
      intro hbot
      rw [hbot, EReal.neg_bot] at hle_sup
      exact EReal.coe_ne_top _ (top_le_iff.mp (hle_sup.trans hsup_lt))
    exact ⟨hne_bot, hlt_top.ne⟩
  have hcoincide : ∀ xStar ∈ {xStar |
      supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊥ ∧
      supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊤},
      secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u =
        -supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ∧
      -supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar =
        -lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar := by
    intro xStar hxStar
    have hx_prox : xStar ∈ dirProximalNormalCone (G ⁻¹' D) xBar u := hcor.1.1 ▸ hxStar
    obtain ⟨yStar, hyStar⟩ := (hcor.1.2 xStar hx_prox).1
    obtain ⟨h1, h2⟩ := (hcor.1.2 xStar hx_prox).2 yStar hyStar
    have hx_lim : xStar ∈ innerLimitingNormalCone
        {p : H₁ | fderiv ℝ G xBar p ∈
          posTangentConeAt (posTangentConeAt D (G xBar)) (fderiv ℝ G xBar u)} 0 :=
      hcor.2.1 ▸ hsub_dom hxStar
    have h3 := (hcor.2.2 xStar hx_lim).2.1 yStar hyStar
    exact ⟨h1, h2.trans h3.symm⟩
  have hdiff : ∀ xStar : H₁,
      secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u ≠
        -lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar →
      supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar = ⊤ := by
    intro xStar hne
    by_contra hne_top
    obtain ⟨p₀, hp₀⟩ := hT2_ne
    have hne_bot : supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊥ :=
      fun hbot ↦ EReal.coe_ne_bot _ (le_bot_iff.mp (hbot ▸ le_supportFun (innerₗ H₁) hp₀ xStar))
    obtain ⟨h1, h2⟩ := hcoincide xStar ⟨hne_bot, hne_top⟩
    exact hne (h1.trans h2)
  exact ⟨hsub_dom, hcoincide, hdiff⟩

/-- Domain chain from linearized cone to disjunctive M-multipliers: for a polyhedral set `D`,
`xBar ∈ G ⁻¹' D`, and `u ∈ disjLinCone G D xBar`, letting
`K := {p | DG p ∈ posTangentConeAt (posTangentConeAt D (G xBar)) (DG u)}`, we have
`innerLimitingNormalCone K 0 ⊆ DG.adjoint '' innerLimitingNormalCone (T_D) (DG u)`
and the latter equals `{xStar | (disjMMultipliers G D xBar u xStar).Nonempty}`. -/
theorem innerLimitingNormalCone_kerTangent_subset_nonempty_disjMMultipliers {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {G : H₁ → H₂} {D : Set H₂} (hD : IsPolyhedralSet D) {xBar u : H₁}
    (hx : xBar ∈ G ⁻¹' D) (hu : u ∈ disjLinCone G D xBar) :
    let DG := fderiv ℝ G xBar
    let K_D := posTangentConeAt (posTangentConeAt D (G xBar)) (DG u)
    innerLimitingNormalCone {p : H₁ | DG p ∈ K_D} 0 ⊆
        DG.adjoint '' innerLimitingNormalCone K_D 0 ∧
      DG.adjoint '' innerLimitingNormalCone K_D 0 =
        DG.adjoint '' innerLimitingNormalCone (posTangentConeAt D (G xBar)) (DG u) ∧
      DG.adjoint '' innerLimitingNormalCone (posTangentConeAt D (G xBar)) (DG u) =
        {xStar | (disjMMultipliers G D xBar u xStar).Nonempty} := by
  intro DG K_D
  have hKD_poly : IsPolyhedralSet K_D :=
    isPolyhedralSet_posTangentConeAt (isPolyhedralSet_posTangentConeAt hD (G xBar)) (DG u)
  have h0_KD : DG 0 + 0 ∈ K_D := by
    rw [map_zero, add_zero]; exact zero_mem_posTangentConeAt_of_mem (mem_disjLinCone_iff.mp hu)
  obtain ⟨δ, hδ, κ, hκ, hball⟩ :=
    exists_pos_infDist_preimage_le_of_isPolyhedralSet hKD_poly DG 0 h0_KD
  have h0_mem : (0 : H₁) ∈ DG ⁻¹' K_D := by
    change DG 0 ∈ K_D; rw [map_zero]
    exact zero_mem_posTangentConeAt_of_mem (mem_disjLinCone_iff.mp hu)
  have hset_K : {q : H₁ | DG q ∈ K_D} = DG ⁻¹' K_D := rfl
  have hmscq : HasDirMSCQ DG K_D 0 0 :=
    ⟨κ, hκ, h0_mem, δ, hδ, 1, zero_lt_one, fun p hp ↦ by
      rw [sub_zero, dirNhd_zero, Metric.mem_ball, dist_zero_right] at hp
      have h1 := hball p (by simpa [Metric.mem_ball, dist_zero_right] using hp)
      rw [← hset_K]; simpa using h1⟩
  obtain ⟨κ₀, hsub_with⟩ := hmscq
  have hsub1 : innerLimitingNormalCone {p : H₁ | DG p ∈ K_D} 0 ⊆
      DG.adjoint '' innerLimitingNormalCone K_D 0 := by
    have hcl_K : IsClosed {p : H₁ | DG p ∈ K_D} :=
      (isClosed_posTangentConeAt _ _).preimage DG.continuous
    rw [← dirLimitingNormalCone_zero_eq_innerLimitingNormalCone hcl_K 0, hset_K]
    have hpre :=
      hsub_with.dirLimitingNormalCone_preimage_subset hKD_poly.isClosed DG.contDiff.contDiffAt
    rw [DG.hasFDerivAt.fderiv, map_zero] at hpre
    rw [← dirLimitingNormalCone_zero_eq_innerLimitingNormalCone hKD_poly.isClosed 0]
    exact hpre
  have heq2 : DG.adjoint '' innerLimitingNormalCone K_D 0 =
      DG.adjoint '' innerLimitingNormalCone (posTangentConeAt D (G xBar)) (DG u) := by
    rw [innerLimitingNormalCone_posTangentConeAt_eq_secondOrder_of_isPolyhedralSet hD hx (DG u),
      secondOrderTangentSet_of_isPolyhedralSet hD hx (DG u)]
  have heq3 : DG.adjoint '' innerLimitingNormalCone (posTangentConeAt D (G xBar)) (DG u) =
      {xStar | (disjMMultipliers G D xBar u xStar).Nonempty} := by
    ext xStar
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.Nonempty, mem_disjMMultipliers_iff]
    exact ⟨fun ⟨y, hy, hadj⟩ ↦ ⟨y, hy, hadj.symm⟩, fun ⟨y, hy, hadj⟩ ↦ ⟨y, hy, hadj.symm⟩⟩
  exact ⟨hsub1, heq2, heq3⟩

/-- Singleton disjunctive multipliers and exact second-order evaluations under directional
nondegeneracy: for polyhedral `D`, `xBar ∈ G ⁻¹' D`, `u ∈ disjLinCone G D xBar`, and `ContDiffAt
ℝ 2 G xBar`:
-  **(i)**: `dom σ_{T²_Γ(xBar; u)} = DG.adjoint '' innerFrechetNormalCone (T_D) (DG u)` and `=
   dirProximalNormalCone (G ⁻¹' D) xBar u`, and `disjSMultipliers G D xBar u xStar` is a
   singleton `{y₀}` attaining `d² δ_Γ = -σ = ⟪y₀, D2G u u⟫_ℝ`.
-  **(ii)**: `dom σ̂_{T²_Γ(xBar; u)} = DG.adjoint '' innerLimitingNormalCone (T_D) (DG u)` and `=
   dirLimitingNormalCone (G ⁻¹' D) xBar u`, and `disjMMultipliers G D xBar u xStar` is a
   singleton `{y₀}` attaining `-σ̂ = ⟪y₀, D2G u u⟫_ℝ`. -/
theorem disjunctive_secondOrder_of_directionalNondegeneracy {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {G : H₁ → H₂} {D : Set H₂} (hD : IsPolyhedralSet D) {xBar u : H₁}
    (hx : xBar ∈ G ⁻¹' D) (hu : u ∈ disjLinCone G D xBar) (hg : ContDiffAt ℝ 2 G xBar)
    (hnd : ∀ yStar ∈ Submodule.span ℝ (dirLimitingNormalCone D (G xBar) (fderiv ℝ G xBar u)),
      (fderiv ℝ G xBar).adjoint yStar = 0 → yStar = 0) :
    let DG := fderiv ℝ G xBar
    let D2G := fderiv ℝ (fderiv ℝ G) xBar
    ({xStar | supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊥ ∧
        supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊤} =
        DG.adjoint '' innerFrechetNormalCone (posTangentConeAt D (G xBar)) (DG u) ∧
      DG.adjoint '' innerFrechetNormalCone (posTangentConeAt D (G xBar)) (DG u) =
        dirProximalNormalCone (G ⁻¹' D) xBar u ∧
      ∀ xStar ∈ {xStar |
          supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊥ ∧
          supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊤},
        ∃ y₀, disjSMultipliers G D xBar u xStar = {y₀} ∧
          secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u =
            -supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ∧
          -supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar =
            (⟪y₀, D2G u u⟫_ℝ : EReal)) ∧
      ({xStar | lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊥ ∧
        lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊤} =
        DG.adjoint '' innerLimitingNormalCone (posTangentConeAt D (G xBar)) (DG u) ∧
      DG.adjoint '' innerLimitingNormalCone (posTangentConeAt D (G xBar)) (DG u) =
        dirLimitingNormalCone (G ⁻¹' D) xBar u ∧
      ∀ xStar ∈ {xStar |
          lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊥ ∧
          lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊤},
        ∃ y₀, disjMMultipliers G D xBar u xStar = {y₀} ∧
          -lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar =
            (⟪y₀, D2G u u⟫_ℝ : EReal)) := by
  intro DG D2G
  have hg1 : ContDiffAt ℝ 1 G xBar := hg.of_le one_le_two
  have hg_fd : HasFDerivAt G DG xBar := (hg.differentiableAt (by norm_num)).hasFDerivAt
  have hmscq : HasDirMSCQ G D xBar u :=
    hasDirMSCQ_of_directionalNondegeneracy hD.isClosed hx hg1 hg_fd hnd
  have hcrcq : ∀ yStar ∈ Submodule.span ℝ (dirLimitingNormalCone D (G xBar) (DG u)),
      DG.adjoint yStar = 0 → ⟪yStar, D2G u u⟫_ℝ = 0 := fun yStar hy hadj ↦ by
    rw [hnd yStar hy hadj, inner_zero_left]
  have hcor := disjunctive_secondSubderiv_and_lowerGenSupportFun_of_genNondegen
    hD hu hmscq hg hcrcq
  have huniq : ∀ xStar y₁ y₂, y₁ ∈ disjMMultipliers G D xBar u xStar →
      y₂ ∈ disjMMultipliers G D xBar u xStar → y₁ = y₂ := by
    intro xStar y₁ y₂ hy₁ hy₂
    obtain ⟨hy₁_in, hadj₁⟩ := mem_disjMMultipliers_iff.mp hy₁
    obtain ⟨hy₂_in, hadj₂⟩ := mem_disjMMultipliers_iff.mp hy₂
    rw [← dirLimitingNormalCone_eq_innerLimiting_posTangentConeAt_of_isPolyhedralSet hD hx]
      at hy₁_in hy₂_in
    have h0 := hnd (y₁ - y₂)
      (Submodule.sub_mem _ (Submodule.subset_span hy₁_in) (Submodule.subset_span hy₂_in))
      (by rw [map_sub, ← hadj₁, ← hadj₂, sub_self])
    exact sub_eq_zero.mp h0
  have hdom_i : {xStar | supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊥ ∧
      supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊤} =
      DG.adjoint '' innerFrechetNormalCone (posTangentConeAt D (G xBar)) (DG u) := by
    obtain ⟨κ, hsub_with⟩ := hmscq
    obtain ⟨U, hU_open, huU, _, _, _, _, hU⟩ := hsub_with.exists_isOpen_nhds
    have hL := exists_submodule_of_directionalNondegeneracy hD.isClosed hx u hnd
    have hfr_eq := innerFrechetNormalCone_posTangentConeAt_preimage_eq_of_isOpen hU_open
      (fun u' hu' ↦ (hU u' hu').2) hg_fd huU ⟨_, hL⟩
    rw [hcor.1.1,
      (setOf_supportFun_secondOrderTangentSet_disjunctive_ne_bot_ne_top hD hu ⟨κ, hsub_with⟩ hg).2,
      hfr_eq]
  have heq_dir_prox : DG.adjoint '' innerFrechetNormalCone (posTangentConeAt D (G xBar)) (DG u) =
      dirProximalNormalCone (G ⁻¹' D) xBar u := by
    rw [← hdom_i, hcor.1.1]
  have hpart_i : ∀ xStar ∈ {xStar |
      supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊥ ∧
      supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊤},
      ∃ y₀, disjSMultipliers G D xBar u xStar = {y₀} ∧
        secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u =
          -supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ∧
        -supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar =
          (⟪y₀, D2G u u⟫_ℝ : EReal) := by
    intro xStar hxStar
    have hxStar_img :
        xStar ∈ DG.adjoint '' innerFrechetNormalCone (posTangentConeAt D (G xBar)) (DG u) :=
      hdom_i ▸ hxStar
    obtain ⟨y₀, hy₀_fr, hy₀_adj⟩ := hxStar_img
    have hy₀_S : y₀ ∈ disjSMultipliers G D xBar u xStar :=
      mem_disjSMultipliers_iff.mpr ⟨hy₀_fr, hy₀_adj.symm⟩
    have hsing : disjSMultipliers G D xBar u xStar = {y₀} := by
      ext y; simp only [Set.mem_singleton_iff]
      exact ⟨fun hy ↦ huniq xStar y y₀ (disjSMultipliers_subset_disjMMultipliers _ _ _ _ _ hy)
        (disjSMultipliers_subset_disjMMultipliers _ _ _ _ _ hy₀_S), fun hy ↦ hy ▸ hy₀_S⟩
    have hy₀_M := disjSMultipliers_subset_disjMMultipliers _ _ _ _ _ hy₀_S
    obtain ⟨h1, h2⟩ := (hcor.1.2 xStar (hcor.1.1 ▸ hxStar)).2 y₀ hy₀_M
    exact ⟨y₀, hsing, h1, h2⟩
  let K_D := posTangentConeAt (posTangentConeAt D (G xBar)) (DG u)
  have hKD_poly : IsPolyhedralSet K_D :=
    isPolyhedralSet_posTangentConeAt (isPolyhedralSet_posTangentConeAt hD (G xBar)) (DG u)
  have h0_KD : (0 : H₁) ∈ DG ⁻¹' K_D := by
    change DG 0 ∈ K_D; rw [map_zero]
    exact zero_mem_posTangentConeAt_of_mem (mem_disjLinCone_iff.mp hu)
  have hnd_KD : ∀ yStar ∈ Submodule.span ℝ (dirLimitingNormalCone K_D (DG 0) (fderiv ℝ DG 0 0)),
      (fderiv ℝ DG 0).adjoint yStar = 0 → yStar = 0 := by
    intro yStar hyStar hadj
    rw [DG.hasFDerivAt.fderiv] at hadj
    simp only [DG.hasFDerivAt.fderiv, map_zero] at hyStar
    rw [dirLimitingNormalCone_zero_eq_innerLimitingNormalCone hKD_poly.isClosed] at hyStar
    change yStar ∈ Submodule.span ℝ (innerLimitingNormalCone
      (posTangentConeAt (posTangentConeAt D (G xBar)) (DG u)) 0) at hyStar
    rw [← secondOrderTangentSet_of_isPolyhedralSet hD hx (DG u),
      ← innerLimitingNormalCone_posTangentConeAt_eq_secondOrder_of_isPolyhedralSet hD hx (DG u),
      ← dirLimitingNormalCone_eq_innerLimiting_posTangentConeAt_of_isPolyhedralSet hD hx] at hyStar
    exact hnd yStar hyStar hadj
  have hthm41_KD := dirLimitingNormalCone_disjunctive_eq_of_directionalNondegeneracy
    hKD_poly h0_KD DG.contDiff.contDiffAt 0 hnd_KD
  have hthm41_G := dirLimitingNormalCone_disjunctive_eq_of_directionalNondegeneracy
    hD hx hg1 u hnd
  have hdom_ii : {xStar | lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊥ ∧
      lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊤} =
      DG.adjoint '' innerLimitingNormalCone (posTangentConeAt D (G xBar)) (DG u) := by
    have hcl_K : IsClosed {p : H₁ | DG p ∈ K_D} := hKD_poly.isClosed.preimage DG.continuous
    rw [hcor.2.1]
    have hdir_K : innerLimitingNormalCone {p : H₁ | DG p ∈ K_D} 0 =
        dirLimitingNormalCone (DG ⁻¹' K_D) 0 0 :=
      (dirLimitingNormalCone_zero_eq_innerLimitingNormalCone hcl_K 0).symm
    have hpos_KD : posTangentConeAt K_D 0 = K_D := by
      have h0_eq : ((0 : H₂) + ·) '' K_D = K_D := by ext y; simp
      conv_lhs => rw [← h0_eq]
      exact posTangentConeAt_cone_eq (isClosed_posTangentConeAt _ _)
        (fun c hc _ hy ↦ smul_mem_posTangentConeAt hy hc) (0 : H₂)
    simp only [DG.hasFDerivAt.fderiv, map_zero] at hthm41_KD
    rw [hdir_K, hthm41_KD.1, hthm41_KD.2.1, hpos_KD]
    change DG.adjoint '' innerLimitingNormalCone
        (posTangentConeAt (posTangentConeAt D (G xBar)) (DG u)) 0 =
      DG.adjoint '' innerLimitingNormalCone (posTangentConeAt D (G xBar)) (DG u)
    rw [← secondOrderTangentSet_of_isPolyhedralSet hD hx (DG u),
      ← innerLimitingNormalCone_posTangentConeAt_eq_secondOrder_of_isPolyhedralSet hD hx (DG u)]
  have heq_dir_lim : DG.adjoint '' innerLimitingNormalCone (posTangentConeAt D (G xBar)) (DG u) =
      dirLimitingNormalCone (G ⁻¹' D) xBar u :=
    (hthm41_G.1.trans hthm41_G.2.1).symm
  have hpart_ii : ∀ xStar ∈ {xStar |
      lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊥ ∧
      lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊤},
      ∃ y₀, disjMMultipliers G D xBar u xStar = {y₀} ∧
        -lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar =
          (⟪y₀, D2G u u⟫_ℝ : EReal) := by
    intro xStar hxStar
    have hxStar_K : xStar ∈ innerLimitingNormalCone {p : H₁ | DG p ∈ K_D} 0 :=
      hcor.2.1 ▸ hxStar
    obtain ⟨y₀, hy₀_M⟩ := (hcor.2.2 xStar hxStar_K).1
    have hsing : disjMMultipliers G D xBar u xStar = {y₀} := by
      ext y; simp only [Set.mem_singleton_iff]
      exact ⟨fun hy ↦ huniq xStar y y₀ hy hy₀_M, fun hy ↦ hy ▸ hy₀_M⟩
    exact ⟨y₀, hsing, (hcor.2.2 xStar hxStar_K).2.1 y₀ hy₀_M⟩
  exact ⟨⟨hdom_i, heq_dir_prox, hpart_i⟩, ⟨hdom_ii, heq_dir_lim, hpart_ii⟩⟩

end GenAndDirectionalNondegeneracy

/-! ### `[Nontrivial]` Witnesses -/

section Witnesses

private lemma quad_coordAxes_derivs :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
    let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ x 0 • e₀ + (x 1 + x 0 ^ 2) • e₁
    let DG := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let D2G : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      ((2 : ℝ) • p0).smulRight (p0.smulRight e₁)
    ContDiff ℝ 2 G ∧ fderiv ℝ G 0 = DG ∧ fderiv ℝ (fderiv ℝ G) 0 = D2G := by
  intro e₀ e₁ p0 G DG D2G
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hc0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := p0.contDiff
  have hc1 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 + x 0 ^ 2) :=
    p1.contDiff.add (hc0.pow 2)
  have hG_c2 : ContDiff ℝ 2 G := (hc0.smul contDiff_const).add (hc1.smul contDiff_const)
  have hp0 : ∀ x, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) p0 x :=
    fun x ↦ p0.hasFDerivAt
  have hp1 : ∀ x, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) p1 x :=
    fun x ↦ p1.hasFDerivAt
  have hfd_all : ∀ x, HasFDerivAt G (DG + ((2 * x 0) • p0).smulRight e₁) x := fun x ↦ by
    have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2) ((2 * x 0) • p0) x := by
      convert (hp0 x).pow 2 using 1; ext v; simp [p0]
    have htot := ((hp0 x).smul_const e₀).add (((hp1 x).add hsq).smul_const e₁)
    convert htot using 1
    ext v i; fin_cases i <;> simp [DG, p0, p1, e₀, e₁]
  have hfd0 : fderiv ℝ G 0 = DG := by
    have h := (hfd_all 0).fderiv; simpa using h
  have hfd2 : fderiv ℝ (fderiv ℝ G) 0 = D2G := by
    have heq : fderiv ℝ G = fun x ↦ DG + (2 * x 0) • (p0.smulRight e₁) := by
      ext x v i
      have hx := DFunLike.congr_fun ((hfd_all x).fderiv) v
      have hxi := congrArg (fun f : EuclideanSpace ℝ (Fin 2) ↦ f i) hx
      simpa [DG, p0, e₁] using hxi
    rw [heq]
    have h_op : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
        DG + (2 * x 0) • (p0.smulRight e₁)) D2G 0 := by
      have hs := (hasFDerivAt_const DG 0).add
        (((hp0 0).const_mul (2 : ℝ)).smul_const (p0.smulRight e₁))
      convert hs using 1
      ext v w i; simp [D2G, p0]
    exact h_op.fderiv
  exact ⟨hG_c2, hfd0, hfd2⟩

/-- Positive and negative `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)`:
for the nonlinear map `G(x₀, x₁) = (x₀, x₁ + x₀²)` into `coordAxesSet` at `xBar = 0`, `u = e₀`,
directional normal cone equality, exact curvature evaluation (`d² δ_Γ(0; xStar)(e₀) = 2 * xStar 1`),
translated-cone evaluation (`-σ̂ = 2 * xStar 1` with `p₀ = -2 • e₁`), and singleton multipliers (
`{xStar}` and `dom σ = dom σ̂ = {xStar | xStar 0 = 0}`) hold, while `e₀ ∉ dom σ̂`,
`d² δ_Γ(0; e₀)(e₀) = ⊥`, and `d² δ_Γ(0; -e₀)(e₀) = ⊤`. -/
theorem disjunctive_coordAxesSet_quad_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ x 0 • e₀ + (x 1 + x 0 ^ 2) • e₁
    dirLimitingNormalCone (G ⁻¹' coordAxesSet) 0 e₀ = {xStar | xStar 0 = 0} ∧
      {xStar | supportFun (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (secondOrderTangentSet (G ⁻¹' coordAxesSet) 0 e₀) xStar ≠ ⊥ ∧
        supportFun (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (secondOrderTangentSet (G ⁻¹' coordAxesSet) 0 e₀) xStar ≠ ⊤} =
        {xStar | xStar 0 = 0} ∧
      {xStar | lowerGenSupportFun
        (secondOrderTangentSet (G ⁻¹' coordAxesSet) 0 e₀) xStar ≠ ⊥ ∧
        lowerGenSupportFun
          (secondOrderTangentSet (G ⁻¹' coordAxesSet) 0 e₀) xStar ≠ ⊤} =
        {xStar | xStar 0 = 0} ∧
      (∀ xStar : EuclideanSpace ℝ (Fin 2), xStar 0 = 0 →
        disjSMultipliers G coordAxesSet 0 e₀ xStar = {xStar} ∧
        disjMMultipliers G coordAxesSet 0 e₀ xStar = {xStar} ∧
        secondSubderiv (charIndicator (G ⁻¹' coordAxesSet)) 0 xStar e₀ =
          ((2 * xStar 1 : ℝ) : EReal) ∧
        -lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' coordAxesSet) 0 e₀) xStar =
          ((2 * xStar 1 : ℝ) : EReal)) ∧
      secondSubderiv (charIndicator (G ⁻¹' coordAxesSet)) 0 e₁ e₀ = 2 ∧
      e₀ ∉ {xStar | lowerGenSupportFun
        (secondOrderTangentSet (G ⁻¹' coordAxesSet) 0 e₀) xStar ≠ ⊥ ∧
        lowerGenSupportFun
          (secondOrderTangentSet (G ⁻¹' coordAxesSet) 0 e₀) xStar ≠ ⊤} ∧
      secondSubderiv (charIndicator (G ⁻¹' coordAxesSet)) 0 e₀ e₀ = ⊥ ∧
      secondSubderiv (charIndicator (G ⁻¹' coordAxesSet)) 0 (-e₀) e₀ = ⊤ := by
  intro e₀ e₁ G
  obtain ⟨hG_c2, hfd0, hfd2⟩ := quad_coordAxes_derivs
  have hx0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ G ⁻¹' coordAxesSet := by
    simp [G, mem_coordAxesSet_iff]
  have hG0 : G 0 = 0 := by simp [G]
  have he₀_tan : e₀ ∈ posTangentConeAt coordAxesSet 0 := by
    rw [mem_posTangentConeAt_iff_exists_seq_pos]
    exact ⟨fun k ↦ 1 / ((k : ℝ) + 1), fun _ ↦ e₀, inv_nat_pos', tendsto_inv_nat',
      tendsto_const_nhds, fun _ ↦ Or.inr (by simp [e₀])⟩
  have hu_lin : e₀ ∈ disjLinCone G coordAxesSet 0 := by
    rw [mem_disjLinCone_iff, hfd0, hG0]; exact he₀_tan
  have hnd :
      ∀ yStar ∈ Submodule.span ℝ (dirLimitingNormalCone coordAxesSet (G 0) (fderiv ℝ G 0 e₀)),
        (fderiv ℝ G 0).adjoint yStar = 0 → yStar = 0 := fun yStar _ hadj ↦ by
    rwa [hfd0, ContinuousLinearMap.adjoint_id] at hadj
  have h41 := dirLimitingNormalCone_disjunctive_eq_of_directionalNondegeneracy
    isPolyhedralSet_coordAxesSet hx0 (hG_c2.contDiffAt.of_le one_le_two) e₀ hnd
  have hcor57 := disjunctive_secondOrder_of_directionalNondegeneracy
    isPolyhedralSet_coordAxesSet hx0 hu_lin hG_c2.contDiffAt hnd
  have hdir_axes : dirLimitingNormalCone coordAxesSet (G 0) (fderiv ℝ G 0 e₀) =
      {xStar : EuclideanSpace ℝ (Fin 2) | xStar 0 = 0} := by
    rw [hG0, hfd0, ContinuousLinearMap.id_apply]
    ext xStar; exact mem_dirLimitingNormalCone_coordAxesSet_zero_single_zero_iff
  have him_id : ∀ S : Set (EuclideanSpace ℝ (Fin 2)),
      ⇑(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) '' S = S := fun S ↦ by
    ext x; simp
  have hdom1 : {xStar : EuclideanSpace ℝ (Fin 2) | xStar 0 = 0} =
      (fderiv ℝ G 0).adjoint ''
        innerLimitingNormalCone (posTangentConeAt coordAxesSet (G 0)) (fderiv ℝ G 0 e₀) := by
    rw [← h41.2.1, ← hdir_axes, hfd0, ContinuousLinearMap.adjoint_id, him_id]
  have hdir_eq : dirLimitingNormalCone (G ⁻¹' coordAxesSet) 0 e₀ = {xStar | xStar 0 = 0} := by
    rw [h41.1, h41.2.1, ← hdom1]
  have hdom_sig : {xStar | supportFun (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (secondOrderTangentSet (G ⁻¹' coordAxesSet) 0 e₀) xStar ≠ ⊥ ∧
      supportFun (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (secondOrderTangentSet (G ⁻¹' coordAxesSet) 0 e₀) xStar ≠ ⊤} = {xStar | xStar 0 = 0} := by
    have hpos_axes : posTangentConeAt coordAxesSet 0 = coordAxesSet := by
      have hcone : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ coordAxesSet, c • x ∈ coordAxesSet := by
        rintro c _ x (hx0' | hx1')
        · exact Or.inl (by simp [hx0'])
        · exact Or.inr (by simp [hx1'])
      simpa using posTangentConeAt_cone_eq isClosed_coordAxesSet hcone 0
    have hpol_eq : innerFrechetNormalCone (posTangentConeAt coordAxesSet 0) e₀ =
        {xStar : EuclideanSpace ℝ (Fin 2) | xStar 0 = 0} := by
      refine Subset.antisymm ?_ ?_
      · intro zStar hzStar
        have hz_lim : zStar ∈ innerLimitingNormalCone (posTangentConeAt coordAxesSet 0) e₀ :=
          innerFrechetNormalCone_subset_innerLimitingNormalCone _ _ hzStar
        rw [← dirLimitingNormalCone_eq_innerLimiting_posTangentConeAt_of_isPolyhedralSet
          isPolyhedralSet_coordAxesSet zero_mem_coordAxesSet e₀] at hz_lim
        exact mem_dirLimitingNormalCone_coordAxesSet_zero_single_zero_iff.mp hz_lim
      · intro zStar hz0
        rw [hpos_axes, mem_innerFrechetNormalCone_iff_exists_pos]
        refine ⟨Or.inr (by simp [e₀]), fun ε hε ↦ ⟨1 / 2, by norm_num, fun y hy hyn ↦ ?_⟩⟩
        have hy0_ne : y 0 ≠ 0 := fun hy0 ↦ by
          have hc : |y 0 - 1| ≤ ‖y - e₀‖ := by
            have h1 := PiLp.norm_apply_le (p := 2) (y - e₀) 0
            simpa [e₀, PiLp.sub_apply, Real.norm_eq_abs] using h1
          rw [hy0, zero_sub, abs_neg, abs_one] at hc; linarith
        have hy1 : y 1 = 0 := (mem_coordAxesSet_iff.mp hy).resolve_left hy0_ne
        have hinner : ⟪zStar, y - e₀⟫_ℝ = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
          simp only [PiLp.sub_apply, star_trivial]
          rw [show zStar.ofLp 0 = 0 from hz0, show y.ofLp 1 = 0 from hy1]
          simp [e₀]
        rw [hinner]; positivity
    rw [hcor57.1.1, hG0, hfd0, ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id,
      him_id, hpol_eq]
  have hdom_hat : {xStar | lowerGenSupportFun
      (secondOrderTangentSet (G ⁻¹' coordAxesSet) 0 e₀) xStar ≠ ⊥ ∧
      lowerGenSupportFun
        (secondOrderTangentSet (G ⁻¹' coordAxesSet) 0 e₀) xStar ≠ ⊤} =
      {xStar | xStar 0 = 0} := by
    rw [hcor57.2.1, hG0, hfd0, ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id,
      him_id, ← dirLimitingNormalCone_eq_innerLimiting_posTangentConeAt_of_isPolyhedralSet
        isPolyhedralSet_coordAxesSet zero_mem_coordAxesSet e₀]
    ext xStar; exact mem_dirLimitingNormalCone_coordAxesSet_zero_single_zero_iff
  have hfor : ∀ xStar : EuclideanSpace ℝ (Fin 2), xStar 0 = 0 →
      disjSMultipliers G coordAxesSet 0 e₀ xStar = {xStar} ∧
      disjMMultipliers G coordAxesSet 0 e₀ xStar = {xStar} ∧
      secondSubderiv (charIndicator (G ⁻¹' coordAxesSet)) 0 xStar e₀ =
        ((2 * xStar 1 : ℝ) : EReal) ∧
      -lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' coordAxesSet) 0 e₀) xStar =
        ((2 * xStar 1 : ℝ) : EReal) := by
    intro xStar hx0'
    have hxStar_sig : xStar ∈ {z |
        supportFun (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (secondOrderTangentSet (G ⁻¹' coordAxesSet) 0 e₀) z ≠ ⊥ ∧
        supportFun (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (secondOrderTangentSet (G ⁻¹' coordAxesSet) 0 e₀) z ≠ ⊤} := by
      rw [hdom_sig]; exact hx0'
    have hxStar_hat : xStar ∈ {z |
        lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' coordAxesSet) 0 e₀) z ≠ ⊥ ∧
        lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' coordAxesSet) 0 e₀) z ≠ ⊤} := by
      rw [hdom_hat]; exact hx0'
    obtain ⟨y₁, hy₁_sing, hsub1, hsup1⟩ := hcor57.1.2.2 xStar hxStar_sig
    obtain ⟨y₂, hy₂_sing, hhat2⟩ := hcor57.2.2.2 xStar hxStar_hat
    have hy₁_mem : y₁ ∈ disjSMultipliers G coordAxesSet 0 e₀ xStar := by
      rw [hy₁_sing]; exact Set.mem_singleton y₁
    have hy₂_mem : y₂ ∈ disjMMultipliers G coordAxesSet 0 e₀ xStar := by
      rw [hy₂_sing]; exact Set.mem_singleton y₂
    have hy₁_eq : y₁ = xStar := by
      have hadj := (mem_disjSMultipliers_iff.mp hy₁_mem).2
      rw [hfd0, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] at hadj
      exact hadj.symm
    have hy₂_eq : y₂ = xStar := by
      have hadj := (mem_disjMMultipliers_iff.mp hy₂_mem).2
      rw [hfd0, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] at hadj
      exact hadj.symm
    have hD2_val : ⟪xStar, fderiv ℝ (fderiv ℝ G) 0 e₀ e₀⟫_ℝ = 2 * xStar 1 := by
      rw [hfd2]
      have he00 : (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0) e₀ = 1 := by simp [e₀]
      have hvec : (((2 : ℝ) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).smulRight
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).smulRight e₁)) e₀ e₀ = (2 : ℝ) • e₁ := by
        simp [he00]
      rw [hvec, real_inner_smul_right, EuclideanSpace.inner_single_right]; simp
    rw [hy₁_eq] at hy₁_sing hsup1
    rw [hy₂_eq] at hy₂_sing hhat2
    exact ⟨hy₁_sing, hy₂_sing, by rw [hsub1, hsup1, hD2_val], by rw [hhat2, hD2_val]⟩
  have he₁_val : secondSubderiv (charIndicator (G ⁻¹' coordAxesSet)) 0 e₁ e₀ = 2 := by
    have h1 := (hfor e₁ (by dsimp [e₁]; simp)).2.2.1
    have he11 : e₁ (1 : Fin 2) = (1 : ℝ) := by simp [e₁]
    rw [he11, mul_one] at h1
    exact h1
  have he₀_not : e₀ ∉ {xStar | lowerGenSupportFun
      (secondOrderTangentSet (G ⁻¹' coordAxesSet) 0 e₀) xStar ≠ ⊥ ∧
      lowerGenSupportFun
        (secondOrderTangentSet (G ⁻¹' coordAxesSet) 0 e₀) xStar ≠ ⊤} := by
    rw [hdom_hat]; simp [e₀]
  have he₀_bot : secondSubderiv (charIndicator (G ⁻¹' coordAxesSet)) 0 e₀ e₀ = ⊥ := by
    rw [secondSubderiv_charIndicator_eq_liminf hx0]
    let t : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)
    let wSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ e₀ + (-t k) • e₁
    have ht_pos : ∀ k, 0 < t k := inv_nat_pos'
    have hmem : ∀ k, 0 + t k • wSeq k ∈ G ⁻¹' coordAxesSet := fun k ↦ by
      change G (0 + t k • wSeq k) ∈ coordAxesSet
      rw [mem_coordAxesSet_iff]; right
      simp [G, wSeq, e₀, e₁]; ring
    have hp : Tendsto (fun k ↦ (t k, wSeq k)) atTop (𝓝[>] (0 : ℝ) ×ˢ 𝓝 e₀) :=
      (tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_nat', Eventually.of_forall ht_pos⟩).prodMk (by
        simpa [wSeq, t] using (tendsto_const_nhds (x := e₀)).add
          ((tendsto_inv_nat'.neg).smul_const e₁))
    have hcomp : ((fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        by classical exact if 0 + p.1 • p.2 ∈ G ⁻¹' coordAxesSet then
          ((-2 * ⟪e₀, p.2⟫_ℝ / p.1 : ℝ) : EReal) else (⊤ : EReal)) ∘
        fun k ↦ (t k, wSeq k)) = fun k : ℕ ↦ ((-2 * ((k : ℝ) + 1) : ℝ) : EReal) := by
      ext k; dsimp; classical simp only [hmem k, ↓reduceIte]
      have hin : ⟪e₀, wSeq k⟫_ℝ = 1 := by
        simp [wSeq, e₀, e₁, inner_add_right, real_inner_smul_right,
          EuclideanSpace.inner_single_right]
      rw [hin]; dsimp [t]; congr 1; field_simp
    have hbot : Tendsto (fun k : ℕ ↦ -2 * ((k : ℝ) + 1)) atTop atBot := by
      rw [tendsto_atBot]; intro M; obtain ⟨K, hK⟩ := exists_nat_gt (-M / 2)
      refine eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
      have hle : (K : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    exact le_bot_iff.mp ((hp.liminf_le_liminf_comp).trans
      (by rw [hcomp, (EReal.tendsto_coe_nhds_bot_iff.mpr hbot).liminf_eq]))
  have hneg_e₀_top : secondSubderiv (charIndicator (G ⁻¹' coordAxesSet)) 0 (-e₀) e₀ = ⊤ :=
    secondSubderiv_charIndicator_eq_top_of_notMem hx0 (Or.inr (by
      rw [inner_neg_left, EuclideanSpace.inner_single_left]; simp [e₀]))
  exact ⟨hdir_eq, hdom_sig, hdom_hat, hfor, he₁_val, he₀_not, he₀_bot, hneg_e₀_top⟩

/-- Negative / non-singleton multiplier witness on `ℝ → EuclideanSpace ℝ (Fin 2)`:
for `G x = x • e₀` into `coordAxesSet` at `xBar = 0` in direction `u = 1`, directional
nondegeneracy fails at `yStar = e₁`, and `disjMMultipliers G coordAxesSet 0 1 0` contains every
multiple `c • e₁` (hence is not a singleton). -/
theorem disjunctive_nonunique_multiplier_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let G : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ x • e₀
    e₁ ∈ Submodule.span ℝ (dirLimitingNormalCone coordAxesSet (G 0) (fderiv ℝ G 0 1)) ∧
      (fderiv ℝ G 0).adjoint e₁ = 0 ∧
      ∀ c : ℝ, c • e₁ ∈ disjMMultipliers G coordAxesSet 0 1 0 := by
  intro e₀ e₁ G
  have hfd : HasFDerivAt G ((ContinuousLinearMap.id ℝ ℝ).smulRight e₀) 0 :=
    (hasFDerivAt_id (0 : ℝ)).smul_const e₀
  have hadj : (fderiv ℝ G 0).adjoint e₁ = 0 := by
    refine ext_inner_right ℝ fun t ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, hfd.fderiv]
    simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have hmem_dir : ∀ c : ℝ, c • e₁ ∈ dirLimitingNormalCone coordAxesSet (G 0) (fderiv ℝ G 0 1) := by
    intro c
    rw [show G 0 = 0 by simp [G], hfd.fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul]
    rw [mem_dirLimitingNormalCone_coordAxesSet_zero_single_zero_iff]
    simp [e₁]
  refine ⟨Submodule.subset_span (by simpa using hmem_dir 1), hadj, fun c ↦ ?_⟩
  rw [mem_disjMMultipliers_iff,
    ← dirLimitingNormalCone_eq_innerLimiting_posTangentConeAt_of_isPolyhedralSet
      isPolyhedralSet_coordAxesSet (by simp [G, mem_coordAxesSet_iff])]
  exact ⟨hmem_dir c, by rw [map_smul, hadj, smul_zero]⟩

end Witnesses

end Papers.arxiv_2203_10015

