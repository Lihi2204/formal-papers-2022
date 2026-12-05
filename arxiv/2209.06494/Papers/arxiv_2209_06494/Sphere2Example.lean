module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Abolfazl Aghili, Hanieh Mirebrahimi,
   Ameneh Babaee, "On the Targeted Complexity of a Map", arXiv:2209.06494 (v1),
   https://arxiv.org/abs/2209.06494. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

import Mathlib.Analysis.Normed.Module.Connected
public import Papers.arxiv_2209_06494.TargetedPavesic

/-!
# Section 4 Example: Upper Hemisphere Contraction on $S^2$

This module formalizes **Section 4, Example (item 4, `Figure \ref{fi5.1nn}`, line 402)** of
Aghili, Mirebrahimi, and Babaee (`arXiv:2209.06494v1`): for $X = S^2$, $B$ the closed upper
hemisphere $\{p \in S^2 \mid p_2 \ge 0\}$, and $f : S^2 \to S^2$ the self-map contracting $B$ to
the north pole and stretching the open lower hemisphere homeomorphically onto $S^2 \setminus \{N\}$,
we prove $\mathrm{TC}^P(f, B) = \mathrm{cat}(f) = \mathrm{cat}(S^2) = 1$.

## Main declarations

- `Papers.arxiv_2209_06494.northPole2`, `Papers.arxiv_2209_06494.southPole2`,
  `Papers.arxiv_2209_06494.upperHemisphere2`: distinguished poles and closed upper hemisphere on
  `Sphere2`.
- `Papers.arxiv_2209_06494.contractUpperHemisphere2`: continuous self-map of `Sphere2`
  contracting `upperHemisphere2` to `northPole2`.
- `Papers.arxiv_2209_06494.contractUpperHemisphere2_homotopic_id`: homotopy
  `contractUpperHemisphere2 ~ id_{S^2}` via normalized linear interpolation (since `f(p) ≠ -p`).
- `Papers.arxiv_2209_06494.lsCategoryMap_contractUpperHemisphere2`:
  `cat(contractUpperHemisphere2) = 1`.
- `Papers.arxiv_2209_06494.pavesicTargetedTC_contractUpperHemisphere2`:
  `TC^P(contractUpperHemisphere2, upperHemisphere2) = 1`.
-/

public section

open Set ContinuousMap TopologicalSpace Topology
open scoped unitInterval

namespace Papers.arxiv_2209_06494

section Sphere2Example

/-- North pole `(0, 0, 1)` on `Sphere2`. -/
@[expose] noncomputable def northPole2 : Sphere2 :=
  ⟨EuclideanSpace.single 2 1, by simp⟩

/-- South pole `(0, 0, -1)` on `Sphere2`. -/
@[expose] noncomputable def southPole2 : Sphere2 :=
  ⟨EuclideanSpace.single 2 (-1), by simp⟩

/-- Closed upper hemisphere `{p ∈ S^2 | p_2 ≥ 0}` (Section 4, Example item 4). -/
@[expose] def upperHemisphere2 : Set Sphere2 :=
  {p : Sphere2 | (0 : ℝ) ≤ p.1 2}

private lemma sphere2_coord_sq_sum (p : Sphere2) :
    (p.1 0) ^ 2 + (p.1 1) ^ 2 + (p.1 2) ^ 2 = 1 := by
  have hnorm : ‖p.1‖ = 1 := by
    have hp := p.2
    simp only [Metric.mem_sphere, dist_zero_right] at hp
    exact hp
  have hsq : ‖p.1‖ ^ 2 = (1 : ℝ) := by rw [hnorm]; norm_num
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
  simp only [Real.norm_eq_abs, sq_abs] at hsq
  exact hsq

/-- Radial stereographic-type expansion of the lower hemisphere `p_2 ≤ 0` into `ℝ^3`
(extended continuously to all of `S^2` via `max 0 (-z) / (1 - min 0 z)`). -/
@[expose] noncomputable def lowerHemisphereMapVec (p : Sphere2) : EuclideanSpace ℝ (Fin 3) :=
  let z := p.1 2
  let r := 2 * Real.sqrt (max 0 (-z) / (1 - min 0 z))
  WithLp.toLp 2 ![r * p.1 0, r * p.1 1, 2 * z + 1]

private lemma norm_lowerHemisphereMapVec (p : Sphere2) (hz : p.1 2 ≤ 0) :
    ‖lowerHemisphereMapVec p‖ = 1 := by
  have hsq_sum := sphere2_coord_sq_sum p
  have h1z : 0 < 1 - p.1 2 := by linarith
  have hnonneg : 0 ≤ -p.1 2 / (1 - p.1 2) := div_nonneg (by linarith) h1z.le
  have hmax : max 0 (-p.1 2) = -p.1 2 := max_eq_right (by linarith)
  have hmin : min 0 (p.1 2) = p.1 2 := min_eq_right hz
  have hnorm_sq : ‖lowerHemisphereMapVec p‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    dsimp [lowerHemisphereMapVec]
    rw [hmax, hmin]
    simp only [sq_abs]
    have hsqrt : Real.sqrt (-p.1 2 / (1 - p.1 2)) ^ 2 = -p.1 2 / (1 - p.1 2) :=
      Real.sq_sqrt hnonneg
    have hxy : (p.1 0) ^ 2 + (p.1 1) ^ 2 = 1 - (p.1 2) ^ 2 := by linarith
    calc
      (2 * Real.sqrt (-p.1 2 / (1 - p.1 2)) * p.1 0) ^ 2 +
          (2 * Real.sqrt (-p.1 2 / (1 - p.1 2)) * p.1 1) ^ 2 +
          (2 * p.1 2 + 1) ^ 2
        = 4 * (Real.sqrt (-p.1 2 / (1 - p.1 2)) ^ 2) * ((p.1 0) ^ 2 + (p.1 1) ^ 2) +
            (2 * p.1 2 + 1) ^ 2 := by ring
      _ = 4 * (-p.1 2 / (1 - p.1 2)) * (1 - (p.1 2) ^ 2) + (2 * p.1 2 + 1) ^ 2 := by
          rw [hsqrt, hxy]
      _ = 1 := by
          have hne : 1 - p.1 2 ≠ 0 := h1z.ne'
          field_simp [hne]
          ring
  have hnonneg_norm : 0 ≤ ‖lowerHemisphereMapVec p‖ := norm_nonneg _
  nlinarith

/-- Membership of `lowerHemisphereMapVec p` in the unit sphere `Sphere2` when `p_2 ≤ 0`. -/
lemma mem_sphere2_lowerHemisphereMapVec (p : Sphere2) (hz : p.1 2 ≤ 0) :
    lowerHemisphereMapVec p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  simp only [Metric.mem_sphere, dist_zero_right]
  exact norm_lowerHemisphereMapVec p hz

/-- Self-map `f : S^2 → S^2` contracting the upper hemisphere `upperHemisphere2` to `northPole2`
and stretching the open lower hemisphere homeomorphically onto `S^2 \ {northPole2}`
(Section 4, Example item 4, `Figure \ref{fi5.1nn}`). -/
@[expose] noncomputable def contractUpperHemisphere2 : C(Sphere2, Sphere2) where
  toFun p :=
    if hz : (0 : ℝ) ≤ p.1 2 then
      northPole2
    else
      ⟨lowerHemisphereMapVec p, mem_sphere2_lowerHemisphereMapVec p (le_of_not_ge hz)⟩
  continuous_toFun := by
    have hp2 : Continuous (fun p : Sphere2 ↦ p.1 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp continuous_subtype_val
    have hp0 : Continuous (fun p : Sphere2 ↦ p.1 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_subtype_val
    have hp1 : Continuous (fun p : Sphere2 ↦ p.1 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp continuous_subtype_val
    have hdiv : Continuous (fun p : Sphere2 ↦ max 0 (-p.1 2) / (1 - min 0 (p.1 2))) :=
      (continuous_const.max hp2.neg).div (continuous_const.sub (continuous_const.min hp2))
        fun p ↦ by
          have hmin : min 0 (p.1 2) ≤ 0 := min_le_left 0 (p.1 2)
          linarith
    have hr : Continuous (fun p : Sphere2 ↦ 2 * Real.sqrt (max 0 (-p.1 2) / (1 - min 0 (p.1 2)))) :=
      continuous_const.mul hdiv.sqrt
    have hvec : Continuous (fun p : Sphere2 ↦
        ![2 * Real.sqrt (max 0 (-p.1 2) / (1 - min 0 (p.1 2))) * p.1 0,
          2 * Real.sqrt (max 0 (-p.1 2) / (1 - min 0 (p.1 2))) * p.1 1,
          2 * p.1 2 + 1]) := by
      refine continuous_pi fun i ↦ ?_
      fin_cases i
      · exact hr.mul hp0
      · exact hr.mul hp1
      · exact (continuous_const.mul hp2).add continuous_const
    have hlow : Continuous lowerHemisphereMapVec :=
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp hvec
    have hcont_if : Continuous (fun p : Sphere2 ↦
        if (0 : ℝ) ≤ p.1 2 then northPole2.1 else lowerHemisphereMapVec p) := by
      refine Continuous.if_le continuous_const hlow continuous_const hp2 fun p hp ↦ ?_
      have hpz : p.1 2 = 0 := hp.symm
      ext i
      fin_cases i <;> simp [northPole2, lowerHemisphereMapVec, hpz]
    have hcont_val : Continuous (fun p : Sphere2 ↦
        (if hz : (0 : ℝ) ≤ p.1 2 then northPole2 else
          (⟨lowerHemisphereMapVec p, mem_sphere2_lowerHemisphereMapVec p
            (le_of_not_ge hz)⟩ : Sphere2)).1) :=
      hcont_if.congr fun p ↦ by split_ifs <;> rfl
    exact Continuous.subtype_mk
      (p := fun v : EuclideanSpace ℝ (Fin 3) ↦ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      hcont_val fun p ↦ (if hz : (0 : ℝ) ≤ p.1 2 then northPole2 else
        ⟨lowerHemisphereMapVec p, mem_sphere2_lowerHemisphereMapVec p (le_of_not_ge hz)⟩).2

/-- `contractUpperHemisphere2` sends every point of `upperHemisphere2` to `northPole2`. -/
theorem contractUpperHemisphere2_apply_of_mem {p : Sphere2} (hp : p ∈ upperHemisphere2) :
    contractUpperHemisphere2 p = northPole2 := by
  dsimp [contractUpperHemisphere2]
  split_ifs with h
  · rfl
  · exact absurd hp h

/-- Image of `upperHemisphere2` under `contractUpperHemisphere2` is `{northPole2}`. -/
theorem contractUpperHemisphere2_image_upperHemisphere2 :
    contractUpperHemisphere2 '' upperHemisphere2 = {northPole2} := by
  have hnorth_mem : northPole2 ∈ upperHemisphere2 := by
    dsimp [upperHemisphere2, northPole2]
    simp
  ext y
  simp only [mem_image, mem_singleton_iff]
  refine ⟨fun ⟨p, hp, hpy⟩ ↦ hpy ▸ contractUpperHemisphere2_apply_of_mem hp, fun h ↦ ?_⟩
  exact ⟨northPole2, hnorth_mem, h ▸ contractUpperHemisphere2_apply_of_mem hnorth_mem⟩

private lemma contractUpperHemisphere2_val_ne_neg (p : Sphere2) :
    (contractUpperHemisphere2 p).1 ≠ -p.1 := by
  intro heq
  by_cases hz : (0 : ℝ) ≤ p.1 2
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) heq
    rw [contractUpperHemisphere2_apply_of_mem hz] at h1
    simp [northPole2] at h1
    linarith
  · have hz_lt : p.1 2 < 0 := lt_of_not_ge hz
    have hval : (contractUpperHemisphere2 p).1 = lowerHemisphereMapVec p := by
      dsimp [contractUpperHemisphere2]
      split_ifs with h
      · exact absurd h hz
      · rfl
    rw [hval] at heq
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) heq
    dsimp [lowerHemisphereMapVec] at h2
    change 2 * p.1 2 + 1 = -p.1 2 at h2
    have hpz : p.1 2 = -1 / 3 := by linarith
    have hsqrt : Real.sqrt (-p.1 2 / (1 - p.1 2)) = 1 / 2 := by
      have hquot : -p.1 2 / (1 - p.1 2) = (1 / 2 : ℝ) ^ 2 := by
        rw [hpz]
        norm_num
      rw [hquot, Real.sqrt_sq (by norm_num)]
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) heq
    dsimp [lowerHemisphereMapVec] at h0 h1
    have hmax : max 0 (-p.1 2) = -p.1 2 := max_eq_right (by linarith)
    have hmin : min 0 (p.1 2) = p.1 2 := min_eq_right hz_lt.le
    rw [hmax, hmin] at h0 h1
    change 2 * Real.sqrt (-p.1 2 / (1 - p.1 2)) * p.1 0 = -p.1 0 at h0
    change 2 * Real.sqrt (-p.1 2 / (1 - p.1 2)) * p.1 1 = -p.1 1 at h1
    rw [hsqrt] at h0 h1
    have hp0 : p.1 0 = 0 := by linarith
    have hp1 : p.1 1 = 0 := by linarith
    have hsum := sphere2_coord_sq_sum p
    rw [hp0, hp1, hpz] at hsum
    norm_num at hsum

private noncomputable def sphere2SegmentVec (t : I) (p : Sphere2) : EuclideanSpace ℝ (Fin 3) :=
  (1 - (t : ℝ)) • (contractUpperHemisphere2 p).1 + (t : ℝ) • p.1

private lemma sphere2SegmentVec_ne_zero (t : I) (p : Sphere2) :
    sphere2SegmentVec t p ≠ 0 := by
  intro h0
  have h1 : (1 - (t : ℝ)) • (contractUpperHemisphere2 p).1 = -((t : ℝ) • p.1) :=
    eq_neg_of_add_eq_zero_left h0
  have hnorm : ‖(1 - (t : ℝ)) • (contractUpperHemisphere2 p).1‖ = ‖-((t : ℝ) • p.1)‖ :=
    congrArg norm h1
  have hnf : ‖(contractUpperHemisphere2 p).1‖ = 1 := by
    have hmem := (contractUpperHemisphere2 p).2
    simp only [Metric.mem_sphere, dist_zero_right] at hmem
    exact hmem
  have hnp : ‖p.1‖ = 1 := by
    have hmem := p.2
    simp only [Metric.mem_sphere, dist_zero_right] at hmem
    exact hmem
  rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2),
    Real.norm_of_nonneg t.2.1, hnf, hnp, mul_one, mul_one] at hnorm
  have hhalf : (t : ℝ) = 1 / 2 := by linarith
  dsimp [sphere2SegmentVec] at h0
  rw [hhalf] at h0
  have hsum : (contractUpperHemisphere2 p).1 + p.1 = 0 := by
    have hsmul : ((1 / 2 : ℝ)) • ((contractUpperHemisphere2 p).1 + p.1) = 0 := by
      convert h0 using 1
      module
    exact (smul_eq_zero.mp hsmul).resolve_left (by norm_num)
  exact contractUpperHemisphere2_val_ne_neg p (eq_neg_of_add_eq_zero_left hsum)

private lemma mem_sphere2_normalized_segment (q : I × Sphere2) :
    ‖sphere2SegmentVec q.1 q.2‖⁻¹ • sphere2SegmentVec q.1 q.2 ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sphere2SegmentVec_ne_zero q.1 q.2))]

/-- `contractUpperHemisphere2` is homotopic to `id_{S^2}` (since `f(p) ≠ -p` everywhere). -/
theorem contractUpperHemisphere2_homotopic_id :
    contractUpperHemisphere2.Homotopic (ContinuousMap.id Sphere2) := by
  have hcont_vec : Continuous (fun q : I × Sphere2 ↦ sphere2SegmentVec q.1 q.2) :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp (contractUpperHemisphere2.continuous.comp
        continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd))
  refine ⟨{
    toFun := fun q ↦ ⟨‖sphere2SegmentVec q.1 q.2‖⁻¹ • sphere2SegmentVec q.1 q.2,
      mem_sphere2_normalized_segment q⟩
    continuous_toFun :=
      Continuous.subtype_mk
        (p := fun v : EuclideanSpace ℝ (Fin 3) ↦
          v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        ((Continuous.inv₀ hcont_vec.norm fun q ↦
          norm_ne_zero_iff.mpr (sphere2SegmentVec_ne_zero q.1 q.2)).smul hcont_vec)
        mem_sphere2_normalized_segment
    map_zero_left := fun p ↦ by
      apply Subtype.ext
      have hv : sphere2SegmentVec 0 p = (contractUpperHemisphere2 p).1 := by
        simp [sphere2SegmentVec]
      have hnv : ‖sphere2SegmentVec 0 p‖ = 1 := by
        rw [hv]
        have hmem := (contractUpperHemisphere2 p).2
        simp only [Metric.mem_sphere, dist_zero_right] at hmem
        exact hmem
      change ‖sphere2SegmentVec 0 p‖⁻¹ • sphere2SegmentVec 0 p = (contractUpperHemisphere2 p).1
      rw [hv] at hnv ⊢
      rw [hnv, inv_one, one_smul]
    map_one_left := fun p ↦ by
      apply Subtype.ext
      have hv : sphere2SegmentVec 1 p = p.1 := by
        simp [sphere2SegmentVec]
      have hnv : ‖sphere2SegmentVec 1 p‖ = 1 := by
        rw [hv]
        have hmem := p.2
        simp only [Metric.mem_sphere, dist_zero_right] at hmem
        exact hmem
      change ‖sphere2SegmentVec 1 p‖⁻¹ • sphere2SegmentVec 1 p = p.1
      rw [hv] at hnv ⊢
      rw [hnv, inv_one, one_smul] }⟩

/-- `cat(contractUpperHemisphere2) = cat(id_{S^2}) = 1` (Section 4, Example item 4). -/
theorem lsCategoryMap_contractUpperHemisphere2 :
    lsCategoryMap contractUpperHemisphere2 = 1 := by
  have hcongr : lsCategoryMap contractUpperHemisphere2 =
      lsCategoryMap (ContinuousMap.id Sphere2) := by
    rw [lsCategoryMap_def, lsCategoryMap_def]
    congr 1
    refine iInf_congr fun k ↦ iInf_congr_Prop ?_ fun _ ↦ rfl
    refine ⟨fun ⟨U, hU, hnull⟩ ↦ ⟨U, hU, fun i ↦ ?_⟩,
      fun ⟨U, hU, hnull⟩ ↦ ⟨U, hU, fun i ↦ ?_⟩⟩
    · obtain ⟨y₀, ⟨Hy⟩⟩ := hnull i
      refine ⟨y₀, ((contractUpperHemisphere2_homotopic_id.symm.comp
        (Homotopic.refl (subtypeVal (U i : Set Sphere2)))).trans ⟨Hy⟩)⟩
    · obtain ⟨y₀, ⟨Hy⟩⟩ := hnull i
      refine ⟨y₀, ((contractUpperHemisphere2_homotopic_id.comp
        (Homotopic.refl (subtypeVal (U i : Set Sphere2)))).trans ⟨Hy⟩)⟩
  exact hcongr.trans lsCategoryMap_id_sphere2

/-- **Section 4 Example (item 4, `Figure \ref{fi5.1nn}`)**:
`TC^P(contractUpperHemisphere2, upperHemisphere2) = 1`. -/
theorem pavesicTargetedTC_contractUpperHemisphere2 :
    pavesicTargetedTC contractUpperHemisphere2 upperHemisphere2 = 1 := by
  have : Nonempty Sphere2 := ⟨northPole2⟩
  have hle : pavesicTargetedTC contractUpperHemisphere2 upperHemisphere2 ≤ 1 := by
    obtain ⟨c⟩ := TauCeti.nonempty_lsCategoricalCover_of_normalizedLSCategory_eq
      normalizedLSCategory_sphere2
    rw [pavesicTargetedTC_def, TauCeti.sectionalCategory_le_iff]
    refine TauCeti.SectionalCover.sectionalCategoryCount_le
      { opens := fun i ↦ Opens.comap ContinuousMap.fst (c.opens i)
        subset_iUnion := fun q _ ↦ by
          obtain ⟨i, hi⟩ := mem_iUnion.mp (c.subset_iUnion (mem_univ q.1))
          exact mem_iUnion.mpr ⟨i, hi⟩
        hasHomotopySection := fun i ↦ ?_ }
    obtain ⟨p_i, ⟨H⟩⟩ := c.nullhomotopic i
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num
    have hconn : PathConnectedSpace Sphere2 :=
      isPathConnected_iff_pathConnectedSpace.mp
        (isPathConnected_sphere hrank 0 zero_le_one)
    let ω : Path p_i northPole2 := PathConnectedSpace.somePath p_i northPole2
    let V : Opens (Sphere2 × (contractUpperHemisphere2 '' upperHemisphere2)) :=
      Opens.comap ContinuousMap.fst (c.opens i)
    let projV : C(V, c.opens i) := ⟨fun v ↦ ⟨v.1.1, v.2⟩, by fun_prop⟩
    let α : C(V, C(I, Sphere2)) :=
      (H.toContinuousMap.comp ⟨fun p : V × I ↦ (p.2, projV p.1), continuous_snd.prodMk
        (projV.continuous.comp continuous_fst)⟩).curry
    let β : C(V, C(I, Sphere2)) := ContinuousMap.const V ω.toContinuousMap
    have hjoin : ∀ v : V, α v 1 = β v 0 := fun v ↦
      (H.apply_one (projV v)).trans ω.source.symm
    have hmem : ∀ v : V, concatUnitPath (α v) (β v) (hjoin v) 1 ∈ upperHemisphere2 := fun v ↦ by
      rw [concatUnitPath_one]
      have h1 : β v 1 = northPole2 := ω.target
      rw [h1]
      dsimp [upperHemisphere2, northPole2]
      simp
    let s : C(V, TauCeti.RelativePathSpace Sphere2 upperHemisphere2) :=
      { toFun := fun v ↦ ⟨concatUnitPath (α v) (β v) (hjoin v), hmem v⟩
        continuous_toFun := Continuous.subtype_mk (continuous_concatUnitPath α β hjoin) hmem }
    refine ⟨s, ⟨{
      toFun := fun p ↦ ((s p.2).1 0, p.2.1.2)
      continuous_toFun :=
        ((continuous_eval_const 0).comp (continuous_subtype_val.comp (s.continuous.comp
          continuous_snd))).prodMk (continuous_snd.comp (continuous_subtype_val.comp
          continuous_snd))
      map_zero_left := fun v ↦ Prod.ext rfl (by
        apply Subtype.ext
        change v.1.2.1 = contractUpperHemisphere2 ((concatUnitPath (α v) (β v) (hjoin v)) 1)
        rw [concatUnitPath_one]
        have hβ : (β v) 1 = northPole2 := ω.target
        rw [hβ, contractUpperHemisphere2_apply_of_mem
          (by dsimp [upperHemisphere2, northPole2]; simp)]
        have hmem_v : v.1.2.1 ∈ ({northPole2} : Set Sphere2) :=
          contractUpperHemisphere2_image_upperHemisphere2 ▸ v.1.2.2
        exact mem_singleton_iff.mp hmem_v)
      map_one_left := fun v ↦ Prod.ext (by
        dsimp [s]
        rw [concatUnitPath_zero]
        exact H.apply_zero (projV v)) rfl }⟩⟩
  have hge : 1 ≤ pavesicTargetedTC contractUpperHemisphere2 upperHemisphere2 := by
    by_contra hlt
    rw [not_le, Order.lt_one_iff, pavesicTargetedTC_def,
      TauCeti.sectionalCategory_eq_zero_iff] at hlt
    obtain ⟨s, ⟨H⟩⟩ := hlt
    let q : C(Sphere2, Sphere2 × (contractUpperHemisphere2 '' upperHemisphere2)) :=
      ⟨fun p ↦ (p, ⟨northPole2, contractUpperHemisphere2_image_upperHemisphere2 ▸
        mem_singleton northPole2⟩), continuous_id.prodMk continuous_const⟩
    have hid_null : (ContinuousMap.id Sphere2).Homotopic
        (ContinuousMap.const Sphere2 northPole2) := by
      have h1 : (ContinuousMap.id Sphere2).Homotopic
          ⟨fun p ↦ (s (q p)).1 0, (continuous_eval_const 0).comp
            (continuous_subtype_val.comp (s.comp q).continuous)⟩ :=
        ⟨{
          toFun := fun r ↦ (H (unitInterval.symm r.1, q r.2)).1
          continuous_toFun := continuous_fst.comp (H.continuous.comp
            ((unitInterval.continuous_symm.comp continuous_fst).prodMk (q.continuous.comp
              continuous_snd)))
          map_zero_left := fun p ↦ by
            rw [unitInterval.symm_zero]
            exact congrArg Prod.fst (H.apply_one (q p))
          map_one_left := fun p ↦ by
            rw [unitInterval.symm_one]
            exact congrArg Prod.fst (H.apply_zero (q p)) }⟩
      have h2 : (⟨fun p ↦ (s (q p)).1 0, (continuous_eval_const 0).comp
          (continuous_subtype_val.comp (s.comp q).continuous)⟩ : C(Sphere2, Sphere2)).Homotopic
          ⟨fun p ↦ (s (q p)).1 1, (continuous_eval_const 1).comp
            (continuous_subtype_val.comp (s.comp q).continuous)⟩ :=
        ⟨{
          toFun := fun r ↦ (s (q r.2)).1 r.1
          continuous_toFun := continuous_eval.comp
            (((continuous_subtype_val.comp (s.comp q).continuous).comp continuous_snd).prodMk
              continuous_fst)
          map_zero_left := fun _ ↦ rfl
          map_one_left := fun _ ↦ rfl }⟩
      have hf_const : contractUpperHemisphere2.comp
          ⟨fun p ↦ (s (q p)).1 1, (continuous_eval_const 1).comp
            (continuous_subtype_val.comp (s.comp q).continuous)⟩ =
          ContinuousMap.const Sphere2 northPole2 :=
        ContinuousMap.ext fun p ↦ contractUpperHemisphere2_apply_of_mem (s (q p)).2
      exact contractUpperHemisphere2_homotopic_id.symm.trans
        ((Homotopic.refl contractUpperHemisphere2).comp (h1.trans h2) |>.trans
          (hf_const ▸ Homotopic.refl _))
    have hcat0 : TauCeti.normalizedLSCategory Sphere2 = 0 := by
      rw [TauCeti.normalizedLSCategory_eq_zero_iff]
      exact (contractible_iff_id_nullhomotopic Sphere2).mpr ⟨northPole2, hid_null⟩
    rw [normalizedLSCategory_sphere2] at hcat0
    exact one_ne_zero hcat0
  exact le_antisymm hle hge

end Sphere2Example

end Papers.arxiv_2209_06494
